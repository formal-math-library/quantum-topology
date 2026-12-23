/-
The stage of a diagram as layers on words of strands and labels `n`.
-/
import Canon.FoamCategories.Foam.Web
import Canon.FoamCategories.LadderPiece
import Mathlib.Data.List.ReduceOption

/-!
# The stage of a diagram on tokens

Once its zeros are erased, a sequence of labels of a stage is a word of tokens: a strand, or a
label `n`.  A cup splits a label `n` into a strand and its reverse and a cap merges these, and a
label `n` passes a strand by such a split and such a merge.  So the stage of a diagram is a
sequence of cups, caps and crossings on tokens, which is the diagram with zigzags inserted when
the labels `n` are forgotten.

* `FoamCat.TokenLayer`: a cup, a cap or a crossing between tokens.
* `FoamCat.stageTokens`: the tokens of a word at a stage.
* `FoamCat.stageLayers`: the layers of a diagram at a stage.
* `FoamCat.isTokenPath_stageLayers`: they lead from the stage to itself.
-/

namespace FoamCat

open Diagram.Layered

variable {n : ℕ}

/-- The label of a token: `n`, or the label of a strand. -/
def tokenLabel : Option (Strand n) → ℕ
  | none => n
  | some z => z.label

/-- A cup, a cap or a crossing between tokens that stay. -/
abbrev TokenLayer (n : ℕ) : Type :=
  List (Option (Strand n)) × Piece (Strand n) PEmpty.{1} × List (Option (Strand n))

namespace TokenLayer

/-- The tokens that enter a piece: a cup starts at a label `n`. -/
def tokensIn : Piece (Strand n) PEmpty.{1} → List (Option (Strand n))
  | .inl f => f.elim
  | .inr (.inl z) => [some z.reverse, some z]
  | .inr (.inr (.inl _)) => [none]
  | .inr (.inr (.inr (x, y, _))) => [some x, some y]

/-- The tokens that leave a piece: a cap ends at a label `n`. -/
def tokensOut : Piece (Strand n) PEmpty.{1} → List (Option (Strand n))
  | .inl f => f.elim
  | .inr (.inl _) => [none]
  | .inr (.inr (.inl z)) => [some z, some z.reverse]
  | .inr (.inr (.inr (x, y, _))) => [some y, some x]

/-- The tokens that enter a layer. -/
def dom (l : TokenLayer n) : List (Option (Strand n)) :=
  l.1 ++ tokensIn l.2.1 ++ l.2.2

/-- The tokens that leave a layer. -/
def cod (l : TokenLayer n) : List (Option (Strand n)) :=
  l.1 ++ tokensOut l.2.1 ++ l.2.2

/-- The layer with the labels `n` forgotten. -/
def forget (l : TokenLayer n) : LinkLayer n :=
  (l.1.reduceOption, l.2.1, l.2.2.reduceOption)

/-- Forgetting the labels `n` at the two ends of a layer. -/
theorem dom_forget (l : TokenLayer n) :
    (forget l).dom Strand.reverse PEmpty.elim = (dom l).reduceOption ∧
      (forget l).cod Strand.reverse PEmpty.elim = (cod l).reduceOption := by
  obtain ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  all_goals
    simp [forget, dom, cod, tokensIn, tokensOut, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
      List.reduceOption_append, List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]

end TokenLayer

/-- A sequence of layers of tokens that leads from one word to another. -/
def IsTokenPath : List (Option (Strand n)) → List (TokenLayer n) → List (Option (Strand n)) → Prop
  | u, [], v => u = v
  | u, l :: ls, v => u = TokenLayer.dom l ∧ IsTokenPath (TokenLayer.cod l) ls v

namespace IsTokenPath

/-- Sequences of layers with a common word compose. -/
theorem append : ∀ {A A' : List (TokenLayer n)} {u w v : List (Option (Strand n))},
    IsTokenPath u A w → IsTokenPath w A' v → IsTokenPath u (A ++ A') v
  | [], _, _, _, _, h, h' => by
    obtain rfl := h
    exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, append h.2 h'⟩

/-- Forgetting the labels `n` gives a sequence of layers of strands. -/
theorem forget : ∀ {ls : List (TokenLayer n)} {u v : List (Option (Strand n))},
    IsTokenPath u ls v → IsTanglePath u.reduceOption (ls.map TokenLayer.forget) v.reduceOption
  | [], _, _, h => congrArg List.reduceOption h
  | l :: _, _, _, h => by
    refine ⟨(congrArg List.reduceOption h.1).trans (TokenLayer.dom_forget l).1.symm, ?_⟩
    rw [(TokenLayer.dom_forget l).2]
    exact forget h.2

end IsTokenPath

/-- A label `n` brought from behind the strands `q` to the front of them, between the tokens `pre`
and `post`. -/
def passLeft (pre : List (Option (Strand n))) :
    List (Strand n) → List (Option (Strand n)) → List (TokenLayer n)
  | [], _ => []
  | z :: q, post =>
    passLeft (pre ++ [some z]) q post ++
      [(pre ++ [some z], .cup z.reverse, q.map some ++ post),
        (pre, .cap z.reverse, some z :: q.map some ++ post)]

/-- A label `n` brought from in front of the strands `q` to behind them, between the tokens `pre`
and `post`. -/
def passRight (pre : List (Option (Strand n))) :
    List (Strand n) → List (Option (Strand n)) → List (TokenLayer n)
  | [], _ => []
  | z :: q, post =>
    [(pre, .cup z, some z :: q.map some ++ post), (pre ++ [some z], .cap z, q.map some ++ post)] ++
      passRight (pre ++ [some z]) q post

/-- The label `n` arrives in front. -/
theorem isTokenPath_passLeft : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n))),
    IsTokenPath (pre ++ q.map some ++ none :: post) (passLeft pre q post)
      (pre ++ none :: q.map some ++ post)
  | [], pre, post => by simp [passLeft, IsTokenPath]
  | z :: q, pre, post => by
    have h := isTokenPath_passLeft q (pre ++ [some z]) post
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    refine h.append ?_
    simp [IsTokenPath, TokenLayer.dom, TokenLayer.cod, TokenLayer.tokensIn, TokenLayer.tokensOut,
      Piece.cup, Piece.cap]

/-- The label `n` arrives behind. -/
theorem isTokenPath_passRight : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n))),
    IsTokenPath (pre ++ none :: q.map some ++ post) (passRight pre q post)
      (pre ++ q.map some ++ none :: post)
  | [], pre, post => by simp [passRight, IsTokenPath]
  | z :: q, pre, post => by
    have h := isTokenPath_passRight q (pre ++ [some z]) post
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    refine IsTokenPath.append ?_ h
    simp [IsTokenPath, TokenLayer.dom, TokenLayer.cod, TokenLayer.tokensIn, TokenLayer.tokensOut,
      Piece.cup, Piece.cap]

/-- The tokens of a word of strands at the stage `s`. -/
def stageTokens (s : ℕ) (u : List (Strand n)) : List (Option (Strand n)) :=
  u.map some ++ List.replicate (s - u.length / 2) none

/-- The labels of the tokens are those of the stage with the zeros erased. -/
theorem map_tokenLabel_stageTokens (hn : 0 < n) (s : ℕ) (u : List (Strand n)) :
    (stageTokens s u).map tokenLabel = eraseZeros (stageObject s u) := by
  have hpos : ∀ z : Strand n, z.label ≠ 0 := fun z => by
    have := z.colour_pos
    have := z.colour_lt
    unfold Strand.label
    split_ifs <;> omega
  simp only [stageTokens, stageObject, eraseZeros_append, List.map_append, List.map_map,
    List.map_replicate, tokenLabel]
  have h₀ : ∀ c : ℕ, eraseZeros (List.replicate c 0) = [] := fun c => by
    simp [eraseZeros]
  have h₁ : ∀ c : ℕ, eraseZeros (List.replicate c n) = List.replicate c n := fun c => by
    simp [eraseZeros, hn.ne']
  have h₂ : eraseZeros (u.map Strand.label) = u.map Strand.label := by
    simp [eraseZeros, List.filter_eq_self, hpos]
  rw [h₀, h₁, h₂, List.append_nil]
  rfl

/-- The layers of a layer of a diagram at the stage `s`: a cup takes the first label `n` to its
place, a cap takes the new one back to the others. -/
def layerTokens (s : ℕ) : LinkLayer n → List (TokenLayer n)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inr (.inl x)), q) =>
    let post := List.replicate (s - (p.length + q.length) / 2 - 1) none
    passLeft (p.map some) q post ++ [(p.map some, .cup x, q.map some ++ post)]
  | (p, .inr (.inl x), q) =>
    let post := List.replicate (s - (p.length + q.length) / 2 - 1) none
    (p.map some, .cap x, q.map some ++ post) :: passRight (p.map some) q post
  | (p, .inr (.inr (.inr (x, y, over))), q) =>
    [(p.map some, .cross x y over,
      q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none)]

/-- The layers of a layer of a diagram lead between the stages of its two words. -/
theorem isTokenPath_layerTokens {s : ℕ} : ∀ (l : LinkLayer n),
    (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s →
    (l.cod Strand.reverse PEmpty.elim).length ≤ 2 * s →
    IsTokenPath (stageTokens s (l.dom Strand.reverse PEmpty.elim)) (layerTokens s l)
      (stageTokens s (l.cod Strand.reverse PEmpty.elim))
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inr (.inl x)), q), hd, hc => by
    simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
      List.length_nil, List.append_nil] at hd hc ⊢
    have h := isTokenPath_passLeft q (p.map some)
      (List.replicate (s - (p.length + q.length) / 2 - 1) none)
    rw [← List.replicate_succ, show s - (p.length + q.length) / 2 - 1 + 1 =
      s - (p.length + q.length) / 2 by omega] at h
    simp only [stageTokens, List.map_append, List.length_append, List.append_assoc,
      List.cons_append] at h ⊢
    refine h.append ?_
    simp [IsTokenPath, TokenLayer.dom, TokenLayer.cod, TokenLayer.tokensIn, TokenLayer.tokensOut,
      Piece.cup, show s - (p.length + (q.length + 1 + 1)) / 2 = s - (p.length + q.length) / 2 - 1 by omega]
  | (p, .inr (.inl x), q), hd, hc => by
    simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, List.length_append, List.length_cons,
      List.length_nil, List.append_nil] at hd hc ⊢
    have h := isTokenPath_passRight q (p.map some)
      (List.replicate (s - (p.length + q.length) / 2 - 1) none)
    rw [← List.replicate_succ, show s - (p.length + q.length) / 2 - 1 + 1 =
      s - (p.length + q.length) / 2 by omega] at h
    simp only [stageTokens, List.map_append, List.length_append, List.append_assoc,
      List.cons_append] at h ⊢
    refine ⟨?_, ?_⟩
    · simp [TokenLayer.dom, TokenLayer.tokensIn, Piece.cap,
        show s - (p.length + (q.length + 1 + 1)) / 2 = s - (p.length + q.length) / 2 - 1 by omega]
    · convert h using 2
      simp [TokenLayer.cod, TokenLayer.tokensOut, Piece.cap]
  | (p, .inr (.inr (.inr (x, y, over))), q), _, _ => by
    simp [layerTokens, IsTokenPath, TokenLayer.dom, TokenLayer.cod, TokenLayer.tokensIn,
      TokenLayer.tokensOut, Piece.cross, stageTokens, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
      show p.length + (q.length + 1 + 1) = p.length + 2 + q.length by omega]

/-- The layers of a sequence of layers at the stage `s`. -/
def stageLayers (s : ℕ) (ls : List (LinkLayer n)) : List (TokenLayer n) :=
  ls.flatMap (layerTokens s)

/-- **The layers of a diagram lead from the stage to the stage.** -/
theorem isTokenPath_stageLayers {s : ℕ} : ∀ {ls : List (LinkLayer n)} {u v : List (Strand n)},
    IsTanglePath u ls v → FitsStage s ls →
    IsTokenPath (stageTokens s u) (stageLayers s ls) (stageTokens s v)
  | [], _, _, h, _ => congrArg (stageTokens s) h
  | l :: ls, u, v, h, hf => by
    obtain ⟨rfl, h⟩ := h
    rw [stageLayers, List.flatMap_cons]
    exact (isTokenPath_layerTokens l (hf l List.mem_cons_self).1 (hf l List.mem_cons_self).2).append
      (isTokenPath_stageLayers h fun l' hl' => hf l' (List.mem_cons_of_mem l hl'))

end FoamCat
