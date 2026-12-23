/-
The web of a stage at a tuple of states of its crossings.
-/
import Canon.FoamCategories.CrossingWeb
import Canon.Lemmas.FoamCategories.Comparison.StageTokens

/-!
# The word of a stage at a tuple of states

At a state of its crossing a layer of tokens is a web: a cup is a split, a cap is a merge and a
crossing is the two rungs of the state.  The words of the layers, the last layer first, lead from
the labels of the first region to those of the last.

* `FoamCat.TokenLayer.State`: the states of a layer.
* `FoamCat.TokenLayer.word`: the word of a layer at a state.
* `FoamCat.stageWord`: the word of a sequence of layers at a tuple of states.
* `FoamCat.wordAct_stageWord`: **it leads between the labels of the two ends**.
-/

namespace FoamCat

open PresentedBicategory Diagram.Layered

variable {n : ℕ}

/-- The labels of a word of tokens are not zero. -/
theorem eraseZeros_map_tokenLabel (hn : 0 < n) (u : List (Option (Strand n))) :
    eraseZeros (u.map tokenLabel) = u.map tokenLabel := by
  refine List.filter_eq_self.2 fun c hc => ?_
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hc
  refine decide_eq_true ?_
  rcases o with _ | z
  · exact hn.ne'
  · have := z.colour_pos
    have := z.colour_lt
    simp only [tokenLabel, Strand.label, ne_eq]
    split_ifs <;> omega

namespace TokenLayer

/-- The states of a layer: those of its crossing, seen with both strands upwards, the second
strand at the bottom left. -/
@[reducible] def State : TokenLayer n → Type
  | (_, .inr (.inr (.inr (x, y, _))), _) => CrossingState y.colour x.colour
  | _ => Unit

/-- The web of a layer at a state. -/
def word : ∀ l : TokenLayer n, State l → List WebStep
  | (_, .inl f, _), _ => f.elim
  | (p, .inr (.inl _), _), _ => [.merge p.length]
  | (p, .inr (.inr (.inl z)), _), _ => [.split p.length z.label]
  | (p, .inr (.inr (.inr (x, y, _))), _), t =>
    eRung (p.map tokenLabel) (x.colour - t.1) x.colour (y.colour + t.1 - x.colour) ++
      fRung (p.map tokenLabel) (x.colour - t.1) y.colour t.1

/-- Both strands of the crossing of a layer run forwards and the labels at the state are at most
`n`. -/
def Fitting : ∀ l : TokenLayer n, State l → Prop
  | (_, .inr (.inr (.inr (x, y, _))), _), t =>
    x.forward = true ∧ y.forward = true ∧ y.colour + t.1 ≤ n
  | (_, .inr (.inl _), _), _ => True
  | (_, .inr (.inr (.inl _)), _), _ => True
  | (_, .inl f, _), _ => f.elim

/-- The web of a layer leads between the labels of its ends. -/
theorem wordAct_word (hn : 0 < n) : ∀ (l : TokenLayer n) (t : State l), Fitting l t →
    wordAct (webAct n) (word l t) (some ((dom l).map tokenLabel)) =
      some ((cod l).map tokenLabel)
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inl z), q), _, _ => by
    have := z.colour_pos
    have := z.colour_lt
    have h : z.reverse.label + z.label = n := by
      cases hz : z.forward <;> simp [Strand.label, hz] <;> omega
    have hp : 0 < z.label ∧ 0 < z.reverse.label := by
      cases hz : z.forward <;> simp [Strand.label, hz] <;> omega
    have e := webAct_merge (n := n) (p.map tokenLabel) (q.map tokenLabel) hp.2 hp.1 h.le
    simpa [word, dom, cod, tokensIn, tokensOut, Piece.cap, tokenLabel, wordAct, h] using e
  | (p, .inr (.inr (.inl z)), q), _, _ => by
    have := z.colour_pos
    have := z.colour_lt
    have h : z.label + z.reverse.label = n := by
      cases hz : z.forward <;> simp [Strand.label, hz] <;> omega
    have hp : 0 < z.label ∧ 0 < z.reverse.label := by
      cases hz : z.forward <;> simp [Strand.label, hz] <;> omega
    have e := webAct_split (n := n) (p.map tokenLabel) (q.map tokenLabel) hp.1 hp.2
    simpa [word, dom, cod, tokensIn, tokensOut, Piece.cup, tokenLabel, wordAct, h] using e
  | (p, .inr (.inr (.inr (x, y, over))), q), t, ⟨hx, hy, ht⟩ => by
    have h₁ : (t.1 : ℕ) ≤ x.colour := Nat.lt_succ_iff.mp t.1.isLt
    have h₂ := t.2
    have := y.colour_lt
    have e₁ := wordAct_fRung (n := n) (p.map tokenLabel) (x.colour - t.1) y.colour t.1
      (q.map tokenLabel) (by omega)
    have e₂ := wordAct_eRung (n := n) (p.map tokenLabel) (x.colour - t.1) x.colour
      (y.colour + t.1 - x.colour) (q.map tokenLabel) (by omega)
    rw [Nat.sub_add_cancel h₁] at e₁
    rw [show x.colour - t.1 + (y.colour + t.1 - x.colour) = y.colour by omega,
      show y.colour + t.1 - x.colour + x.colour = t.1 + y.colour by omega] at e₂
    have hd : eraseZeros (p.map tokenLabel ++ [x.colour, y.colour] ++ q.map tokenLabel) =
        (dom (p, Piece.cross x y over, q)).map tokenLabel := by
      refine Eq.trans (congrArg eraseZeros ?_) (eraseZeros_map_tokenLabel hn _)
      simp [dom, tokensIn, Piece.cross, tokenLabel, Strand.label, hx, hy]
    have hc : eraseZeros (p.map tokenLabel ++ [y.colour, x.colour] ++ q.map tokenLabel) =
        (cod (p, Piece.cross x y over, q)).map tokenLabel := by
      refine Eq.trans (congrArg eraseZeros ?_) (eraseZeros_map_tokenLabel hn _)
      simp [cod, tokensOut, Piece.cross, tokenLabel, Strand.label, hx, hy]
    rw [hd] at e₁
    rw [hc] at e₂
    rw [word, wordAct_append]
    exact (congrArg (wordAct (webAct n) _) e₁).trans e₂

end TokenLayer

/-- A state for every layer of a sequence. -/
abbrev StageStates (ls : List (TokenLayer n)) : Type :=
  ∀ i : Fin ls.length, TokenLayer.State ls[(i : ℕ)]

/-- The word of a sequence of layers at a tuple of states, the last layer first. -/
def stageWord : ∀ ls : List (TokenLayer n), StageStates ls → List WebStep
  | [], _ => []
  | l :: ls, τ => stageWord ls (fun i => τ i.succ) ++ TokenLayer.word l (τ ⟨0, Nat.succ_pos _⟩)

/-- **The word of a stage leads between the labels of its two ends.** -/
theorem wordAct_stageWord (hn : 0 < n) : ∀ {ls : List (TokenLayer n)}
    {u v : List (Option (Strand n))}, IsTokenPath u ls v → ∀ τ : StageStates ls,
    (∀ i, TokenLayer.Fitting _ (τ i)) →
    wordAct (webAct n) (stageWord ls τ) (some (u.map tokenLabel)) = some (v.map tokenLabel)
  | [], u, v, h, _, _ => by
    obtain rfl := h
    rfl
  | l :: ls, u, v, h, τ, hτ => by
    obtain ⟨rfl, h⟩ := h
    rw [stageWord, wordAct_append, TokenLayer.wordAct_word hn l _ (hτ ⟨0, Nat.succ_pos _⟩)]
    exact wordAct_stageWord hn h _ fun i => hτ i.succ

end FoamCat
