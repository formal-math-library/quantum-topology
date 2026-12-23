/-
The diagram of a stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageTokens
import Canon.Lemmas.FoamCategories.Comparison.ZigzagExclusion

/-!
# The diagram of a stage

Forgetting the labels `n` of the stage of a diagram gives the diagram with zigzags inserted.  Its
complex of factors has the homology of that of the diagram, and its crossings are those of the
diagram.

* `FoamCat.ColouredKR.stageDiagram`: the diagram.
* `FoamCat.ColouredKR.sameTotal_stageDiagram`: its factors.
-/

namespace FoamCat.ColouredKR

open Diagram.Layered

variable {n : ℕ}

/-- The diagram of the stage `s` of a diagram. -/
def stageDiagram (s : ℕ) (D : LinkDiagram n) (hf : FitsStage s D.1) : LinkDiagram n :=
  ⟨(stageLayers s D.1).map TokenLayer.forget, by
    have h := (isTokenPath_stageLayers D.2 hf).forget
    simp only [stageTokens, List.map_nil, List.nil_append, List.reduceOption_replicate_none] at h
    exact h⟩

/-- A word of strands among the tokens. -/
theorem reduceOption_map_some (u : List (Strand n)) : (u.map some).reduceOption = u := by
  induction u with
  | nil => rfl
  | cons z u ih => rw [List.map_cons, List.reduceOption_cons_of_some, ih]

/-- The crossings of a stage are those of the layers. -/
theorem mem_stageLayers_cross {s : ℕ} {ls : List (LinkLayer n)} {x y : Strand n} {over : Bool}
    {p q : List (Option (Strand n))}
    (h : ((p, .cross x y over, q) : TokenLayer n) ∈ stageLayers s ls) :
    ∃ p' q', ((p', .cross x y over, q') : LinkLayer n) ∈ ls := by
  have hleft : ∀ (w : List (Strand n)) (pre post : List (Option (Strand n))),
      ((p, .inr (.inr (.inr (x, y, over))), q) : TokenLayer n) ∉ passLeft pre w post := by
    intro w
    induction w with
    | nil => simp [passLeft]
    | cons z w ih => simp [passLeft, ih, Piece.cup, Piece.cap]
  have hright : ∀ (w : List (Strand n)) (pre post : List (Option (Strand n))),
      ((p, .inr (.inr (.inr (x, y, over))), q) : TokenLayer n) ∉ passRight pre w post := by
    intro w
    induction w with
    | nil => simp [passRight]
    | cons z w ih => simp [passRight, ih, Piece.cup, Piece.cap]
  obtain ⟨⟨p', pc, q'⟩, hl, hm⟩ := List.mem_flatMap.1 h
  rcases pc with f | z | z | ⟨x', y', o'⟩
  · exact f.elim
  · simp [layerTokens, hright, Piece.cross, Piece.cap] at hm
  · simp [layerTokens, hleft, Piece.cross, Piece.cup] at hm
  · refine ⟨p', q', ?_⟩
    simp only [layerTokens, List.mem_singleton, Prod.mk.injEq, Piece.cross,
      Sum.inr.injEq] at hm
    obtain ⟨-, ⟨rfl, rfl, rfl⟩, -⟩ := hm
    exact hl

variable {k : Type} [Field k] [CharZero k]
  {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
  (hχ : ∀ a b positive t t', CrossingStep positive t t' →
    MarkedWeb.IsMorphism n (χ a b positive t t') 1)

include hχ

/-- A zigzag among further layers can be left out. -/
theorem sameTotal_zigzag_append (left : Bool) (B C : List (LinkLayer n)) (p q : List (Strand n))
    (z : Strand n) (D' : LinkDiagram n) (hD' : D'.1 = B ++ zigzagLayers left p q z ++ C) :
    ∃ D : LinkDiagram n, D.1 = B ++ C ∧ SameTotal MarkedWeb.varDegree MarkedWeb.varDegree
      ((n : ℤ) + 1) (listFamily (factors k D' χ)) (listFamily (factors k D χ)) := by
  have h : IsTanglePath [] (B ++ [] ++ C) [] :=
    (hD' ▸ D'.2 : IsTanglePath [] _ []).replace fun w w' hw => by
      cases left <;>
        simp [zigzagLayers, IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup,
          Piece.cap] at hw ⊢ <;>
        obtain ⟨rfl, rfl⟩ := hw <;> rfl
  rw [List.append_nil] at h
  exact ⟨⟨B ++ C, h⟩, rfl, sameTotal_zigzag left B C p q z D' _ hD' rfl χ hχ⟩

/-- A passage to the front can be left out. -/
theorem sameTotal_passLeft : ∀ (w : List (Strand n)) (pre post : List (Option (Strand n)))
    (B C : List (LinkLayer n)) (D' : LinkDiagram n),
    D'.1 = B ++ (passLeft pre w post).map TokenLayer.forget ++ C →
      ∃ D : LinkDiagram n, D.1 = B ++ C ∧ SameTotal MarkedWeb.varDegree MarkedWeb.varDegree
        ((n : ℤ) + 1) (listFamily (factors k D' χ)) (listFamily (factors k D χ))
  | [], _, _, B, C, D', h => ⟨D', by simpa [passLeft] using h, SameTotal.refl⟩
  | z :: w, pre, post, B, C, D', h => by
    obtain ⟨D₁, hD₁, h₁⟩ := sameTotal_zigzag_append hχ true
      (B ++ (passLeft (pre ++ [some z]) w post).map TokenLayer.forget) C pre.reduceOption
      (w ++ post.reduceOption) z D' (by
        simp [h, passLeft, zigzagLayers, TokenLayer.forget, List.reduceOption_append,
          List.reduceOption_cons_of_some, reduceOption_map_some, List.append_assoc])
    obtain ⟨D₂, hD₂, h₂⟩ := sameTotal_passLeft w (pre ++ [some z]) post B C D₁ hD₁
    exact ⟨D₂, hD₂, h₁.trans h₂⟩

/-- A passage to the back can be left out. -/
theorem sameTotal_passRight : ∀ (w : List (Strand n)) (pre post : List (Option (Strand n)))
    (B C : List (LinkLayer n)) (D' : LinkDiagram n),
    D'.1 = B ++ (passRight pre w post).map TokenLayer.forget ++ C →
      ∃ D : LinkDiagram n, D.1 = B ++ C ∧ SameTotal MarkedWeb.varDegree MarkedWeb.varDegree
        ((n : ℤ) + 1) (listFamily (factors k D' χ)) (listFamily (factors k D χ))
  | [], _, _, B, C, D', h => ⟨D', by simpa [passRight] using h, SameTotal.refl⟩
  | z :: w, pre, post, B, C, D', h => by
    obtain ⟨D₁, hD₁, h₁⟩ := sameTotal_zigzag_append hχ false B
      ((passRight (pre ++ [some z]) w post).map TokenLayer.forget ++ C) pre.reduceOption
      (w ++ post.reduceOption) z D' (by
        simp [h, passRight, zigzagLayers, TokenLayer.forget, List.reduceOption_append,
          List.reduceOption_cons_of_some, reduceOption_map_some, List.append_assoc])
    obtain ⟨D₂, hD₂, h₂⟩ := sameTotal_passRight w (pre ++ [some z]) post B C D₁
      (by rw [hD₁, List.append_assoc])
    exact ⟨D₂, hD₂, h₁.trans h₂⟩

/-- The stage of some layers can be replaced by the layers. -/
theorem sameTotal_stageLayers (s : ℕ) : ∀ (ls B : List (LinkLayer n)) (D' : LinkDiagram n),
    D'.1 = B ++ (stageLayers s ls).map TokenLayer.forget →
      ∃ D : LinkDiagram n, D.1 = B ++ ls ∧ SameTotal MarkedWeb.varDegree MarkedWeb.varDegree
        ((n : ℤ) + 1) (listFamily (factors k D' χ)) (listFamily (factors k D χ))
  | [], B, D', h => ⟨D', by simpa [stageLayers] using h, SameTotal.refl⟩
  | (p, pc, q) :: ls, B, D', h => by
    have step : ∃ D₁ : LinkDiagram n,
        D₁.1 = (B ++ [(p, pc, q)]) ++ (stageLayers s ls).map TokenLayer.forget ∧
        SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
          (listFamily (factors k D' χ)) (listFamily (factors k D₁ χ)) := by
      rcases pc with f | z | z | ⟨x, y, over⟩
      · exact f.elim
      · obtain ⟨D₁, hD₁, h₁⟩ := sameTotal_passRight hχ q (p.map some)
          (List.replicate (s - (p.length + q.length) / 2 - 1) none)
          (B ++ [(p, .cap z, q)]) ((stageLayers s ls).map TokenLayer.forget) D' (by
            simp [h, stageLayers, layerTokens, TokenLayer.forget, List.reduceOption_append,
              reduceOption_map_some, List.reduceOption_replicate_none, Piece.cap,
              List.append_assoc])
        exact ⟨D₁, hD₁, h₁⟩
      · obtain ⟨D₁, hD₁, h₁⟩ := sameTotal_passLeft hχ q (p.map some)
          (List.replicate (s - (p.length + q.length) / 2 - 1) none)
          B ((p, .cup z, q) :: (stageLayers s ls).map TokenLayer.forget) D' (by
            simp [h, stageLayers, layerTokens, TokenLayer.forget, List.reduceOption_append,
              reduceOption_map_some, List.reduceOption_replicate_none, Piece.cup,
              List.append_assoc])
        exact ⟨D₁, by simp [hD₁, Piece.cup], h₁⟩
      · exact ⟨D', by
          simp [h, stageLayers, layerTokens, TokenLayer.forget, List.reduceOption_append,
            reduceOption_map_some, List.reduceOption_replicate_none, Piece.cross,
            List.append_assoc],
          SameTotal.refl⟩
    obtain ⟨D₁, hD₁, h₁⟩ := step
    obtain ⟨D₂, hD₂, h₂⟩ := sameTotal_stageLayers s ls (B ++ [(p, pc, q)]) D₁ hD₁
    exact ⟨D₂, by simp [hD₂], h₁.trans h₂⟩

/-- **The factors of the diagram of a stage have the homology of those of the diagram.** -/
theorem sameTotal_stageDiagram (s : ℕ) (D : LinkDiagram n) (hf : FitsStage s D.1) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((n : ℤ) + 1)
      (listFamily (factors k (stageDiagram s D hf) χ)) (listFamily (factors k D χ)) := by
  obtain ⟨E, hE, h⟩ := sameTotal_stageLayers hχ s D.1 [] (stageDiagram s D hf) rfl
  obtain rfl : E = D := Subtype.ext hE
  exact h

end FoamCat.ColouredKR
