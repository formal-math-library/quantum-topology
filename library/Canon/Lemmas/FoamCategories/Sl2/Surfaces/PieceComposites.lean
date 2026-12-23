/-
Foams between sl2 ladders are combinations of composites of the elementary foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.OpenLadders

/-!
# Composites of pieces

* `FoamCat.Sl2.Piece.exists_combination_of_isRealizedBy`: every foam in space between two ladders
  evaluates like an integral combination of composites of pieces.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ}

/-- A diagram of generating foams is a composite of pieces beside rungs. -/
theorem Piece.exists_prod_eq_of_isDiag {x : Option (Labels m)} {u v : List (Rung m)}
    {d : List (Layer (Rung m) (Gen m))}
    (h : IsDiag Rung.act Gen.reg Gen.dom Gen.cod x u v d) :
    ∃ L : List (List (Rung m) × (Σ s t, Piece m s t) × List (Rung m)),
      (d.map (FreeAlgebra.ι ℤ)).prod = (L.map fun g => foamCell x g.1 g.2.1.2.2 g.2.2).prod := by
  induction d generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons l d ih =>
    obtain ⟨hr, -, -, hd⟩ := isDiag_cons_iff.1 h
    obtain ⟨L, hL⟩ := ih hd
    obtain ⟨p, ⟨⟨ℓ, lo, hi, P⟩, hP⟩, q⟩ := l
    refine ⟨(p, ⟨lo, hi, P⟩, q) :: L, ?_⟩
    simp only [List.map_cons, List.prod_cons, hL]
    rw [foamCell, show wordAct Rung.act q x = some ℓ from hr.symm]
    simp only [dif_pos (show P.IsFoam ℓ from hP)]

/-- **The pieces suffice**: a foam in space between two ladders that changes nothing outside a disc
round them evaluates, whatever lies outside and however it is closed off, like an integral
combination of composites of pieces, each beside rungs that it leaves as they are. -/
theorem Piece.exists_combination_of_isRealizedBy (ℓ : Labels m) (u v : List (Rung m)) :
    ∃ K : ℕ, ∀ (p q : Rows m) (a : ℕ) (U : Set (ℝ × ℝ)) (P : LocalTerm 2), p.reduceOption = u →
      q.reduceOption = v → p.length = q.length → K ≤ p.length → IsLadderDisc m p.length a U →
        ∃ c ∈ Submodule.span ℤ {d ∈ foamCells (some ℓ) u v |
            ∃ L : List (List (Rung m) × (Σ s t, Piece m s t) × List (Rung m)),
              d = (L.map fun g => foamCell (some ℓ) g.1 g.2.1.2.2 g.2.2).prod},
          ∀ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)), IsSurrounding ℓ p q a H₀ H →
            P.IsRealizedBy U W → (c, fun A B =>
              oppositeValue (((A.stack W).stack B).toDecoratedFoam.polynomialValue 2 ℤ)) ∈
                surfaceValues ℓ p q H₀ H := by
  obtain ⟨K, hK⟩ := exists_mem_surfaceValues_of_isRealizedBy ℓ u v
  refine ⟨K, fun p q a U P hp hq hpq hl hU => ?_⟩
  obtain ⟨c, hc⟩ := hK p q a U P hp hq hpq hl hU
  by_cases hP : ∃ (H₀ H : ℤ × ℤ →₀ ℤ) (W : FoamBetween (web H₀) (web H)),
    IsSurrounding ℓ p q a H₀ H ∧ P.IsRealizedBy U W
  · obtain ⟨H₀, H, W, h, hW⟩ := hP
    refine ⟨c, ?_, hc⟩
    have hmem := mem_foamCells_of_mem_surfaceValues (hc H₀ H W h hW)
    rw [hp, hq] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨Submodule.subset_span ⟨d, hd, rfl⟩, exists_prod_eq_of_isDiag hd⟩
  · exact ⟨0, zero_mem _, fun H₀ H W h hW => (hP ⟨H₀, H, W, h, hW⟩).elim⟩

end FoamCat.Sl2
