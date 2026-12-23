/-
Tripods in diagrams coloured by a symplectic space.
-/
import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Probe

/-!
# Tripods in diagrams coloured by a symplectic space

Up to sign the map `χ⁻¹ ∘ s ∘ φ` carries a tripod to that on the vectors of its colours, if no leg
`i⁻` of it pairs with a leg `j⁺`.

## Main results

* `FurtherTheory.CylinderValues.exists_series_tripod`.
* `FurtherTheory.CylinderValues.component_one_of_tripod`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Jacobi SymplecticJacobi SymplecticJacobi.Space

variable {g : ℕ} {H : Type} [AddCommGroup H] [Module ℚ H]

/-- Every coloured tripod is the part with one vertex of a series without struts. -/
theorem exists_series_tripod {C : Type} (col : Fin 3 → C) :
    ∃ u : JacobiSeries ℚ C, JacobiSeries.yPart ℚ _ u = u ∧
      ∀ d, GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ 1 u) =
        if d = 2 then DiagramSpace.of ℚ tripod col else 0 := by
  let T : DiagramSpace.degreePart ℚ C 2 :=
    ⟨DiagramSpace.of ℚ tripod col, DiagramSpace.of_mem_degreePart _ _ (by simp)⟩
  have h (d : ℕ) := GradedCompletion.component_ofHomogeneous (𝒜 := DiagramSpace.degreePart ℚ C) 2
    d T
  refine ⟨GradedCompletion.ofHomogeneous _ 2 T, GradedCompletion.ext fun d => ?_, fun d => ?_⟩
  · rw [JacobiSeries.yPart, GradedCompletion.component_mapL, h]
    split_ifs
    · refine (DiagramSpace.keep_of _ _ _).trans (if_pos fun l _ hl => ?_)
      obtain ⟨p, hp⟩ := tripod_legsOnVertices l
      exact absurd (hp.symm.trans hl) Sum.inl_ne_inr
    · exact map_zero _
  · rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, h]
    split_ifs
    · exact (DiagramSpace.keep_of _ _ _).trans (if_pos (by simp))
    · exact map_zero _

/-- A series whose part with one vertex is a tripod, no leg `i⁻` of which pairs with a leg `j⁺`,
goes to one with minus the tripod on the vectors of its colours. -/
theorem component_one_of_tripod (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (α β : Fin g → H)
    {col : Fin 3 → Fin g ⊕ Fin g}
    (hcol : ∀ a b i j, col a = Sum.inr i → col b = Sum.inl j → ω (α i) (β j) = 0)
    {u : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (hu : ∀ d, GradedCompletion.component _ d (JacobiSeries.iDegreePart ℚ _ 1 u) =
      if d = 2 then DiagramSpace.of ℚ tripod col else 0) :
    (Series.chiInverseSPhi ω α β u).component 1 = -ofFin tripod fun l => Sum.elim β α (col l) := by
  simp only [Series.component, Series.chiInverseSPhi]
  rw [Finset.sum_eq_single 2]
  · rw [hu, if_pos rfl, phi_of, Diagram.cls_fin, phiPoints, LinearMap.comp_apply, eulerSign_of,
      map_smul, Fintype.card_fin, ← Diagram.cls_fin, chiInverse_cls _ _ _ _ tripod_legsOnVertices,
      contraction_eq_ofSpace ω _ _ fun a b => ?_, Diagram.cls_fin, ofSpace_of]
    · norm_num
    · by_cases hr : minusBeforePlus col a b
      · rcases ha : col a with i | i <;> rcases hb : col b with j | j <;>
          simp [minusBeforePlus, ha, hb] at hr
        simp [hcol a b i j ha hb]
      · rw [precedingHalf_of_not hr, zero_mul]
  · intro d _ hd
    rw [hu, if_neg hd, map_zero]
  · simp

end FurtherTheory.CylinderValues

end
