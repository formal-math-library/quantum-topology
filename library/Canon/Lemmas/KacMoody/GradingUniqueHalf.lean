/-
The grading of Rouquier's category `B` is determined by the degrees of its generators.
-/
import Canon.KacMoody.HalfDecategorification
import Canon.Lemmas.KacMoody.GradingUnique

/-!
# The grading of Rouquier's category `B` is determined by the degrees of its generators

* `KacMoody.B.eq_grading_iff`: `KacMoody.B.grading` is the only grading with scalars in degree zero
  and the degrees of dots and crossings that Rouquier gives.
-/

open CategoryTheory Bicategory PresentedBicategory

namespace KacMoody.B

/-- **The grading of `B` is the one with Rouquier's degrees.**  A grading of `B` is
`KacMoody.B.grading` exactly when scalars have degree zero, the dot `x_s` has degree `2 d_s` and the
crossing `τ_st` has degree `-d_s a_st`. -/
theorem eq_grading_iff {I k : Type*} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
    {C : QuantumGroup.CartanDatum I}
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j))) (Γ : Grading (B k Q)) :
    Γ = grading k Q C hQ ↔
      (∀ (r : k) {a b : B k Q} (x : a ⟶ b), r • 𝟙 x ∈ Γ.deg x x 0) ∧
      (∀ s, dot k Q s ∈ Γ.deg _ _ (2 * C.d s)) ∧
      ∀ s t, cross k Q s t ∈ Γ.deg _ _ (-(C.d s * C.cartan s t)) := by
  have hd (s : I) : C.pairing s s = 2 * C.d s := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  constructor
  · rintro rfl
    refine ⟨fun r _ _ x => (mem_grading_deg_iff _ _).2 ⟨r • 1, _, Submodule.smul_mem _ r
      one_mem_homogeneousPart, cell_smul r (one_mem_cells _ _)⟩, fun s => ?_, fun s t =>
      mk_mem_grading_deg _ _ _ (halfCross_mem_homogeneousPart C.pairing [] s t [])⟩
    rw [← hd]
    exact mk_mem_grading_deg _ _ _ (halfDot_mem_homogeneousPart C.pairing [] s [])
  · rintro ⟨h0, h1, h2⟩
    refine eq_grading Γ h0 fun g _ => ?_
    obtain ⟨s, _ | t⟩ := g
    · have h3 := h1 s
      rw [← hd] at h3
      exact ⟨_, _, _, _, rfl, rfl, h3⟩
    · exact ⟨_, _, _, _, rfl, rfl, h2 s t⟩

end KacMoody.B
