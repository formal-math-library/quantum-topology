/-
The negative-dimensional Gaussian integral of the proofs and the formal Gaussian integral.
-/
import Canon.Aarhus.Proofs.IntegralTruncated
import Canon.Lemmas.Jacobi.GaussianParts.Perturbation

/-!
# The negative-dimensional Gaussian integral

`Canon.FiniteType.LeggedGraph.gaussValue φ (-2n) n Λ c D` of the proofs is the negative-dimensional
integral of a diagram `D` with the colours `c` against the Gaussian of the matrix `Λ`, followed by
a linear map `φ` on the trivalent graphs.  The official integral `Jacobi.gaussianIntegral Λ G` is
the formal Gaussian integral of a Gaussian series `G`.  For every diagram `D` without strut
components, every invertible symmetric `Λ` and every `φ` that kills the sums over all ways of
joining `2n + 2` legs in pairs, the first is `det (-Λ) ^ n` times the value of `φ` on the official
integral of `exp (½ ∑ Λ x y • s_{xy}) ⊔ D`.  The class modulo the graphs of degree above `n` is
such a `φ`.

## Main statements

* `Published2.Links.GaussianIntegral.gaussValue_eq_gaussianIntegral`: the comparison.
* `Published2.Links.GaussianIntegral.gaussValue_leglessClass`: the case of the truncated algebra.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph Jacobi

namespace Published2.Links.GaussianIntegral

variable {K : Type} [Field K]

/-- A combination of trivalent graphs that vanishes modulo all high degrees is zero. -/
theorem eq_zero_of_forall_mk {x : Space K Empty} (h : ∀ n, Space.Truncated.mk K n x = 0) :
    x = 0 := by
  have hx : ∃ N, ∀ M, N ≤ M → ∑ j ∈ Finset.range M, Space.vertexProj K Empty j x = x := by
    clear h
    induction x using Space.induction_on with
    | h0 => exact ⟨0, fun M _ => by simp⟩
    | hof n D =>
      refine ⟨n + 1, fun M hM => ?_⟩
      rw [Finset.sum_eq_single n, Space.vertexProj_of, if_pos rfl]
      · intro j _ hj
        rw [Space.vertexProj_of, if_neg hj.symm]
      · intro hn
        exact absurd (Finset.mem_range.2 hM) hn
    | hadd x y hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨N', hN'⟩ := hy
      refine ⟨max N N', fun M hM => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      rw [hN M ((le_max_left _ _).trans hM), hN' M ((le_max_right _ _).trans hM)]
    | hsmul r x hx =>
      obtain ⟨N, hN⟩ := hx
      refine ⟨N, fun M hM => ?_⟩
      simp only [map_smul, ← Finset.smul_sum]
      rw [hN M hM]
  obtain ⟨N, hN⟩ := hx
  rw [← hN N le_rfl]
  exact Finset.sum_eq_zero fun j _ => (Space.Truncated.mk_eq_zero_iff K j x).1 (h j) j (by omega)

variable [CharZero K] {p : ℕ} {M : Type*} [AddCommGroup M] [Module K M]

/-- The Wick sum followed by `φ` is `φ` of the Wick sum. -/
theorem wick_eq_apply {L ι : Type} [Fintype L] (φ : LeggedSpace K Empty →ₗ[K] M) (δ : K)
    (B : Matrix ι ι K) (c : L → ι) (u : LeggedSpace K L) :
    wick φ δ B c u = φ (wick LinearMap.id δ B c u) := by
  classical
  simp only [wick, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, wickTerm_apply,
    LinearMap.id_apply]

/-- The official pairing of a diagram without strut components with dual struts is its Wick
sum. -/
theorem apply_strutPairing (φ : LeggedSpace K Empty →ₗ[K] M) (A : Matrix (Colour p) (Colour p) K)
    (δ : K) (D : TangleDiagram (Colour p)) (hD : D.graph.LegsOnVertices) :
    φ (Space.legged K Empty (strutPairing A (TangleSpace.of K (colourKinds p) D))) =
      wick φ δ (-A) D.site (Space.legged K D.L (D.graph.cls K)) := by
  have hsite : D.site = fun l => (D.legPlaces.symm l).1 :=
    funext fun l => (TangleDiagram.site_eq D (D.mem_legs_site l)).symm
  rw [wick_eq_apply]
  refine congrArg φ ?_
  rw [← LinearEquiv.eq_symm_apply, ← sub_eq_zero]
  refine eq_zero_of_forall_mk fun n => ?_
  rw [map_sub, mk_strutPairing_eq_wick A δ n D hD, wick_eq_apply, hsite, sub_eq_zero]
  rfl

variable (K) in
/-- The series of coloured diagrams with the one term `D`. -/
def diagramSeries (D : TangleDiagram (Colour p)) :
    GradedCompletion (TangleSpace.degreePart K (colourKinds p)) :=
  GradedCompletion.ofHomogeneous _ D.degree
    ⟨TangleSpace.of K (colourKinds p) D, TangleSpace.of_mem_degreePart K _ D⟩

/-- The official integral of `exp (½ ∑ Λ x y • s_{xy}) ⊔ D`, for a diagram `D` without strut
components, is the pairing of `D` with dual struts: a combination of graphs with the trivalent
vertices of `D`. -/
theorem component_gaussianIntegral (Λ : Matrix (Colour p) (Colour p) K)
    (D : TangleDiagram (Colour p)) (hD : D.graph.LegsOnVertices) :
    GradedCompletion.component _ (Fintype.card D.V / 2)
        (gaussianIntegral Λ (quadraticExp Λ * diagramSeries K D)) =
      strutPairing Λ⁻¹ (TangleSpace.of K (colourKinds p) D) := by
  have hterm : ∀ d, strutPairing Λ⁻¹ (GradedCompletion.component _ d (diagramSeries K D)) =
      if d = D.degree then strutPairing Λ⁻¹ (TangleSpace.of K (colourKinds p) D) else 0 := by
    intro d
    rw [diagramSeries, GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rfl
    · exact LinearMap.map_zero _
  rw [GradedCompletion.component_apply, gaussianIntegral, PowerSeries.coeff_mk,
    GaussianParts.gaussianPerturbation_quadraticExp_mul, Finset.sum_congr rfl fun d _ => hterm d]
  by_cases hL : 2 ∣ Fintype.card D.L
  · have hV := D.two_dvd_card
    have hle := card_legs_le D.graph hD
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by rw [TangleDiagram.degree]; omega))]
    refine Space.vertexProj_of_mem K _ ?_
    rw [show 2 * (Fintype.card D.V / 2) = Fintype.card D.V by omega]
    exact strutPairing_of_mem _ D
  · rw [strutPairing_of_eq_zero _ D hL]
    simp

/-- Let `φ` kill the sums over all ways of joining `2n + 2` legs in pairs, a circle counting `-2n`,
and let `Λ` be symmetric and invertible.  The negative-dimensional integral of a coloured diagram
`D` without strut components against the Gaussian of `Λ` is `det (-Λ) ^ n` times the value of `φ`
on the official Gaussian integral of `exp (½ ∑ Λ x y • s_{xy}) ⊔ D`. -/
theorem gaussValue_eq_gaussianIntegral {n : ℕ} {φ : LeggedSpace K Empty →ₗ[K] M}
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace K (J ⊕ Empty), φ (joinAllPairings K J Empty (-(2 * n : K)) v) = 0)
    {Λ : Matrix (Colour p) (Colour p) K} (hΛ : Λ.IsSymm) (hdet : IsUnit Λ.det)
    (D : TangleDiagram (Colour p)) (hD : D.graph.LegsOnVertices) :
    gaussValue φ (-(2 * n : K)) n Λ D.site (Space.legged K D.L (D.graph.cls K)) =
      (-Λ).det ^ n • φ (Space.legged K Empty (GradedCompletion.component _ (Fintype.card D.V / 2)
        (gaussianIntegral Λ (quadraticExp Λ * diagramSeries K D)))) := by
  rw [component_gaussianIntegral Λ D hD, apply_strutPairing φ _ (-(2 * n : K)) D hD,
    gaussValue_eq_smul_wick hφ hΛ hΛ.inv (Matrix.nonsing_inv_mul _ hdet), gaussScalar_eq_det n hΛ]

/-- The comparison modulo the trivalent graphs of degree above `n`. -/
theorem gaussValue_leglessClass (n : ℕ) {Λ : Matrix (Colour p) (Colour p) K} (hΛ : Λ.IsSymm)
    (hdet : IsUnit Λ.det) (D : TangleDiagram (Colour p)) (hD : D.graph.LegsOnVertices) :
    gaussValue (Space.leglessClass K n) (-(2 * n : K)) n Λ D.site
        (Space.legged K D.L (D.graph.cls K)) =
      (-Λ).det ^ n • Space.Truncated.mk K n (GradedCompletion.component _ (Fintype.card D.V / 2)
        (gaussianIntegral Λ (quadraticExp Λ * diagramSeries K D))) := by
  rw [gaussValue_eq_gaussianIntegral (fun J _ => Space.leglessClass_joinAllPairings K n J) hΛ hdet
    D hD, Space.leglessClass_legged]

end Published2.Links.GaussianIntegral

end
