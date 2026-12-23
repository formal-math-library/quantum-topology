import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.OrthogonalLift
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent
import Canon.Lemmas.FurtherProofs.SeidelSmith.SmoothFibre
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The volume forms of the fibres

The determinant of vectors of the kernel of a surjective linear map, together with preimages of the
standard basis, does not depend on the preimages.  So the volume forms of the fibres of the adjoint
quotient are continuous, also from fibre to fibre, and vanish nowhere.
-/

open Set Module EmbeddedKahler Filter Topology SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {p q : ℕ}

/-- The determinant of vectors of a kernel with preimages of the standard basis does not depend on
the preimages. -/
theorem det_append_eq (B : Basis (Fin (p + q)) ℂ V) {A : V →ₗ[ℂ] Fin q → ℂ} {v : Fin p → V}
    (hv : ∀ i, A (v i) = 0) {w w' : Fin q → V} (hw : ∀ k, A (w k) = Pi.single k 1)
    (hw' : ∀ k, A (w' k) = Pi.single k 1) :
    B.det (Fin.append v w) = B.det (Fin.append v w') := by
  obtain ⟨N, hN⟩ : ∃ N : (Fin q → ℂ) →ₗ[ℂ] V, ∀ k, N (Pi.single k 1) = w k - w' k :=
    ⟨(Pi.basisFun ℂ (Fin q)).constr ℂ fun k => w k - w' k, fun k => by
      rw [← Pi.basisFun_apply, Basis.constr_basis]⟩
  have h1 : A ∘ₗ N = 0 := (Pi.basisFun ℂ _).ext fun k => by simp [hN, hw, hw']
  have h2 : LinearMap.det (1 + N ∘ₗ A) = 1 := by
    rw [← LinearMap.det_toMatrix B, map_add, LinearMap.toMatrix_one,
      LinearMap.toMatrix_comp _ (Pi.basisFun ℂ (Fin q)), Matrix.det_one_add_mul_comm,
      ← LinearMap.toMatrix_comp, h1, map_zero, add_zero, Matrix.det_one]
  have h3 := B.det_comp (1 + N ∘ₗ A) (Fin.append v w')
  rw [h2, one_mul] at h3
  rw [← h3]
  refine congrArg _ (funext fun i => Fin.addCases (fun i => ?_) (fun k => ?_) i)
  · simp [hv]
  · simp [hw', hN]

/-- This determinant is not zero on a basis of the kernel. -/
theorem exists_det_append_ne_zero [FiniteDimensional ℂ V] (B : Basis (Fin (p + q)) ℂ V)
    {A : V →ₗ[ℂ] Fin q → ℂ} {w : Fin q → V}
    (hw : ∀ k, A (w k) = Pi.single k 1) (hd : finrank ℂ (LinearMap.ker A) = p) :
    ∃ v : Fin p → V, (∀ i, A (v i) = 0) ∧ B.det (Fin.append v w) ≠ 0 := by
  let b := finBasisOfFinrankEq ℂ (LinearMap.ker A) hd
  have hb : ∀ i, A (b i) = 0 := fun i => (b i).2
  refine ⟨fun i => b i, hb, ?_⟩
  have hli : LinearIndependent ℂ (Fin.append (fun i => (b i : V)) w) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] at hg
    have h1 : ∀ k, g (Fin.natAdd _ k) = 0 := fun k => by
      have h2 := congrFun (congrArg A hg) k
      simpa [hb, hw, Finset.sum_apply, Pi.single_apply] using h2
    have h3 : ∀ i, g (Fin.castAdd _ i) = 0 := by
      refine Fintype.linearIndependent_iff.1 b.linearIndependent _ (Subtype.ext ?_)
      simpa [h1] using hg
    exact Fin.addCases h3 h1
  exact (B.is_basis_iff_det.1 ⟨hli, hli.span_eq_top_of_card_eq_finrank'
    (finrank_eq_card_basis B).symm⟩).ne_zero

/-- It is continuous in the vectors and in the map. -/
theorem continuousOn_det_append {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (B : Basis (Fin (p + q)) ℂ E) {X : Type*} [TopologicalSpace X]
    {A : X → E →L[ℂ] Fin q → ℂ} (hA : Continuous A) (w : X → Fin q → E) :
    ContinuousOn (fun z : X × (Fin p → E) => B.det (Fin.append z.2 (w z.1)))
      {z | (∀ k, A z.1 (w z.1 k) = Pi.single k 1) ∧ ∀ i, A z.1 (z.2 i) = 0} := by
  have hsurj : ∀ {x}, (∀ k, A x (w x k) = Pi.single k 1) → Function.Surjective (A x) := by
    intro x hx c
    refine ⟨∑ k, c k • w x k, ?_⟩
    simp only [map_sum, map_smul, hx]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hdet : Continuous fun v : Fin (p + q) → E => B.det v := by
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (B.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
  rintro z ⟨hz, hz'⟩
  have h1 : ContinuousAt (fun y => SeidelSmith.Transport.orthLift (A y)) z.1 :=
    ContinuousAt.comp (g := SeidelSmith.Transport.orthLift)
      (SeidelSmith.Transport.contDiffAt_orthLift (hsurj hz)).continuousAt hA.continuousAt
  have h2 : ContinuousAt (fun y : X × (Fin p → E) => Fin.append y.2 fun k =>
      SeidelSmith.Transport.orthLift (A y.1) (Pi.single k 1)) z := by
    refine continuousAt_pi.2 fun i => Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp only [Fin.append_left]
      fun_prop
    · simpa using (h1.comp continuousAt_fst).clm_apply continuousAt_const
  have h3 : ∀ y : X × (Fin p → E), (∀ k, A y.1 (w y.1 k) = Pi.single k 1) →
      (∀ i, A y.1 (y.2 i) = 0) → B.det (Fin.append y.2 (w y.1)) = B.det (Fin.append y.2 fun k =>
        SeidelSmith.Transport.orthLift (A y.1) (Pi.single k 1)) := fun y hy hy' =>
    det_append_eq B (A := (A y.1).toLinearMap) hy' hy fun k =>
      SeidelSmith.Transport.apply_orthLift (hsurj hy) _
  exact ((hdet.continuousAt.comp h2).continuousWithinAt).congr (fun y hy => h3 y hy.1 hy.2)
    (h3 z hz hz')

end Linear

section Fibre

variable {n : ℕ}

/-- The volume forms of the fibres are continuous on tangent vectors, also from fibre to fibre. -/
theorem continuousOn_fibreVolume (n : ℕ) :
    ContinuousOn (fun z : Slice n × (Fin (2 * n) → Slice n) => fibreVolume n z.1 z.2)
      {z | Function.Surjective (fderiv ℂ (adjointQuotient n) z.1) ∧
        ∀ i, fderiv ℂ (adjointQuotient n) z.1 (z.2 i) = 0} := by
  classical
  let w : Slice n → Fin (2 * n - 1) → Slice n := fun y k =>
    if h : Function.Surjective (fderiv ℂ (adjointQuotient n) y) then
      (h (Pi.single k 1)).choose else 0
  have hw : ∀ {y}, Function.Surjective (fderiv ℂ (adjointQuotient n) y) → ∀ k,
      fderiv ℂ (adjointQuotient n) y (w y k) = Pi.single k 1 := fun h k => by
    simp only [w, h, dite_true]
    exact (h (Pi.single k 1)).choose_spec
  refine ((continuousOn_det_append (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n))
    ((contDiff_adjointQuotient n).continuous_fderiv (by simp)) w).mono
      fun z hz => ⟨hw hz.1, hz.2⟩).congr fun z hz => ?_
  have h : Function.Surjective (fderiv ℂ (adjointQuotient n) z.1) := hz.1
  simp only [fibreVolume, w, h, dite_true]
  rfl

/-- The volume form of a fibre is not zero. -/
theorem exists_fibreVolume_ne_zero {y : Slice n}
    (hy : Function.Surjective (fderiv ℂ (adjointQuotient n) y)) :
    ∃ v : Fin (2 * n) → Slice n, (∀ i, fderiv ℂ (adjointQuotient n) y (v i) = 0) ∧
      fibreVolume n y v ≠ 0 := by
  obtain ⟨v, hv, h⟩ := exists_det_append_ne_zero
    (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n))
    (A := (fderiv ℂ (adjointQuotient n) y).toLinearMap)
    (w := fun k => (hy (Pi.single k 1)).choose) (fun k => (hy (Pi.single k 1)).choose_spec)
    (finrank_ker_fderiv_adjointQuotient hy)
  refine ⟨v, hv, ?_⟩
  rw [fibreVolume, dif_pos hy]
  exact h

variable {μ : Fin (2 * n) → ℂ}

/-- The fibres over distinct points are regular. -/
theorem isRegularFibre_fibre (hn : 1 ≤ n) (hμ : Function.Injective μ) :
    SeidelSmith.IsRegularFibre (fun y => fibreEquation n (μ, y)) (fibre n μ) := by
  have h : ContDiff ℂ ω fun y => fibreEquation n (μ, y) :=
    (contDiff_fibreEquation n).comp (contDiff_const.prodMk contDiff_id)
  exact ⟨(h.of_le le_top).restrict_scalars ℝ, h.differentiable (by simp), fun y hy =>
    surjective_fderiv_fibreEquation hn hμ ((mem_fibre_iff_fibreEquation hn μ y).1 hy),
    mem_fibre_iff_fibreEquation hn μ⟩

/-- The derivative of the adjoint quotient at a point of such a fibre is onto, and its kernel is the
tangent space. -/
theorem mem_tangent_fibre_iff (hn : 1 ≤ n) (hμ : Function.Injective μ) {y : Slice n}
    (hy : y ∈ fibre n μ) : Function.Surjective (fderiv ℂ (adjointQuotient n) y) ∧
      ∀ v, v ∈ tangent (fibre n μ) y ↔ fderiv ℂ (adjointQuotient n) y v = 0 := by
  have h1 : fderiv ℂ (fun y => fibreEquation n (μ, y)) y = fderiv ℂ (adjointQuotient n) y :=
    fderiv_sub_const (f := adjointQuotient n) fun k : Fin (2 * n - 1) =>
      (∏ j, (Polynomial.X - Polynomial.C (centred μ j))).coeff k
  have h2 := isRegularFibre_fibre hn hμ
  exact ⟨h1 ▸ h2.surjective y hy, fun v => h1 ▸ h2.mem_tangent_iff hy⟩

/-- **The volume forms trivialise the canonical bundle of a fibre over distinct points.** -/
theorem isVolumeFormOn_fibre (hn : 1 ≤ n) (hμ : Function.Injective μ) :
    IsVolumeFormOn (fibre n μ) (fibreVolume n) := by
  refine ⟨(continuousOn_fibreVolume n).mono fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn hμ hz.1
    exact ⟨h1, fun i => (h2 _).1 (hz.2 i)⟩
  · obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn hμ hy
    obtain ⟨v, hv, h3⟩ := exists_fibreVolume_ne_zero h1
    exact ⟨v, fun i => (h2 _).2 (hv i), h3⟩

end Fibre

end FurtherTheory.SymplecticKhovanov
