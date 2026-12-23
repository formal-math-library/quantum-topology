/-
The twisting by the adjoint representation of a simply connected group is trivial.
-/
import Canon.Lemmas.KTheory.FHT.GroupChart
import Canon.Lemmas.KTheory.Spinors.DirectSum
import Canon.Lemmas.KTheory.Spinors.GradedSymbol
import Canon.Lemmas.FurtherNotions.MathlibLinks.SpinorClifford
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-!
# The twisting by the adjoint representation

A real representation `V` of a compact group `G` twists its `K`-theory by the complexified Clifford
algebra of `V`, graded by parity, on which `G` acts.  This twisting is trivial if the algebra is
that of all operators of a graded representation of `G`, which means that `V` has spinors.  So the
twisting by the Lie algebra of a compact, simply connected group is trivial.

## Main definitions

* `KTheory.IsCliffordTrivial`: the twisting by a representation is trivial.

## Main results

* `KTheory.nonempty_spinorModule_iff`: it is trivial exactly if there are spinors.
* `KTheory.Spinors.exists_isCliffordTrivial`: the twisting by the adjoint representation.
-/

noncomputable section

open CliffordAlgebra Matrix Module TensorProduct
open scoped ComplexOrder

namespace KTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V]

variable (G) in
/-- **The twisting by a representation `V` is trivial.**  The twisting of the `G`-equivariant
`K`-theory by a real representation `V` with an invariant form `Q` is the complexified Clifford
algebra of `V`, graded by parity, with the action of `G`.  It is trivial if it is the algebra of all
operators of a complex representation `ρ` of `G` with a grading `ε`.

See more: fht-consistent-orientation-moduli p.8 -/
def IsCliffordTrivial (Q : QuadraticForm ℝ V) : Prop :=
  ∃ (N : ℕ) (ρ : G →* Matrix (Fin N) (Fin N) ℂ) (ε : Matrix (Fin N) (Fin N) ℂ)
    (e : ℂ ⊗[ℝ] CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ),
    Continuous ρ ∧ ε * ε = 1 ∧ (∀ g, Commute (ρ g) ε) ∧
      (∀ a, e (1 ⊗ₜ involute a) = ε * e (1 ⊗ₜ a) * ε) ∧
      ∀ (g : G) (v : V), ρ g * e (1 ⊗ₜ ι Q v) = e (1 ⊗ₜ ι Q (g • v)) * ρ g

/-- Spinors of `V` trivialise the twisting by `V`. -/
theorem SpinorModule.isCliffordTrivial {q : V → ℝ} (S : SpinorModule G V q) {Q : QuadraticForm ℝ V}
    (hQ : ∀ v, Q v = q v) : IsCliffordTrivial G Q := by
  obtain ⟨e, he⟩ := FurtherNotions.SpinorClifford.exists_algEquiv S hQ
  refine ⟨_, S.rep, S.gradingMatrix, e, S.continuous_rep, S.gradingMatrix_mul_self,
    S.rep_gradingMatrix, fun a => ?_, fun g v => by rw [he, he, S.rep_clifford]⟩
  have h1 : ∀ x y : CliffordAlgebra Q, (1 : ℂ) ⊗ₜ[ℝ] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := fun x y => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    have h : e (1 ⊗ₜ algebraMap ℝ _ r) = r • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, tmul_smul, ← Algebra.TensorProduct.one_def]
      exact (e.toLinearMap.map_smul_of_tower r 1).trans (congrArg (r • ·) (map_one e))
    rw [AlgHom.commutes, h, mul_smul_comm, smul_mul_assoc, mul_one, S.gradingMatrix_mul_self]
  | ι v =>
    rw [involute_ι, tmul_neg, map_neg, he, S.gradingMatrix_clifford, neg_mul, mul_assoc,
      S.gradingMatrix_mul_self, mul_one]
  | mul a b ha hb =>
    rw [map_mul, h1, h1, map_mul, map_mul, ha, hb]
    simp only [mul_assoc]
    rw [← mul_assoc S.gradingMatrix S.gradingMatrix, S.gradingMatrix_mul_self, one_mul]
  | add a b ha hb => rw [map_add, tmul_add, tmul_add, map_add, map_add, ha, hb, mul_add, add_mul]

omit [TopologicalSpace V] in
/-- A positive definite form is the squared length in some coordinates. -/
theorem exists_coordinates_of_posDef [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V}
    (hQ : Q.PosDef) : ∃ u : V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ), ∀ v, u v ⬝ᵥ u v = Q v := by
  obtain ⟨w, hw, ⟨f⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q
    (QuadraticMap.separatingLeft_of_anisotropic Q hQ.anisotropic)
  have h1 : ∀ i, w i = 1 := fun i => (hw i).resolve_left fun h => by
    have h0 := hQ (f.symm (Pi.single i 1)) (by simp)
    rw [← f.map_app, f.apply_symm_apply] at h0
    simp [QuadraticMap.weightedSumSquares_apply, Pi.single_apply, h] at h0
    linarith
  refine ⟨f.toLinearEquiv, fun v => ?_⟩
  rw [← f.map_app, QuadraticMap.weightedSumSquares_apply]
  simp [dotProduct, h1]

omit [TopologicalSpace V] in
/-- In orthonormal coordinates the complexified Clifford algebra is that of the standard spinors. -/
theorem exists_algEquiv_complexGamma {m : ℕ} {Q : QuadraticForm ℝ V} (u : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ))
    (hu : ∀ v, u v ⬝ᵥ u v = Q v) :
    ∃ e : ℂ ⊗[ℝ] CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ,
      ∀ v, e (1 ⊗ₜ ι Q v) = complexGamma m (u v) := by
  let S := standardSpinors PUnit.{1} (ContinuousLinearEquiv.refl ℝ (Fin (2 * m) → ℝ))
  obtain ⟨Q', hQ'⟩ := FurtherNotions.SpinorClifford.exists_quadraticForm S
  obtain ⟨e, he⟩ := FurtherNotions.SpinorClifford.exists_algEquiv S hQ'
  let f : Q.IsometryEquiv Q' := ⟨u, fun v => (hQ' (u v)).trans (hu v)⟩
  refine ⟨(Algebra.TensorProduct.congr AlgEquiv.refl (equivOfIsometry f)).trans e, fun v => ?_⟩
  exact (congrArg e ((Algebra.TensorProduct.map_tmul _ _ _ _).trans
    (congrArg (1 ⊗ₜ[ℝ] ·) (map_apply_ι f.toIsometry v)))).trans (he (f v))

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- Spinors from a family of matrices that moves the standard ones as the group moves `V`. -/
theorem nonempty_spinorModule_of_complexGamma [CompactSpace G] {m : ℕ} {Q : QuadraticForm ℝ V}
    (hQ : Q.PosDef) (u : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ)) (hu : ∀ v, u v ⬝ᵥ u v = Q v)
    (ρ : G →* Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (hρ : Continuous ρ)
    (hε : ∀ g, Commute (ρ g) (spinorGrading m))
    (hg : ∀ g v, ρ g * complexGamma m (u v) = complexGamma m (u (g • v)) * ρ g) :
    Nonempty (SpinorModule G V Q) := by
  have i₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos _⟩
  have := u.symm.finiteDimensional
  let S := standardSpinors G u.toContinuousLinearEquiv
  have h1 : ∀ g, (ρ g)ᴴ * ρ g = (((ρ g)ᴴ * ρ g) i₀ i₀) • 1 := fun g => by
    obtain ⟨r, hr⟩ := exists_smul_one_of_commute_complexGamma (X := (ρ g)ᴴ * ρ g) fun w => by
      have h := hg g (u.symm w)
      rw [u.apply_symm_apply] at h
      have h' := congrArg conjTranspose h
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_complexGamma,
        conjTranspose_complexGamma] at h'
      rw [Commute, SemiconjBy, mul_assoc, h, ← mul_assoc, ← h', mul_assoc]
    rw [hr]
    simp
  let ν : G →* ℂ :=
    { toFun := fun g => ((ρ g)ᴴ * ρ g) i₀ i₀
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, conjTranspose_mul, mul_assoc, ← mul_assoc (ρ g)ᴴ, h1 g]
        simp }
  have hν : Continuous ν := by
    have h : Continuous fun g => (ρ g)ᴴ * ρ g := hρ.matrix_conjTranspose.mul hρ
    exact h.matrix_elem i₀ i₀
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hν.continuousOn
  have hle : ∀ g, ‖ν g‖ ≤ 1 := fun g => by_contra fun h => by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    refine (hC (g ^ k) trivial).not_gt ?_
    rwa [map_pow, norm_pow]
  have hν1 : ∀ g, ν g = 1 := fun g => by
    have h : ‖ν g‖ * ‖ν g⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    have h0 : 0 ≤ ν g := (posSemidef_conjTranspose_mul_self (ρ g)).diag_nonneg
    rw [Complex.eq_coe_norm_of_nonneg h0,
      (hle g).antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) (hle g⁻¹)), Complex.ofReal_one]
  have hU : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := fun g =>
    mem_unitaryGroup_iff'.2 ((h1 g).trans ((congrArg (· • 1) (hν1 g)).trans (one_smul ℂ 1)))
  exact ⟨{
    m := m
    finiteDimensional := this
    finrank_eq := S.finrank_eq
    rep := ρ
    continuous_rep := hρ
    rep_mem_unitary := hU
    even := spinorParity m
    rep_even := fun g => commute_spinorGrading_iff.1 (hε g)
    clifford := complexGammaₗ m ∘ₗ u.toLinearMap
    continuous_clifford := LinearMap.continuous_of_finiteDimensional _
    clifford_odd := fun v => complexGamma_odd _
    clifford_conjTranspose := fun v => conjTranspose_complexGamma m _
    clifford_mul_self := fun v => by rw [← hu]; exact complexGamma_mul_self m _
    rep_clifford := hg
    continuous_form := (show Continuous fun v => u v ⬝ᵥ u v from S.continuous_form).congr hu
    tendsto_form := (S.tendsto_form : Filter.Tendsto (fun v => u v ⬝ᵥ u v) (Filter.cocompact V)
      Filter.atTop).congr hu
    form_pos := hQ }⟩

/-- **A representation has spinors exactly if its twisting is trivial.** -/
theorem nonempty_spinorModule_iff [FiniteDimensional ℝ V] [CompactSpace G] {Q : QuadraticForm ℝ V}
    (hQ : Q.PosDef) : Nonempty (SpinorModule G V Q) ↔ IsCliffordTrivial G Q := by
  refine ⟨fun ⟨S⟩ => S.isCliffordTrivial fun _ => rfl, ?_⟩
  rintro ⟨N, ρ, ε, e, hρ, hε, hρε, hinv, hg⟩
  obtain ⟨m, rfl, hm⟩ : ∃ m, N = 2 ^ m ∧ finrank ℝ V = 2 * m := by
    have h := e.toLinearEquiv.finrank_eq
    rw [finrank_baseChange, FurtherNotions.SpinorClifford.finrank_cliffordAlgebra, finrank_matrix,
      Fintype.card_fin, finrank_self, mul_one] at h
    obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 ⟨N, h⟩
    refine ⟨m, rfl, Nat.pow_right_injective le_rfl (h.trans ?_)⟩
    show 2 ^ m * 2 ^ m = 2 ^ (2 * m)
    rw [two_mul, pow_add]
  obtain ⟨u₀, hu₀⟩ := exists_coordinates_of_posDef hQ
  obtain ⟨u, hu⟩ : ∃ u : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ), ∀ v, u v ⬝ᵥ u v = Q v := hm ▸ ⟨u₀, hu₀⟩
  obtain ⟨e₀, he₀⟩ := exists_algEquiv_complexGamma u hu
  obtain ⟨T, hT⟩ := (toLinAlgEquiv'.symm.trans (e₀.symm.trans (e.trans toLinAlgEquiv')) :
    End ℂ (Fin (2 ^ m) → ℂ) ≃ₐ[ℂ] End ℂ (Fin (2 ^ m) → ℂ)).eq_linearEquivConjAlgEquiv
  set P := LinearMap.toMatrix' T.toLinearMap
  set P' := LinearMap.toMatrix' T.symm.toLinearMap
  have h1 : P' * P = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  have h2 : P * P' = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have he : ∀ x, e x = P * e₀ x * P' := fun x => by
    have h := DFunLike.congr_fun hT (toLinAlgEquiv' (e₀ x))
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, LinearEquiv.conjAlgEquiv_apply] at h
    have h' : LinearMap.toMatrix' (toLin' (e x)) = LinearMap.toMatrix'
        (T.toLinearMap ∘ₗ toLin' (e₀ x) ∘ₗ T.symm.toLinearMap) := congrArg _ h
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin', ← mul_assoc] at h'
  have hc : ∀ v, e (1 ⊗ₜ ι Q v) * P = P * complexGamma m (u v) := fun v => by
    rw [he, he₀, mul_assoc, h1, mul_one]
  have hc' : ∀ v, P' * e (1 ⊗ₜ ι Q v) = complexGamma m (u v) * P' := fun v => by
    rw [he, he₀, ← mul_assoc, ← mul_assoc, h1, one_mul]
  let ρ' : G →* Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
    { toFun := fun g => P' * ρ g * P
      map_one' := by rw [map_one, mul_one, h1]
      map_mul' := fun g h => by
        rw [map_mul, mul_assoc (P' * ρ g), ← mul_assoc P, ← mul_assoc P, h2, one_mul]
        simp only [mul_assoc] }
  have hE : ∀ w, P' * ε * P * complexGamma m w = -(complexGamma m w * (P' * ε * P)) := fun w => by
    have h := hinv (ι Q (u.symm w))
    rw [involute_ι, tmul_neg, map_neg] at h
    have hw := hc (u.symm w)
    have hw' := hc' (u.symm w)
    rw [u.apply_symm_apply] at hw hw'
    rw [mul_assoc, ← hw, ← mul_assoc, mul_assoc P' ε,
      show ε * e (1 ⊗ₜ ι Q (u.symm w)) = -(e (1 ⊗ₜ ι Q (u.symm w)) * ε) by
        rw [← neg_mul, h, mul_assoc, hε, mul_one],
      mul_neg, neg_mul, ← mul_assoc, hw', mul_assoc (complexGamma m w), mul_assoc, mul_assoc]
  have hE' : P' * ε * P * (P' * ε * P) = 1 := by
    calc P' * ε * P * (P' * ε * P) = P' * (ε * (P * P') * ε) * P := by simp only [mul_assoc]
      _ = 1 := by rw [h2, mul_one, hε, mul_one, h1]
  obtain ⟨s, hs⟩ := Spinors.exists_sign_of_anticommute hE hE'
  refine nonempty_spinorModule_of_complexGamma hQ u hu ρ'
    ((continuous_const.mul hρ).mul continuous_const) (fun g => ?_) fun g v => ?_
  · have h : Commute (ρ' g) (P' * ε * P) :=
      calc P' * ρ g * P * (P' * ε * P) = P' * (ρ g * (P * P') * ε) * P := by simp only [mul_assoc]
        _ = P' * (ε * (P * P') * ρ g) * P := by rw [h2, mul_one, mul_one, (hρε g).eq]
        _ = P' * ε * P * (P' * ρ g * P) := by simp only [mul_assoc]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simpa [hs] using h
  · show P' * ρ g * P * _ = _ * (P' * ρ g * P)
    rw [mul_assoc (P' * ρ g), ← hc, ← mul_assoc, mul_assoc P', hg, ← mul_assoc P', hc']
    simp only [mul_assoc]

/-- **The adjoint shift is trivial for simply connected groups.**  The twisting by the Lie algebra
of a compact, simply connected group of unitary matrices, with as many trivial dimensions added, is
trivial. -/
theorem Spinors.exists_isCliffordTrivial {n : Type*} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G]
    [SimplyConnectedSpace (matrixSubmonoid G)] :
    ∃ Q : QuadraticForm ℝ (ThomSpace G (finrank ℝ (AdjointSpace G))), (∀ v, Q v = thomForm v) ∧
      IsCliffordTrivial G Q := by
  obtain ⟨S⟩ := nonempty_spinorModule_thom (G := G) rfl ConjugationTwisting.isClosed_matrixSubmonoid
  obtain ⟨Q, hQ⟩ := FurtherNotions.SpinorClifford.exists_quadraticForm S
  exact ⟨Q, hQ, S.isCliffordTrivial hQ⟩

end KTheory

end
