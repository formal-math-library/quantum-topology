import Canon.Lemmas.FurtherTheory.Faithful.Operator.Data
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Twists
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumForm

/-!
# Densities that a finite group of symmetries preserves

The densities of a Kähler manifold with a given multiple of the metric as Levi form of the logarithm
form an affine space on which the symmetries of the Kähler manifold act.  So with one density there
is one that a finite group of symmetries preserves.

## Main results

* `FurtherTheory.Faithful.IsKahlerForm.levi_logDensity_average`: the average of a density.
* `FurtherTheory.Faithful.IsDensityFamily.exists_invariant`: densities that the twists preserve.
-/

open Filter Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- The Levi form of a linear combination. -/
theorem levi_sum_mul {ι : Type*} {s : Finset ι} {a : ℝ} {φ : ι → (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : ∀ i ∈ s, ContDiffAt ℝ ∞ (φ i) z) :
    levi (fun y => a * ∑ i ∈ s, φ i y) z = (a : ℂ) • ∑ i ∈ s, levi (φ i) z := by
  have h1 : ∀ i ∈ s, ContDiffAt ℝ ∞ (fun y => (φ i y : ℂ)) z := fun i hi =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hφ i hi)
  ext b c
  have h2 : dHol (Pi.single b 1) (fun y => ((a * ∑ i ∈ s, φ i y : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun y => (a : ℂ) • ∑ i ∈ s, dHol (Pi.single b 1) (fun y => (φ i y : ℂ)) y := by
    filter_upwards [(Finset.eventually_all s).2 fun i hi =>
      ((h1 i hi).of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    have h3 : ∀ i ∈ s, DifferentiableAt ℝ (fun y => (φ i y : ℂ)) y := fun i hi =>
      (hy i hi).differentiableAt (by simp)
    rw [← wirtinger_sum h3, ← wirtinger_const_smul (a : ℂ) (DifferentiableAt.fun_sum h3)]
    congr 1
    funext w
    push_cast
    rfl
  have h4 : ∀ i ∈ s, DifferentiableAt ℝ (dHol (Pi.single b 1) fun y => (φ i y : ℂ)) z := fun i hi =>
    (contDiffAt_wirtinger (h1 i hi) _ _).differentiableAt (by simp)
  rw [Matrix.smul_apply, Matrix.sum_apply]
  exact (wirtinger_congr h2).trans ((wirtinger_const_smul (a : ℂ)
    (DifferentiableAt.fun_sum h4)).trans (congrArg _ (wirtinger_sum h4)))

variable {J : M → E → E} {T : M → M} (hT : IsHolomorphicSelfMap I J T)
  {τ : (Fin m → ℂ) → M} {z : Fin m → ℂ}

include hT

/-- A symmetry maps holomorphic parametrisations to such. -/
theorem IsHolomorphicParam.comp_selfMap (hTb : Function.Bijective (dSelf I T (τ z)))
    (hτ : IsHolomorphicParam I J τ z) : IsHolomorphicParam I J (T ∘ τ) z where
  contMDiffAt := hτ.contMDiffAt.mono fun w hw => hT.1.contMDiffAt.comp w hw
  bijective := by
    have h := mfderiv_comp z (hT.1.mdifferentiable (by simp) (τ z))
      (hτ.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp))
    rw [h]
    exact hTb.comp hτ.bijective
  map_smul_I := by
    filter_upwards [hτ.contMDiffAt, hτ.map_smul_I] with w hw hwJ v
    have h := mfderiv_comp w (hT.1.mdifferentiable (by simp) (τ w)) (hw.mdifferentiableAt (by simp))
    rw [h]
    exact (congrArg (dSelf I T (τ w)) (hwJ v)).trans (hT.2 _ _)

omit hT

/-- A symmetry preserves the matrix of the metric. -/
theorem kahlerMatrix_comp_selfMap {Ω : M → E → E → ℝ} (hT : ContMDiff I I ∞ T)
    (hΩ : ∀ m v w, Ω (T m) (dSelf I T m v) (dSelf I T m w) = Ω m v w)
    (hτ : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) I τ z) :
    kahlerMatrix I Ω (T ∘ τ) z = kahlerMatrix I Ω τ z := by
  have h := mfderiv_comp z (hT.mdifferentiable (by simp) (τ z)) hτ
  have h1 : ∀ v w : Fin m → ℂ, Ω ((T ∘ τ) z) (mfderiv 𝓘(ℝ, Fin m → ℂ) I (T ∘ τ) z v)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) I (T ∘ τ) z w) =
        Ω (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z v) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z w) :=
    fun v w => by
      rw [h]
      exact hΩ _ _ _
  ext a c
  simp only [kahlerMatrix, Matrix.of_apply, h1]

/-- **The average of a density** over finitely many symmetries has the same multiple of the metric
as Levi form. -/
theorem IsKahlerForm.levi_logDensity_average [IsManifold I ∞ M] {J : M → E →L[ℝ] E}
    {Ω : M → E → E → ℝ} (h : IsKahlerForm I J Ω) {κ : Type*} [Fintype κ] [Nonempty κ]
    {T : κ → M → M} (hT : ∀ k, IsHolomorphicSelfMap I (fun m => J m) (T k))
    (hTb : ∀ k m, Function.Bijective (dSelf I (T k) m))
    (hTΩ : ∀ k m v w, Ω (T k m) (dSelf I (T k) m v) (dSelf I (T k) m w) = Ω m v w) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {b : ℂ}
    (hb : ∀ (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ), IsHolomorphicParam I (fun m => J m) τ z →
      levi (logDensity I Ω φ τ) z = b • kahlerMatrix I Ω τ z) (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ)
    (hτ : IsHolomorphicParam I (fun m => J m) τ z) :
    levi (logDensity I Ω (fun m => (Fintype.card κ : ℝ)⁻¹ * ∑ k, φ (T k m)) τ) z =
      b • kahlerMatrix I Ω τ z := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ k, IsHolomorphicParam I (fun m => J m) (T k ∘ τ) z := fun k =>
    hτ.comp_selfMap (hT k) (hTb k _)
  have h2 : logDensity I Ω (fun m => (Fintype.card κ : ℝ)⁻¹ * ∑ k, φ (T k m)) τ =ᶠ[𝓝 z]
      fun w => (Fintype.card κ : ℝ)⁻¹ * ∑ k, logDensity I Ω φ (T k ∘ τ) w := by
    filter_upwards [hτ.contMDiffAt] with w hw
    simp only [logDensity, kahlerMatrix_comp_selfMap (hT _).1 (hTΩ _)
      (hw.mdifferentiableAt (by simp)), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Function.comp_apply]
    field_simp
  rw [levi_congr h2, levi_sum_mul fun k _ => h.contDiffAt_logDensity hφ (h1 k)]
  simp only [hb _ _ (h1 _), kahlerMatrix_comp_selfMap (hT _).1 (hTΩ _)
    (hτ.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)), Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    inv_mul_cancel₀ (by exact_mod_cast hκ), one_smul]

section Moduli

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

/-- **Densities that the twists preserve.** -/
theorem IsDensityFamily.exists_invariant {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {C : TeichmullerCoordinates g N} {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : IsDensityFamily Q C r φ) :
    ∃ φ', IsDensityFamily Q C r φ' ∧ ∀ y χ m, φ' y (twistModuli χ m) = φ' y m := by
  let := Q.charted
  let := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hg := two_pos.trans_le Q.two_le_genus
  refine ⟨fun y m => (Fintype.card (Fin g × Fin 2 → ZMod n) : ℝ)⁻¹ *
    ∑ χ : Fin g × Fin 2 → ZMod n, φ y (twistModuli χ m), ⟨?_, fun y τ z hz => ?_⟩,
      fun y χ m => ?_⟩
  · exact contMDiff_const.mul (contMDiff_finsetSum fun χ _ => hφ.contMDiff.comp
      (contMDiff_fst.prodMk ((IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff hg).comp
        contMDiff_snd)))
  · have hh := C.isTeichmullerPoint_lift y
    exact (isKahlerForm_form Q hh).levi_logDensity_average
      (fun χ => isHolomorphicSelfMap_twistModuli Q hh χ) (bijective_dSelf_twistModuli Q)
      (fun χ => IsAtiyahBottForm.apply_mfderiv_twistModuli χ Q.symplecticForm_eq Q.smooth_iff hg)
      (hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) (hφ.levi_logDensity y) τ z hz
  · simp only [twistModuli_add]
    exact congrArg _ (Fintype.sum_equiv (Equiv.addRight χ) _ _ fun _ => rfl)

end Moduli

end FurtherTheory.Faithful
