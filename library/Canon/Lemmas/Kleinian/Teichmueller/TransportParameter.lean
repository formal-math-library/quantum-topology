/-
The change of normalisation in the parameters by invariant coefficients.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Parameter
import Canon.Lemmas.Kleinian.Teichmueller.Transport

/-!
# Change of normalisation in the parameters

When `y ∘ m = c ∘ x`, pulling back by `c⁻¹` carries the coefficients invariant at `x` isometrically
onto those invariant at `y`.

## Main definitions

* `Kleinian.Teichmueller.pullbackLp g`: the pullback on `L^∞`.
* `Kleinian.Teichmueller.coefficientTransport`: the isometry of the coefficient spaces.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

/-- Pullbacks compose. -/
theorem beltramiPullback_beltramiPullback (g g' : SL(2, ℂ)) (μ : ℂ → ℂ) :
    beltramiPullback g (beltramiPullback g' μ) =ᵐ[volume] beltramiPullback (g' * g) μ := by
  filter_upwards [ae_denom_ne_zero g, ae_denom_ne_zero (g' * g)] with z hz hz'
  have hd : (g' * g) 1 0 * z + (g' * g) 1 1 =
      (g' 1 0 * moebiusMap g z + g' 1 1) * (g 1 0 * z + g 1 1) := by
    simp only [moebiusMap, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  have hz'' : g' 1 0 * moebiusMap g z + g' 1 1 ≠ 0 := left_ne_zero_of_mul (hd ▸ hz')
  have hmap : moebiusMap (g' * g) z = moebiusMap g' (moebiusMap g z) := by
    have h := moebiusAtInfinity_mul g' g (z : OnePoint ℂ)
    rw [moebiusAtInfinity_coe_of_ne hz', moebiusAtInfinity_coe_of_ne hz,
      moebiusAtInfinity_coe_of_ne hz''] at h
    exact OnePoint.coe_injective h
  have hderiv : moebiusDeriv (g' * g) z = moebiusDeriv g' (moebiusMap g z) * moebiusDeriv g z := by
    rw [moebiusDeriv, moebiusDeriv, moebiusDeriv, hd, mul_pow, mul_inv]
  rw [beltramiPullback, beltramiPullback, beltramiPullback, hmap, hderiv, map_mul]
  ring

/-- The pullback by the identity. -/
theorem beltramiPullback_one (μ : ℂ → ℂ) (z : ℂ) : beltramiPullback 1 μ z = μ z := by
  simp [beltramiPullback, moebiusMap, moebiusDeriv]

/-- The pullback of an element of `L^∞` is one. -/
theorem memLp_beltramiPullback (g : SL(2, ℂ)) (v : Lp ℂ ⊤ (volume : Measure ℂ)) :
    MemLp (beltramiPullback g v) ⊤ volume :=
  memLp_top_of_bound (aestronglyMeasurable_beltramiPullback g (Lp.aestronglyMeasurable v)) ‖v‖
    ((ae_comp_moebiusMap g (ae_norm_coeFn_le v)).mono fun z hz =>
      norm_beltramiPullback_le z (norm_nonneg v) hz)

/-- The pullback on `L^∞`. -/
def pullbackLp (g : SL(2, ℂ)) :
    Lp ℂ ⊤ (volume : Measure ℂ) →ₗ[ℂ] Lp ℂ ⊤ (volume : Measure ℂ) where
  toFun v := (memLp_beltramiPullback g v).toLp _
  map_add' v w := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ((beltramiPullback_congr_ae g (Lp.coeFn_add v w)).trans
      (ae_of_all _ fun z => ?_))
    simp only [beltramiPullback, Pi.add_apply, add_mul]
  map_smul' r v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ((beltramiPullback_congr_ae g (Lp.coeFn_smul r v)).trans
      (ae_of_all _ fun z => ?_))
    simp only [beltramiPullback, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The values of the pullback. -/
theorem coeFn_pullbackLp (g : SL(2, ℂ)) (v : Lp ℂ ⊤ (volume : Measure ℂ)) :
    (pullbackLp g v : ℂ → ℂ) =ᵐ[volume] beltramiPullback g v :=
  (memLp_beltramiPullback g v).coeFn_toLp

/-- Pulling back twice. -/
theorem pullbackLp_pullbackLp (g g' : SL(2, ℂ)) (v : Lp ℂ ⊤ (volume : Measure ℂ)) :
    pullbackLp g (pullbackLp g' v) = pullbackLp (g' * g) v :=
  Lp.ext <| (coeFn_pullbackLp g _).trans <| (beltramiPullback_congr_ae g (coeFn_pullbackLp g' v)).trans
    <| (beltramiPullback_beltramiPullback g g' v).trans (coeFn_pullbackLp _ v).symm

/-- Pulling back by the identity. -/
theorem pullbackLp_one (v : Lp ℂ ⊤ (volume : Measure ℂ)) : pullbackLp 1 v = v :=
  Lp.ext <| (coeFn_pullbackLp 1 v).trans (ae_of_all _ fun z => beltramiPullback_one _ z)

/-- The pullback is an isometry. -/
theorem norm_pullbackLp (g : SL(2, ℂ)) (v : Lp ℂ ⊤ (volume : Measure ℂ)) :
    ‖pullbackLp g v‖ = ‖v‖ := by
  have hle : ∀ g (v : Lp ℂ ⊤ (volume : Measure ℂ)), ‖pullbackLp g v‖ ≤ ‖v‖ := fun g v => by
    change ‖(memLp_beltramiPullback g v).toLp _‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound
      ((ae_comp_moebiusMap g (ae_norm_coeFn_le v)).mono fun z hz =>
        norm_beltramiPullback_le z (norm_nonneg v) hz))).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg v))
  refine le_antisymm (hle g v) ?_
  have := hle g⁻¹ (pullbackLp g v)
  rwa [pullbackLp_pullbackLp, mul_inv_cancel, pullbackLp_one] at this

variable {A B : Frame} {m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {x : Deformation A}
  {y : Deformation B}

/-- A matrix `c` with `y ∘ m = c ∘ x`. -/
def Transported.matrix (hy : Transported m x y) : SL(2, ℂ) := hy.choose.out

/-- The defining property of the matrix. -/
theorem Transported.matrix_spec (hy : Transported m x y) (u : OnePoint ℂ) :
    y.map.onePointCongr (sphereMoebius m u) = sphereMoebius
      (hy.matrix : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (x.map.onePointCongr u) := by
  rw [Transported.matrix, QuotientGroup.out_eq']
  exact hy.choose_spec u

/-- The pullback by the inverse of a matrix `g` with `y ∘ m = g ∘ x` carries invariant coefficients
at `x` to invariant ones at `y`. -/
theorem pullbackLp_mem (h : A.Carries B m) {g : SL(2, ℂ)}
    (hg : ∀ u, y.map.onePointCongr (sphereMoebius m u) =
      sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (x.map.onePointCongr u))
    {v : Lp ℂ ⊤ (volume : Measure ℂ)} (hv : v ∈ coefficientSpace x) :
    pullbackLp g⁻¹ v ∈ coefficientSpace y := by
  intro b hb g' hg'
  have hA : m⁻¹ * b * m ∈ A.group := (h.mem_group _).1 (by simpa [mul_assoc] using hb)
  have hconj : Conjugates x.map (m⁻¹ * b * m)
      ((g⁻¹ * g' * g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun u => by
    refine (sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)).injective ?_
    rw [← hg, ← Equiv.Perm.mul_apply, ← map_mul, show m * (m⁻¹ * b * m) = b * m by group,
      ← Equiv.Perm.mul_apply (sphereMoebius _) (sphereMoebius _) (x.map.onePointCongr u), ← map_mul,
      ← QuotientGroup.mk_mul, show g * (g⁻¹ * g' * g) = g' * g by group, QuotientGroup.mk_mul,
      map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg', hg]
  have hfix : pullbackLp (g⁻¹ * g' * g) v = v :=
    Lp.ext ((coeFn_pullbackLp _ v).trans (hv _ hA _ hconj).symm)
  have : pullbackLp g' (pullbackLp g⁻¹ v) = pullbackLp g⁻¹ v := by
    conv_rhs => rw [← hfix, pullbackLp_pullbackLp]
    rw [pullbackLp_pullbackLp]
    congr 1
    group
  exact (Lp.ext_iff.1 this).symm.trans (coeFn_pullbackLp g' _)

/-- **The isometry of the coefficient spaces.** -/
def coefficientTransport (h : A.Carries B m) (hy : Transported m x y) :
    coefficientSpace x ≃ₗᵢ[ℂ] coefficientSpace y where
  toFun v := ⟨pullbackLp hy.matrix⁻¹ (v : Lp ℂ ⊤ (volume : Measure ℂ)),
    pullbackLp_mem h hy.matrix_spec v.2⟩
  invFun w := ⟨pullbackLp hy.matrix (w : Lp ℂ ⊤ (volume : Measure ℂ)), by
    have hs : ∀ u, x.map.onePointCongr (sphereMoebius m⁻¹ u) = sphereMoebius
        ((hy.matrix⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (y.map.onePointCongr u) := fun u => by
      obtain ⟨u, rfl⟩ := (sphereMoebius m).surjective u
      rw [hy.matrix_spec, map_inv, QuotientGroup.mk_inv, map_inv, Equiv.Perm.coe_inv,
        Equiv.symm_apply_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    simpa using pullbackLp_mem h.symm hs w.2⟩
  left_inv v := Subtype.ext <| by
    change pullbackLp hy.matrix (pullbackLp hy.matrix⁻¹ (v : Lp ℂ ⊤ (volume : Measure ℂ))) = v
    rw [pullbackLp_pullbackLp, inv_mul_cancel, pullbackLp_one]
  right_inv w := Subtype.ext <| by
    change pullbackLp hy.matrix⁻¹ (pullbackLp hy.matrix (w : Lp ℂ ⊤ (volume : Measure ℂ))) = w
    rw [pullbackLp_pullbackLp, mul_inv_cancel, pullbackLp_one]
  map_add' v w := Subtype.ext (map_add _ _ _)
  map_smul' r v := Subtype.ext (map_smul _ _ _)
  norm_map' v := norm_pullbackLp _ _

end Kleinian.Teichmueller
