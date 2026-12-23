/-
Radial points: conical points seen by the dynamics on the sphere.
-/
import Canon.Lemmas.Kleinian.ConicalCriterion
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Kleinian.GeometricallyFinite.ConvergenceCriterion

/-!
# Radial points

A point `x` of the sphere at infinity is radial for a group when elements of the group pull it
apart from all other points: they carry `x` to a sequence tending to one point and every other
point to a sequence tending to another.  A point of the plane is radial exactly when it is
conical.  The notion refers only to the action on the sphere, so homeomorphisms which conjugate
one group into another carry radial points to radial points.

## Main results

* `Kleinian.IsRadialPoint`: the definition.
* `Kleinian.IsRadialPoint.exists_dist_axis`: orbit points near every geodesic ending at one.
* `Kleinian.isConical_iff_isRadialPoint`: the equivalence with conical points.
* `Kleinian.IsRadialPoint.map`: transport by a conjugating homeomorphism.
-/

open Filter Topology Matrix Complex Kleinian.Uniformisation
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- `x` is radial for `Γ`: some sequence of its elements carries `x` towards one point and every
other point towards a second one. -/
def IsRadialPoint (Γ : Subgroup SL(2, ℂ)) (x : OnePoint ℂ) : Prop :=
  ∃ (γ : ℕ → SL(2, ℂ)) (a b : OnePoint ℂ), a ≠ b ∧ (∀ n, γ n ∈ Γ) ∧
    Tendsto (fun n => moebiusAtInfinity (γ n) x) atTop (𝓝 a) ∧
    ∀ y ≠ x, Tendsto (fun n => moebiusAtInfinity (γ n) y) atTop (𝓝 b)

/-- The point with given homogeneous coordinates depends continuously on them. -/
theorem tendsto_spherePoint {α : Type*} {l : Filter α} {u v : α → ℂ} {a b : ℂ}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (h : b = 0 → a ≠ 0) :
    Tendsto (fun i => spherePoint (u i) (v i)) l (𝓝 (spherePoint a b)) :=
  OnePoint.tendsto_ite_div hu hv h

/-- A nonzero multiple gives the same point. -/
theorem spherePoint_mul {c u v : ℂ} (hc : c ≠ 0) :
    spherePoint (c * u) (c * v) = spherePoint u v := by
  by_cases hv : v = 0
  · simp [spherePoint, hv]
  · rw [spherePoint, spherePoint, if_neg hv, if_neg (mul_ne_zero hc hv), mul_div_mul_left _ _ hc]

/-- The image of `∞` in homogeneous coordinates. -/
theorem moebiusAtInfinity_infty_eq (g : SL(2, ℂ)) :
    moebiusAtInfinity g OnePoint.infty = spherePoint (g 0 0) (g 1 0) :=
  toGL_smul_infty g

/-- The image of `0` in homogeneous coordinates. -/
theorem moebiusAtInfinity_zero_eq (g : SL(2, ℂ)) :
    moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = spherePoint (g 0 1) (g 1 1) := by
  rw [moebiusAtInfinity_coe, mul_zero, mul_zero, zero_add, zero_add]

/-- **Orbit points near every geodesic to a radial point**: if `g` carries `0` to `x`, then for
some `C` orbit points of the base point are within `C` of points `g • (0, t)` with `t` arbitrarily
small. -/
theorem IsRadialPoint.exists_dist_axis {Γ : Subgroup SL(2, ℂ)} {x : OnePoint ℂ}
    (h : IsRadialPoint Γ x) {g : SL(2, ℂ)}
    (hg : moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = x) :
    ∃ C, ∀ ε > 0, ∃ t, ∃ ht : 0 < t, t < ε ∧ ∃ δ ∈ Γ,
      dist (δ • basePoint) (g • UpperHalfSpace.mk 0 t ht) ≤ C := by
  obtain ⟨γ, a, b, hab, hγ, hxa, hyb⟩ := h
  set M : ℕ → SL(2, ℂ) := fun n => γ n * g with hM
  have hdet : ∀ n, M n 0 0 * M n 1 1 - M n 0 1 * M n 1 0 = 1 := fun n => by
    have := (M n).det_coe
    rwa [Matrix.det_fin_two] at this
  set c₁ : ℕ → ℂ × ℂ := fun n => (M n 0 0, M n 1 0)
  set c₂ : ℕ → ℂ × ℂ := fun n => (M n 0 1, M n 1 1)
  have hN₁ : ∀ n, 0 < ‖c₁ n‖ := fun n => norm_pos_iff.2 fun e => by
    have e1 : M n 0 0 = 0 := congrArg Prod.fst e
    have e2 : M n 1 0 = 0 := congrArg Prod.snd e
    simpa [e1, e2] using hdet n
  have hN₂ : ∀ n, 0 < ‖c₂ n‖ := fun n => norm_pos_iff.2 fun e => by
    have e1 : M n 0 1 = 0 := congrArg Prod.fst e
    have e2 : M n 1 1 = 0 := congrArg Prod.snd e
    simpa [e1, e2] using hdet n
  set u : ℕ → ℂ × ℂ := fun n => (‖c₁ n‖⁻¹ : ℝ) • c₁ n with hu_def
  set v : ℕ → ℂ × ℂ := fun n => (‖c₂ n‖⁻¹ : ℝ) • c₂ n with hv_def
  have hu1 : ∀ n, ‖u n‖ = 1 := fun n => by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN₁ n).ne']
  have hv1 : ∀ n, ‖v n‖ = 1 := fun n => by
    rw [hv_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN₂ n).ne']
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, φ, hφ, hlim⟩ := ((isCompact_sphere (0 : ℂ × ℂ) 1).prod
    (isCompact_sphere (0 : ℂ × ℂ) 1)).tendsto_subseq (x := fun n => (u n, v n))
    (fun n => ⟨by simpa using hu1 n, by simpa using hv1 n⟩)
  have huU : Tendsto (fun n => u (φ n)) atTop (𝓝 U) :=
    (continuous_fst.tendsto _).comp hlim
  have hvV : Tendsto (fun n => v (φ n)) atTop (𝓝 V) :=
    (continuous_snd.tendsto _).comp hlim
  have hU0 : U.2 = 0 → U.1 ≠ 0 := fun h2 h1 => by
    simp [show U = 0 from Prod.ext h1 h2] at hU
  have hV0 : V.2 = 0 → V.1 ≠ 0 := fun h2 h1 => by
    simp [show V = 0 from Prod.ext h1 h2] at hV
  have hscale : ∀ (c : ℂ × ℂ), c ≠ 0 → spherePoint ((‖c‖⁻¹ : ℝ) • c).1 ((‖c‖⁻¹ : ℝ) • c).2 =
      spherePoint c.1 c.2 := fun c hc => by
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    exact spherePoint_mul (by simpa using hc)
  have hgx : ∀ y ≠ ((0 : ℂ) : OnePoint ℂ), moebiusAtInfinity g y ≠ x := fun y hy e =>
    hy (MulAction.injective (SpecialLinearGroup.toGL g) (e.trans hg.symm))
  have hMb : ∀ y ≠ ((0 : ℂ) : OnePoint ℂ),
      Tendsto (fun n => moebiusAtInfinity (M (φ n)) y) atTop (𝓝 b) := fun y hy => by
    simpa [hM, moebiusAtInfinity_mul, Function.comp_def] using
      (hyb _ (hgx y hy)).comp hφ.tendsto_atTop
  have hUb : spherePoint U.1 U.2 = b := by
    refine tendsto_nhds_unique (tendsto_spherePoint ((continuous_fst.tendsto _).comp huU)
      ((continuous_snd.tendsto _).comp huU) hU0) ((hMb _ (OnePoint.infty_ne_coe 0)).congr fun n => ?_)
    exact (moebiusAtInfinity_infty_eq _).trans (hscale (c₁ (φ n)) (norm_pos_iff.1 (hN₁ _))).symm
  have hVa : spherePoint V.1 V.2 = a := by
    refine tendsto_nhds_unique (tendsto_spherePoint ((continuous_fst.tendsto _).comp hvV)
      ((continuous_snd.tendsto _).comp hvV) hV0) ((hxa.comp hφ.tendsto_atTop).congr fun n => ?_)
    rw [Function.comp_apply, ← hg, ← moebiusAtInfinity_mul]
    exact (moebiusAtInfinity_zero_eq _).trans (hscale (c₂ (φ n)) (norm_pos_iff.1 (hN₂ _))).symm
  set δ := U.1 * V.2 - V.1 * U.2 with hδ
  have hδ0 : δ ≠ 0 := fun e => hab (by
    rw [← hUb, ← hVa]
    exact spherePoint_eq hV0 hU0 (by linear_combination -e))
  -- the product of the column lengths is bounded
  have hprod : Tendsto (fun n => ‖c₁ (φ n)‖ * ‖c₂ (φ n)‖) atTop (𝓝 ‖δ‖⁻¹) := by
    have h1 : Tendsto (fun n => (u (φ n)).1 * (v (φ n)).2 - (v (φ n)).1 * (u (φ n)).2) atTop
        (𝓝 δ) :=
      (((continuous_fst.tendsto _).comp huU).mul ((continuous_snd.tendsto _).comp hvV)).sub
        (((continuous_fst.tendsto _).comp hvV).mul ((continuous_snd.tendsto _).comp huU))
    refine (h1.norm.inv₀ (norm_ne_zero_iff.2 hδ0)).congr fun n => ?_
    have e : (u (φ n)).1 * (v (φ n)).2 - (v (φ n)).1 * (u (φ n)).2 =
        ((‖c₁ (φ n)‖⁻¹ * ‖c₂ (φ n)‖⁻¹ : ℝ) : ℂ) := by
      simp only [hu_def, hv_def, c₁, c₂, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
      push_cast
      linear_combination (((‖(M (φ n) 0 0, M (φ n) 1 0)‖ : ℝ) : ℂ)⁻¹ *
        ((‖(M (φ n) 0 1, M (φ n) 1 1)‖ : ℝ) : ℂ)⁻¹) * hdet (φ n)
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_inv, inv_inv, inv_inv]
  obtain ⟨K, hK⟩ := hprod.bddAbove_range
  refine ⟨2 * Real.sqrt K ^ 2, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, ‖c₂ (φ n)‖ / ‖c₁ (φ n)‖ < ε := by
    by_contra hcon
    push Not at hcon
    set s : ℕ → ℝ := fun n => ‖c₁ (φ n)‖ / ‖c₂ (φ n)‖
    have hs : ∀ n, s n ∈ Set.Icc 0 ε⁻¹ := fun n => by
      refine ⟨by positivity, ?_⟩
      show ‖c₁ (φ n)‖ / ‖c₂ (φ n)‖ ≤ ε⁻¹
      rw [← inv_div, inv_le_inv₀ (div_pos (hN₂ _) (hN₁ _)) hε]
      exact hcon n
    obtain ⟨s₀, -, ψ, hψ, hs₀⟩ := isCompact_Icc.tendsto_subseq hs
    have hs' : Tendsto (fun n => (s (ψ n) : ℂ)) atTop (𝓝 (s₀ : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hs₀
    have hW : U.2 * s₀ + V.2 = 0 → U.1 * s₀ + V.1 ≠ 0 := fun h2 h1 => hδ0 (by
      rw [hδ]; linear_combination U.1 * h2 - U.2 * h1)
    have hlim' := tendsto_spherePoint
      ((((continuous_fst.tendsto _).comp huU).comp hψ.tendsto_atTop |>.mul hs').add
        (((continuous_fst.tendsto _).comp hvV).comp hψ.tendsto_atTop))
      ((((continuous_snd.tendsto _).comp huU).comp hψ.tendsto_atTop |>.mul hs').add
        (((continuous_snd.tendsto _).comp hvV).comp hψ.tendsto_atTop)) hW
    have hone : ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) :=
      fun e => one_ne_zero (OnePoint.coe_injective e)
    have hb' : spherePoint (U.1 * s₀ + V.1) (U.2 * s₀ + V.2) = b := by
      refine tendsto_nhds_unique hlim' (((hMb _ hone).comp hψ.tendsto_atTop).congr fun n => ?_)
      set m := φ (ψ n) with hm
      rw [Function.comp_apply, ← hm, moebiusAtInfinity_coe, mul_one, mul_one]
      have h1 : ((‖c₁ m‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hN₁ m).ne'
      have h2 : ((‖c₂ m‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hN₂ m).ne'
      rw [← spherePoint_mul (inv_ne_zero h2)]
      simp only [Function.comp_apply, s, hu_def, hv_def, Prod.smul_fst, Prod.smul_snd,
        Complex.real_smul, ← hm]
      push_cast
      congr 1 <;> simp only [c₁, c₂] at h1 h2 ⊢ <;> field_simp
    have hdet' : U.2 * (U.1 * s₀ + V.1) - U.1 * (U.2 * s₀ + V.2) = 0 := by
      have h := hb'.trans hUb.symm
      rw [spherePoint, spherePoint] at h
      split_ifs at h with h2 h2' h2'
      · rw [h2, h2']; ring
      · exact absurd h (OnePoint.infty_ne_coe _)
      · exact absurd h (OnePoint.coe_ne_infty _)
      · rw [OnePoint.coe_eq_coe, div_eq_div_iff h2 h2'] at h
        linear_combination h
    exact hδ0 (by rw [hδ]; linear_combination -hdet')
  have ht : 0 < ‖c₂ (φ n)‖ / ‖c₁ (φ n)‖ := div_pos (hN₂ _) (hN₁ _)
  refine ⟨_, ht, hn, (γ (φ n))⁻¹, inv_mem (hγ _), ?_⟩
  rw [← dist_smul (γ (φ n)), smul_inv_smul, ← rescale_zero_smul_basePoint, ← mul_smul, ← mul_smul]
  refine dist_le_of_norm_entry_le fun i j => ?_
  set t := ‖c₂ (φ n)‖ / ‖c₁ (φ n)‖
  have e : rescale 0 t ht 0 0 = (Real.sqrt t : ℂ) ∧ rescale 0 t ht 0 1 = 0 / Real.sqrt t ∧
      rescale 0 t ht 1 0 = 0 ∧ rescale 0 t ht 1 1 = (Real.sqrt t : ℂ)⁻¹ := ⟨rfl, rfl, rfl, rfl⟩
  have key₁ : ‖c₁ (φ n)‖ * Real.sqrt t ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (hN₁ (φ n)).le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (hK ⟨n, rfl⟩))
    simp only [t]
    field_simp
  have key₂ : ‖c₂ (φ n)‖ * (Real.sqrt t)⁻¹ ≤ Real.sqrt K := by
    rw [← Real.sqrt_inv, ← Real.sqrt_sq (hN₂ (φ n)).le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (hK ⟨n, rfl⟩))
    simp only [t, inv_div]
    field_simp
  change ‖(M (φ n) * rescale 0 t ht) i j‖ ≤ _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e.1, e.2.1, e.2.2.1, e.2.2.2, zero_div,
    mul_zero, add_zero, zero_add, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans key₁
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]
  · refine (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))).trans key₂
    fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]

/-- A point of the plane is radial exactly when it is conical. -/
theorem isConical_iff_isRadialPoint {Γ : Subgroup SL(2, ℂ)} {z : ℂ} :
    IsConical Γ z ↔ IsRadialPoint Γ (z : OnePoint ℂ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, a, b, hab, hg, -, hb, ha⟩ := h.exists_tendsto
    exact ⟨g, b, a, hab.symm, hg, hb, ha⟩
  · obtain ⟨C, hC⟩ := h.exists_dist_axis (g := rescale z 1 one_pos) (by
      rw [moebiusAtInfinity, rescale_smul, mul_zero, add_zero])
    exact isConical_of_dist_axis
      (by rw [rescale_smul, mul_zero, add_zero]) hC

/-- Radial points for a subgroup are radial for the group. -/
theorem IsRadialPoint.mono {Γ Γ' : Subgroup SL(2, ℂ)} (hle : Γ ≤ Γ') {x : OnePoint ℂ}
    (h : IsRadialPoint Γ x) : IsRadialPoint Γ' x := by
  obtain ⟨γ, a, b, hab, hγ, h⟩ := h
  exact ⟨γ, a, b, hab, fun n => hle (hγ n), h⟩

/-- A homeomorphism of the sphere which conjugates the action of `Γ` into that of `Γ'` carries
radial points to radial points. -/
theorem IsRadialPoint.map {Γ Γ' : Subgroup SL(2, ℂ)} (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hψ : ∀ γ ∈ Γ, ∃ γ' ∈ Γ', ∀ y, moebiusAtInfinity γ' (ψ y) = ψ (moebiusAtInfinity γ y))
    {x : OnePoint ℂ} (h : IsRadialPoint Γ x) : IsRadialPoint Γ' (ψ x) := by
  obtain ⟨γ, a, b, hab, hγ, hxa, hyb⟩ := h
  choose γ' hγ' hconj using fun n => hψ (γ n) (hγ n)
  refine ⟨γ', ψ a, ψ b, ψ.injective.ne hab, hγ', ?_, fun y hy => ?_⟩
  · simpa only [hconj, Function.comp_def] using (ψ.continuous.tendsto a).comp hxa
  · obtain ⟨y, rfl⟩ := ψ.surjective y
    simpa only [hconj, Function.comp_def] using
      (ψ.continuous.tendsto b).comp (hyb y fun e => hy (congrArg ψ e))

/-- Orbit points near a geodesic arbitrarily far out make its end radial. -/
theorem isRadialPoint_of_dist_axis {Γ : Subgroup SL(2, ℂ)} {g : SL(2, ℂ)} {C : ℝ}
    (h : ∀ ε > 0, ∃ t, ∃ ht : 0 < t, t < ε ∧ ∃ δ ∈ Γ,
      dist (δ • basePoint) (g • UpperHalfSpace.mk 0 t ht) ≤ C) :
    IsRadialPoint Γ (moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ)) := by
  set k := g⁻¹
  have hk : IsConical (Γ.map (MulAut.conj k).toMonoidHom) 0 := by
    refine isConical_of_dist_axis (g := 1) (C := C + dist (k⁻¹ • basePoint) basePoint)
      (by rw [map_one, one_smul]) fun ε hε => ?_
    obtain ⟨t, ht, htε, δ, hδ, hd⟩ := h ε hε
    refine ⟨t, ht, htε, k * δ * k⁻¹, ⟨δ, hδ, rfl⟩, ?_⟩
    rw [one_smul, mul_smul, mul_smul, ← dist_smul g, show g • k • δ • k⁻¹ • basePoint =
      δ • k⁻¹ • basePoint from smul_inv_smul g _]
    refine (dist_triangle _ (δ • basePoint) _).trans ?_
    rw [dist_smul]
    linarith
  have h2 := (isConical_iff_isRadialPoint.1 hk).map (Γ' := Γ) (Deformation.moebiusHomeomorph g)
    fun γ hγ => by
      obtain ⟨δ, hδ, rfl⟩ := hγ
      refine ⟨δ, hδ, fun y => ?_⟩
      simp only [Deformation.moebiusHomeomorph_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        k, inv_inv, moebiusAtInfinity_mul]
      simp only [moebiusAtInfinity, map_inv, smul_inv_smul]
  rwa [Deformation.moebiusHomeomorph_apply] at h2

/-- The group permutes its radial points. -/
theorem IsRadialPoint.moebius_mem {Γ : Subgroup SL(2, ℂ)} {g : SL(2, ℂ)} (hg : g ∈ Γ)
    {x : OnePoint ℂ} (h : IsRadialPoint Γ x) : IsRadialPoint Γ (moebiusAtInfinity g x) := by
  have : ContinuousConstSMul (GL (Fin 2) ℂ) (OnePoint ℂ) := ⟨OnePoint.continuous_gl_smul⟩
  refine h.map (Homeomorph.smul (SpecialLinearGroup.toGL g)) fun γ hγ => ?_
  refine ⟨g * γ * g⁻¹, mul_mem (mul_mem hg hγ) (inv_mem hg), fun y => ?_⟩
  show moebiusAtInfinity _ (moebiusAtInfinity g y) = moebiusAtInfinity g _
  rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul, inv_mul_cancel_right]

end Kleinian
