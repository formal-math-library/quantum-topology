/-
The size of the defect of a map of the half plane in the cylindrical metric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilyBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CutOff

/-!
# The size of the defect

How far a map is from being holomorphic is measured in the cylindrical metric.  The size does not
depend on the scale, it changes in a simple way under affine maps of the domain, and near maps have
near defects.

## Main definitions

* `KnotContact.Gluing.cylinderNorm x v`: the norm of a tangent vector at `x`.
* `KnotContact.Gluing.defectSize J u z`: the size of the defect of the map `u`.

## Main results

* `KnotContact.Gluing.exists_norm_defect_bound`: the size is comparable with the defect.
* `KnotContact.Gluing.defectSize_comp_affine`: the size in affine coordinates.
* `KnotContact.Gluing.exists_norm_defect_le`: the defects of near maps.
* `KnotContact.Gluing.exists_norm_defect_affine_le`: the defect in affine coordinates.
-/

open Set Metric Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily fibreScaling gradientSize punctured relDist)
open ScaledHalfPlane (scale scale_nonneg)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}
  {u D : ℂ → Phase} {x x' v w : Phase} {z : ℂ} {c r t : ℝ}

/-- The norm of a tangent vector at `x` in the cylindrical metric. -/
def cylinderNorm (x v : Phase) : ℝ :=
  ‖v.1‖ + ‖x.2‖⁻¹ * ‖v.2‖

theorem cylinderNorm_nonneg : 0 ≤ cylinderNorm x v := by
  unfold cylinderNorm
  positivity

theorem cylinderNorm_add_le : cylinderNorm x (v + w) ≤ cylinderNorm x v + cylinderNorm x w := by
  have h1 := norm_add_le v.1 w.1
  have h2 := mul_le_mul_of_nonneg_left (norm_add_le v.2 w.2) (inv_nonneg.2 (norm_nonneg x.2))
  unfold cylinderNorm
  change ‖v.1 + w.1‖ + _ * ‖v.2 + w.2‖ ≤ _
  linarith

theorem cylinderNorm_smul (a : ℝ) : cylinderNorm x (a • v) = |a| * cylinderNorm x v := by
  unfold cylinderNorm
  change ‖a • v.1‖ + _ * ‖a • v.2‖ = _
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  ring

theorem cylinderNorm_scaleFibre (hc : 0 < c) :
    cylinderNorm (scaleFibre c x) (scaleFibre c v) = cylinderNorm x v := by
  unfold cylinderNorm scaleFibre
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le, mul_inv]
  congr 1
  field_simp

/-- The norms at near points are comparable. -/
theorem cylinderNorm_le_two_mul (hx : x.2 ≠ 0) (h : relDist x' x ≤ 1 / 2) :
    cylinderNorm x' v ≤ 2 * cylinderNorm x v := by
  have h0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have h1 := (Compactness.norm_snd_sub_le hx x').trans (mul_le_mul_of_nonneg_right h h0.le)
  have h2 : ‖x.2‖ / 2 ≤ ‖x'.2‖ := by
    have := norm_sub_norm_le x.2 x'.2
    rw [norm_sub_rev] at this
    linarith
  have h3 : ‖x'.2‖⁻¹ ≤ 2 * ‖x.2‖⁻¹ := by
    refine (inv_anti₀ (by positivity) h2).trans_eq ?_
    rw [inv_div, div_eq_mul_inv]
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg v.2)
  unfold cylinderNorm
  linarith [norm_nonneg v.1]

/-- The norm of a vector at a point with a covector of length one. -/
theorem norm_le_cylinderNorm (hx : ‖x.2‖ = 1) :
    ‖v‖ ≤ cylinderNorm x v ∧ cylinderNorm x v ≤ 2 * ‖v‖ := by
  unfold cylinderNorm
  rw [hx, inv_one, one_mul, two_mul]
  exact ⟨max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)),
    add_le_add (norm_fst_le v) (norm_snd_le v)⟩

/-- The structures of a family are bounded and Lipschitz in the cylindrical metric. -/
theorem exists_acs_bound (h𝒯 : IsFamily 𝒯) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ∈ 𝒯, ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ R → ∀ v,
      cylinderNorm x (T.acs x v) ≤ K * cylinderNorm x v ∧ ∀ x', relDist x' x ≤ 1 / 2 →
        cylinderNorm x (T.acs x' v - T.acs x v) ≤ K * relDist x' x * cylinderNorm x v := by
  set K : Set Phase := closedBall (0 : Space) (R + 1) ×ˢ {p : Space | 1 / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2}
  have hK : IsCompact K := by
    refine (isCompact_closedBall _ _).prod ?_
    refine (isCompact_closedBall (0 : Space) 2).of_isClosed_subset ?_ fun p hp =>
      mem_closedBall_zero_iff.2 hp.2
    exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hKp : K ⊆ punctured := fun y hy h => by
    have := hy.2.1
    rw [show y.2 = 0 from h, norm_zero] at this
    norm_num at this
  obtain ⟨C₀, hC₀⟩ := h𝒯.exists_norm_iteratedFDeriv_le hK hKp 0
  obtain ⟨C₁, hC₁⟩ := h𝒯.exists_norm_iteratedFDeriv_le hK hKp 1
  have key : ∀ T ∈ 𝒯, ∀ x : Phase, ‖x.2‖ = 1 → ‖x.1‖ ≤ R → ∀ v,
      cylinderNorm x (T.acs x v) ≤ 2 * (|C₀| + |C₁|) * cylinderNorm x v ∧
        ∀ x', relDist x' x ≤ 1 / 2 → cylinderNorm x (T.acs x' v - T.acs x v) ≤
          2 * (|C₀| + |C₁|) * relDist x' x * cylinderNorm x v := by
    intro T hT x hx hR v
    have hball : closedBall x (1 / 2) ⊆ K := fun y hy => by
      have h1 := mem_closedBall_iff_norm.1 hy
      have h2 := norm_fst_le (y - x)
      have h3 := norm_snd_le (y - x)
      have h4 := norm_sub_norm_le y.1 x.1
      have h5 := abs_le.1 ((abs_norm_sub_norm_le y.2 x.2).trans (h3.trans h1))
      change ‖y.1 - x.1‖ ≤ _ at h2
      exact ⟨mem_closedBall_zero_iff.2 (by linarith), by linarith, by linarith⟩
    have hxK := hball (mem_closedBall_self (by norm_num))
    have hv := norm_le_cylinderNorm (v := v) hx
    refine ⟨?_, fun x' hx' => ?_⟩
    · have h1 := (hC₀ T hT x hxK).1
      rw [norm_iteratedFDeriv_zero] at h1
      have h2 := ((T.acs x).le_opNorm v).trans
        (mul_le_mul h1 hv.1 (norm_nonneg _) ((norm_nonneg _).trans h1))
      refine (norm_le_cylinderNorm hx).2.trans ?_
      nlinarith [le_abs_self C₀, abs_nonneg C₁, cylinderNorm_nonneg (x := x) (v := v)]
    · have h1 : ‖x' - x‖ ≤ relDist x' x := (norm_le_cylinderNorm (v := x' - x) hx).1
      have h2 : ‖T.acs x' - T.acs x‖ ≤ |C₁| * ‖x' - x‖ := by
        refine (convex_closedBall x (1 / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
          (fun y hy => ?_) (fun y hy => ?_) (mem_closedBall_self (by norm_num))
          (mem_closedBall_iff_norm.2 (h1.trans hx'))
        · exact ((h𝒯.contDiffOn_acs T hT).contDiffAt (isOpen_fibre_ne_zero.mem_nhds
            (hKp (hball hy)))).differentiableAt (by simp)
        · have h3 := (hC₁ T hT y (hball hy)).1
          rw [norm_iteratedFDeriv_one] at h3
          exact h3.trans (le_abs_self C₁)
      refine (norm_le_cylinderNorm hx).2.trans ?_
      have h3 : ‖T.acs x' v - T.acs x v‖ ≤ |C₁| * relDist x' x * cylinderNorm x v :=
        ((T.acs x' - T.acs x).le_opNorm v).trans (mul_le_mul (h2.trans (by gcongr)) hv.1
          (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Compactness.relDist_nonneg _ _)))
      have h4 : 0 ≤ |C₀| * relDist x' x * cylinderNorm x v :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (Compactness.relDist_nonneg _ _)) cylinderNorm_nonneg
      linarith
  refine ⟨2 * (|C₀| + |C₁|), by positivity, fun T hT x hx hR v => ?_⟩
  have hc : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  set c := ‖x.2‖ with hcd
  have hs (y : Phase) : scaleFibre c (scaleFibre c⁻¹ y) = y := by
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hc.ne']
    simp [scaleFibre]
  have hT' (y w : Phase) : T.acs y w =
      scaleFibre c ((T.scale c).acs (scaleFibre c⁻¹ y) (scaleFibre c⁻¹ w)) := by
    change _ = scaleFibre c (scaleFibre c⁻¹ (T.acs (scaleFibre c (scaleFibre c⁻¹ y))
      (scaleFibre c (scaleFibre c⁻¹ w))))
    rw [hs, hs, hs]
  have hx1 : ‖(scaleFibre c⁻¹ x).2‖ = 1 := by
    change ‖c⁻¹ • x.2‖ = 1
    rw [norm_smul, norm_inv, hcd, norm_norm, inv_mul_cancel₀ hc.ne']
  obtain ⟨h1, h2⟩ := key (T.scale c) (h𝒯.scale_mem T hT c hc) (scaleFibre c⁻¹ x) hx1 hR
    (scaleFibre c⁻¹ v)
  have hv : cylinderNorm (scaleFibre c⁻¹ x) (scaleFibre c⁻¹ v) = cylinderNorm x v :=
    cylinderNorm_scaleFibre (inv_pos.2 hc)
  rw [hv] at h1 h2
  have hn (w : Phase) : cylinderNorm x (scaleFibre c w) = cylinderNorm (scaleFibre c⁻¹ x) w := by
    conv_lhs => rw [← hs x]
    exact cylinderNorm_scaleFibre hc
  refine ⟨by rwa [hT', hn], fun x' hx' => ?_⟩
  have h3 := h2 (scaleFibre c⁻¹ x') (by rwa [Compactness.relDist_scaleFibre (inv_pos.2 hc)])
  rwa [Compactness.relDist_scaleFibre (inv_pos.2 hc), ← hn, ← Compactness.fibreScaling_apply,
    map_sub, Compactness.fibreScaling_apply, Compactness.fibreScaling_apply, ← hT', ← hT'] at h3

/-- The size of `∂u/∂x + J ∂u/∂y` in the cylindrical metric. -/
def defectSize (J : Phase → Phase →L[ℝ] Phase) (u : ℂ → Phase) (z : ℂ) : ℝ :=
  cylinderNorm (u z) (fderivWithin ℝ u upperHalf z 1 +
    J (u z) (fderivWithin ℝ u upperHalf z Complex.I))

theorem defectSize_nonneg : 0 ≤ defectSize J u z :=
  cylinderNorm_nonneg

/-- The defect is comparable with its size in the cylindrical metric. -/
theorem exists_norm_defect_bound (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (R : ℝ) :
    ∃ K > 0, ∀ T ∈ 𝒯, ∀ (X : Finset ℂ) (u : ℂ → Phase) (z : ℂ), (u z).2 ≠ 0 → ‖(u z).1‖ ≤ R →
      ‖defect N T.acs X u z‖ ≤ K * (scale X z * defectSize T.acs u z) ∧
      scale X z * defectSize T.acs u z ≤ K * ‖defect N T.acs X u z‖ := by
  obtain ⟨K, hK, hK'⟩ := exists_complexFrame_bound h𝒯 R
  refine ⟨K, hK, fun T hT X u z h0 hR => ?_⟩
  obtain ⟨hi, hb⟩ := hK' T hT (u z) h0 hR
  have h1 : defect N T.acs X u z = (complexFrame T.acs (u z)).inverse (scale X z •
      (fderivWithin ℝ u upperHalf z 1 + T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I))) := by
    rw [defect, lowTerm_zero hN.contDiffOn h0, smul_add]
    simp [turn]
  have h2 : complexFrame T.acs (u z) (defect N T.acs X u z) = scale X z •
      (fderivWithin ℝ u upperHalf z 1 + T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I)) := by
    rw [h1, hi.self_apply_inverse]
  have h3 : 0 ≤ scale X z := by
    unfold scale
    positivity
  have h4 := hb (defect N T.acs X u z)
  rw [h2] at h4
  change _ ≤ cylinderNorm _ _ ∧ cylinderNorm _ _ ≤ _ at h4
  rw [cylinderNorm_smul, abs_of_nonneg h3] at h4
  refine ⟨?_, h4.2⟩
  rw [inv_mul_le_iff₀ hK] at h4
  exact h4.1

theorem defectSize_congr {u' : ℂ → Phase} {J' : Phase → Phase →L[ℝ] Phase} (hz : z ∈ upperHalf)
    (h : u =ᶠ[𝓝[upperHalf] z] u') (hJ : J (u' z) = J' (u' z)) :
    defectSize J u z = defectSize J' u' z := by
  rw [defectSize, defectSize, h.fderivWithin_eq (h.self_of_nhdsWithin hz),
    h.self_of_nhdsWithin hz, hJ]

/-- The size of the defect in affine coordinates, with the covectors scaled. -/
theorem defectSize_comp_affine {T : Target} (hc : 0 < c) (ht : 0 < t) (x : ℝ) (hz : z ∈ upperHalf)
    (hu : DifferentiableWithinAt ℝ u upperHalf ((z - x) / t)) :
    defectSize T.acs (fun z => scaleFibre c (u ((z - x) / t))) z =
      t⁻¹ * defectSize (T.scale c).acs u ((z - x) / t) := by
  have hs (y : Phase) : scaleFibre c (scaleFibre c⁻¹ y) = y := by
    rw [scaleFibre_scaleFibre, mul_inv_cancel₀ hc.ne']
    simp [scaleFibre]
  have hT (y w : Phase) : T.acs (scaleFibre c y) (scaleFibre c w) =
      scaleFibre c ((T.scale c).acs y w) := by
    change _ = scaleFibre c (scaleFibre c⁻¹ (T.acs (scaleFibre c y) (scaleFibre c w)))
    rw [hs]
  have h (a : ℂ →L[ℝ] Phase) (y : Phase) : (fibreScaling c).comp (t⁻¹ • a) 1 +
      T.acs (scaleFibre c y) ((fibreScaling c).comp (t⁻¹ • a) Complex.I) =
        scaleFibre c (t⁻¹ • (a 1 + (T.scale c).acs y (a Complex.I))) := by
    change scaleFibre c (t⁻¹ • a 1) + T.acs (scaleFibre c y) (scaleFibre c (t⁻¹ • a Complex.I)) = _
    rw [hT, ← Compactness.fibreScaling_apply, ← Compactness.fibreScaling_apply, ← map_add, map_smul,
      ← smul_add, Compactness.fibreScaling_apply]
  rw [defectSize, fderivWithin_comp_affine hc ht x hz hu, h, cylinderNorm_scaleFibre hc,
    cylinderNorm_smul, abs_of_pos (inv_pos.2 ht), defectSize]

/-- The sizes of the defects of near maps. -/
theorem exists_defectSize_le (h𝒯 : IsFamily 𝒯) (R C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T ∈ 𝒯, ∀ (D u : ℂ → Phase) (z : ℂ) (r : ℝ), (D z).2 ≠ 0 → ‖(D z).1‖ ≤ R →
      0 ≤ r → r * gradientSize upperHalf D z ≤ C → jetDist r D u z ≤ 1 / 2 →
      r * defectSize T.acs u z ≤ K * (r * defectSize T.acs D z + jetDist r D u z) := by
  obtain ⟨K, hK, hK'⟩ := exists_acs_bound h𝒯 R
  refine ⟨2 * (1 + 2 * K + K * |C|), by positivity, fun T hT D u z r h0 hR hr hC hu => ?_⟩
  have hK1 := hK' T hT (D z) h0 hR
  have hd := relDist_le_jetDist (y := D) (u := u) (z := z) hr
  have hd0 := Compactness.relDist_nonneg (u z) (D z)
  have hn (d : ℂ →L[ℝ] Phase) (w : ℂ) (hw : ‖w‖ = 1) : cylinderNorm (D z) (d w) ≤
      ‖(ContinuousLinearMap.fst ℝ Space Space).comp d‖ +
        ‖(D z).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp d‖ := by
    have h1 := ((ContinuousLinearMap.fst ℝ Space Space).comp d).le_opNorm w
    have h2 := ((ContinuousLinearMap.snd ℝ Space Space).comp d).le_opNorm w
    rw [hw, mul_one] at h1 h2
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  set a := fderivWithin ℝ u upperHalf z with ha
  set b := fderivWithin ℝ D upperHalf z with hb
  have h1 (w : ℂ) (hw : ‖w‖ = 1) : r * cylinderNorm (D z) ((a - b) w) ≤ jetDist r D u z :=
    (mul_le_mul_of_nonneg_left (hn (a - b) w hw) hr).trans (le_add_of_nonneg_left hd0)
  have h2 : r * cylinderNorm (D z) (b Complex.I) ≤ |C| :=
    ((mul_le_mul_of_nonneg_left (hn b _ Complex.norm_I) hr).trans hC).trans (le_abs_self C)
  have h3 (w : Phase) : cylinderNorm (D z) (T.acs (u z) w) ≤ 2 * K * cylinderNorm (D z) w := by
    have h4 := (hK1 w).1
    have h5 := (hK1 w).2 (u z) (hd.trans hu)
    have h6 := cylinderNorm_add_le (x := D z) (v := T.acs (D z) w)
      (w := T.acs (u z) w - T.acs (D z) w)
    rw [add_sub_cancel] at h6
    have h7 : K * relDist (u z) (D z) * cylinderNorm (D z) w ≤ K * 1 * cylinderNorm (D z) w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) cylinderNorm_nonneg
    linarith
  have h8 : a 1 + T.acs (u z) (a Complex.I) = (b 1 + T.acs (D z) (b Complex.I)) +
      ((a - b) 1 + (T.acs (u z) ((a - b) Complex.I) +
        (T.acs (u z) (b Complex.I) - T.acs (D z) (b Complex.I)))) := by
    simp only [sub_apply, map_sub]
    abel
  have h9 : defectSize T.acs u z ≤ 2 * cylinderNorm (D z) (a 1 + T.acs (u z) (a Complex.I)) :=
    cylinderNorm_le_two_mul h0 (hd.trans hu)
  have h10 : cylinderNorm (D z) (a 1 + T.acs (u z) (a Complex.I)) ≤ defectSize T.acs D z +
      (cylinderNorm (D z) ((a - b) 1) + (2 * K * cylinderNorm (D z) ((a - b) Complex.I) +
        K * relDist (u z) (D z) * cylinderNorm (D z) (b Complex.I))) := by
    rw [h8]
    refine cylinderNorm_add_le.trans (add_le_add le_rfl (cylinderNorm_add_le.trans
      (add_le_add le_rfl (cylinderNorm_add_le.trans (add_le_add (h3 _) ?_)))))
    exact (hK1 _).2 _ (hd.trans hu)
  have h11 := mul_le_mul_of_nonneg_left (h9.trans (mul_le_mul_of_nonneg_left h10 zero_le_two)) hr
  have h12 := h1 1 norm_one
  have h13 := mul_le_mul_of_nonneg_left (h1 _ Complex.norm_I) (mul_nonneg zero_le_two hK)
  have h14 : K * relDist (u z) (D z) * (r * cylinderNorm (D z) (b Complex.I)) ≤
      K * jetDist r D u z * |C| :=
    mul_le_mul (mul_le_mul_of_nonneg_left hd hK) h2 (mul_nonneg hr cylinderNorm_nonneg)
      (mul_nonneg hK (hd0.trans hd))
  have h15 : 0 ≤ (2 * K + K * |C|) * (r * defectSize T.acs D z) :=
    mul_nonneg (by positivity) (mul_nonneg hr defectSize_nonneg)
  linarith

/-- **The defect of a map near another one.** -/
theorem exists_norm_defect_le (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (C : ℝ) {k : ℝ}
    (hk : 0 ≤ k) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T₀ ∈ 𝒯, ∀ T ∈ 𝒯, ∀ (X X' : Finset ℂ) (D u : ℂ → Phase)
      (z : ℂ) (τ : ℝ), (D z).2 ≠ 0 → ‖(D z).1‖ ≤ C → scale X z * gradientSize upperHalf D z ≤ C →
      T₀.acs (D z) = T.acs (D z) → scale X' z ≤ k * scale X z → jetDist (scale X z) D u z ≤ τ →
      τ ≤ 1 / 2 → ‖defect N T.acs X' u z‖ ≤ K * (‖defect N T₀.acs X D z‖ + τ) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_defect_bound h𝒯 hN (C + 1)
  obtain ⟨B, hB, hB'⟩ := exists_defectSize_le h𝒯 C C
  refine ⟨A * k * B * (A + 1), by positivity,
    fun T₀ hT₀ T hT X X' D u z τ h0 h1 h2 hJ hk' hu hτ => ?_⟩
  have hd := (relDist_le_jetDist (scale_nonneg X z)).trans (hu.trans hτ)
  have hu0 : (u z).2 ≠ 0 := by
    intro h
    have h3 := (Compactness.norm_snd_sub_le h0 (u z)).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    rw [h, zero_sub, norm_neg] at h3
    linarith [norm_pos_iff.2 h0]
  have hu1 : ‖(u z).1‖ ≤ C + 1 := by
    have h3 : ‖(u z).1 - (D z).1‖ ≤ 1 / 2 := (le_add_of_nonneg_right (by positivity)).trans hd
    linarith [norm_sub_norm_le (u z).1 (D z).1]
  have e1 := (hA' T hT X' u z hu0 hu1).1
  have e2 := hB' T hT D u z (scale X z) h0 h1 (scale_nonneg X z) h2 (hu.trans hτ)
  have e3 := (hA' T₀ hT₀ X D z h0 (by linarith)).2
  have e4 : defectSize T₀.acs D z = defectSize T.acs D z := by
    rw [defectSize, defectSize, hJ]
  rw [e4] at e3
  have hτ0 : 0 ≤ τ := (jetDist_nonneg (scale_nonneg X z)).trans hu
  calc ‖defect N T.acs X' u z‖ ≤ A * (scale X' z * defectSize T.acs u z) := e1
    _ ≤ A * (k * scale X z * defectSize T.acs u z) := by
        have := defectSize_nonneg (J := T.acs) (u := u) (z := z)
        gcongr
    _ = A * k * (scale X z * defectSize T.acs u z) := by ring
    _ ≤ A * k * (B * (A * ‖defect N T₀.acs X D z‖ + τ)) := by
        refine mul_le_mul_of_nonneg_left (e2.trans ?_) (by positivity)
        gcongr
    _ ≤ A * k * (B * ((A + 1) * (‖defect N T₀.acs X D z‖ + τ))) := by
        gcongr
        nlinarith [norm_nonneg (defect N T₀.acs X D z)]
    _ = _ := by ring

/-- **The defect of a map in affine coordinates.** -/
theorem exists_norm_defect_affine_le (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) (C : ℝ) {k : ℝ}
    (hk : 0 ≤ k) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T' ∈ 𝒯, ∀ T ∈ 𝒯, ∀ (Y X' : Finset ℂ) (E u : ℂ → Phase)
      (z : ℂ) (c t x : ℝ), z ∈ upperHalf → 0 < c → 0 < t → (E ((z - x) / t)).2 ≠ 0 →
      ‖(E ((z - x) / t)).1‖ ≤ C → DifferentiableWithinAt ℝ E upperHalf ((z - x) / t) →
      T'.acs (E ((z - x) / t)) = (T.scale c).acs (E ((z - x) / t)) →
      scale X' z ≤ k * (t * scale Y ((z - x) / t)) →
      u =ᶠ[𝓝[upperHalf] z] (fun z => scaleFibre c (E ((z - x) / t))) →
      ‖defect N T.acs X' u z‖ ≤ K * ‖defect N T'.acs Y E ((z - x) / t)‖ := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_defect_bound h𝒯 hN C
  refine ⟨A * k * A, by positivity,
    fun T' hT' T hT Y X' E u z c t x hz hc ht h0 h1 hE hJ hk' hu => ?_⟩
  have hu' := hu.self_of_nhdsWithin hz
  have e1 := (hA' T hT X' u z (by rw [hu']; exact smul_ne_zero hc.ne' h0) (by rwa [hu'])).1
  have e3 := (hA' T' hT' Y E _ h0 h1).2
  have e4 : defectSize T.acs u z = t⁻¹ * defectSize T'.acs E ((z - x) / t) := by
    rw [defectSize_congr (J' := T.acs) hz hu rfl, defectSize_comp_affine hc ht x hz hE, defectSize,
      defectSize, hJ]
  have hn := defectSize_nonneg (J := T'.acs) (u := E) (z := (z - x) / t)
  calc ‖defect N T.acs X' u z‖ ≤ A * (scale X' z * defectSize T.acs u z) := e1
    _ ≤ A * (k * (t * scale Y ((z - x) / t)) * (t⁻¹ * defectSize T'.acs E ((z - x) / t))) := by
        rw [e4]
        gcongr
    _ = A * k * (scale Y ((z - x) / t) * defectSize T'.acs E ((z - x) / t)) := by field_simp
    _ ≤ A * k * (A * ‖defect N T'.acs Y E ((z - x) / t)‖) := by gcongr
    _ = _ := by ring

end KnotContact.Gluing
