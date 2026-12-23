/-
The inverse of a family of height functions, up to the height zero.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The inverse of a family of heights

A family of functions `Z q` on the half line `y < b` is given, which are smooth and increasing where
they are positive and tend to infinity at `b`.  For every height `z ≥ 0` there is a last point below
which `Z q` is at most `z`.  It depends continuously on `q` and `z`, up to the height `z = 0`, and
smoothly for `z > 0`.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsHeight b Z`: the hypotheses on the family.
* `FurtherProofs.KuperbergHennings.heightInv b Z q z`: the point of height `z`.

## Main results

* `IsHeight.heightInv_lt_iff`: the point of height `z` is below `y` if and only if `z < Z q y`.
* `IsHeight.continuousOn_heightInv`, `IsHeight.contDiffAt_heightInv`: continuity and smoothness.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The functions `Z q` on the half line `y < b` are smooth and increasing where they are positive,
and tend to infinity at `b`; a point below a point where `Z q` is not positive stays a point where
the function is not positive when `q` varies a little. -/
structure IsHeight (b : ℝ) (Z : E → ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn (uncurry Z) {p | p.2 < b}
  contDiffAt : ∀ {q y}, y < b → 0 < Z q y → ContDiffAt ℝ ∞ (uncurry Z) (q, y)
  deriv_pos : ∀ {q y}, y < b → 0 < Z q y → 0 < deriv (Z q) y
  pos_of_lt : ∀ {q y y'}, 0 < Z q y → y < y' → y' < b → 0 < Z q y'
  tendsto : ∀ q, Tendsto (Z q) (𝓝[<] b) atTop
  exists_nonpos : ∀ q, ∃ y < b, Z q y ≤ 0
  eventually_nonpos : ∀ {q y y'}, y < y' → y' < b → Z q y' ≤ 0 → ∀ᶠ r in 𝓝 q, Z r y ≤ 0

/-- The point of height `z`: the last point up to which `Z q` is at most `z`. -/
def heightInv (b : ℝ) (Z : E → ℝ → ℝ) (q : E) (z : ℝ) : ℝ :=
  sInf {y | y < b ∧ z < Z q y}

namespace IsHeight

variable {b : ℝ} {Z : E → ℝ → ℝ}

/-- The heights are continuous functions. -/
theorem continuousOn_apply (h : IsHeight b Z) (q : E) : ContinuousOn (Z q) (Iio b) :=
  h.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => hy

/-- The heights increase where they are positive. -/
theorem lt_of_lt (h : IsHeight b Z) {q : E} {y y' : ℝ} (hy : 0 < Z q y) (hyy' : y < y')
    (hy' : y' < b) : Z q y < Z q y' := by
  refine strictMonoOn_of_deriv_pos (convex_Icc y y')
    ((h.continuousOn_apply q).mono fun t ht => ht.2.trans_lt hy') (fun t ht => ?_)
    (left_mem_Icc.2 hyy'.le) (right_mem_Icc.2 hyy'.le) hyy'
  rw [interior_Icc] at ht
  exact h.deriv_pos (ht.2.trans hy') (h.pos_of_lt hy ht.1 (ht.2.trans hy'))

/-- **The points above a height** form an interval. -/
theorem heightInv_lt_iff (h : IsHeight b Z) {q : E} {y z : ℝ} (hz : 0 ≤ z) (hy : y < b) :
    heightInv b Z q z < y ↔ z < Z q y := by
  set A := {y | y < b ∧ z < Z q y} with hA
  obtain ⟨y₀, hy₀, hZ₀⟩ := h.exists_nonpos q
  have hbdd : BddBelow A := ⟨y₀, fun t ht => not_lt.1 fun htt => by
    linarith [h.pos_of_lt (hz.trans_lt ht.2) htt hy₀]⟩
  have hne : A.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := ((h.tendsto q).eventually_gt_atTop z |>.and self_mem_nhdsWithin).exists
    exact ⟨t, ht', ht⟩
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt hne hlt
    exact ht.2.trans (h.lt_of_lt (hz.trans_lt ht.2) hty hy)
  · have hc : ContinuousAt (Z q) y := (h.continuousOn_apply q).continuousAt (Iio_mem_nhds hy)
    obtain ⟨t, ht, hty⟩ := ((((hc.eventually_const_lt hlt).and (Iio_mem_nhds hy)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio y))).exists
    exact (csInf_le hbdd ⟨ht.2, ht.1⟩).trans_lt hty

/-- The point of height `z` lies below `b`. -/
theorem heightInv_lt (h : IsHeight b Z) {q : E} {z : ℝ} (hz : 0 ≤ z) : heightInv b Z q z < b := by
  obtain ⟨t, ht, ht'⟩ := ((h.tendsto q).eventually_gt_atTop z |>.and self_mem_nhdsWithin).exists
  exact ((h.heightInv_lt_iff hz ht').2 ht).trans ht'

/-- The point of height `z` has the height `z`. -/
theorem apply_heightInv (h : IsHeight b Z) {q : E} {z : ℝ} (hz : 0 ≤ z) :
    Z q (heightInv b Z q z) = z := by
  have hb := h.heightInv_lt (q := q) hz
  have hc : ContinuousAt (Z q) (heightInv b Z q z) :=
    (h.continuousOn_apply q).continuousAt (Iio_mem_nhds hb)
  refine le_antisymm (not_lt.1 fun hlt => lt_irrefl _ ((h.heightInv_lt_iff hz hb).2 hlt)) ?_
  refine ge_of_tendsto (x := 𝓝[>] heightInv b Z q z) (hc.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)] with t ht ht'
  exact ((h.heightInv_lt_iff hz ht').1 ht).le

/-- A point with a positive height is the point of this height. -/
theorem heightInv_apply (h : IsHeight b Z) {q : E} {y : ℝ} (hy : y < b) (hZ : 0 < Z q y) :
    heightInv b Z q (Z q y) = y := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun t ht => ?_)
    (not_lt.1 fun hlt => lt_irrefl _ ((h.heightInv_lt_iff hZ.le hy).1 hlt))
  rcases lt_or_ge t b with htb | htb
  · exact ((h.heightInv_lt_iff hZ.le htb).2 (h.lt_of_lt hZ ht htb)).le
  · exact (h.heightInv_lt hZ.le).le.trans htb

/-- **The point of height `z` depends continuously** on the parameter and the height, up to the
height zero. -/
theorem continuousOn_heightInv (h : IsHeight b Z) :
    ContinuousOn (uncurry (heightInv b Z)) {p | 0 ≤ p.2} := by
  rintro ⟨q, z⟩ (hz : 0 ≤ z)
  have hb := h.heightInv_lt (q := q) hz
  have hcont : ∀ y < b, ContinuousAt (fun p : E × ℝ => Z p.1 y) (q, z) := fun y hy =>
    ContinuousAt.comp (f := fun p : E × ℝ => (p.1, y)) (g := uncurry Z) (x := (q, z))
      (h.continuousOn.continuousAt ((isOpen_lt continuous_snd continuous_const).mem_nhds hy))
      (continuousAt_fst.prodMk continuousAt_const)
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨y', hy₁, hy₂⟩ := exists_between (show y < heightInv b Z q z from hy)
    obtain ⟨y'', hy₃, hy₄⟩ := exists_between hy₂
    have hle : Z q y'' ≤ z := not_lt.1 fun hlt =>
      hy₄.not_gt ((h.heightInv_lt_iff hz (hy₄.trans hb)).2 hlt)
    have key : ∀ᶠ p : E × ℝ in 𝓝 (q, z), 0 ≤ p.2 → Z p.1 y' ≤ p.2 := by
      rcases le_or_gt (Z q y'') 0 with h0 | h0
      · filter_upwards [continuousAt_fst.eventually
          (h.eventually_nonpos hy₃ (hy₄.trans hb) h0)] with p hp hp'
        exact hp.trans hp'
      · have hlt : Z q y' < z := by
          rcases le_or_gt (Z q y') 0 with h1 | h1
          · exact h1.trans_lt (h0.trans_le hle)
          · exact (h.lt_of_lt h1 hy₃ (hy₄.trans hb)).trans_le hle
        filter_upwards [(hcont y' (hy₂.trans hb)).eventually_lt continuousAt_snd hlt] with p hp _
        exact hp.le
    filter_upwards [nhdsWithin_le_nhds key, self_mem_nhdsWithin] with p hp hp'
    exact hy₁.trans_le (not_lt.1 fun hlt =>
      ((h.heightInv_lt_iff hp' (hy₂.trans hb)).1 hlt).not_ge (hp hp'))
  · obtain ⟨y', hy₁, hy₂⟩ := exists_between (lt_min (show heightInv b Z q z < y from hy) hb)
    have hy'b := hy₂.trans_le (min_le_right _ _)
    filter_upwards [nhdsWithin_le_nhds (continuousAt_snd.eventually_lt (hcont y' hy'b)
      ((h.heightInv_lt_iff hz hy'b).1 hy₁)), self_mem_nhdsWithin] with p hp hp'
    exact ((h.heightInv_lt_iff hp' hy'b).2 hp).trans_le (hy₂.le.trans (min_le_left _ _))

variable [FiniteDimensional ℝ E]

/-- **The point of height `z > 0` depends smoothly** on the parameter and the height. -/
theorem contDiffAt_heightInv (h : IsHeight b Z) {q : E} {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ ∞ (uncurry (heightInv b Z)) (q, z) := by
  set y := heightInv b Z q z with hy
  have hyb : y < b := h.heightInv_lt hz.le
  have hZ : Z q y = z := h.apply_heightInv hz.le
  have hpos : 0 < Z q y := hZ ▸ hz
  have hs := h.contDiffAt hyb hpos
  have hd : DifferentiableAt ℝ (uncurry Z) (q, y) := hs.differentiableAt (by simp)
  set F : E × ℝ → E × ℝ := fun p => (p.1, uncurry Z p) with hF
  have hFs : ContDiffAt ℝ ∞ F (q, y) := contDiffAt_fst.prodMk hs
  set D : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ (uncurry Z) (q, y))
  have hline : HasDerivAt (Z q) (fderiv ℝ (uncurry Z) (q, y) (0, 1)) y :=
    hd.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y q).prodMk (hasDerivAt_id y))
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 ?_
    rintro ⟨a, c⟩ h0
    obtain rfl : a = 0 := congrArg Prod.fst h0
    have h2 : fderiv ℝ (uncurry Z) (q, y) ((0 : E), c) = 0 := congrArg Prod.snd h0
    rw [show ((0 : E), c) = c • ((0 : E), (1 : ℝ)) by simp, map_smul, smul_eq_mul,
      ← hline.deriv] at h2
    rw [(mul_eq_zero.1 h2).resolve_right (h.deriv_pos hyb hpos).ne']
    rfl
  let D' : (E × ℝ) ≃L[ℝ] E × ℝ := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  have hFD : HasFDerivAt F (D' : E × ℝ →L[ℝ] E × ℝ) (q, y) := by
    have e : (D' : E × ℝ →L[ℝ] E × ℝ) = D := ContinuousLinearMap.ext fun _ => rfl
    rw [e]
    exact hasFDerivAt_fst.prodMk hd.hasFDerivAt
  have hinv := hFs.hasStrictFDerivAt' hFD (by simp)
  have hFq : F (q, y) = (q, z) := Prod.ext rfl hZ
  have hg : ContDiffAt ℝ ∞ (fun p => (hinv.localInverse F D' (q, y) p).2) (q, z) := by
    rw [← hFq]
    exact (hFs.to_localInverse hFD (by simp)).snd
  refine hg.congr_of_eventuallyEq ?_
  have hopen : {p : E × ℝ | 0 ≤ p.2} ∈ 𝓝 (q, z) :=
    continuousAt_snd.eventually (Ici_mem_nhds hz)
  have ht : Tendsto (fun p : E × ℝ => (p.1, heightInv b Z p.1 p.2)) (𝓝 (q, z)) (𝓝 (q, y)) :=
    continuousAt_fst.prodMk (h.continuousOn_heightInv.continuousAt hopen)
  filter_upwards [ht.eventually hinv.eventually_left_inverse, hopen] with p hp hp'
  have hFw : F (p.1, heightInv b Z p.1 p.2) = p := Prod.ext rfl (h.apply_heightInv hp')
  rw [hFw] at hp
  exact (congrArg Prod.snd hp).symm

/-- The speed at which the point of height `z > 0` moves up when the height grows. -/
theorem hasDerivAt_heightInv (h : IsHeight b Z) {q : E} {z : ℝ} (hz : 0 < z) :
    HasDerivAt (heightInv b Z q) (deriv (Z q) (heightInv b Z q z))⁻¹ z := by
  have hyb := h.heightInv_lt (q := q) hz.le
  have hpos : 0 < Z q (heightInv b Z q z) := (h.apply_heightInv hz.le).symm ▸ hz
  have hc : ContinuousAt (heightInv b Z q) z :=
    (h.contDiffAt_heightInv (q := q) hz).continuousAt.comp (f := fun z => (q, z))
      (continuousAt_const.prodMk continuousAt_id)
  have h1 := h.deriv_pos hyb hpos
  refine (differentiableAt_of_deriv_ne_zero h1.ne').hasDerivAt.of_local_left_inverse hc h1.ne' ?_
  filter_upwards [Ioi_mem_nhds hz] with t ht using h.apply_heightInv (le_of_lt ht)

end IsHeight

end FurtherProofs.KuperbergHennings

end
