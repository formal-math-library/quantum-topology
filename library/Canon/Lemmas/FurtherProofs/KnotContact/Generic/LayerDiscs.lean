/-
Discs of a cobordism in the part between its ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearEdge
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GrowingCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndRates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs

/-!
# Discs between the ends of a cobordism

Only a compact part of a disc has covectors whose size is between two given positive numbers.  So
variations of the structure that vanish elsewhere decay along the disc.  A disc that does not meet
the part of the layer where the structure may vary is above it: elsewhere in the layer it would have
a constant distance from the origin of three-space, and the structure is the standard one there.

## Main results

* `KnotContact.IsDisc.le_norm_snd`: discs above a layer.
* `KnotContact.Compactness.IsEndDisc.isCompact_norm_snd`: the part of a disc in a layer is compact.
* `KnotContact.IsLocalFamily.exists_memLp`: variations decay along a disc.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (Cylinders IsEndDisc IsHomogeneous IsSetting Target exists_tendsto_or_cobounded
  relDist)
open Gluing (MarkedDisc endFilter endPoint endWeight)
open ScaledHalfPlane (area scale)

/-- A curve for the standard structure is constant if its points have a constant distance from the
origin of three-space. -/
theorem fderiv_eq_zero_of_standard {u : ℂ → Phase} {z : ℂ} {r : ℝ} (hu : ContDiffAt ℝ 2 u z)
    (h0 : (u z).2 ≠ 0) (hr : ∀ᶠ w in 𝓝 z, ‖(u w).1‖ = r)
    (h : ∀ᶠ w in 𝓝 z, fderiv ℝ u w 1 = (-(‖(u w).2‖⁻¹ • (fderiv ℝ u w Complex.I).2),
      ‖(u w).2‖ • (fderiv ℝ u w Complex.I).1)) : fderiv ℝ u z = 0 := by
  have h0' : ∀ᶠ w in 𝓝 z, (u w).2 ≠ 0 :=
    (continuous_snd.continuousAt.comp hu.continuousAt).eventually_ne h0
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w :=
    (hu.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  -- the derivatives are tangent to the spheres
  have h1 : ∀ᶠ w in 𝓝 z, ∀ v, ⟪(u w).1, (fderiv ℝ u w v).1⟫ = 0 := by
    filter_upwards [hr.eventually_nhds, hd] with w hw hdw v
    have h2 : HasFDerivAt (fun y => ‖(u y).1‖ ^ 2) _ w := hdw.hasFDerivAt.fst.norm_sq
    have h3 : (fun y => ‖(u y).1‖ ^ 2) =ᶠ[𝓝 w] fun _ => r ^ 2 := hw.mono fun y hy => by
      simp only [hy]
    have h4 := congrArg (fun A => A v)
      (h2.unique ((hasFDerivAt_const (r ^ 2) w).congr_of_eventuallyEq h3))
    simpa using h4
  have h2 : ∀ᶠ w in 𝓝 z, ⟪(u w).1, (fderiv ℝ u w 1).2⟫ = 0 ∧
      ⟪(u w).1, (fderiv ℝ u w Complex.I).2⟫ = 0 := by
    filter_upwards [h1, h, h0'] with w hw h3 h4
    refine ⟨by rw [h3, real_inner_smul_right, hw, mul_zero], ?_⟩
    have h5 := hw 1
    rw [h3, inner_neg_right, real_inner_smul_right, neg_eq_zero] at h5
    exact (mul_eq_zero.1 h5).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h4))
  have hd2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have key (v w : ℂ) (hv : ∀ᶠ y in 𝓝 z, ⟪(u y).1, (fderiv ℝ u y v).2⟫ = 0) :
      ⟪(fderiv ℝ u z w).1, (fderiv ℝ u z v).2⟫ + ⟪(u z).1, (fderiv ℝ (fderiv ℝ u) z w v).2⟫ =
        0 := by
    have h3 := hd.self_of_nhds.hasFDerivAt.fst.inner ℝ
      (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).snd
    have h4 := congrArg (fun A => A w)
      (h3.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hv))
    simpa [add_comm] using h4
  have h3 := key Complex.I 1 (h2.mono fun y hy => hy.2)
  have h4 := key 1 Complex.I (h2.mono fun y hy => hy.1)
  have h5 : fderiv ℝ (fderiv ℝ u) z 1 Complex.I = fderiv ℝ (fderiv ℝ u) z Complex.I 1 :=
    (hu.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have hp : 0 < ‖(u z).2‖ := norm_pos_iff.2 h0
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h.self_of_nhds
  simp only at e1 e2
  have e3 : (fderiv ℝ u z Complex.I).2 = -(‖(u z).2‖ • (fderiv ℝ u z 1).1) := by
    rw [e1, smul_neg, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, neg_neg]
  have h6 : ‖(u z).2‖ * (‖(fderiv ℝ u z 1).1‖ ^ 2 + ‖(fderiv ℝ u z Complex.I).1‖ ^ 2) = 0 := by
    rw [e3, h5, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    rw [e2, real_inner_smul_right, real_inner_self_eq_norm_sq] at h4
    linarith
  have h7 := (mul_eq_zero.1 h6).resolve_left hp.ne'
  have h8 : (fderiv ℝ u z 1).1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h7).1)
  have h9 : (fderiv ℝ u z Complex.I).1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h7).2)
  have h10 : fderiv ℝ u z 1 = 0 := Prod.ext h8 (by rw [e2, h9, smul_zero]; rfl)
  have h11 : fderiv ℝ u z Complex.I = 0 := Prod.ext h9 (by rw [e3, h8, smul_zero, neg_zero]; rfl)
  ext v : 1
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
  rw [hv, map_add, map_smul, map_smul, h10, h11]
  simp

/-- **Discs above a layer.**  A disc that does not meet the layer and is above it somewhere is above
it everywhere. -/
theorem IsDisc.le_norm_snd {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ}
    {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase} (hu : IsDisc L J x u top ends) {R a b : ℝ}
    (hab : a < b) (hstd : ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hR : ∀ z : ℂ, 0 < z.im → ‖(u z).1‖ ≤ R)
    (hO : ∀ z : ℂ, 0 < z.im → u z ∉ {x : Phase | a < ‖x.2‖ ∧ ‖x.2‖ < b ∧ ‖x.1‖ < R})
    (htop : ∃ z : ℂ, 0 < z.im ∧ b ≤ ‖(u z).2‖) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    b ≤ ‖(u z).2‖ := by
  set H : Set ℂ := {z | 0 < z.im} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHx : H ⊆ puncturedHalf x := fun y hy => ⟨le_of_lt hy, fun i e => by
    rw [e] at hy
    simp [hH] at hy⟩
  have hup {y : ℂ} (hy : y ∈ H) : upperHalf ∈ 𝓝 y :=
    mem_of_superset (hHo.mem_nhds hy) fun w hw => (hHx hw).1
  have hcd {y : ℂ} (hy : y ∈ H) : ContDiffAt ℝ ∞ u y :=
    hu.contDiffOn.contDiffAt (mem_of_superset (hHo.mem_nhds hy) hHx)
  have hf {y : ℂ} (hy : y ∈ H) : ContinuousAt (fun z => ‖(u z).2‖) y :=
    (hcd hy).continuousAt.snd.norm
  -- in the layer the map is locally constant
  have hloc {y : ℂ} (hy : y ∈ H) (h1 : a < ‖(u y).2‖) (h2 : ‖(u y).2‖ < b) :
      ∀ᶠ w in 𝓝 y, ‖(u w).2‖ = ‖(u y).2‖ := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hHo.mem_nhds hy)
      ((hf hy).eventually (Ioo_mem_nhds h1 h2)))
    have h3 {w : ℂ} (hw : w ∈ ball y r) : ‖(u w).1‖ = R := by
      obtain ⟨h4, h5⟩ := hball hw
      exact (hR w h4).antisymm (not_lt.1 fun h6 => hO w h4 ⟨h5.1, h5.2, h6⟩)
    have h4 {w : ℂ} (hw : w ∈ ball y r) : fderiv ℝ u w = 0 := by
      refine fderiv_eq_zero_of_standard (r := R) ((hcd (hball hw).1).of_le (by norm_cast))
        (hu.fibre_ne_zero w (hHx (hball hw).1)) ?_ ?_
      · exact mem_of_superset (isOpen_ball.mem_nhds hw) fun w' hw' => h3 hw'
      · refine mem_of_superset (isOpen_ball.mem_nhds hw) fun w' hw' => ?_
        have h5 := hu.holomorphic w' (hHx (hball hw').1)
        rw [hstd _ (hu.fibre_ne_zero w' (hHx (hball hw').1)) (h3 hw').ge,
          fderivWithin_of_mem_nhds (hup (hball hw').1)] at h5
        exact (eq_neg_of_add_eq_zero_left h5).trans (Prod.ext rfl (neg_neg _))
    refine mem_of_superset (ball_mem_nhds y hr) fun w hw => ?_
    have h5 := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (convex_ball y r).isPreconnected
      (fun w hw => (hcd (hball hw).1).differentiableAt (by simp) |>.differentiableWithinAt)
      (fun w hw => h4 hw) hw (mem_ball_self hr)
    exact congrArg (fun y : Phase => ‖y.2‖) h5
  -- so the disc is above the layer on the open half plane
  have key : ∀ y ∈ H, b ≤ ‖(u y).2‖ := by
    by_contra! hcon
    obtain ⟨y, hy, hyb⟩ := hcon
    obtain ⟨γ, hγ, hγb⟩ := exists_between (max_lt hab hyb)
    obtain ⟨hγa, hγy⟩ := max_lt_iff.1 hγ
    obtain ⟨y', hy', hyb'⟩ := htop
    have h1 : IsOpen {w ∈ H | ‖(u w).2‖ ≤ γ} := isOpen_iff_mem_nhds.2 fun w ⟨hw, hwγ⟩ => by
      rcases hwγ.lt_or_eq with h | h
      · filter_upwards [hHo.mem_nhds hw, (hf hw).eventually_lt_const h] with w' h2 h3 using
          ⟨h2, h3.le⟩
      · filter_upwards [hHo.mem_nhds hw, hloc hw (h ▸ hγa) (h ▸ hγb)] with w' h2 h3 using
          ⟨h2, h3.le.trans h.le⟩
    have h2 : IsOpen {w ∈ H | γ < ‖(u w).2‖} := isOpen_iff_mem_nhds.2 fun w ⟨hw, hwγ⟩ => by
      filter_upwards [hHo.mem_nhds hw, (hf hw).eventually_const_lt hwγ] with w' h2 h3 using ⟨h2, h3⟩
    obtain ⟨w, -, h3, h4⟩ := (convex_halfSpace_im_gt 0).isPreconnected _ _ h1 h2
      (fun w hw => (le_or_gt ‖(u w).2‖ γ).imp (fun h => ⟨hw, h⟩) fun h => ⟨hw, h⟩)
      ⟨y, hy, hy, hγy.le⟩ ⟨y', hy', hy', hγb.trans_le hyb'⟩
    exact h3.2.not_gt h4.2
  have h1 : z ∈ closure H := by
    rw [hH, Complex.closure_setOfPred_lt_im]
    exact hz.1
  exact closure_minimal (image_subset_iff.2 key) isClosed_Ici
    (((hu.contDiffOn.continuousOn.snd.norm z hz).mono hHx).mem_closure_image h1)

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ} {c : ι}
  {e : Fin k → ι}

/-- The cylinders of a setting are homogeneous. -/
theorem Compactness.IsSetting.exists_isHomogeneous (h : IsSetting 𝒯 L R V) (i : ι) :
    ∃ κ : ℝ, 0 < κ * V.action i ∧ IsHomogeneous (V.map i) κ := by
  obtain ⟨κ, hκ, hmul⟩ := h.exists_exponent_pos i
  obtain ⟨T, -, hu, -⟩ := h.isBoundedCurve i
  exact ⟨κ, hκ, hu.contDiffOn, hu.mapsTo, hmul⟩

/-- The points of a disc whose covectors have a size between two positive numbers form a compact
set. -/
theorem Compactness.IsEndDisc.isCompact_norm_snd {T : Target} {b : Fin k → ℝ} {w : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) (h : IsSetting 𝒯 L R V) {a : ℝ} (ha : 0 < a) (a' : ℝ) :
    IsCompact {z | z ∈ puncturedHalf b ∧ ‖(w z).2‖ ∈ Icc a a'} := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun l hl => ?_
  have hK : ∀ᶠ z in (l : Filter ℂ), z ∈ puncturedHalf b ∧ ‖(w z).2‖ ∈ Icc a a' :=
    le_principal_iff.1 hl
  have hup : ∀ᶠ z in (l : Filter ℂ), z ∈ upperHalf := hK.mono fun z hz => hz.1.1
  -- at the ends the covectors are small or large
  have hend {e : Option ℝ} {i : ι} {s : ℝ} (hs : 0 < s) (hl : (l : Filter ℂ) ≤ endFilter e)
      (ht : Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - endPoint e)))) (endFilter e)
        (𝓝 0)) : False := by
    obtain ⟨κ, hκ, hV⟩ := h.exists_isHomogeneous i
    rcases Gluing.tendsto_norm_snd hV (left_ne_zero_of_mul hκ.ne') hs ht with h1 | h1
    · obtain ⟨z, h2, h3⟩ := ((h1.mono_left hl).eventually_lt_const ha |>.and hK).exists
      exact h2.not_ge h3.2.1
    · obtain ⟨z, h2, h3⟩ := ((h1.mono_left hl).eventually_gt_atTop a' |>.and hK).exists
      exact h2.not_ge h3.2.2
  obtain ⟨z₀, hz₀⟩ | hcob := exists_tendsto_or_cobounded l id
  · by_cases hb : ∃ i, z₀ = b i
    · obtain ⟨i, rfl⟩ := hb
      obtain ⟨s, hs, ht⟩ := hw.exists_end i
      refine (hend (e := some (b i)) hs (le_inf hz₀ (le_principal_iff.2 ?_)) ht).elim
      exact hK.mono fun z hz => ⟨hz.1.1, hz.1.2 i⟩
    push Not at hb
    have h1 : z₀ ∈ puncturedHalf b := ⟨isClosed_upperHalf.mem_of_tendsto hz₀ hup, hb⟩
    have h2 : (l : Filter ℂ) ≤ 𝓝[puncturedHalf b] z₀ :=
      le_inf hz₀ (le_principal_iff.2 (hK.mono fun z hz => hz.1))
    exact ⟨z₀, ⟨h1, isClosed_Icc.mem_of_tendsto ((hw.continuousOn.1.snd.norm z₀ h1).mono_left h2)
      (hK.mono fun z hz => hz.2)⟩, hz₀⟩
  · obtain ⟨s, hs, ht⟩ := hw.exists_top
    exact (hend (e := none) hs (le_inf hcob (le_principal_iff.2 hup))
      (by simpa [endPoint, endFilter] using ht)).elim

/-- Functions on a compact set without marks are bounded by one of the weighted space. -/
theorem Gluing.exists_memLp_of_isCompact {X : Finset ℂ} (hX : ScaledHalfPlane.IsMarking X)
    {K : Set ℂ} (hK : IsCompact K) (hKX : Disjoint K (X : Set ℂ)) (δ δ' M : ℝ) :
    ∃ g : ℂ → ℝ, MemLp g 4 (area X (endWeight X δ δ')) ∧ (∀ z ∉ K, 0 ≤ g z) ∧ ∀ z ∈ K, M ≤ g z := by
  obtain ⟨r, hr, hd⟩ := hKX.exists_cthickenings hK X.finite_toSet.isClosed
  obtain ⟨φ, h1, h0, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_cthickening
    (hd.mono_left (self_subset_cthickening K))
  have key {l : Filter ℂ} (hl : ∀ᶠ z in l, φ z = 0) (f : ℂ → ℝ) : (fun z => |M| * φ z) =O[l] f :=
    .of_bound 1 (hl.mono fun z hz => by simp [hz])
  refine ⟨fun z => |M| * φ z, Gluing.memLp_endWeight hX (by fun_prop)
    (fun a ha => ⟨δ + 1, by linarith, key ?_ _⟩) ⟨2 * δ' - δ + 1, by linarith, key ?_ _⟩,
    fun z _ => mul_nonneg (abs_nonneg M) (h01 z).1, fun z hz => ?_⟩
  · exact nhdsWithin_le_nhds (mem_of_superset
      (mem_nhdsSet_iff_forall.1 (cthickening_mem_nhdsSet _ hr) _ ha) h0)
  · have h2 := hasCompactSupport_iff_eventuallyEq.1 hc
    rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact] at h2
    exact h2.filter_mono inf_le_left
  · exact (le_abs_self M).trans_eq (by simp [h1 hz])

/-- The domain of a marked disc. -/
theorem Gluing.MarkedDisc.sdiff_marks {n : ℕ} (D : MarkedDisc k n) :
    upperHalf \ D.marks = puncturedHalf D.point := by
  ext z
  refine and_congr_right fun hz : 0 ≤ z.im => ?_
  have hI : z ≠ -Complex.I := fun h => by
    rw [h] at hz
    norm_num at hz
  simp [marks, hI, eq_comm]

/-- **Variations between the ends decay along a disc**, because only a compact part of the disc is
there. -/
theorem IsLocalFamily.exists_memLp {J W : Phase → Phase →L[ℝ] Phase} {O : Set Phase}
    {μ : ℕ → Phase → Phase →L[ℝ] Phase} (hμ : IsLocalFamily J W O μ) {a b : ℝ} (ha : 0 < a)
    (hO : ∀ x ∈ O, ‖x.2‖ ∈ Icc a b) (h : IsSetting 𝒯 L R V) {E : MarkedDisc k 0}
    (hE : E.target ∈ 𝒯) (hd : IsEndDisc E.target L R V E.point c e E.map) (δ : ℝ) :
    ∃ g : ℂ → ℝ, MemLp g 4 (area E.marks (endWeight E.marks δ δ)) ∧
      ∀ i, ∀ z ∈ upperHalf \ E.marks, scale E.marks z *
        ‖(complexFrame E.target.acs (E.map z)).inverse (μ i (E.map z)
          (fderivWithin ℝ E.map upperHalf z 1 -
            J (E.map z) (fderivWithin ℝ E.map upperHalf z Complex.I)))‖ ≤ g z := by
  have hK := hd.isCompact_norm_snd h ha b
  set K := {z | z ∈ puncturedHalf E.point ∧ ‖(E.map z).2‖ ∈ Icc a b}
  have hX : ScaledHalfPlane.IsMarking E.marks := MarkedDisc.isMarking
  have hKX : K ⊆ upperHalf \ E.marks := fun z hz => E.sdiff_marks.ge hz.1
  obtain ⟨C, hu⟩ : ∃ C, IsBoundedMap L E.marks C E.map := hd.exists_isBoundedMap h hE
  obtain ⟨B, hB, hμB⟩ := hμ.exists_norm_rescale_le
  have hJ := hμ.isCylindrical.contDiffOn.continuousOn.comp hu.contDiffOn.continuousOn
    hu.fibre_ne_zero
  have hdu := ScaledHalfPlane.continuousOn_fderivWithin hu.contDiffOn
  have hP := (contDiffOn_inverse_frame (h.isFamily.contDiffOn_acs _ hE) hu.contDiffOn
    hu.fibre_ne_zero fun z hz => isInvertible_complexFrame h.isFamily hE
      (hu.fibre_ne_zero z hz)).continuousOn
  have hF : ContinuousOn (fun z => scale E.marks z *
      (‖(complexFrame E.target.acs (E.map z)).inverse‖ * ((1 + |b|) * (B * (1 + a⁻¹)) *
        ‖fderivWithin ℝ E.map upperHalf z 1 -
          J (E.map z) (fderivWithin ℝ E.map upperHalf z Complex.I)‖))) (upperHalf \ E.marks) :=
    (ScaledHalfPlane.continuousOn_scale hX).mul (hP.norm.mul
      (continuousOn_const.mul ((hdu.clm_apply continuousOn_const).sub
        (hJ.clm_apply (hdu.clm_apply continuousOn_const))).norm))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono hKX)
  obtain ⟨g, hg, hg0, hgM⟩ := Gluing.exists_memLp_of_isCompact hX hK
    (disjoint_left.2 fun z hz => (hKX hz).2) δ δ M
  refine ⟨g, hg, fun i z hz => ?_⟩
  by_cases hzK : z ∈ K
  · refine le_trans ?_ ((le_abs_self _).trans ((hM z hzK).trans (hgM z hzK)))
    obtain ⟨h1, h2⟩ := hzK.2
    have hc := ha.trans_le h1
    have h3 : ‖(scaleFibre ‖(E.map z).2‖⁻¹ (E.map z)).2‖ = 1 := by
      simp [scaleFibre, norm_smul, hc.ne']
    have h4 := (hμB _ hc (scaleFibre ‖(E.map z).2‖⁻¹ (E.map z)) (by norm_num [h3])
      (by norm_num [h3])).2 i
    have h5 : ‖μ i (E.map z)‖ ≤ (1 + |b|) * (B * (1 + a⁻¹)) := by
      rw [eq_rescale (μ i) hc.ne' (E.map z)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul h4 ?_ (norm_nonneg _) hB))
        (norm_nonneg _) (by positivity))
      · refine (Gluing.norm_fibreScaling_le _).trans ?_
        rw [abs_norm]
        gcongr
        exact h2.trans (le_abs_self b)
      · refine (Gluing.norm_fibreScaling_le _).trans ?_
        rw [abs_inv, abs_norm]
        gcongr
    refine mul_le_mul_of_nonneg_left ?_ (ScaledHalfPlane.scale_pos hX.1 hz.2).le
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)))
      (norm_nonneg _))
  · have h1 : E.map z ∉ O := fun h2 => hzK ⟨E.sdiff_marks.le hz, hO _ h2⟩
    rw [(hμ.eventually_eq_zero i _ h1 (hu.fibre_ne_zero z hz)).self_of_nhds, zero_apply, map_zero,
      norm_zero, mul_zero]
    exact hg0 z hzK

end KnotContact

end
