/-
Bifold bundles are isomorphic near each point.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SignActions

/-!
# Local isomorphisms of bifold bundles

The stabiliser of a point of a bifold acts on the fibres of all bifold bundles in the same way.  The
mean over the stabiliser of an isomorphism of the fibres is near the point an isomorphism of the
bundles.

## Main definitions

* `FurtherProofs.Orbifold.Official.IsSignCocycle`: rotations which lift sign changes.
* `FurtherProofs.Orbifold.Official.zeroAxes`: the axes of the stabiliser of a point.

## Main results

* `FurtherProofs.Orbifold.Official.IsSignCocycle.exists_eq`: isomorphisms of such lifts.
* `FurtherProofs.Orbifold.Official.isSignCocycle`: the lifts to a bifold bundle.
* `FurtherProofs.Orbifold.Official.exists_isIsoOver_image`: isomorphisms which are given in one
  chart.
* `FurtherProofs.Orbifold.Official.exists_isIsoOver_apply_eq`: isomorphisms with a given value.
* `FurtherProofs.Orbifold.Official.exists_isIsoOver_near`: isomorphisms near a point.
* `FurtherProofs.Orbifold.Official.exists_isBundleMap_near`: isomorphisms of the bundles of
  quaternion algebras.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ}

private theorem signAct_mul (s t : Fin n → ℤˣ) (x : Coord n) :
    signAct (s * t) x = signAct s (signAct t x) := by
  ext k
  simp [signAct, mul_assoc]

/-- A rotation of square one near the identity is the identity. -/
private theorem eq_one_of_norm_lt {h : End3} (h2 : h * h = 1) (h1 : ‖h - 1‖ < 2) : h = 1 := by
  have h3 : (h - 1) * (h - 1) = (-2 : ℝ) • (h - 1) := by
    rw [mul_sub, sub_mul, h2]
    simp only [one_mul, mul_one]
    module
  have h4 := norm_mul_le (h - 1) (h - 1)
  rw [h3, norm_smul] at h4
  norm_num at h4
  by_contra h0
  have h5 : 0 < ‖h - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  nlinarith

/-- The rotations `h s x` depend smoothly on `x` and lift the even sign changes `s` of the axes in
`J` to a bundle. -/
structure IsSignCocycle (J : Finset (Fin n)) (D : Set (Coord n))
    (h : (Fin n → ℤˣ) → Coord n → End3) : Prop where
  contDiffOn {s : Fin n → ℤˣ} : s ∈ signGroup J → ContDiffOn ℝ ∞ (h s) D
  isRotation {s : Fin n → ℤˣ} {x : Coord n} : s ∈ signGroup J → x ∈ D → IsRotation (h s x)
  map_mul {s t : Fin n → ℤˣ} {x : Coord n} : s ∈ signGroup J → t ∈ signGroup J → x ∈ D →
    h (s * t) x = h s (signAct t x) * h t x

namespace IsSignCocycle

variable {J : Finset (Fin n)} {D : Set (Coord n)} {h k : (Fin n → ℤˣ) → Coord n → End3}
  {x : Coord n}

/-- The lifts of the sign changes of fewer axes. -/
theorem mono (hh : IsSignCocycle J D h) {J' : Finset (Fin n)} (hJ : J' ⊆ J) :
    IsSignCocycle J' D h :=
  have hs {s : Fin n → ℤˣ} (hs : s ∈ signGroup J') : s ∈ signGroup J :=
    ⟨fun k hk => hs.1 k fun h => hk (hJ h), hs.2⟩
  ⟨fun h => hh.contDiffOn (hs h), fun h => hh.isRotation (hs h),
    fun h h' => hh.map_mul (hs h) (hs h')⟩

/-- The identity of the axes lifts to the identity. -/
theorem map_one (hh : IsSignCocycle J D h) (hx : x ∈ D) : h 1 x = 1 := by
  have h1 : (1 : Fin n → ℤˣ) ∈ signGroup J := (signs J).one_mem
  have h2 := hh.map_mul h1 h1 hx
  rw [mul_one, show signAct 1 x = x from PiLp.ext fun k => by simp [signAct]] at h2
  exact rotation_left_cancel (hh.isRotation h1 hx) (h2.symm.trans (mul_one _).symm)

/-- **The mean over the sign changes.**  A rotation which commutes with the sign changes at `x` is
the value of rotations near `x` which commute with them. -/
theorem exists_eq (hD : IsOpen D) (hh : IsSignCocycle J D h) (hk : IsSignCocycle J D k)
    (hx : x ∈ D) {u : End3} (hu : IsRotation u) (huk : ∀ s ∈ signGroup J, u * h s x = k s x * u) :
    ∃ V θ, IsOpen V ∧ x ∈ V ∧ V ⊆ D ∧ ContDiffOn ℝ ∞ θ V ∧ (∀ y ∈ V, IsRotation (θ y)) ∧
      θ x = u ∧ ∀ s ∈ signGroup J, ∀ y ∈ V, θ (signAct s y) * h s y = k s y * θ y := by
  classical
  obtain ⟨N, r, ε, hN, hε, hεN, hr, hrN, hru, hrm⟩ := exists_rotationRetraction
  let m (y : Coord n) : End3 := (Fintype.card (signs J) : ℝ)⁻¹ •
    ∑ s : signs J, star (k s y) * u * h s y
  have hm : ContDiffOn ℝ ∞ m D := by
    have h1 (s : signs J) : ContDiffOn ℝ ∞ (fun y => star (k s y) * u * h s y) D :=
      ((contDiff_star.comp_contDiffOn (hk.contDiffOn s.2)).clm_comp contDiffOn_const).clm_comp
        (hh.contDiffOn s.2)
    exact (ContDiffOn.sum fun s _ => h1 s).const_smul _
  have hmx : m x = u := by
    have h1 (s : signs J) : star (k s x) * u * h s x = u := by
      rw [mul_assoc, huk s s.2, ← mul_assoc, (hk.isRotation s.2 hx).1, one_mul]
    simp only [m, h1, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by simp)]
  refine ⟨D ∩ m ⁻¹' N, r ∘ m, hm.continuousOn.isOpen_inter_preimage hD hN,
    ⟨hx, hεN u hu (hmx.symm ▸ Metric.mem_ball_self hε)⟩, inter_subset_left,
    hr.comp (hm.mono inter_subset_left) fun y hy => hy.2, fun y hy => hrN _ hy.2,
    (congrArg r hmx).trans (hru u hu), fun t ht y ⟨hy, hyN⟩ => ?_⟩
  have h1 (s : signs J) : star (k s (signAct t y)) * u * h s (signAct t y) =
      k t y * (star (k (s * t) y) * u * h (s * t) y) * star (h t y) := by
    have h2 := mul_star_of_isRotation (hh.isRotation ht hy)
    have h3 := mul_star_of_isRotation (hk.isRotation ht hy)
    rw [hh.map_mul s.2 ht hy, hk.map_mul s.2 ht hy, star_mul]
    simp only [mul_assoc, h2, mul_one]
    rw [← mul_assoc (k t y), h3, one_mul]
  have h2 (F : (Fin n → ℤˣ) → End3) : ∑ s : signs J, F (s * t) = ∑ s : signs J, F s :=
    Equiv.sum_comp (Equiv.mulRight (⟨t, ht⟩ : signs J)) fun s => F s
  have h3 : m (signAct t y) = k t y * m y * star (h t y) := by
    simp only [m, h1]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h2 fun s => star (k s y) * u * h s y, mul_smul_end3,
      smul_mul_end3]
  obtain ⟨h4, h5, -⟩ := hrm _ (hk.isRotation ht hy) _ hyN
  obtain ⟨-, -, -, h6⟩ := hrm _ (isRotation_star (hh.isRotation ht hy)) _ h4
  rw [Function.comp_apply, Function.comp_apply, h3, h6, h5, mul_assoc, (hh.isRotation ht hy).1,
    mul_one]

end IsSignCocycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {i : A.Index}
  {x : Coord n}

/-- The changes of frames along the sign changes of a chart. -/
theorem exists_signFrames (P : BifoldBundle A) (i : A.Index) :
    ∃ h : (Fin n → ℤˣ) → Coord n → End3, ∀ s ∈ signGroup (A.axes i),
      IsFrameChange P i i (A.domain i) (signAct s) (h s) := by
  choose! h H using fun s (hs : s ∈ signGroup (A.axes i)) =>
    exists_isFrameChange P (isLift_signAct i hs)
  exact ⟨h, H⟩

section SignFrames

variable {h : (Fin n → ℤˣ) → Coord n → End3}
  (hP : ∀ s ∈ signGroup (A.axes i), IsFrameChange P i i (A.domain i) (signAct s) (h s))
include hP

/-- The changes of frames lift the sign changes of a chart to the bundle. -/
theorem isSignCocycle : IsSignCocycle (A.axes i) (A.domain i) h where
  contDiffOn hs := (hP _ hs).contDiffOn
  isRotation hs := (hP _ hs).isRotation
  map_mul {s t _} hs ht hx :=
    (hP _ ((signs (A.axes i)).mul_mem hs ht)).eq_of_eventuallyEq ((hP t ht).trans (hP s hs)) hx
      ⟨hx, A.stable_domain i t ht hx⟩ (.of_forall fun y => signAct_mul s t y)

/-- A change of two signs acts nontrivially on the fibres over the points which it keeps. -/
private theorem signFrames_ne_one (hx : x ∈ A.domain i) {j k : Fin n} (hj : j ∈ A.axes i)
    (hk : k ∈ A.axes i) (hjx : x j = 0) (hkx : x k = 0) (hjk : j ≠ k) : h (twoSigns j k) x ≠ 1 := by
  intro h1
  have hs := twoSigns_mem hj hk
  have hc := (hP _ hs).contDiffOn.continuousOn
  -- points near the given one whose other coordinates are not zero
  let c (ε : ℝ) : Coord n := x + ε • WithLp.toLp 2 fun l => if x l = 0 ∧ l ≠ j ∧ l ≠ k then 1 else 0
  have hc0 : Tendsto c (𝓝[≠] 0) (𝓝 x) := by
    have h2 : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
    simpa [c] using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun y => ‖h (twoSigns j k) y - 1‖) (𝓝 x) (𝓝 0) := by
    have h3 : Tendsto (fun y => ‖h (twoSigns j k) y - 1‖) (𝓝 x) (𝓝 ‖h (twoSigns j k) x - 1‖) :=
      ((hc.continuousAt ((A.isOpen_domain i).mem_nhds hx)).sub_const 1).norm
    simpa [h1] using h3
  obtain ⟨ε, hε, hεd, hε0⟩ := ((hc0.eventually (h2.eventually_lt_const two_pos)).and
    ((hc0.eventually ((A.isOpen_domain i).mem_nhds hx)).and self_mem_nhdsWithin)).exists
  have h3 (l : Fin n) : c ε l = if x l = 0 ∧ l ≠ j ∧ l ≠ k then ε else x l := by
    simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h <;> simp [h]
  obtain ⟨-, h4, h5⟩ := stabiliserRotation_spec hs hεd (by
    ext l
    by_cases hl : l = j ∨ l = k
    · have h4 : c ε l = 0 := by rcases hl with rfl | rfl <;> simp [h3, hjx, hkx]
      simp [signAct, h4]
    · push Not at hl
      simp [signAct, twoSigns, Pi.mulSingle_eq_of_ne hl.1, Pi.mulSingle_eq_of_ne hl.2]) hc
    fun r hr => (hP _ hs).apply_eq hr.1 hr.2
  refine h5 ?_ (fun s hs hsc => ?_) (eq_one_of_norm_lt h4 hε)
  · intro h
    have h6 := congrFun h j
    simp [twoSigns, Pi.mulSingle_eq_of_ne hjk] at h6
  · have h6 (l : Fin n) (hl : l ≠ j ∧ l ≠ k) : s l = 1 := by
      have h6 : c ε l ≠ 0 := by
        rw [h3]
        split_ifs with h
        exacts [hε0, fun h0 => h ⟨h0, hl⟩]
      refine (Int.units_eq_one_or (s l)).resolve_right fun h => h6 ?_
      have h7 := congrArg (fun y : Coord n => y l) hsc
      simp only [signAct, h] at h7
      exact self_eq_neg.1 (by simpa using h7.symm)
    have h7 : s = Pi.mulSingle j (s j) * Pi.mulSingle k (s k) := by
      funext l
      by_cases hl : l = j ∨ l = k
      · rcases hl with rfl | rfl <;> simp [hjk, hjk.symm]
      · push Not at hl
        simp [h6 l hl, hl]
    have h8 : s j * s k = 1 := (Fintype.prod_eq_mul j k hjk h6).symm.trans hs.2
    rcases Int.units_eq_one_or (s j) with h9 | h9
    · rw [h9, one_mul] at h8
      rw [h7, h9, h8]
      simp
    · rw [h9, neg_one_mul, neg_eq_iff_eq_neg] at h8
      rw [h7, h9, h8]
      exact .inr rfl

/-- The axes along which the coordinates of a point are zero: their even sign changes are its
stabiliser. -/
def zeroAxes (A : BifoldAtlas n I M S) (i : A.Index) (x : Coord n) : Finset (Fin n) :=
  (A.axes i).filter (x · = 0)

omit h hP in
/-- The stabiliser of a point. -/
theorem mem_signGroup_zeroAxes {s : Fin n → ℤˣ} :
    s ∈ signGroup (zeroAxes A i x) ↔ s ∈ signGroup (A.axes i) ∧ signAct s x = x := by
  refine ⟨fun hs => ⟨⟨fun k hk => hs.1 k fun h => hk (Finset.mem_filter.1 h).1, hs.2⟩, ?_⟩,
    fun ⟨hs, hsx⟩ => ⟨fun k hk => ?_, hs.2⟩⟩
  · ext k
    by_cases hk : x k = 0
    · simp [signAct, hk]
    · simp [signAct, hs.1 k fun h => hk (Finset.mem_filter.1 h).2]
  · refine (Int.units_eq_one_or (s k)).resolve_right fun h1 => hk ?_
    have h2 := congrArg (fun y : Coord n => y k) hsx
    simp only [signAct, h1] at h2
    refine Finset.mem_filter.2 ⟨by_contra fun h3 => ?_, self_eq_neg.1 (by simpa using h2.symm)⟩
    simp [hs.1 k h3] at h1

/-- The stabiliser of a point acts on the fibre. -/
theorem isSignAction (hx : x ∈ A.domain i) :
    IsSignAction (zeroAxes A i x) fun s => h s x where
  isRotation hs := (hP _ (mem_signGroup_zeroAxes.1 hs).1).isRotation hx
  map_mul hs ht := by
    obtain ⟨ht, htx⟩ := mem_signGroup_zeroAxes.1 ht
    simpa only [htx] using (isSignCocycle hP).map_mul (mem_signGroup_zeroAxes.1 hs).1 ht hx
  ne_one hj hk := signFrames_ne_one hP hx (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hk).1
    (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hk).2

end SignFrames

/-- **Isomorphisms in one chart** which commute with the changes of frames in it are isomorphisms
over its image. -/
theorem exists_isIsoOver_image {V : Set (Coord n)} (hV : IsOpen V) (hVi : V ⊆ A.domain i)
    {θ : Coord n → End3} (hθ : ContDiffOn ℝ ∞ θ V) (hr : ∀ y ∈ V, IsRotation (θ y))
    (he : ∀ y ∈ V, ∀ z ∈ V, IsFree (A.axes i) y → A.chart i y = A.chart i z →
      Q.transition i i y z * θ y = θ z * P.transition i i y z) :
    ∃ τ, IsIsoOver P Q (A.chart i '' V) τ ∧ EqOn (τ i) θ V := by
  choose! c hcV hc using fun (p : M) (hp : p ∈ A.chart i '' V) => hp
  have hreg {j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint j x) (hy : y ∈ V)
      (h : A.chart i y = A.chart j x) : A.IsRegularPoint i y :=
    ⟨hVi hy, by_contra fun hf => (A.chart_mem_iff j x hx.1).1
      (h ▸ (A.chart_mem_iff i y (hVi hy)).2 hf) hx.2⟩
  let f : FrameZeroForm A := fun j x => Q.transition i j (c (A.chart j x)) x *
    θ (c (A.chart j x)) * P.transition j i x (c (A.chart j x))
  -- the rotations do not depend on the points in the chart
  have hf {j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint j x) (hy : y ∈ V)
      (h : A.chart i y = A.chart j x) :
      f j x = Q.transition i j y x * θ y * P.transition j i x y := by
    have hp : A.chart j x ∈ A.chart i '' V := ⟨y, hy, h⟩
    have h1 := hreg hx hy h
    have h2 := hreg hx (hcV _ hp) (hc _ hp)
    have h3 := h.trans (hc _ hp).symm
    dsimp only [f]
    rw [← P.transition_comp j i i x y _ hx h1 h2 h.symm h3,
      ← Q.transition_comp i i j y _ x h1 h2 hx h3 (hc _ hp), ← mul_assoc, mul_assoc _ (θ _),
      ← he y hy _ (hcV _ hp) h1.2 h3, ← mul_assoc]
  refine (exists_isIsoOver_of_isFree (P := P) (Q := Q) (A.isOpen_image i V hV hVi) (θ := f)
    (fun j x hx hxO => ?_) (fun {j x} hx hxO => ?_) fun {j l x y} hx hy e hxO => ?_).imp
      fun τ h => ⟨h.1, eqOn_of_isFree (T := A.axes i) hV ((h.1.contDiffOn i).continuousOn.mono
        fun y hy => ⟨hVi hy, y, hy, rfl⟩) hθ.continuousOn fun y hy hy' => ?_⟩
  · obtain ⟨y, hy, h⟩ := hxO
    obtain ⟨U, ψ, hU, hxU, hUd, rfl, hψ⟩ := A.exists_lift j i x hx y (hVi hy) h.symm
    obtain ⟨k, K⟩ := exists_isFrameChange P ⟨hU, hUd, hψ⟩
    obtain ⟨l, L⟩ := exists_isFrameChange Q ⟨hU, hUd, hψ⟩
    have hUx := hU.mem_nhds hxU
    refine ⟨fun r => star (l r) * θ (ψ r) * k r, ?_, ?_⟩
    · exact (((contDiff_star.contDiffAt.comp x (L.contDiffOn.contDiffAt hUx)).clm_comp
        ((hθ.contDiffAt (hV.mem_nhds hy)).comp x (K.contDiffAt hxU)))).clm_comp
          (K.contDiffOn.contDiffAt hUx)
    · filter_upwards [hUx, (K.contDiffAt hxU).continuousAt (hV.mem_nhds hy)] with r hr hrV hrf
      have hj : A.IsRegularPoint j r := ⟨hUd hr, hrf⟩
      have hi := hreg hj hrV (hψ.2.2 r hr)
      have h1 := Q.transition_comp j i j r _ r hj hi hj (hψ.2.2 r hr).symm (hψ.2.2 r hr)
      have h2 := mul_star_of_isRotation (L.isRotation hr)
      rw [Q.transition_self j r hj, ← L.apply_eq hr hrf] at h1
      rw [hf hj hrV (hψ.2.2 r hr), K.apply_eq hr hrf, ← mul_one (Q.transition i j _ r), ← h2,
        ← mul_assoc, h1, one_mul]
  · have h1 := hreg hx (hcV _ hxO) (hc _ hxO)
    exact isRotation_mul (isRotation_mul (Q.isRotation i j _ x h1 hx (hc _ hxO)) (hr _ (hcV _ hxO)))
      (P.isRotation j i x _ hx h1 (hc _ hxO).symm)
  · have h1 := hreg hx (hcV _ hxO) (hc _ hxO)
    dsimp only [f]
    rw [← e, ← Q.transition_comp i j l _ x y h1 hx hy (hc _ hxO) e,
      ← P.transition_comp j l i x y _ hx hy h1 e (e.symm.trans (hc _ hxO).symm)]
    simp only [mul_assoc]
  · have h1 : A.IsRegularPoint i y := ⟨hVi hy, hy'⟩
    rw [h.2 h1 ⟨y, hy, rfl⟩, hf h1 hy rfl, P.transition_self i y h1, Q.transition_self i y h1,
      one_mul, mul_one]

/-- **An isomorphism of the fibres** over a point which commutes with the stabiliser of the point
is the value of an isomorphism of the bundles near this point. -/
theorem exists_isIsoOver_apply_eq {h k : (Fin n → ℤˣ) → Coord n → End3}
    (hP : ∀ s ∈ signGroup (A.axes i), IsFrameChange P i i (A.domain i) (signAct s) (h s))
    (hQ : ∀ s ∈ signGroup (A.axes i), IsFrameChange Q i i (A.domain i) (signAct s) (k s))
    (hx : x ∈ A.domain i) {u : End3} (hu : IsRotation u)
    (huk : ∀ s ∈ signGroup (A.axes i), s ≠ 1 → signAct s x = x → u * h s x = k s x * u) :
    ∃ O τ, IsOpen O ∧ A.chart i x ∈ O ∧ IsIsoOver P Q O τ ∧ τ i x = u := by
  have hJ {s : Fin n → ℤˣ} (hs : s ∈ signGroup (zeroAxes A i x)) := mem_signGroup_zeroAxes.1 hs
  have hP' := (isSignCocycle hP).mono (Finset.filter_subset (x · = 0) _)
  have hQ' := (isSignCocycle hQ).mono (Finset.filter_subset (x · = 0) _)
  obtain ⟨V, θ, hV, hxV, hVi, hθ, hr, rfl, he⟩ :=
    hP'.exists_eq (A.isOpen_domain i) hQ' hx hu fun s hs => by
      by_cases h1 : s = 1
      · rw [h1, hP'.map_one hx, hQ'.map_one hx, one_mul, mul_one]
      · exact huk s (hJ hs).1 h1 (hJ hs).2
  obtain ⟨W, hW, hWs⟩ := exists_nhds_signAct x
  obtain ⟨W', hW', hWo, hxW⟩ := mem_nhds_iff.1 hW
  have hVW := hV.inter hWo
  refine (exists_isIsoOver_image hVW (fun y hy => hVi hy.1) (hθ.mono inter_subset_left)
    (fun y hy => hr y hy.1) fun y hy z hz hf e => ?_).elim fun τ hτ =>
      ⟨_, τ, A.isOpen_image i _ hVW fun y hy => hVi hy.1, ⟨x, ⟨hxV, hxW⟩, rfl⟩, hτ.1,
        hτ.2 ⟨hxV, hxW⟩⟩
  obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y (hVi hy.1) z (hVi hz.1)).1 e
  rw [← (hP _ hs).apply_eq (hVi hy.1) hf, ← (hQ _ hs).apply_eq (hVi hy.1) hf]
  exact (he s (mem_signGroup_zeroAxes.2 ⟨hs, hWs s y (hW' hy.2) (hW' hz.2)⟩) y hy.1).symm

/-- **Bifold bundles are isomorphic near each point.** -/
theorem exists_isIsoOver_near (P Q : BifoldBundle A) (p : M) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ ∃ τ, IsIsoOver P Q O τ := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨h, hP⟩ := exists_signFrames P i
  obtain ⟨k, hQ⟩ := exists_signFrames Q i
  obtain ⟨u, hu, huk⟩ := (isSignAction hP hx).exists_mul_eq
    ((Finset.card_filter_le _ _).trans (A.card_axes i)) (isSignAction hQ hx)
  obtain ⟨O, τ, hO, hxO, hτ, -⟩ := exists_isIsoOver_apply_eq hP hQ hx hu fun s hs _ hsx =>
    huk s (mem_signGroup_zeroAxes.2 ⟨hs, hsx⟩)
  exact ⟨O, hO, hxO, τ, hτ⟩

/-- **The bundles of quaternion algebras** of two bifold bundles are isomorphic near each point. -/
theorem exists_isBundleMap_near [LindelofSpace M] [T2Space M] (g : BifoldMetric A)
    (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B B' : FrameOneForm A}
    (hB : P.IsConnection B) (hB' : Q.IsConnection B') (p : Bifold A) :
    ∃ (O : Set (Bifold A)) (hO : IsOpen O) (U : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (b : Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]), p ∈ O ∧
        (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g ho hA hB') (.ofSet O hO) U
          (fun _ => 1) b := by
  obtain ⟨O, hO, hp, τ, hτ⟩ := exists_isIsoOver_near P Q p
  have h1 (q : Bifold A) : (metricFrame g ho hA).cover.derivMatrix (metricFrame g ho hA).cover id
      (lift q) = 1 := InstantonKnot.MetricFrame.derivMatrix_eq_one (.refl _ _)
  refine (QuaternionBundle.exists_isBundleMap_of_derivMatrix (F := quaternionBundle g ho hA hB')
    (F' := quaternionBundle g ho hA hB) (j := .ofSet O hO) (U := turn τ) (B := fun _ => 1)
    (MetricFrame.isPositive_of_det_pos fun q hq => ?_)
    (fun _ => InstantonKnot.Official.quaternionTurn_mul _) fun q hq => ?_).elim fun b hb =>
      ⟨O, hO, turn τ, b, hp, hb⟩
  all_goals obtain ⟨s, hs, W, h⟩ := hτ.exists_isCoveredLift g ho hA hB hB' hO hq
  exacts [⟨_, h.toIsLift, by simp [h1]⟩, ⟨_, W, h, h1 q⟩]

end FurtherProofs.Orbifold.Official
