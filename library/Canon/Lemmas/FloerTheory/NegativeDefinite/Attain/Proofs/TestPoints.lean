/-
Test points of a twisted frame beside the crossings and beside the middle circle.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.Proofs.LongitudeStrands
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.StepSlope
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Crossing
import Canon.Lemmas.NegativeDefiniteFilling.Winding.Frame

/-!
# Test points

The meridian of a frame with coordinates twisted from those of `F` is the longitude of `F`.  Just
after each crossing of a lower circle with it an angle is marked, whose point is off thin bands of
the tunnels, a thin strip about the longitude and a thin vertical strip at `u = c`.  So in a thin
twist with a push the point is still on its circle and the sides of the circle there are off the
three other families and off the places of the spirals.  The middle circle has such a point at
`u = W₀`.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_testWitnesses`: the marks.
* `FloerTheory.NegativeDefinite.testPoint_spec`: the test points on the lower circles.
* `FloerTheory.NegativeDefinite.middlePoint_spec`: the test point on the middle circle.
* `FloerTheory.NegativeDefinite.testPoint_separates`: the marks separate the pushed crossings.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis

noncomputable section

namespace FloerAnalysis

/-- The passages of a mark `a + ε` from `a + 2π i` to `b + 2π j`, when `b` is at least `ε` after
`a` and less than a turn after it. -/
theorem crossCount_mark {a b ε : ℝ} (i j : ℤ) (hε : 0 < ε) (hε' : ε < 2 * π) (hb : a + ε ≤ b)
    (hb' : b < a + 2 * π) :
    crossCount (a + ε) (a + i * (2 * π)) (b + j * (2 * π)) = j - i + 1 := by
  have hπ := Real.two_pi_pos
  have h1 : ⌊(a + i * (2 * π) - (a + ε)) / (2 * π)⌋ = i - 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    rw [le_div_iff₀ hπ, div_lt_iff₀ hπ]
    constructor <;> linarith
  have h2 : ⌊(b + j * (2 * π) - (a + ε)) / (2 * π)⌋ = j := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
    constructor <;> linarith
  rw [crossCount, h1, h2]
  ring

/-- **Marks just after two angles tell them apart.**  From a translate of `a` by periods to a
translate of `b` one of the marks `a + ε`, `b + ε` is passed. -/
theorem crossCount_mark_ne_zero {a b ε : ℝ} (i j : ℤ) (hε : 0 < ε) (hb : a + ε ≤ b)
    (hb' : b + ε < a + 2 * π)
    (h : crossCount (a + ε) (a + i * (2 * π)) (b + j * (2 * π)) = 0) :
    crossCount (b + ε) (a + i * (2 * π)) (b + j * (2 * π)) ≠ 0 := by
  rw [crossCount_mark i j hε (by linarith) hb (by linarith)] at h
  have h' := crossCount_mark (a := b) (b := a + 2 * π) j (i - 1) hε (by linarith) hb'.le
    (by linarith)
  rw [show a + 2 * π + ((i - 1 : ℤ) : ℝ) * (2 * π) = a + i * (2 * π) by push_cast; ring,
    crossCount_swap] at h'
  omega

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Beside a point off a closed set a curve is off it. -/
theorem eventually_sidePoint_notMem_of_isClosed {c : Circle → S} {θ : ℝ} {K : Set S}
    (hK : IsClosed K) (h : c (Circle.exp θ) ∉ K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, sidePoint c θ r ∉ K ∧ sidePoint c θ (-r) ∉ K :=
  ((tendsto_sidePoint c θ).eventually (hK.isOpen_compl.mem_nhds h)).filter_mono nhdsWithin_le_nhds
    |>.and (nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually
      ((tendsto_sidePoint c θ).eventually (hK.isOpen_compl.mem_nhds h))))

namespace Surgery.TriangleFrame

variable [RiemannSurface S] {t : ℕ} (F : TriangleFrame S t)

omit [RiemannSurface S] in
/-- The vertical coordinate of the torus may be reduced to a period. -/
theorem torus_fract_snd (a b : ℝ) : F.torus (a, Int.fract b) = F.torus (a, b) :=
  F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-⌊b⌋, by rw [Int.fract]; push_cast; ring⟩

/-- The closed strips about the longitude inside the cross are closed. -/
theorem isClosed_image_strip {r : ℝ} (hr : r < F.radius) :
    IsClosed (F.torus '' {x | |x.2| ≤ r}) := by
  have e : F.torus '' {x | |x.2| ≤ r} = F.torus '' (Icc 0 1 ×ˢ Icc (-r) r) := by
    refine Subset.antisymm ?_ (image_mono fun x hx => abs_le.2 hx.2)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(Int.fract x.1, x.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, abs_le.1 hx⟩,
      F.torus_fract x.1 x.2⟩
  rw [e]
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun x hx =>
    (F.torus_isLocalDiffeomorphAt x (mem_cross.2 (Or.inr ⟨0, by
      simpa using (abs_le.2 hx.2).trans_lt hr⟩))).contMDiffAt.continuousAt.continuousWithinAt
    ).isClosed

/-- A point off the cores, off the longitude and off a vertical curve near the meridian is off
thin neighbourhoods of them. -/
theorem eventually_off {c : ℝ} (hc : |c| < F.radius) {p : S} (hp : p ∉ circleSet F.coreLongitude)
    (hv : ∀ v, p ≠ F.torus (c, v)) :
    ∀ᶠ W in 𝓝[>] (0 : ℝ), (∀ i u y, |y| ≤ W → p ≠ F.band i (u, y)) ∧
      (∀ x : ℝ × ℝ, |x.1 - c| ≤ W → p ≠ F.torus x) ∧
      ∀ x : ℝ × ℝ, |x.2| ≤ W → p ≠ F.torus x := by
  rw [circleSet_coreLongitude, mem_union, mem_iUnion, not_or, not_exists] at hp
  have h1 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, ∀ u ∈ Icc 0 (2 * π), F.band i (u, w) ≠ p := by
    refine eventually_all.2 fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    exact (ContinuousAt.comp (x := ((0 : ℝ), u)) (g := F.band i)
      (F.isBand i).contMDiff.continuous.continuousAt continuous_swap.continuousAt).eventually_ne
      fun h => hp.1 i ⟨u, h⟩
  have h2 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, F.torus (c + w, v) ≠ p := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
    exact (ContinuousAt.comp (x := ((0 : ℝ), v)) (g := F.torus)
      (f := fun z : ℝ × ℝ => (c + z.1, z.2))
      (F.torus_isLocalDiffeomorphAt _
        (mem_cross.2 (Or.inl ⟨0, by simpa using hc⟩))).contMDiffAt.continuousAt
      (by fun_prop)).eventually_ne (by simpa using (hv v).symm)
  have h3 : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, F.torus (u, w) ≠ p := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
    exact (ContinuousAt.comp (x := ((0 : ℝ), u)) (g := F.torus)
      (F.torus_isLocalDiffeomorphAt (u, 0) (F.longitude_mem_cross u)).contMDiffAt.continuousAt
      continuous_swap.continuousAt).eventually_ne fun h => hp.2 ⟨u, h⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  filter_upwards [Ioo_mem_nhdsGT hr] with W hW
  have key : ∀ w : ℝ, |w| ≤ W → (∀ i, ∀ u ∈ Icc 0 (2 * π), F.band i (u, w) ≠ p) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, F.torus (c + w, v) ≠ p) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, F.torus (u, w) ≠ p := fun w hw =>
    hball (y := w) (by rw [Real.dist_eq, sub_zero]; linarith [hW.2])
  refine ⟨fun i u y hy he => ?_, fun x hx he => ?_, fun x hx he => ?_⟩
  · refine (key y hy).1 i (toIcoMod Real.two_pi_pos 0 u)
      ⟨(toIcoMod_mem_Ico Real.two_pi_pos 0 u).1,
        by linarith [(toIcoMod_mem_Ico Real.two_pi_pos 0 u).2]⟩ ?_
    rw [he]
    conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 u, zsmul_eq_mul,
      (F.isBand i).periodic_int]
  · refine (key (x.1 - c) hx).2.1 (Int.fract x.2)
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ ?_
    rw [add_sub_cancel, F.torus_fract_snd]
    exact he.symm
  · refine (key x.2 hx).2.2 (Int.fract x.1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ ?_
    rw [F.torus_fract]
    exact he.symm

/-- The lower circles meet the cores with the longitude in finitely many points. -/
theorem finite_lower_inter_coreLongitude :
    (circleSet F.lower ∩ circleSet F.coreLongitude).Finite :=
  finite_curves_inter
    (Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint)
    F.isCurveFamily_coreLongitude F.crosses_lower_axes.2

/-- Just after a crossing with the cores or the longitude a lower circle is off them and off a
vertical curve near the meridian whose crossing with the longitude is off the lower circles. -/
theorem eventually_mark {c : ℝ} (hc : |c| < F.radius)
    (hc0 : F.torus (c, 0) ∉ circleSet F.lower) {k : Fin (t + 1)} {a : ℝ}
    (ha : F.lower k (Circle.exp a) ∈ circleSet F.coreLongitude) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.lower k (Circle.exp (a + ε)) ∉ circleSet F.coreLongitude ∧
      ∀ v, F.lower k (Circle.exp (a + ε)) ≠ F.torus (c, v) := by
  have hlow := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set E := {ε ∈ Ioo (0 : ℝ) π |
    F.lower k (Circle.exp (a + ε)) ∈ circleSet F.lower ∩ circleSet F.coreLongitude}
  have hE : E.Finite := by
    refine Set.Finite.of_finite_image (f := fun ε => F.lower k (Circle.exp (a + ε)))
      (F.finite_lower_inter_coreLongitude.subset (image_subset_iff.2 fun ε hε => hε.2))
      fun x hx y hy hxy => ?_
    have h := Circle.exp_injOn_Ico (a := a) (b := a + 2 * π) (by simp)
      (show a + x ∈ Ico a (a + 2 * π) from
        ⟨by linarith [hx.1.1], by linarith [hx.1.2, Real.pi_pos]⟩)
      (show a + y ∈ Ico a (a + 2 * π) from
        ⟨by linarith [hy.1.1], by linarith [hy.1.2, Real.pi_pos]⟩) (hlow.injective k hxy)
    linarith
  have hVc : IsClosed ((fun v : ℝ => F.torus (c, v)) '' Icc 0 1) := by
    refine (isCompact_Icc.image_of_continuousOn fun v _ => ?_).isClosed
    exact (ContinuousAt.comp (g := F.torus) (f := fun v : ℝ => (c, v))
      (F.torus_isLocalDiffeomorphAt (c, v)
        (mem_cross.2 (Or.inl ⟨0, by simpa using hc⟩))).contMDiffAt.continuousAt
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hoff : F.lower k (Circle.exp a) ∉ (fun v : ℝ => F.torus (c, v)) '' Icc 0 1 := by
    rintro ⟨v, -, hv⟩
    have hmem : F.torus (c, v) ∈ circleSet F.lower :=
      mem_iUnion.2 ⟨k, _, hv.symm⟩
    have hx : ((c, v) : ℝ × ℝ) ∈ cross F.radius := mem_cross.2 (Or.inl ⟨0, by simpa using hc⟩)
    rw [← show F.torus (c, v) = _ from hv, circleSet_coreLongitude] at ha
    rcases ha with h | ⟨u, hu⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
      exact F.band_ne_torus i (s, 0) (by simp) _ hx hs
    · obtain ⟨⟨m, hm⟩, n, hn⟩ := F.torus_injective _ hx _ (F.longitude_mem_cross u) hu.symm
      rw [F.torus_eq_of_sub (x := (c, v)) (y := (c, 0)) ⟨0, by simp⟩ ⟨n, by simpa using hn⟩]
        at hmem
      exact hc0 hmem
  have hcont : Continuous fun ε => F.lower k (Circle.exp (a + ε)) :=
    (hlow.continuous k).comp (Circle.exp.continuous.comp (continuous_const.add continuous_id))
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, nhdsWithin_le_nhds
    (hE.isClosed.isOpen_compl.mem_nhds (show (0 : ℝ) ∈ Eᶜ from fun h => lt_irrefl 0 h.1.1)),
    nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
      (x := (0 : ℝ)) (hVc.isOpen_compl.mem_nhds (by simpa using hoff)))] with ε hε hεE hεV
  refine ⟨fun h => hεE ⟨hε, mem_iUnion.2 ⟨k, mem_range_self _⟩, h⟩, fun v hv => hεV ?_⟩
  exact ⟨Int.fract v, ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩,
    (F.torus_fract_snd c v).trans hv.symm⟩

/-- **Test witnesses.**  Finitely many marked angles of the lower circles, with points off thin
bands of the tunnels, off a thin vertical strip at `u = c` and off a thin strip about the
longitude, separate the crossings of each lower circle with the cores and the longitude. -/
theorem exists_testWitnesses {c : ℝ} (hc : |c| < F.radius)
    (hc0 : F.torus (c, 0) ∉ circleSet F.lower) :
    ∃ (Wit : Fin (t + 1) → Finset ℝ) (W₀ : ℝ), 0 < W₀ ∧
      (∀ k, ∀ w ∈ Wit k,
        (∀ i u y, |y| ≤ W₀ → F.lower k (Circle.exp w) ≠ F.band i (u, y)) ∧
        (∀ x : ℝ × ℝ, |x.1 - c| ≤ W₀ → F.lower k (Circle.exp w) ≠ F.torus x) ∧
        ∀ x : ℝ × ℝ, |x.2| ≤ W₀ → F.lower k (Circle.exp w) ≠ F.torus x) ∧
      ∀ k (s s' : ℝ), F.lower k (Circle.exp s) ∈ circleSet F.coreLongitude →
        F.lower k (Circle.exp s') ∈ circleSet F.coreLongitude →
        (∀ w ∈ Wit k, crossCount w s s' = 0) → Circle.exp s = Circle.exp s' := by
  have hlow := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  set A : Fin (t + 1) → Set ℝ := fun k =>
    {a ∈ Ico 0 (2 * π) | F.lower k (Circle.exp a) ∈ circleSet F.coreLongitude}
  have hA : ∀ k, (A k).Finite := fun k =>
    Set.Finite.of_finite_image (f := fun a => F.lower k (Circle.exp a))
      (F.finite_lower_inter_coreLongitude.subset (image_subset_iff.2 fun a ha =>
        ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩, ha.2⟩))
      fun x hx y hy hxy => Circle.exp_injOn_Ico (by simp) hx.1 hy.1 (hlow.injective k hxy)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k, ∀ a ∈ A k,
      (∀ b ∈ A k, a < b → a + ε ≤ b ∧ b + ε < a + 2 * π) ∧
      F.lower k (Circle.exp (a + ε)) ∉ circleSet F.coreLongitude ∧
      ∀ v, F.lower k (Circle.exp (a + ε)) ≠ F.torus (c, v) := by
    refine eventually_all.2 fun k => (hA k).eventually_all.2 fun a ha =>
      Eventually.and ((hA k).eventually_all.2 fun b hb => ?_) (F.eventually_mark hc hc0 ha.2)
    refine eventually_imp_distrib_left.2 fun hab => ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hab)
      (show 0 < a + 2 * π - b by linarith [ha.1.1, hb.1.2]))] with ε hε
    constructor <;> linarith [hε.2, min_le_left (b - a) (a + 2 * π - b),
      min_le_right (b - a) (a + 2 * π - b)]
  obtain ⟨ε, hmark, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨W₀, hW, hW₀⟩ := ((eventually_all.2 fun k => (hA k).eventually_all.2 fun a ha =>
    F.eventually_off hc (hmark k a ha).2.1 (hmark k a ha).2.2).and self_mem_nhdsWithin).exists
  refine ⟨fun k => (hA k).toFinset.image (· + ε), W₀, hW₀, fun k w hw => ?_,
    fun k s s' hs hs' hzero => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    exact hW k a ((Finite.mem_toFinset _).1 ha)
  -- the two angles in one period
  have hper : ∀ (r : ℝ) (m : ℤ), Circle.exp (r + m * (2 * π)) = Circle.exp r := fun r m =>
    Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hmod : ∀ r, F.lower k (Circle.exp r) ∈ circleSet F.coreLongitude →
      ∃ a ∈ A k, ∃ i : ℤ, r = a + i * (2 * π) := fun r hr => by
    have h : r = toIcoMod Real.two_pi_pos 0 r + toIcoDiv Real.two_pi_pos 0 r * (2 * π) := by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    exact ⟨_, ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 r, by rwa [h, hper] at hr⟩, _, h⟩
  obtain ⟨a, ha, i, rfl⟩ := hmod s hs
  obtain ⟨b, hb, j, rfl⟩ := hmod s' hs'
  rw [hper, hper]
  have hw : ∀ e ∈ A k, crossCount (e + ε) (a + i * (2 * π)) (b + j * (2 * π)) = 0 := fun e he =>
    hzero _ (Finset.mem_image.2 ⟨e, (Finite.mem_toFinset _).2 he, rfl⟩)
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨h1, h2⟩ := (hmark k a ha).1 b hb h
    exact absurd (hw b hb) (crossCount_mark_ne_zero i j hε h1 h2 (hw a ha))
  · rfl
  · obtain ⟨h1, h2⟩ := (hmark k b hb).1 a ha h
    exact absurd (by rw [crossCount_swap, hw a ha, neg_zero]) (crossCount_mark_ne_zero j i hε h1 h2
      (by rw [crossCount_swap, hw b hb, neg_zero]))

end Surgery.TriangleFrame

end FloerAnalysis

namespace FloerTheory.NegativeDefinite

open FloerAnalysis.Surgery FloerAnalysis.Winding

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {t : ℕ} {F G : TriangleFrame S t} {N : ℤ} {c W W₀ : ℝ} {a i : ℕ} {w₀ : ℝ}
  (hP : IsPush G a w₀) (ha : 0 < a) (hi : i ≤ a)

omit [RiemannSurface S] in
include hP in
/-- The coordinates of the middle of the annulus. -/
theorem push_coordinate {p : ℝ} (hp : |p| ≤ 1 / 2) :
    |w₀ * (2 + clampParam p)| ≤ 4 * w₀ ∧ 3 / 2 * w₀ ≤ w₀ * (2 + clampParam p) := by
  rw [clampParam_of_abs_le (hp.trans (by norm_num))]
  obtain ⟨h1, h2⟩ := abs_le.1 hp
  have := hP.pos
  exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

include hP in
/-- Where a pushed lower circle meets the meridian system it is the circle, and meets the cores or
the longitude of `F`. -/
theorem lower_eq_of_mem_meridianSystem (hlow : G.lower = F.lower) (hband : G.band = F.band)
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    {k : Fin (t + 1)} {z : Circle}
    (h : (hP.frame ha hi).lower k z ∈ circleSet (hP.frame ha hi).meridianSystem) :
    (hP.frame ha hi).lower k z = F.lower k z ∧
      F.lower k z ∈ circleSet F.coreLongitude := by
  have hfix : ∀ y ∈ circleSet (hP.frame ha hi).meridianSystem, ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 →
      pushBand G w₀ p ≠ y := by
    rw [TriangleFrame.circleSet_meridianSystem]
    rintro y (hy | ⟨v, rfl⟩) p hp
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
      exact hP.band_ne_pushBand j (p := (s, 0)) (by simp) p
    · exact hP.torus_ne_pushBand (x := (0, v)) (by simp [hP.pos.le]) hp
  have he : (hP.frame ha hi).lower k z = G.lower k z :=
    ((hP.map.injective ((hP.map_eventuallyEq (hfix _ h)).self_of_nhds.symm)).symm :)
  rw [he, hlow] at h
  refine ⟨hlow ▸ he, ?_⟩
  rw [TriangleFrame.circleSet_meridianSystem] at h
  rw [TriangleFrame.circleSet_coreLongitude, ← hband]
  refine h.imp id fun ⟨v, hv⟩ => ⟨v + c + N * Real.periodicStep 0 (2 * W) id 0, ?_⟩
  rw [← hv]
  show _ = G.torus (0, v)
  simp [htor]

include hP in
/-- **Test points on the lower circles.**  At a marked angle the pushed circle of a thin twist is
the circle, off the meridian, middle and third families, and beside it are points off all four
families, off thin bands of the tunnels and off the strip of the turns. -/
theorem testPoint_spec (hlow : G.lower = F.lower) (hband : G.band = F.band)
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    (hW : 0 < W) (hWW₀ : W ≤ W₀) (hW₀ : W₀ < F.radius) (hrad : G.radius ≤ W / 4) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) (h3 : 3 * ε ≤ W₀) (hεw : ε ≤ w₀) {k : Fin (t + 1)} {w : ℝ}
    (hbands : ∀ j u y, |y| ≤ W₀ → F.lower k (Circle.exp w) ≠ F.band j (u, y))
    (hvert : ∀ x : ℝ × ℝ, |x.1 - c| ≤ W₀ → F.lower k (Circle.exp w) ≠ F.torus x)
    (hhor : ∀ x : ℝ × ℝ, |x.2| ≤ W₀ → F.lower k (Circle.exp w) ≠ F.torus x) :
    let G' := hP.frame ha hi
    G'.lower k (Circle.exp w) = F.lower k (Circle.exp w) ∧
    F.lower k (Circle.exp w) ∉ circleSet G'.meridianSystem ∪ circleSet (G'.middleSystem hε hε') ∧
    F.lower k (Circle.exp w) ∉ circleSet (G'.longitudeSystem ε) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ ({sidePoint (G'.lower k) w r,
        sidePoint (G'.lower k) w (-r)} : Set S),
      p ∉ circleSet G'.lower ∧ p ∉ circleSet G'.meridianSystem ∧
      p ∉ circleSet (G'.middleSystem hε hε') ∧ p ∉ circleSet (G'.longitudeSystem ε) ∧
      (∀ j u y, |y| ≤ 3 * ε → p ≠ F.band j (u, y)) ∧
      ∀ x : ℝ × ℝ, |x.2| < W → p ≠ F.torus x := by
  intro G'
  set P := F.lower k (Circle.exp w)
  have hw₀ := hP.pos
  have hle := hP.le_radius
  have hW2 : W < 1 / 2 := by linarith [F.radius_lt]
  have hε2 : ε < 1 / 2 := by linarith [F.radius_lt]
  have hεh : ε < 1 := by linarith
  -- the coordinates of the frame near the axes are off the point
  have htor' : ∀ x : ℝ × ℝ, (∃ m : ℤ, |x.1 - m| ≤ W₀) ∨ (∃ n : ℤ, |x.2 - n| ≤ W₀) →
      P ≠ G.torus x := by
    intro x hx
    by_cases hu : ∃ m : ℤ, |x.1 - m| ≤ W₀
    · obtain ⟨m, hm⟩ := hu
      rw [show G.torus x = G.torus (x.1 - m, x.2) from
        G.torus_eq_of_sub ⟨m, by ring⟩ ⟨0, by simp⟩, htor]
      exact hhor _ (by simpa [abs_sub_comm] using hm)
    · obtain ⟨n, hn⟩ := hx.resolve_left hu
      push Not at hu
      obtain ⟨l, hl, -⟩ := exists_periodicStep_id_eventuallyEq_int hW hW2
        (u := x.1) fun m => hWW₀.trans (hu m).le
      rw [htor]
      simp only [hl]
      rw [F.torus_eq_of_sub (y := (x.2 - n + c, -x.1)) ⟨n + N * l, by push_cast; ring⟩
        ⟨0, by simp⟩]
      exact hvert _ (by simpa using hn)
  have hpush : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → pushBand G w₀ p ≠ P := fun p hp e => by
    refine htor' _ (Or.inl ⟨0, ?_⟩) e.symm
    rw [Int.cast_zero, sub_zero]
    linarith [(push_coordinate hP hp).1]
  have he : G'.lower k (Circle.exp w) = P := by
    show hP.map (G.lower k (Circle.exp w)) = P
    rw [hlow]
    exact (hP.map_eventuallyEq hpush).self_of_nhds
  have hmer : P ∉ circleSet G'.meridianSystem := by
    rw [TriangleFrame.circleSet_meridianSystem]
    rintro (h | ⟨v, hv⟩)
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
      exact hbands j u 0 (by simp; linarith) (hband ▸ hu.symm)
    · exact htor' (0, v) (Or.inl ⟨0, by simp; linarith⟩) hv.symm
  have hsin : ∀ d s : ℝ, 0 ≤ d → |d * Real.sin s| ≤ d := fun d s hd => by
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_of_le_one_right hd (Real.abs_sin_le_one s)
  have hmid : P ∉ circleSet (G'.middleSystem hε hε') := by
    rw [TriangleFrame.circleSet_middleSystem]
    rintro (h | ⟨u, hu⟩)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      exact hbands j s (ε * Real.sin s) ((hsin _ _ hε.le).trans (by linarith))
        (hband ▸ hs.symm)
    · refine htor' _ ?_ hu.symm
      exact (mem_cross.1 (diagonalHeight_mem_cross (η := 1 / 8) (c := 3 / 10) (by norm_num)
        (by norm_num) hε hε' (by norm_num) (by norm_num) le_rfl u)).imp
        (fun ⟨m, hm⟩ => ⟨m, by linarith⟩) fun ⟨m, hm⟩ => ⟨m, by linarith⟩
  have hlong : P ∉ circleSet (G'.longitudeSystem ε) := by
    rw [TriangleFrame.circleSet_longitudeSystem]
    rintro (h | ⟨u, hu⟩)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      exact hbands j s (2 * ε * Real.sin (s - π / 3))
        ((hsin _ _ (by linarith)).trans (by linarith)) (hband ▸ hs.symm)
    · exact htor' (u, 0) (Or.inr ⟨0, by simp; linarith⟩) hu.symm
  refine ⟨he, fun h => h.elim hmer hmid, hlong, ?_⟩
  have hlowG := Diag.isCurveFamily_of_isSmoothEmbedding G'.lower_isSmoothEmbedding G'.lower_disjoint
  have hmerG := G'.isCurveFamily_meridianSystem
  have hside := Stab.eventually_sidePoint_mem_offCurves hlowG hmerG (k := k) (θ := w)
    fun j hj => hmer (he ▸ mem_iUnion.2 ⟨j, hj⟩)
  have hclosed : ∀ {d : ℕ} {b : Fin d → Circle → S}, (∀ j, Continuous (b j)) →
      IsClosed (circleSet b) := fun hb =>
    isClosed_iUnion_of_finite fun j => (isCompact_range (hb j)).isClosed
  have hmid' := eventually_sidePoint_notMem_of_isClosed (θ := w) (c := G'.lower k)
    (hclosed fun j => (G'.isSmoothEmbedding_middleSystem hε hεh hεw j).isEmbedding.continuous)
    (he.symm ▸ hmid)
  have hlong' := eventually_sidePoint_notMem_of_isClosed (θ := w) (c := G'.lower k)
    (hclosed fun j =>
      (G'.isSmoothEmbedding_longitudeSystem hε hε2 j).isEmbedding.continuous) (he.symm ▸ hlong)
  have hband' := eventually_sidePoint_notMem_of_isClosed (θ := w) (c := G'.lower k)
    (isClosed_iUnion_of_finite fun j => (F.isBand j).isClosed_image_middle (δ := 3 * ε))
    (K := ⋃ j, F.band j '' (univ ×ˢ Icc (-(3 * ε)) (3 * ε))) (by
      rw [he, mem_iUnion]
      rintro ⟨j, ⟨u, y⟩, ⟨-, hy⟩, e⟩
      exact hbands j u y ((abs_le.2 hy).trans h3) e.symm)
  have hstrip' := eventually_sidePoint_notMem_of_isClosed (θ := w) (c := G'.lower k)
    (F.isClosed_image_strip (lt_of_le_of_lt hWW₀ hW₀)) (by
      rw [he]
      rintro ⟨x, hx, e⟩
      exact hhor x (le_trans hx hWW₀) e.symm)
  filter_upwards [hside, hmid', hlong', hband', hstrip'] with r h1 h2 h3 h4 h5
  have key : ∀ p, p ∈ offCurves (range ∘ G'.lower) (range ∘ G'.meridianSystem) →
      p ∉ circleSet (G'.middleSystem hε hε') → p ∉ circleSet (G'.longitudeSystem ε) →
      p ∉ ⋃ j, F.band j '' (univ ×ˢ Icc (-(3 * ε)) (3 * ε)) →
      p ∉ F.torus '' {x | |x.2| ≤ W} →
      p ∉ circleSet G'.lower ∧ p ∉ circleSet G'.meridianSystem ∧
      p ∉ circleSet (G'.middleSystem hε hε') ∧ p ∉ circleSet (G'.longitudeSystem ε) ∧
      (∀ j u y, |y| ≤ 3 * ε → p ≠ F.band j (u, y)) ∧
      ∀ x : ℝ × ℝ, |x.2| < W → p ≠ F.torus x := fun p q1 q2 q3 q4 q5 =>
    ⟨fun h => q1 (Or.inl h), fun h => q1 (Or.inr h), q2, q3,
      fun j u y hy e => q4 (mem_iUnion.2 ⟨j, (u, y), ⟨trivial, abs_le.1 hy⟩, e.symm⟩),
      fun x hx e => q5 ⟨x, le_of_lt (show |x.2| < W from hx), e.symm⟩⟩
  rintro p (rfl | rfl)
  exacts [key _ h1.1 h2.1 h3.1 h4.1 h5.1, key _ h1.2 h2.2 h3.2 h4.2 h5.2]


include hP in
/-- **The test point on the middle circle.**  In a twist thinner than `W₀` with a square free of
lower circles about `(c, 0)`, the middle circle at `u = W₀` is off the other three families, and
beside it are points off all four families, off thin bands of the tunnels and off the strip of
the turns. -/
theorem middlePoint_spec (hlow : G.lower = F.lower) (hband : G.band = F.band)
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    (hW : 0 < W) (hWW₀ : W < W₀) (hW₀ : W₀ < F.radius) (hrad : G.radius ≤ W / 4)
    (hsq : ∀ x : ℝ × ℝ, |x.1| ≤ W₀ → |x.2| ≤ W₀ → F.torus (c + x.1, x.2) ∉ circleSet F.lower)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (h3 : 3 * ε ≤ W₀) (hεw : ε ≤ w₀) :
    let G' := hP.frame ha hi
    let q := G'.middleSystem hε hε' (Fin.last t) (Circle.exp (2 * π * W₀))
    q ∉ circleSet G'.lower ∪ circleSet G'.meridianSystem ∧
    q ∉ circleSet (G'.longitudeSystem ε) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ ({sidePoint (G'.middleSystem hε hε' (Fin.last t)) (2 * π * W₀) r,
        sidePoint (G'.middleSystem hε hε' (Fin.last t)) (2 * π * W₀) (-r)} : Set S),
      p ∉ circleSet G'.lower ∧ p ∉ circleSet G'.meridianSystem ∧
      p ∉ circleSet (G'.middleSystem hε hε') ∧ p ∉ circleSet (G'.longitudeSystem ε) ∧
      (∀ j u y, |y| ≤ 3 * ε → p ≠ F.band j (u, y)) ∧
      ∀ x : ℝ × ℝ, |x.2| < W → p ≠ F.torus x := by
  intro G' q
  have hεW : ε ≤ W₀ := (le_mul_of_one_le_left hε.le (by norm_num)).trans h3
  have hr2 := F.radius_lt
  have hw₀ := hP.pos
  have hle := hP.le_radius
  have hε2 : ε < 1 / 2 := by linarith
  have hεh : ε < 1 := by linarith
  have hfar : ∀ (u : ℝ) (m : ℤ), |u| < W₀ → W₀ - u ≠ m := fun u m hu e => by
    obtain ⟨u1, u2⟩ := abs_lt.1 hu
    have h0 : (0 : ℝ) < m := by linarith
    have h1 : (m : ℝ) < 1 := by linarith
    have h0' : 0 < m := by exact_mod_cast h0
    have h1' : m < 1 := by exact_mod_cast h1
    omega
  -- the point, at a height `v` below `ε`
  obtain ⟨v, hv, hqv⟩ : ∃ v : ℝ, |v| < ε ∧ q = G.torus (W₀, v) := by
    have hq : q = G.torus (W₀, middleHeight hε hε' W₀) := by
      simp only [q, TriangleFrame.middleSystem, Fin.snoc_last]
      refine (graphCircle_exp (F := G') (h := middleHeight hε hε') (fun u => ⟨-1, by
        have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
          (3 / 10) u 1
        simp only [middleHeight]
        push_cast at this ⊢
        linarith⟩) _).trans ?_
      simp [G', Real.pi_ne_zero]
      rfl
    rcases mem_cross.1 (diagonalHeight_mem_cross (η := 1 / 8) (c := 3 / 10) (by norm_num)
      (by norm_num) hε hε' (by norm_num) (by norm_num) le_rfl W₀) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact absurd (sub_sub_self W₀ m) (hfar _ m (hm.trans_le (by linarith)))
    · exact ⟨_, hm, hq.trans (G.torus_eq_of_sub ⟨0, by simp⟩ ⟨m, sub_sub_cancel _ _⟩)⟩
  have hcr : ((W₀, v) : ℝ × ℝ) ∈ cross G.radius :=
    mem_cross.2 (Or.inr ⟨0, by rw [Int.cast_zero, sub_zero]; linarith⟩)
  have hqF : q = F.torus (c + v, -W₀) := by
    obtain ⟨l, hl, -⟩ := exists_periodicStep_id_eventuallyEq_int hW (by linarith)
      (u := W₀) fun m => not_lt.1 fun h =>
        hfar _ m (h.trans hWW₀) (sub_sub_self W₀ m)
    rw [hqv, htor]
    simp only [hl]
    exact F.torus_eq_of_sub ⟨N * l, by push_cast; ring⟩ ⟨0, by simp⟩
  have hbandq : ∀ (j : Fin t) u y, |y| < 1 → q ≠ F.band j (u, y) := fun j u y hy e =>
    G.band_ne_torus j (u, y) hy _ hcr (by rw [hband, ← e, hqv])
  have hlowq : q ∉ circleSet G'.lower := by
    intro hm
    obtain ⟨k, z, hz⟩ := mem_iUnion.1 hm
    have hfix : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → pushBand G w₀ p ≠ q := fun p hp e => by
      obtain ⟨⟨m, hm⟩, -⟩ := G.torus_injective _ hcr _ ((hP.band_coordinate p.2).2 _)
        (hqv.symm.trans e.symm)
      exact hfar _ m ((push_coordinate hP hp).1.trans_lt (by linarith)) hm
    have he : F.lower k z = q := by
      rw [← hlow]
      exact hP.map.injective (hz.trans (hP.map_eventuallyEq hfix).self_of_nhds.symm)
    refine hsq (v, -W₀) ((hv.trans_le (by linarith)).le)
      (by simp [abs_of_pos (hW.trans hWW₀)]) (mem_iUnion.2 ⟨k, z, ?_⟩)
    rw [he, hqF]
  have hmerq : q ∉ circleSet G'.meridianSystem := by
    rw [TriangleFrame.circleSet_meridianSystem]
    rintro (h | ⟨u, hu⟩)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      exact hbandq j s 0 (by simp) (hband ▸ hs.symm)
    · obtain ⟨⟨m, hm⟩, -⟩ := G.torus_injective _ hcr _ (G.meridian_mem_cross u)
        (hqv.symm.trans hu.symm)
      exact hfar 0 m (by simp; linarith) (by simpa using hm)
  have hlongq : q ∉ circleSet (G'.longitudeSystem ε) := by
    intro h
    rcases G'.mem_middle_longitude hε hε2 hεw ⟨mem_iUnion.2 ⟨_, mem_range_self _⟩, h⟩ with
      ⟨j, s, -, hs⟩ | hs
    · exact hbandq j s (ε * Real.sin s) (TriangleFrame.abs_middleGraph_lt hε hεh s) (hband ▸ hs)
    · obtain ⟨⟨m, hm⟩, -⟩ := G.torus_injective _ hcr _ (G.longitude_mem_cross (3 / 10 * ε))
        (hqv.symm.trans hs)
      exact hfar _ m (by rw [abs_of_pos (by linarith)]; linarith) hm
  refine ⟨fun h => h.elim hlowq hmerq, hlongq, ?_⟩
  have hmidG := Diag.isCurveFamily_of_isSmoothEmbedding
    (G'.isSmoothEmbedding_middleSystem hε hεh hεw) (G'.disjoint_middleSystem hε hεh hεw)
  have hside := Stab.eventually_sidePoint_mem_offCurves hmidG G'.isCurveFamily_meridianSystem
    (k := Fin.last t) (θ := 2 * π * W₀) fun j hj => hmerq (mem_iUnion.2 ⟨j, hj⟩)
  have hlow' := eventually_sidePoint_notMem_of_isClosed (θ := 2 * π * W₀)
    (c := G'.middleSystem hε hε' (Fin.last t)) (K := circleSet G'.lower)
    (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (G'.lower_isSmoothEmbedding j).isEmbedding.continuous).isClosed) hlowq
  have hlong' := eventually_sidePoint_notMem_of_isClosed (θ := 2 * π * W₀)
    (c := G'.middleSystem hε hε' (Fin.last t)) (K := circleSet (G'.longitudeSystem ε))
    (isClosed_iUnion_of_finite fun j => (isCompact_range
      (G'.isSmoothEmbedding_longitudeSystem hε hε2 j).isEmbedding.continuous).isClosed) hlongq
  have hband' := eventually_sidePoint_notMem_of_isClosed (θ := 2 * π * W₀)
    (c := G'.middleSystem hε hε' (Fin.last t))
    (isClosed_iUnion_of_finite fun j => (F.isBand j).isClosed_image_middle (δ := 3 * ε))
    (K := ⋃ j, F.band j '' (univ ×ˢ Icc (-(3 * ε)) (3 * ε))) (by
      rw [mem_iUnion]
      rintro ⟨j, ⟨u, y⟩, ⟨-, hy⟩, e⟩
      exact hbandq j u y ((abs_le.2 hy).trans_lt (by linarith)) e.symm)
  have hstrip' := eventually_sidePoint_notMem_of_isClosed (θ := 2 * π * W₀)
    (c := G'.middleSystem hε hε' (Fin.last t))
    (F.isClosed_image_strip (hWW₀.trans hW₀)) (by
      rintro ⟨x, hx, e⟩
      have hx' : |x.2| ≤ W := hx
      obtain ⟨-, m, hm⟩ := F.torus_injective x
        (mem_cross.2 (Or.inr ⟨0, by rw [Int.cast_zero, sub_zero]; linarith⟩)) _
        (mem_cross.2 (Or.inr ⟨0, by simpa [abs_of_pos (hW.trans hWW₀)] using hW₀⟩))
        (e.trans hqF)
      exact hfar (-x.2) m (by rw [abs_neg]; linarith) (by simp only at hm; linarith))
  filter_upwards [hside, hlow', hlong', hband', hstrip'] with r h1 h2 h3 h4 h5
  have key : ∀ p, p ∈ offCurves (range ∘ G'.middleSystem hε hε') (range ∘ G'.meridianSystem) →
      p ∉ circleSet G'.lower → p ∉ circleSet (G'.longitudeSystem ε) →
      p ∉ ⋃ j, F.band j '' (univ ×ˢ Icc (-(3 * ε)) (3 * ε)) →
      p ∉ F.torus '' {x | |x.2| ≤ W} →
      p ∉ circleSet G'.lower ∧ p ∉ circleSet G'.meridianSystem ∧
      p ∉ circleSet (G'.middleSystem hε hε') ∧ p ∉ circleSet (G'.longitudeSystem ε) ∧
      (∀ j u y, |y| ≤ 3 * ε → p ≠ F.band j (u, y)) ∧
      ∀ x : ℝ × ℝ, |x.2| < W → p ≠ F.torus x := fun p q1 q2 q3 q4 q5 =>
    ⟨q2, fun h => q1 (Or.inr h), fun h => q1 (Or.inl h), q3,
      fun j u y hy e => q4 (mem_iUnion.2 ⟨j, (u, y), ⟨trivial, abs_le.1 hy⟩, e.symm⟩),
      fun x hx e => q5 ⟨x, le_of_lt (show |x.2| < W from hx), e.symm⟩⟩
  rintro p (rfl | rfl)
  exacts [key _ h1.1 h2.1 h3.1 h4.1 h5.1, key _ h1.2 h2.2 h3.2 h4.2 h5.2]


include hP in
/-- **The marks separate the crossings of the pushed circles** with the meridian system. -/
theorem testPoint_separates (hlow : G.lower = F.lower) (hband : G.band = F.band)
    (htor : G.torus = fun x =>
      F.torus (x.2 + c + N * Real.periodicStep 0 (2 * W) id x.1, -x.1))
    {Wit : Fin (t + 1) → Finset ℝ}
    (hsep : ∀ k (s s' : ℝ), F.lower k (Circle.exp s) ∈ circleSet F.coreLongitude →
      F.lower k (Circle.exp s') ∈ circleSet F.coreLongitude →
      (∀ w ∈ Wit k, crossCount w s s' = 0) → Circle.exp s = Circle.exp s') :
    let G' := hP.frame ha hi
    ∀ k (s s' : ℝ), G'.lower k (Circle.exp s) ∈ circleSet G'.meridianSystem →
      G'.lower k (Circle.exp s') ∈ circleSet G'.meridianSystem →
      (∀ w ∈ Wit k, crossCount w s s' = 0) → Circle.exp s = Circle.exp s' :=
  fun k s s' hs hs' => hsep k s s' (lower_eq_of_mem_meridianSystem hP ha hi hlow hband htor hs).2
    (lower_eq_of_mem_meridianSystem hP ha hi hlow hband htor hs').2

end FloerTheory.NegativeDefinite
