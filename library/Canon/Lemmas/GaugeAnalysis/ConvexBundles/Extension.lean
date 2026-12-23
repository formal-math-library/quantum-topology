/-
Bifold bundles over some charts of an atlas extend to all charts.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Frames
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Lifts

/-!
# Bifold bundles and the charts of an atlas

Let some charts of a bifold atlas cover, and let the other charts have convex domains.  Then a
bifold bundle over those charts has frames on all others, so it is the restriction of a bundle over
the whole atlas: over charts with convex domains there are as many bundles as over any smaller
charts.

## Main definitions

* `InstantonWeb.BifoldAtlas.part`: the atlas of some of the charts.
* `InstantonWeb.IsChartFrame`: frames over a further chart.
* `InstantonWeb.bundleOfFrames`: the bundle over all charts.

## Main results

* `InstantonWeb.exists_isChartFrame`: frames exist over charts with convex domains.
* `InstantonWeb.exists_bundle_of_part`: a bundle over some charts extends to all charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open InstantonWeb.FlatModel (one_mem_signGroup signAct_one)

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A continuous function on an open set whose values at the free points are rotations has only
rotations as values. -/
theorem isRotation_of_isFree {T : Finset (Fin n)} {U : Set (Coord n)} (hU : IsOpen U)
    {h : Coord n → End3} (hh : ContinuousOn h U)
    (h1 : ∀ r ∈ U, IsFree T r → IsRotation (h r)) {r : Coord n} (hr : r ∈ U) : IsRotation (h r) :=
  ⟨eqOn_of_isFree hU ((BifoldConnection.contDiff_star.continuous.comp_continuousOn hh).mul hh)
    continuousOn_const (fun r hr hf => (h1 r hr hf).1) hr,
  eqOn_of_isFree hU (ContinuousLinearMap.continuous_det.comp_continuousOn hh)
    continuousOn_const (fun r hr hf => (h1 r hr hf).2) hr⟩

/-- The charts `κ j` cover. -/
def BifoldAtlas.Covers (A : BifoldAtlas n I M S) {ι : Type} (κ : ι → A.Index) : Prop :=
  ∀ p, ∃ j, ∃ x ∈ A.domain (κ j), A.chart (κ j) x = p

/-- The atlas of some of the charts of an atlas, which cover. -/
abbrev BifoldAtlas.part (A : BifoldAtlas n I M S) {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ) :
    BifoldAtlas n I M S where
  Index := ι
  axes j := A.axes (κ j)
  card_axes j := A.card_axes (κ j)
  domain j := A.domain (κ j)
  isOpen_domain j := A.isOpen_domain (κ j)
  stable_domain j := A.stable_domain (κ j)
  chart j := A.chart (κ j)
  continuousOn_chart j := A.continuousOn_chart (κ j)
  isOpen_image j := A.isOpen_image (κ j)
  chart_eq_iff j := A.chart_eq_iff (κ j)
  chart_mem_iff j := A.chart_mem_iff (κ j)
  exists_chart := hκ
  contMDiffAt_chart j := A.contMDiffAt_chart (κ j)
  bijective_mfderiv j := A.bijective_mfderiv (κ j)
  exists_lift j k := A.exists_lift (κ j) (κ k)

variable {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ}

/-- A frame over the chart `i` of a bundle over the charts `κ j`, given by the changes to the
frames of those charts. -/
structure IsChartFrame (P : BifoldBundle (A.part hκ)) (i : A.Index)
    (f : ι → Coord n → Coord n → End3) : Prop where
  /-- They are rotations. -/
  isRotation : ∀ j x y, A.IsRegularPoint i x → A.IsRegularPoint (κ j) y →
    A.chart i x = A.chart (κ j) y → IsRotation (f j x y)
  /-- The cocycle law. -/
  transition_mul : ∀ j k x y z, A.IsRegularPoint i x → A.IsRegularPoint (κ j) y →
    A.IsRegularPoint (κ k) z → A.chart i x = A.chart (κ j) y → A.chart i x = A.chart (κ k) z →
      P.transition j k y z * f j x y = f k x z
  /-- They extend smoothly along the changes of charts. -/
  exists_extension : ∀ j U ψ, A.IsLift i (κ j) U ψ → ∃ h : Coord n → End3, ContDiffOn ℝ ∞ h U ∧
    ∀ r ∈ U, IsFree (A.axes i) r → h r = f j r (ψ r)

/-- The change of frames between two changes of charts from one chart to the charts `κ j` extends
smoothly to the singular points. -/
theorem exists_contDiffAt_transition (P : BifoldBundle (A.part hκ)) {i : A.Index} {j k : ι}
    {U V : Set (Coord n)} {ψ φ : Coord n → Coord n} (hψ : A.IsLift i (κ j) U ψ)
    (hφ : A.IsLift i (κ k) V φ) {r : Coord n} (hr : r ∈ U) (hr' : r ∈ V) :
    ∃ h : Coord n → End3, ContDiffAt ℝ ∞ h r ∧
      ∀ᶠ q in 𝓝 r, IsFree (A.axes i) q → h q = P.transition j k (ψ q) (φ q) := by
  obtain ⟨W, χ, hχ, hrW, hχr, -, hχψ⟩ := hψ.exists_inverse hr
  have hl : A.IsLift (κ j) (κ k) (W ∩ χ ⁻¹' V) (φ ∘ χ) := hφ.comp hχ
  have hrl : ψ r ∈ W ∩ χ ⁻¹' V := ⟨hrW, by rwa [mem_preimage, hχr]⟩
  obtain ⟨h, hh, he⟩ := P.exists_extension j k _ _ hl
  refine ⟨h ∘ ψ, (hh.contDiffAt (hl.1.mem_nhds hrl)).comp r
    (hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)), ?_⟩
  filter_upwards [hχψ, (hψ.continuousAt hr).eventually (hl.1.mem_nhds hrl), hψ.1.mem_nhds hr]
    with q hq hq' hqU hqf
  refine (he (ψ q) hq' ((isFree_iff_of_isLift hψ hqU).2 hqf)).trans ?_
  rw [Function.comp_apply, hq]

/-- **A bundle over some charts has frames on each chart** with a convex domain. -/
theorem exists_isChartFrame (P : BifoldBundle (A.part hκ)) {i : A.Index}
    (hi : Convex ℝ (A.domain i)) : ∃ f, IsChartFrame P i f := by
  classical
  let τ : Type := {a : ι × Set (Coord n) × (Coord n → Coord n) // A.IsLift i (κ a.1) a.2.1 a.2.2}
  choose h hh he using fun a b : τ => exists_contDiffOn_of_isFree (T := A.axes i)
    (U := a.1.2.1 ∩ b.1.2.1) (f := fun r => P.transition a.1.1 b.1.1 (a.1.2.2 r) (b.1.2.2 r))
    fun r hr => exists_contDiffAt_transition P a.2 b.2 hr.1 hr.2
  -- the regular points over a regular point of the chart
  have hreg : ∀ (a : τ), ∀ x ∈ a.1.2.1, IsFree (A.axes i) x →
      A.IsRegularPoint (κ a.1.1) (a.1.2.2 x) ∧ A.chart (κ a.1.1) (a.1.2.2 x) = A.chart i x :=
    fun a x hx hf => ⟨⟨a.2.2.2.1 hx, (isFree_iff_of_isLift a.2 hx).2 hf⟩, a.2.2.2.2.2 x hx⟩
  have hopen : ∀ a b : τ, IsOpen (a.1.2.1 ∩ b.1.2.1) := fun a b => a.2.1.inter b.2.1
  have hrot : ∀ a b : τ, ∀ x ∈ a.1.2.1 ∩ b.1.2.1, IsRotation (h a b x) := fun a b x hx =>
    isRotation_of_isFree (T := A.axes i) (hopen a b) (hh a b).continuousOn (fun r hr hf => by
      rw [he a b r hr hf]
      exact P.isRotation _ _ _ _ (hreg a r hr.1 hf).1 (hreg b r hr.2 hf).1
        ((hreg a r hr.1 hf).2.trans (hreg b r hr.2 hf).2.symm)) hx
  have hcoc : IsRotationCocycle (A.domain i) (fun a : τ => a.1.2.1) h :=
    { isOpen := fun a => a.2.1
      subset_iUnion := fun x hx => by
        obtain ⟨j, y, hy, e⟩ := hκ (A.chart i x)
        obtain ⟨U, ψ, hU, hxU, hUd, -, hm, hψ, ho⟩ := A.exists_lift i (κ j) x hx y hy e.symm
        exact mem_iUnion.2 ⟨⟨(j, U, ψ), hU, hUd, hm, hψ, ho⟩, hxU⟩
      isRotation := fun a b x _ ha hb => hrot a b x ⟨ha, hb⟩
      mul_eq := fun a b c x _ ha hb hc => by
        refine eqOn_of_isFree (T := A.axes i) (U := a.1.2.1 ∩ b.1.2.1 ∩ c.1.2.1)
          (f := fun x => h b c x * h a b x) ((hopen a b).inter c.2.1)
          (((hh b c).continuousOn.mono fun x hx => ⟨hx.1.2, hx.2⟩).mul
            ((hh a b).continuousOn.mono fun x hx => hx.1))
          ((hh a c).continuousOn.mono fun x hx => ⟨hx.1.1, hx.2⟩) (fun r hr hf => ?_) ⟨⟨ha, hb⟩, hc⟩
        have h1 := hreg a r hr.1.1 hf
        have h2 := hreg b r hr.1.2 hf
        have h3 := hreg c r hr.2 hf
        rw [he b c r ⟨hr.1.2, hr.2⟩ hf, he a b r hr.1 hf, he a c r ⟨hr.1.1, hr.2⟩ hf]
        exact P.transition_comp _ _ _ _ _ _ h1.1 h2.1 h3.1 (h1.2.trans h2.2.symm)
          (h2.2.trans h3.2.symm)
      contDiffAt := fun a b x _ ha hb => (hh a b).contDiffAt ((hopen a b).mem_nhds ⟨ha, hb⟩) }
  obtain ⟨f, hf⟩ := hcoc.exists_frames (A.isOpen_domain i) hi
  rcases (A.domain i).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · have h0' : ∀ x, x ∉ A.domain i := fun x hx => by simp [h0] at hx
    exact ⟨fun _ _ _ => 1, fun _ x _ hx => absurd hx.1 (h0' x), fun _ _ x _ _ hx =>
      absurd hx.1 (h0' x), fun _ _ _ h => ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩⟩
  have : Nonempty τ := (mem_iUnion.1 (hcoc.subset_iUnion hx₀)).nonempty
  choose! k hk using fun x (hx : x ∈ A.domain i) => mem_iUnion.1 (hcoc.subset_iUnion hx)
  let g : ι → Coord n → Coord n → End3 := fun j x y =>
    P.transition (k x).1.1 j ((k x).1.2.2 x) y * f (k x) x
  have hg : ∀ (a : τ) (j : ι) x y, A.IsRegularPoint i x → A.IsRegularPoint (κ j) y →
      A.chart i x = A.chart (κ j) y → x ∈ a.1.2.1 →
        g j x y = P.transition a.1.1 j (a.1.2.2 x) y * f a x := fun a j x y hx hy e ha => by
    have h1 := hreg (k x) x (hk x hx.1) hx.2
    have h2 := hreg a x ha hx.2
    rw [(hf (k x) x hx.1 (hk x hx.1)).2.2 a ha, he _ _ _ ⟨hk x hx.1, ha⟩ hx.2, ← mul_assoc]
    exact congrArg (· * f (k x) x) (P.transition_comp _ _ _ _ _ _ h1.1 h2.1 hy
      (h1.2.trans h2.2.symm) (h2.2.trans e)).symm
  refine ⟨g, fun j x y hx hy e => ?_, fun j l x y z hx hy hz e e' => ?_, fun j U ψ hψ =>
    ⟨f ⟨(j, U, ψ), hψ⟩, fun x hx => (hf _ x (hψ.2.1 hx) hx).1.contDiffWithinAt, fun r hr hrf => ?_⟩⟩
  · have h1 := hreg (k x) x (hk x hx.1) hx.2
    exact isRotation_mul (P.isRotation _ _ _ _ h1.1 hy (h1.2.trans e))
      (hf _ x hx.1 (hk x hx.1)).2.1
  · have h1 := hreg (k x) x (hk x hx.1) hx.2
    show _ * (_ * _) = _ * _
    rw [← mul_assoc]
    exact congrArg (· * f (k x) x) (P.transition_comp _ _ _ _ _ _ h1.1 hy hz (h1.2.trans e)
      (e.symm.trans e'))
  · have h1 := hreg ⟨(j, U, ψ), hψ⟩ r hr hrf
    rw [hg ⟨(j, U, ψ), hψ⟩ j r (ψ r) ⟨hψ.2.1 hr, hrf⟩ h1.1 h1.2.symm hr]
    exact (congrArg (· * _) (P.transition_self j (ψ r) h1.1)).trans (one_mul _) |>.symm

namespace IsChartFrame

variable {P : BifoldBundle (A.part hκ)} {i i' : A.Index} {f f' : ι → Coord n → Coord n → End3}

/-- The change from one frame to another does not depend on the chart and the point through which
it is taken. -/
theorem star_mul_eq (hf : IsChartFrame P i f) (hf' : IsChartFrame P i' f') {j k : ι}
    {x x' y z : Coord n} (hx : A.IsRegularPoint i x) (hx' : A.IsRegularPoint i' x')
    (hy : A.IsRegularPoint (κ j) y) (hz : A.IsRegularPoint (κ k) z)
    (e : A.chart i x = A.chart i' x') (ey : A.chart i x = A.chart (κ j) y)
    (ez : A.chart i x = A.chart (κ k) z) :
    star (f' k x' z) * f k x z = star (f' j x' y) * f j x y := by
  rw [← hf.transition_mul j k x y z hx hy hz ey ez,
    ← hf'.transition_mul j k x' y z hx' hy hz (e.symm.trans ey) (e.symm.trans ez), star_mul,
    mul_assoc, ← mul_assoc (star (P.transition j k y z)),
    (P.isRotation j k y z hy hz (ey.symm.trans ez)).1, one_mul]

end IsChartFrame

/-- A point of a chart `κ j` over a point of the bifold. -/
def BifoldAtlas.Covers.point (hκ : A.Covers κ) (p : M) : ι × Coord n :=
  ((hκ p).choose, (hκ p).choose_spec.choose)

theorem BifoldAtlas.Covers.point_spec (hκ : A.Covers κ) (p : M) :
    (hκ.point p).2 ∈ A.domain (κ (hκ.point p).1) ∧
      A.chart (κ (hκ.point p).1) (hκ.point p).2 = p :=
  (hκ p).choose_spec.choose_spec

theorem BifoldAtlas.Covers.isRegularPoint (hκ : A.Covers κ) {i : A.Index} {x : Coord n}
    (hx : A.IsRegularPoint i x) :
    A.IsRegularPoint (κ (hκ.point (A.chart i x)).1) (hκ.point (A.chart i x)).2 := by
  have h := hκ.point_spec (A.chart i x)
  refine ⟨h.1, by_contra fun h' => (A.chart_mem_iff i x hx.1).1 ?_ hx.2⟩
  rw [← h.2]
  exact (A.chart_mem_iff _ _ h.1).2 h'

variable {P : BifoldBundle (A.part hκ)} {F : A.Index → ι → Coord n → Coord n → End3}

/-- The changes between frames over all charts. -/
def frameTransition (hκ : A.Covers κ) (F : A.Index → ι → Coord n → Coord n → End3)
    (i i' : A.Index) (x x' : Coord n) : End3 :=
  star (F i' (hκ.point (A.chart i x)).1 x' (hκ.point (A.chart i x)).2) *
    F i (hκ.point (A.chart i x)).1 x (hκ.point (A.chart i x)).2

theorem frameTransition_eq (hF : ∀ i, IsChartFrame P i (F i)) {i i' : A.Index} {j : ι}
    {x x' y : Coord n} (hx : A.IsRegularPoint i x) (hx' : A.IsRegularPoint i' x')
    (hy : A.IsRegularPoint (κ j) y) (e : A.chart i x = A.chart i' x')
    (ey : A.chart i x = A.chart (κ j) y) :
    frameTransition hκ F i i' x x' = star (F i' j x' y) * F i j x y :=
  (hF i).star_mul_eq (hF i') hx hx' hy (hκ.isRegularPoint hx) e ey (hκ.point_spec _).2.symm

/-- The changes between frames extend smoothly to the singular points. -/
theorem exists_frameTransition_extension (hF : ∀ i, IsChartFrame P i (F i)) {i i' : A.Index}
    {U : Set (Coord n)} {ψ : Coord n → Coord n} (hψ : A.IsLift i i' U ψ) :
    ∃ h : Coord n → End3, ContDiffOn ℝ ∞ h U ∧
      ∀ r ∈ U, IsFree (A.axes i) r → h r = frameTransition hκ F i i' r (ψ r) := by
  refine exists_contDiffOn_of_isFree fun r hr => ?_
  obtain ⟨j, y, hy, e⟩ := hκ (A.chart i r)
  obtain ⟨V, φ, hV, hrV, hVd, -, hm, hφ, ho⟩ := A.exists_lift i' (κ j) (ψ r) (hψ.2.2.1 hr) y hy
    ((hψ.2.2.2.2 r hr).trans e.symm)
  have hl : A.IsLift i' (κ j) V φ := ⟨hV, hVd, hm, hφ, ho⟩
  obtain ⟨h', hh', he'⟩ := (hF i').exists_extension j V φ hl
  obtain ⟨h, hh, he⟩ := (hF i).exists_extension j _ _ (hl.comp hψ)
  have hW := (hl.comp hψ).1.mem_nhds ⟨hr, hrV⟩
  refine ⟨fun q => star (h' (ψ q)) * h q, (BifoldConnection.contDiff_star.contDiffAt.comp r
    ((hh'.contDiffAt (hV.mem_nhds hrV)).comp r (hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hr)))).mul
      (hh.contDiffAt hW), ?_⟩
  filter_upwards [hW] with q hq hqf
  have hf1 := (isFree_iff_of_isLift hψ hq.1).2 hqf
  have hf2 := (isFree_iff_of_isLift hl hq.2).2 hf1
  rw [he' _ hq.2 hf1, he q hq hqf]
  exact (frameTransition_eq hF (j := j) ⟨hψ.2.1 hq.1, hqf⟩ ⟨hψ.2.2.1 hq.1, hf1⟩
    ⟨hm hq.2, hf2⟩ (hψ.2.2.2.2 q hq.1).symm ((hl.comp hψ).2.2.2.2 q hq).symm).symm

/-- At a point whose stabiliser has order two the changes between frames are not trivial. -/
theorem frameTransition_ne_one (hF : ∀ i, IsChartFrame P i (F i)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i)) (h1 : s ≠ 1)
    (hsx : signAct s x = x)
    (hst : ∀ s' ∈ signGroup (A.axes i), signAct s' x = x → s' = 1 ∨ s' = s)
    {U : Set (Coord n)} {h : Coord n → End3} (hU : IsOpen U) (hxU : x ∈ U) (hh : ContinuousOn h U)
    (he : ∀ r ∈ U, A.IsRegularPoint i r → h r = frameTransition hκ F i i r (signAct s r)) :
    h x ≠ 1 := by
  obtain ⟨j, y, hy, e⟩ := hκ (A.chart i x)
  obtain ⟨V, φ, hV, hxV, hVd, hφx, hm, hφ, ho⟩ := A.exists_lift i (κ j) x hx y hy e.symm
  have hl : A.IsLift i (κ j) V φ := ⟨hV, hVd, hm, hφ, ho⟩
  obtain ⟨t, ht, htx, hte⟩ := hl.exists_signAct_comp hxV hs hsx
  have ht1 : t ≠ 1 := fun h0 => h1 <| hl.eq_of_comp_eventuallyEq hxV hs (one_mem_signGroup _) hsx
    (FlatModel.signAct_one x) (hte.mono fun q hq => by
      rw [hq, h0, FlatModel.signAct_one, FlatModel.signAct_one])
  have ht' : t ∈ signGroup ((A.part hκ).axes j) := ht
  obtain ⟨k, hk, hkr, -, -, hk1⟩ := BifoldConnection.exists_stabiliserRotation P ht' ht1
    (hm hxV) htx fun t' ht' htx' => by
      obtain ⟨s', hs', hsx', hse'⟩ := hl.exists_signAct_of_comp hxV ht' htx'
      refine (hst s' hs' hsx').imp (fun h0 => ?_) fun h0 => ?_
      · refine hl.eq_of_eventuallyEq hxV ht' (one_mem_signGroup _) (hse'.mono fun q hq => ?_)
        rw [← hq, h0, signAct_one, signAct_one]
      · refine hl.eq_of_eventuallyEq hxV ht' ht ((hse'.and hte).mono fun q hq => ?_)
        rw [← hq.1, h0, hq.2]
  obtain ⟨g, hg, hge⟩ := (hF i).exists_extension j V φ hl
  have hgr : IsRotation (g x) := isRotation_of_isFree (T := A.axes i) hV hg.continuousOn
    (fun r hr hf => by
      rw [hge r hr hf]
      exact (hF i).isRotation _ _ _ ⟨hVd hr, hf⟩ ⟨hm hr, (isFree_iff_of_isLift hl hr).2 hf⟩
        (ho r hr).symm) hxV
  have hlim : h x = star (g x) * (k (φ x) * g x) := by
    have := neBot_isFree (A.axes i) x
    have hgc := hg.continuousOn.continuousAt (hV.mem_nhds hxV)
    have hsc := (continuous_signAct s).continuousAt (x := x)
    have hsV : ∀ᶠ q in 𝓝 x, signAct s q ∈ V :=
      hsc.eventually (hV.mem_nhds (show signAct s x ∈ V by rwa [hsx]))
    have hgs : ContinuousAt (fun q => g (signAct s q)) x :=
      ContinuousAt.comp (f := signAct s) (by rwa [hsx]) hsc
    have hkc : ContinuousAt (fun q => k (φ q)) x := (hk.continuousOn.continuousAt
      ((A.isOpen_domain (κ j)).mem_nhds (hm hxV))).comp (hl.continuousAt hxV)
    have hlim : ContinuousAt (fun q => star (g (signAct s q)) * (k (φ q) * g q)) x :=
      (BifoldConnection.contDiff_star.continuous.continuousAt.comp hgs).mul (hkc.mul hgc)
    have hlim' := hlim.tendsto
    simp only [hsx] at hlim'
    refine tendsto_nhds_unique (l := 𝓝[{y | IsFree (A.axes i) y}] x)
      (((hh.continuousAt (hU.mem_nhds hxU)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      (hlim'.mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), nhdsWithin_le_nhds (hV.mem_nhds hxV),
      nhdsWithin_le_nhds hsV, nhdsWithin_le_nhds hte, self_mem_nhdsWithin]
      with q hqU hqV hqs hqt hqf
    have hls := isLift_signAct i hs
    have hsf : IsFree (A.axes i) (signAct s q) := (isFree_iff_of_isLift hls (hVd hqV)).2 hqf
    have hφf : A.IsRegularPoint (κ j) (φ q) := ⟨hm hqV, (isFree_iff_of_isLift hl hqV).2 hqf⟩
    have hφf' : A.IsRegularPoint (κ j) (φ (signAct s q)) :=
      ⟨hm hqs, (isFree_iff_of_isLift hl hqs).2 hsf⟩
    have hce : A.chart i (signAct s q) = A.chart i q := hls.2.2.2.2 q (hVd hqV)
    have hcφ : A.chart i q = A.chart (κ j) (φ (signAct s q)) := hce.symm.trans (ho _ hqs).symm
    rw [he q hqU ⟨hVd hqV, hqf⟩, frameTransition_eq hF (j := j) ⟨hVd hqV, hqf⟩
      ⟨hVd hqs, hsf⟩ hφf' hce.symm hcφ, hge _ hqs hsf, hge q hqV hqf, hkr (φ q) hφf, ← hqt]
    exact congrArg _ ((hF i).transition_mul j j q _ _ ⟨hVd hqV, hqf⟩ hφf hφf'
      (ho q hqV).symm hcφ).symm
  intro h0
  rw [h0] at hlim
  refine hk1 ?_
  calc k (φ x) = g x * (star (g x) * (k (φ x) * g x)) * star (g x) := by
        simp only [← mul_assoc]
        rw [mul_star_of_isRotation hgr, one_mul, mul_assoc, mul_star_of_isRotation hgr, mul_one]
    _ = 1 := by rw [← hlim, mul_one, mul_star_of_isRotation hgr]

/-- The bundle with given frames on all charts. -/
def bundleOfFrames (hF : ∀ i, IsChartFrame P i (F i)) : BifoldBundle A where
  transition := frameTransition hκ F
  isRotation i i' x x' hx hx' e := by
    have h := hκ.point_spec (A.chart i x)
    have hr := hκ.isRegularPoint hx
    exact isRotation_mul (isRotation_star ((hF i').isRotation _ _ _ hx' hr (e.symm.trans h.2.symm)))
      ((hF i).isRotation _ _ _ hx hr h.2.symm)
  transition_self i x hx :=
    ((hF i).isRotation _ _ _ hx (hκ.isRegularPoint hx) (hκ.point_spec _).2.symm).1
  transition_comp i i' i'' x x' x'' hx hx' hx'' e e' := by
    have h := (hκ.point_spec (A.chart i x)).2.symm
    have hr := hκ.isRegularPoint hx
    rw [frameTransition_eq hF hx' hx'' hr e' (e.symm.trans h), frameTransition_eq hF hx hx' hr e h,
      frameTransition_eq hF hx hx'' hr (e.trans e') h, mul_assoc, ← mul_assoc (F i' _ _ _),
      mul_star_of_isRotation ((hF i').isRotation _ _ _ hx' hr (e.symm.trans h)), one_mul]
  exists_extension _ _ _ _ hψ := exists_frameTransition_extension hF hψ
  nontrivial_action _ _ hx _ hs h1 hsx hst _ _ hU hxU hh he :=
    frameTransition_ne_one hF hx hs h1 hsx hst hU hxU hh he

/-- The frame of a chart `κ j`. -/
theorem isChartFrame_transition (P : BifoldBundle (A.part hκ)) (j : ι) :
    IsChartFrame P (κ j) (P.transition j) where
  isRotation k x y hx hy e := P.isRotation j k x y hx hy e
  transition_mul k l x y z hx hy hz e e' :=
    P.transition_comp j k l x y z hx hy hz e (e.symm.trans e')
  exists_extension k U ψ hψ := P.exists_extension j k U ψ hψ

/-- **A bundle over some charts of an atlas extends to all charts**, where the given charts cover
and the domains of the others are convex. -/
theorem exists_bundle_of_part (hi : κ.Injective) (hA : ∀ i ∉ range κ, Convex ℝ (A.domain i))
    (P : BifoldBundle (A.part hκ)) : ∃ Q : BifoldBundle A, ∀ j k x y,
      A.IsRegularPoint (κ j) x → A.IsRegularPoint (κ k) y → A.chart (κ j) x = A.chart (κ k) y →
        Q.transition (κ j) (κ k) x y = P.transition j k x y := by
  classical
  choose! G hG using fun i (hi : i ∉ range κ) => exists_isChartFrame P (hA i hi)
  let F : A.Index → ι → Coord n → Coord n → End3 := Function.extend κ P.transition G
  have hF' : ∀ j, F (κ j) = P.transition j := fun j => hi.extend_apply _ _ j
  have hF : ∀ i, IsChartFrame P i (F i) := fun i => by
    by_cases h : i ∈ range κ
    · obtain ⟨j, rfl⟩ := h
      exact hF' j ▸ isChartFrame_transition P j
    · rw [show F i = G i from Function.extend_apply' _ _ _ h]
      exact hG i h
  refine ⟨bundleOfFrames hF, fun j k x y hx hy e => ?_⟩
  refine (frameTransition_eq hF hx hy hy e e).trans ?_
  rw [hF', hF', P.transition_self k y hy, star_one, one_mul]

end InstantonWeb
