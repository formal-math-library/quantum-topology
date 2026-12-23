/-
Bifold bundles with given frames in more charts.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.InverseLifts
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionAtlas
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConvexFrames

/-!
# Bifold bundles with given frames

A bifold bundle is given by its changes of frames in the charts of an atlas.  Let another atlas have
these charts, or parts of them, and more.  Frames in the other charts which come near their points
from those of the bundle, up to smooth factors, give the bundle in the charts of this atlas.

## Main definitions

* `InstantonWeb.BifoldBundle.frame P i x`: the frame at the point `x` of the chart `i`.
* `InstantonWeb.BifoldBundle.IsFrameAt P f b g x`: frames in a chart of another atlas.

## Main results

* `InstantonWeb.BifoldBundle.IsFrameAt.isSmoothChange`: frames in two charts.
* `InstantonWeb.BifoldBundle.exists_isPart_of_frames`: the bundle with given frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open InstantonWeb.FlatModel (isRotation_one)

noncomputable section

namespace InstantonWeb.BifoldBundle

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A B : BifoldAtlas n I M S}

/-- A point of a chart over each point of the bifold. -/
private def base (A : BifoldAtlas n I M S) (p : M) : A.Index × Coord n :=
  ⟨(A.exists_chart p).choose, (A.exists_chart p).choose_spec.choose⟩

private theorem base_mem (p : M) : (base A p).2 ∈ A.domain (base A p).1 :=
  (A.exists_chart p).choose_spec.choose_spec.1

private theorem chart_base (p : M) : A.chart (base A p).1 (base A p).2 = p :=
  (A.exists_chart p).choose_spec.choose_spec.2

/-- Points over one point are free together. -/
theorem isRegularPoint_of_eq {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y) : A.IsRegularPoint j y :=
  ⟨hy, by_contra fun h => (A.chart_mem_iff i x hx.1).1 (e ▸ (A.chart_mem_iff j y hy).2 h) hx.2⟩

open scoped Classical in
/-- The change of frames to the point `x` of the chart `i` from the chosen point. -/
def frame (P : BifoldBundle A) (i : A.Index) (x : Coord n) : End3 :=
  if IsRotation (P.transition (base A (A.chart i x)).1 i (base A (A.chart i x)).2 x) then
    P.transition (base A (A.chart i x)).1 i (base A (A.chart i x)).2 x else 1

variable {P : BifoldBundle A}

theorem isRotation_frame (i : A.Index) (x : Coord n) : IsRotation (frame P i x) := by
  unfold frame
  split_ifs with h
  exacts [h, isRotation_one]

theorem transition_mul_frame {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) :
    P.transition i j x y * frame P i x = frame P j y := by
  have h1 {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) :
      A.IsRegularPoint (base A (A.chart i x)).1 (base A (A.chart i x)).2 :=
    isRegularPoint_of_eq hx (base_mem _) (chart_base _).symm
  rw [frame, if_pos (P.isRotation _ _ _ _ (h1 hx) hx (chart_base _)), frame,
    if_pos (P.isRotation _ _ _ _ (h1 hy) hy (chart_base _)), ← e]
  exact P.transition_comp _ _ _ _ _ _ (h1 hx) hx hy (chart_base _) e

variable {f : A.Index → B.Index} {O : Set M} {b c : B.Index} {g g' : Coord n → End3}
  {U V : Set (Coord n)} {φ ψ : Coord n → Coord n} {x : Coord n}

/-- Near the point `x` of the chart `b` the rotations `g` differ by a smooth factor from the frames
of the bundle in a chart of its atlas. -/
def IsFrameAt (P : BifoldBundle A) (f : A.Index → B.Index) (b : B.Index) (g : Coord n → End3)
    (x : Coord n) : Prop :=
  ∃ i U φ, B.IsLift b (f i) U φ ∧ x ∈ U ∧
    IsSmoothChange {y | IsFree (B.axes b) y} x (fun y => frame P i (φ y)) g

section

variable (hf : A.IsPart B f O) (hd : ∀ i, B.domain (f i) ⊆ A.domain i)
include hf hd

/-- Changes of charts in the other atlas. -/
theorem isLift_of_isPart {i j : A.Index} (h : B.IsLift (f i) (f j) U φ) :
    A.IsLift i j U φ :=
  ⟨h.1, h.2.1.trans (hd i), fun _ hr => hd j (h.2.2.1 hr), h.2.2.2.1, by
    simpa only [hf.chart_eq] using h.2.2.2.2⟩

/-- The frames of two charts of the atlas. -/
theorem isSmoothChange_frame {i j : A.Index} (hφ : B.IsLift b (f i) U φ)
    (hψ : B.IsLift b (f j) V ψ) (hx : x ∈ U) (hx' : x ∈ V) :
    IsSmoothChange {y | IsFree (B.axes b) y} x (fun y => frame P i (φ y))
      fun y => frame P j (ψ y) := by
  obtain ⟨W, θ, hθ', hxW, e⟩ := hφ.exists_quotient hψ hx hx'
  have hθ := isLift_of_isPart hf hd hθ'
  obtain ⟨q, Q⟩ := exists_isFrameChange P hθ
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 e
  refine ⟨U ∩ φ ⁻¹' W ∩ N, q ∘ φ, (hθ'.comp hφ).1.inter hNo, ⟨⟨hx, hxW⟩, hxN⟩,
    Q.contDiffOn.comp (hφ.2.2.2.1.mono fun y hy => hy.1.1) fun y hy => hy.1.2, fun y hy => ?_⟩
  obtain ⟨⟨⟨hyU, hyW⟩, hyN⟩, hyf⟩ := hy
  have h1 : A.IsRegularPoint i (φ y) := ⟨hd i (hφ.2.2.1 hyU), by
    simpa only [hf.axes_eq] using (isFree_iff_of_isLift hφ hyU).2 hyf⟩
  rw [Function.comp_apply, Q.apply_eq hyW h1.2]
  exact (transition_mul_frame h1 ⟨hθ.2.2.1 hyW, (isFree_iff_of_isLift hθ hyW).2 h1.2⟩
    (hθ.2.2.2.2 _ hyW).symm).trans (congrArg (frame P j) (hN y hyN))

/-- **Frames of two charts** differ by a smooth factor along changes of charts. -/
theorem IsFrameAt.isSmoothChange (hr : ∀ y, IsRotation (g y)) (hψ : B.IsLift b c V ψ) (hx : x ∈ V)
    (hg : IsFrameAt P f b g x) (hg' : IsFrameAt P f c g' (ψ x)) :
    IsSmoothChange {y | IsFree (B.axes b) y} x g (g' ∘ ψ) := by
  obtain ⟨i, U, φ, hφ, hxU, h1⟩ := hg
  obtain ⟨j, U', φ', hφ', hxU', W, k, hW, hxW, hk, h2⟩ := hg'
  refine ((h1.symm (fun _ => isRotation_frame _ _) hr).trans
    (isSmoothChange_frame hf hd hφ (hφ'.comp hψ) hxU ⟨hx, hxU'⟩)).trans
      ⟨V ∩ ψ ⁻¹' W, k ∘ ψ, hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 hW, ⟨hx, hxW⟩,
        hk.comp (hψ.2.2.2.1.mono inter_subset_left) fun y hy => hy.2, fun y hy => ?_⟩
  exact h2 _ ⟨hy.1.2, (isFree_iff_of_isLift hψ hy.1.1).2 hy.2⟩

/-- Stabilisers of order two act nontrivially in the frames `g`. -/
private theorem IsFrameAt.ne_one (hr : ∀ y, IsRotation (g y)) (hg : IsFrameAt P f b g x)
    {s : Fin n → ℤˣ} (hs : s ∈ signGroup (B.axes b)) (hs1 : s ≠ 1) (hsx : signAct s x = x)
    (hst : ∀ s' ∈ signGroup (B.axes b), signAct s' x = x → s' = 1 ∨ s' = s) {u : Coord n → End3}
    (hU : U ∈ 𝓝 x) (hu : ContinuousAt u x)
    (he : ∀ r ∈ U, IsFree (B.axes b) r → u r * g r = g (signAct s r)) : u x ≠ 1 := by
  have hD := BifoldConnection.dense_setOf_isFree (B.axes b)
  obtain ⟨i, V, φ, hφ, hxV, W, k, hW, hxW, hk, hkg⟩ := hg
  obtain ⟨k, hk, hkr, hkg⟩ := exists_smoothFactor (fun _ => isRotation_frame _ _) hr hD hW
    fun y hy => ⟨W, k, hW, hy, hk, hkg⟩
  obtain ⟨t, ht, ht1, htx, htt, e⟩ := hφ.exists_stabiliser hxV hs hs1 hsx hst
  rw [hf.axes_eq] at ht htt
  obtain ⟨q, Q⟩ := exists_isFrameChange P (isLift_signAct i ht)
  have hφx : φ x ∈ A.domain i := hd i (hφ.2.2.1 hxV)
  have hq1 : q (φ x) ≠ 1 := P.nontrivial_action i (φ x) hφx t ht ht1 htx htt _ q
    (A.isOpen_domain i) hφx Q.contDiffOn.continuousOn fun r hr hf => Q.apply_eq hr hf.2
  -- the smooth factor at the point conjugates the actions
  have hsc : Tendsto (signAct s) (𝓝 x) (𝓝 x) := (continuous_signAct s).tendsto' x x hsx
  have hkx := (hk.continuousOn.continuousAt (hW.mem_nhds hxW)).tendsto
  have hqx : Tendsto (fun y => q (φ y)) (𝓝 x) (𝓝 (q (φ x))) :=
    ((Q.contDiffOn.continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hφx)).tendsto).comp
      (hφ.continuousAt hxV)
  have key := tendsto_nhds_unique_of_frequently_eq ((hkx.comp hsc).mul hqx) (hu.tendsto.mul hkx) ?_
  · refine fun hu1 => hq1 (rotation_left_cancel (hkr x) ?_)
    rw [key, hu1, one_mul, mul_one]
  · refine (((e.and hU).and ((hφ.1.eventually_mem hxV).and ((hW.eventually_mem hxW).and
      (hsc.eventually (hW.eventually_mem hxW))))).and_frequently
        (mem_closure_iff_frequently.1 (hD x))).mono ?_
    rintro y ⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, hyf⟩
    have h6 : A.IsRegularPoint i (φ y) := ⟨hd i (hφ.2.2.1 h3), by
      simpa only [hf.axes_eq] using (isFree_iff_of_isLift hφ h3).2 hyf⟩
    have h7 := hkg _ ⟨h5, (isFree_iff_of_isLift (isLift_signAct b hs) (hφ.2.1 h3)).2 hyf⟩
    rw [← he y h2 hyf, ← hkg y ⟨h4, hyf⟩, h1, ← transition_mul_frame h6
      ⟨Q.isLift.2.2.1 h6.1, (isFree_iff_of_isLift Q.isLift h6.1).2 h6.2⟩
      (Q.isLift.2.2.2.2 _ h6.1).symm, ← Q.apply_eq h6.1 h6.2, ← mul_assoc, ← mul_assoc] at h7
    have h8 := congrArg (· * star (frame P i (φ y))) h7
    simpa only [mul_assoc, mul_star_of_isRotation (isRotation_frame i (φ y)), mul_one,
      Function.comp_apply] using h8

open scoped Classical in
/-- **The bundle with given frames.**  The frames `g b` are those of the bundle in its own charts,
and they differ by smooth factors along changes of charts.  At the points with stabilisers of order
two they come from the bundle. -/
theorem exists_isPart_of_frames (hi : Injective f) {g : B.Index → Coord n → End3}
    (hr : ∀ b y, IsRotation (g b y)) (hgf : ∀ i, g (f i) = frame P i)
    (hs : ∀ {b c V ψ x}, B.IsLift b c V ψ → x ∈ V →
      IsSmoothChange {y | IsFree (B.axes b) y} x (g b) (g c ∘ ψ))
    (ht : ∀ {b x s}, x ∈ B.domain b → s ∈ signGroup (B.axes b) →
      (∀ s' ∈ signGroup (B.axes b), signAct s' x = x → s' = 1 ∨ s' = s) →
        IsFrameAt P f b (g b) x) :
    ∃ R : BifoldBundle B, P.IsPart R f ∧ ∀ b c x y, B.IsRegularPoint b x → B.IsRegularPoint c y →
      B.chart b x = B.chart c y → R.transition b c x y = g c y * star (g b x) := by
  let T (b c : B.Index) : Coord n → Coord n → End3 :=
    if h : (∃ i, f i = b) ∧ ∃ j, f j = c then P.transition h.1.choose h.2.choose else
      fun x y => g c y * star (g b x)
  have hTf (i j) : T (f i) (f j) = P.transition i j := by
    have h : (∃ i', f i' = f i) ∧ ∃ j', f j' = f j := ⟨⟨i, rfl⟩, j, rfl⟩
    rw [show T (f i) (f j) = _ from dif_pos h, hi h.1.choose_spec, hi h.2.choose_spec]
  have hreg {i x} (hx : B.IsRegularPoint (f i) x) : A.IsRegularPoint i x :=
    ⟨hd i hx.1, hf.axes_eq i ▸ hx.2⟩
  have hT {b c : B.Index} {x y : Coord n} (hx : B.IsRegularPoint b x) (hy : B.IsRegularPoint c y)
      (e : B.chart b x = B.chart c y) : T b c x y = g c y * star (g b x) := by
    by_cases h : (∃ i, f i = b) ∧ ∃ j, f j = c
    · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := h
      rw [hf.chart_eq, hf.chart_eq] at e
      rw [hTf, hgf, hgf, ← transition_mul_frame (hreg hx) (hreg hy) e, mul_assoc,
        mul_star_of_isRotation (isRotation_frame i x), mul_one]
    · rw [show T b c = _ from dif_neg h]
  refine ⟨{
    transition := T
    isRotation := fun b c x y hx hy e => ?_
    transition_self := fun b x hx => ?_
    transition_comp := fun b c d x y z hx hy hz e e' => ?_
    exists_extension := fun b c U ψ hl => ?_
    nontrivial_action := fun b x hx s hs hs1 hsx hst U u hU hxU hu he => ?_ }, hTf,
    fun _ _ _ _ => hT⟩
  · rw [hT hx hy e]
    exact isRotation_mul (hr c y) (isRotation_star (hr b x))
  · rw [hT hx hx rfl, mul_star_of_isRotation (hr b x)]
  · rw [hT hx hy e, hT hy hz e', hT hx hz (e.trans e'), mul_assoc, ← mul_assoc (star (g c y)),
      (hr c y).1, one_mul]
  · obtain ⟨k, hk, -, he⟩ := exists_smoothFactor (hr b) (fun y => hr c (ψ y))
      (BifoldConnection.dense_setOf_isFree (B.axes b)) hl.1 fun x hx => hs hl hx
    refine ⟨k, hk, fun r hrU hrf => ?_⟩
    rw [hT ⟨hl.2.1 hrU, hrf⟩ ⟨hl.2.2.1 hrU, (isFree_iff_of_isLift hl hrU).2 hrf⟩
      (hl.2.2.2.2 r hrU).symm, ← he r ⟨hrU, hrf⟩, mul_assoc, mul_star_of_isRotation (hr b r),
      mul_one]
  · refine (ht hx hs hst).ne_one hf hd (hr b) hs hs1 hsx hst
      ((hU.inter (B.isOpen_domain b)).mem_nhds ⟨hxU, hx⟩)
      (hu.continuousAt (hU.mem_nhds hxU)) fun r hrU hrf => ?_
    have hl := isLift_signAct b hs
    rw [he r hrU.1 ⟨hrU.2, hrf⟩, hT ⟨hrU.2, hrf⟩ ⟨hl.2.2.1 hrU.2, (isFree_iff_of_isLift hl hrU.2).2
      hrf⟩ (hl.2.2.2.2 r hrU.2).symm, mul_assoc, (hr b r).1, mul_one]

end

end InstantonWeb.BifoldBundle
