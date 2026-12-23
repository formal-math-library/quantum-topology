/-
Sections over orbifolds which are smooth at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# Smoothness of sections over orbifolds at a point

A section over an orbifold is smooth at a point if it is so at the chosen point over it, on the
manifold.  Then it is smooth at each other point over it as well, and the derivatives there are the
same: near regular points the moves carry the readings to each other, and the other points are
limits of these.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothAt`: smoothness of a section at a point.
* `FurtherProofs.Orbifold.MetricBundle.IsDiffAt`: continuous differentiability at a point.
* `FurtherProofs.Orbifold.MetricBundle.IsContinuousAt`: continuity along the regular points.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmoothAt_proj`: smoothness at any point of the manifold.
* `FurtherProofs.Orbifold.MetricBundle.IsDiffAt.deriv_proj`: the derivatives there.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

namespace OrbifoldSpace

variable {m : Move I X} {y : Cover I X}

theorem map_proj_nhds (y : Cover I X) : map proj (𝓝 y) = 𝓝 (proj y) :=
  isOpenMap_proj.map_nhds_eq continuous_proj.continuousAt

/-- Moves keep the regular points. -/
theorem map_move_nhdsWithin (h : y ∈ (move m).source) :
    map (move m) (𝓝[regular] y) = 𝓝[regular] (move m y) := by
  rw [← (move m).map_nhdsWithin_preimage_eq h]
  refine congrArg _ (nhdsWithin_eq_nhdsWithin h (move m).open_source ?_)
  ext z
  exact ⟨fun hz => ⟨(move_mem_regular_iff m hz.2).2 hz.1, hz.2⟩,
    fun hz => ⟨(move_mem_regular_iff m hz.2).1 hz.1, hz.2⟩⟩

private theorem eventually_continuousAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : WithTop ℕ∞} {g : Cover I X → W} (hg : ContMDiffAt I 𝓘(ℝ, W) a g y) :
    ∀ᶠ z in 𝓝 y, ContinuousAt g z :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hg.of_le zero_le)).mono
    fun _ h => h.continuousAt

variable [I.Boundaryless]

instance neBot_nhdsWithin_regular : (𝓝[regular] y).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (dense_regular y)

/-- Functions which are continuous near a point agree there if they agree at regular points. -/
theorem eventuallyEq_of_regular {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g h : Cover I X → Z}
    (hg : ∀ᶠ z in 𝓝 y, ContinuousWithinAt g regular z)
    (hh : ∀ᶠ z in 𝓝 y, ContinuousWithinAt h regular z) (he : g =ᶠ[𝓝[regular] y] h) :
    g =ᶠ[𝓝 y] h := by
  filter_upwards [hg, hh, (eventually_nhdsWithin_iff.1 he).eventually_nhds] with z hgz hhz hz
  exact tendsto_nhds_unique hgz
    (hhz.tendsto.congr' (EventuallyEq.symm (eventually_nhdsWithin_iff.2 hz)))

/-- Smooth functions agree near a point if they agree at regular points. -/
theorem eventuallyEq_of_contMDiffAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a b : WithTop ℕ∞} {g h : Cover I X → W} (hg : ContMDiffAt I 𝓘(ℝ, W) a g y)
    (hh : ContMDiffAt I 𝓘(ℝ, W) b h y) (he : g =ᶠ[𝓝[regular] y] h) : g =ᶠ[𝓝 y] h :=
  eventuallyEq_of_regular ((eventually_continuousAt hg).mono fun _ h => h.continuousWithinAt)
    ((eventually_continuousAt hh).mono fun _ h => h.continuousWithinAt) he

end OrbifoldSpace

namespace MetricBundle

variable (F : MetricBundle T V) {f : X → V} {x : X} {m : Move I X} {y : Cover I X}
  {k l : T.cover.Index}

/-- The section `f` is smooth at `x`. -/
def IsSmoothAt (f : X → V) (x : X) : Prop := F.cover.IsSmoothAt (f ∘ proj) (lift x)

/-- The section `f` is continuously differentiable at `x`, hence near `x`. -/
def IsDiffAt (f : X → V) (x : X) : Prop :=
  ContMDiffAt I 𝓘(ℝ, V) 1 (F.cover.read (T.cover.index (lift x)) (f ∘ proj)) (lift x)

/-- The section `f` is continuous at `x`, where only the regular points near `x` are considered. -/
def IsContinuousAt (f : X → V) (x : X) : Prop :=
  ContinuousWithinAt (F.cover.read (T.cover.index (lift x)) (f ∘ proj)) regular (lift x)

variable {F}

theorem IsSmoothAt.isDiffAt (hf : F.IsSmoothAt f x) : F.IsDiffAt f x :=
  ContMDiffAt.of_le hf (by simp)

private theorem read_congr {g : X → V} (h : g =ᶠ[𝓝 x] f) (k : T.cover.Index) :
    F.cover.read k (g ∘ proj) =ᶠ[𝓝 (lift x)] F.cover.read k (f ∘ proj) :=
  (continuous_proj.continuousAt.eventually (by rwa [proj_lift])).mono fun y hy =>
    congrArg (F.cover.turn k y) hy

/-- Smoothness at a point depends on the section near the point. -/
theorem IsSmoothAt.congr_of_eventuallyEq {g : X → V} (hf : F.IsSmoothAt f x) (h : g =ᶠ[𝓝 x] f) :
    F.IsSmoothAt g x :=
  ContMDiffAt.congr_of_eventuallyEq hf (read_congr h _)

theorem IsDiffAt.congr_of_eventuallyEq {g : X → V} (hf : F.IsDiffAt f x) (h : g =ᶠ[𝓝 x] f) :
    F.IsDiffAt g x :=
  ContMDiffAt.congr_of_eventuallyEq hf (read_congr h _)

theorem IsDiffAt.isContinuousAt (hf : F.IsDiffAt f x) : F.IsContinuousAt f x :=
  (ContMDiffAt.continuousAt hf).continuousWithinAt

theorem IsSmooth.isSmoothAt (hf : F.IsSmooth f) (x : X) : F.IsSmoothAt f x :=
  InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hf _

/-- At regular points a move carries a section to itself. -/
private theorem read_eventuallyEq_regular (h : y ∈ (move m).source) (hk : y ∈ T.cover.source k) :
    F.cover.read (T.carry m k) (f ∘ proj) ∘ move m =ᶠ[𝓝[regular] y]
      F.cover.read k (f ∘ proj) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (((move m).open_source.inter (T.cover.isOpen_source k)).mem_nhds ⟨h, hk⟩)] with z hz hz'
  exact read_carry ⟨hz'.1, .inl hz⟩ hz'.2 f

private theorem continuousWithinAt_carry (h : IsMatched m y) (hk : y ∈ T.cover.source k) :
    ContinuousWithinAt (F.cover.read (T.carry m k) (f ∘ proj)) regular (move m y) ↔
      ContinuousWithinAt (F.cover.read k (f ∘ proj)) regular y := by
  rw [ContinuousWithinAt, ContinuousWithinAt, ← map_move_nhdsWithin h.1, tendsto_map'_iff,
    read_carry h hk f]
  exact tendsto_congr' (read_eventuallyEq_regular h.1 hk)

variable [FiniteDimensional ℝ V]

private theorem continuousWithinAt_change {s : Set (Cover I X)} (hk : y ∈ T.cover.source k)
    (hl : y ∈ T.cover.source l) (hf : ContinuousWithinAt (F.cover.read l (f ∘ proj)) s y) :
    ContinuousWithinAt (F.cover.read k (f ∘ proj)) s y := by
  have h := (F.cover.contMDiffAt_change hk hl).continuousAt.continuousWithinAt.clm_apply hf
  simpa only [InstantonKnot.MetricBundle.change_read] using h

/-- Continuity along the regular points does not depend on the point of the fibre. -/
theorem isContinuousAt_proj (hk : y ∈ T.cover.source k) : F.IsContinuousAt f (proj y) ↔
    ContinuousWithinAt (F.cover.read k (f ∘ proj)) regular y := by
  have h1 := isMatched_base y
  have hl := T.cover.mem_source_index (lift (proj y))
  have h2 := T.mem_source_carry h1.1 hl
  have h3 := continuousWithinAt_carry (F := F) (f := f) h1 hl
  rw [move_base] at h2 h3
  exact ⟨fun h => continuousWithinAt_change hk h2 (h3.2 h),
    fun h => h3.1 (continuousWithinAt_change h2 hk h)⟩

private theorem eventually_continuousWithinAt (hk : y ∈ T.cover.source k)
    (hf : ∀ᶠ x in 𝓝 (proj y), F.IsContinuousAt f x) :
    ∀ᶠ z in 𝓝 y, ContinuousWithinAt (F.cover.read k (f ∘ proj)) regular z := by
  filter_upwards [continuous_proj.continuousAt.eventually hf,
    (T.cover.isOpen_source k).mem_nhds hk] with z hz hkz using (isContinuousAt_proj hkz).1 hz

private theorem eventually_isContinuousAt {a : WithTop ℕ∞} (hk : y ∈ T.cover.source k)
    (hf : ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read k (f ∘ proj)) y) :
    ∀ᶠ x in 𝓝 (proj y), F.IsContinuousAt f x := by
  rw [← map_proj_nhds, eventually_map]
  filter_upwards [eventually_continuousAt hf, (T.cover.isOpen_source k).mem_nhds hk] with z hz hkz
  exact (isContinuousAt_proj hkz).2 hz.continuousWithinAt

variable [I.Boundaryless]

/-- A section which is continuous near a point is smooth there if it is given by a smooth function
at the regular points. -/
theorem contMDiffAt_read_of_regular {a : WithTop ℕ∞} {g : Cover I X → V}
    (hk : y ∈ T.cover.source k) (hf : ∀ᶠ x in 𝓝 (proj y), F.IsContinuousAt f x)
    (hg : ContMDiffAt I 𝓘(ℝ, V) a g y) (h : F.cover.read k (f ∘ proj) =ᶠ[𝓝[regular] y] g) :
    ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read k (f ∘ proj)) y :=
  hg.congr_of_eventuallyEq (eventuallyEq_of_regular (eventually_continuousWithinAt hk hf)
    ((eventually_continuousAt hg).mono fun _ h => h.continuousWithinAt) h)

/-- If a section is continuous near a point, then each move carries its readings to each other. -/
private theorem read_eventuallyEq (h : y ∈ (move m).source) (hk : y ∈ T.cover.source k)
    (hf : ∀ᶠ x in 𝓝 (proj y), F.IsContinuousAt f x) :
    F.cover.read (T.carry m k) (f ∘ proj) ∘ move m =ᶠ[𝓝 y] F.cover.read k (f ∘ proj) := by
  refine eventuallyEq_of_regular ?_ (eventually_continuousWithinAt hk hf)
    (read_eventuallyEq_regular h hk)
  filter_upwards [continuous_proj.continuousAt.eventually hf, (move m).open_source.mem_nhds h,
    (T.cover.isOpen_source k).mem_nhds hk] with z hz hm hkz
  rwa [← proj_move m hm, isContinuousAt_proj (T.mem_source_carry hm hkz), ContinuousWithinAt,
    ← map_move_nhdsWithin hm, tendsto_map'_iff] at hz

/-- Smoothness is carried by moves. -/
private theorem contMDiffAt_read_move_iff {a : WithTop ℕ∞} (ha : a ≤ ∞) (h : y ∈ (move m).source)
    (hk : y ∈ T.cover.source k) :
    ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read (T.carry m k) (f ∘ proj)) (move m y) ↔
      ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read k (f ∘ proj)) y := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have h1 := eventually_isContinuousAt (T.mem_source_carry h hk) hf
    rw [proj_move m h] at h1
    exact (hf.comp y (((contMDiffOn_move m).contMDiffAt
      ((move m).open_source.mem_nhds h)).of_le ha)).congr_of_eventuallyEq
        (read_eventuallyEq h hk h1).symm
  · have h1 := read_eventuallyEq h hk (eventually_isContinuousAt hk hf)
    have h2 := (move m).map_source h
    have h3 : Tendsto (move m).symm (𝓝 (move m y)) (𝓝 y) := by
      have := (move m).continuousAt_symm h2
      rwa [ContinuousAt, (move m).left_inv h] at this
    refine (hf.comp_of_eq (((contMDiffOn_move_symm m).contMDiffAt
      ((move m).open_target.mem_nhds h2)).of_le ha) ((move m).left_inv h)).congr_of_eventuallyEq ?_
    filter_upwards [h3.eventually h1, (move m).open_target.mem_nhds h2] with z hz hz'
    rwa [Function.comp_apply, (move m).right_inv hz'] at hz

/-- Smoothness at the chosen point over the image of `y` is smoothness at `y`. -/
private theorem contMDiffAt_read_lift_iff {a : WithTop ℕ∞} (ha : a ≤ ∞)
    (hk : y ∈ T.cover.source k) : ContMDiffAt I 𝓘(ℝ, V) a
      (F.cover.read (T.cover.index (lift (proj y))) (f ∘ proj)) (lift (proj y)) ↔
        ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read k (f ∘ proj)) y := by
  have h1 := T.cover.mem_source_index (lift (proj y))
  have h2 := T.mem_source_carry (lift_mem_source y) h1
  rw [← contMDiffAt_read_move_iff ha (lift_mem_source y) h1]
  rw [move_base] at h2 ⊢
  have h3 {k l : T.cover.Index} (hk : y ∈ T.cover.source k) (hl : y ∈ T.cover.source l)
      (hf : ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read l (f ∘ proj)) y) :
      ContMDiffAt I 𝓘(ℝ, V) a (F.cover.read k (f ∘ proj)) y := by
    simpa only [InstantonKnot.MetricBundle.change_read] using
      ((F.cover.contMDiffAt_change hk hl).of_le ha).clm_apply hf
  exact ⟨h3 hk h2, h3 h2 hk⟩

/-- **A section is smooth at a point if it is so at any point of the manifold over it.** -/
theorem isSmoothAt_proj : F.IsSmoothAt f (proj y) ↔ F.cover.IsSmoothAt (f ∘ proj) y :=
  contMDiffAt_read_lift_iff le_rfl (T.cover.mem_source_index y)

theorem isDiffAt_proj (hk : y ∈ T.cover.source k) : F.IsDiffAt f (proj y) ↔
    ContMDiffAt I 𝓘(ℝ, V) 1 (F.cover.read k (f ∘ proj)) y :=
  contMDiffAt_read_lift_iff (by simp) hk

theorem IsDiffAt.cover (hf : F.IsDiffAt f (proj y)) : F.cover.IsDiffAt (f ∘ proj) y :=
  ((isDiffAt_proj (T.cover.mem_source_index y)).1 hf).mdifferentiableAt one_ne_zero

/-- Differentiability is an open condition. -/
theorem IsDiffAt.eventually (hf : F.IsDiffAt f x) : ∀ᶠ z in 𝓝 x, F.IsDiffAt f z := by
  have : IsManifold I 1 (Cover I X) := IsManifold.of_le (n := ∞) (by simp)
  rw [← proj_lift (I := I) x, ← map_proj_nhds, eventually_map]
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf,
    (T.cover.isOpen_source _).mem_nhds (T.cover.mem_source_index (lift x))] with y hy hk
  exact (isDiffAt_proj hk).2 hy

theorem IsSmoothAt.eventually_isDiffAt (hf : F.IsSmoothAt f x) : ∀ᶠ z in 𝓝 x, F.IsDiffAt f z :=
  hf.isDiffAt.eventually

/-- The derivatives at matched points agree. -/
theorem IsDiffAt.deriv_move (hf : F.IsDiffAt f (proj y)) (h : IsMatched m y) (i : Fin n) :
    F.cover.deriv i (f ∘ proj) (move m y) = F.cover.deriv i (f ∘ proj) y := by
  set k := T.cover.index y
  have hk := T.cover.mem_source_index y
  have hk' := T.mem_source_carry h.1 hk
  have hf' : F.IsDiffAt f (proj (move m y)) := by rwa [proj_move m h.1]
  have h1 := read_eventuallyEq h.1 hk (eventually_isContinuousAt hk ((isDiffAt_proj hk).1 hf))
  have h2 : frameDeriv T.cover.frame i (F.cover.read (T.carry m k) (f ∘ proj)) (move m y) =
      frameDeriv T.cover.frame i (F.cover.read k (f ∘ proj)) y := by
    rw [frameDeriv, frameDeriv, ← h1.mfderiv_eq, mfderiv_comp y
      (((isDiffAt_proj hk').1 hf').mdifferentiableAt one_ne_zero)
      (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds h.1)).mdifferentiableAt
        (by simp)), ← T.mfderiv_frame i h]
    rfl
  refine (F.cover.turn k y).injective ?_
  rw [← F.turn_carry h hk, InstantonKnot.MetricBundle.turn_deriv hk' hf'.cover, F.turn_carry h hk,
    InstantonKnot.MetricBundle.turn_deriv hk hf.cover, h2, F.form_carry i h hk, read_carry h hk]

/-- **The derivative at a point is the one at any point of the manifold over it.** -/
theorem IsDiffAt.deriv_proj (hf : F.IsDiffAt f (proj y)) (i : Fin n) :
    F.cover.deriv i (f ∘ proj) y = F.deriv i f (proj y) := by
  have h := IsDiffAt.deriv_move (by rwa [proj_lift]) (isMatched_base y) i
  rwa [move_base] at h

/-- Near a point of differentiability the derivative is that on the manifold. -/
theorem IsDiffAt.deriv_eventuallyEq (hf : F.IsDiffAt f (proj y)) (i : Fin n) :
    F.deriv i f ∘ proj =ᶠ[𝓝 y] F.cover.deriv i (f ∘ proj) := by
  filter_upwards [continuous_proj.continuousAt.eventually hf.eventually] with z hz
  exact (hz.deriv_proj i).symm

end MetricBundle

end FurtherProofs.Orbifold
