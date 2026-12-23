/-
The product rule for fields of linear maps between bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Difference
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# The product rule for fields of linear maps over orbifolds

At a singular point the sections over an orbifold do not see a field of linear maps between the
fibres of two bundles.  So a field is smooth if it carries all smooth sections on the manifold over
the orbifold to smooth sections.  Then the covariant derivative of the image of a section is the
image of its covariant derivative, up to a field of linear maps.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.deriv_cover_move`: derivatives of sections on the manifold
  which correspond under a move.
* `FurtherProofs.Orbifold.MetricBundle.exists_deriv_field`: the term of order zero, which is
  measurable and bounded on compact sets.
* `FurtherProofs.Orbifold.MetricBundle.exists_deriv_field_of_isCompact`: the same for fields which
  commute with the covariant derivatives off a compact set.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' W} {m : Move I X} {y : Cover I X}

/-- **Sections on the manifold whose readings correspond under a move** have the same derivatives at
matched points. -/
theorem deriv_cover_move {u v : Cover I X → V} {k : T.cover.Index} (h : IsMatched m y)
    (hk : y ∈ T.cover.source k) (hu : F.cover.IsDiffAt u y) (hv : F.cover.IsDiffAt v (move m y))
    (huv : F.cover.read (T.carry m k) v ∘ move m =ᶠ[𝓝 y] F.cover.read k u) (i : Fin n) :
    F.cover.deriv i v (move m y) = F.cover.deriv i u y := by
  have hk' := T.mem_source_carry h.1 hk
  have h1 : frameDeriv T.cover.frame i (F.cover.read (T.carry m k) v) (move m y) =
      frameDeriv T.cover.frame i (F.cover.read k u) y := by
    rw [frameDeriv, frameDeriv, ← huv.mfderiv_eq, mfderiv_comp y
      ((InstantonKnot.MetricBundle.isDiffAt_iff hk').1 hv) (((contMDiffOn_move m).contMDiffAt
        ((move m).open_source.mem_nhds h.1)).mdifferentiableAt (by simp)), ← T.mfderiv_frame i h]
    rfl
  have h2 : F.cover.read (T.carry m k) v (move m y) = F.cover.read k u y := huv.self_of_nhds
  refine (F.cover.turn k y).injective ?_
  rw [← F.turn_carry h hk, InstantonKnot.MetricBundle.turn_deriv hk' hv, F.turn_carry h hk,
    InstantonKnot.MetricBundle.turn_deriv hk hu, h1, F.form_carry i h hk, h2]

variable [I.Boundaryless] {Y : X → V →L[ℝ] W}
  (hY : ∀ u : Cover I X → V, F.cover.IsSmooth u → F'.cover.IsSmooth fun y => Y (proj y) (u y))
include hY

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The images of sections which correspond under a move correspond. -/
private theorem read_field_eventuallyEq {u v : Cover I X → V} {k : T.cover.Index}
    {l : T'.cover.Index} (h : y ∈ (move m).source) (hk : y ∈ T.cover.source k)
    (hl : y ∈ T'.cover.source l) (hu : F.cover.IsSmooth u) (hv : F.cover.IsSmooth v)
    (huv : F.cover.read (T.carry m k) v ∘ move m =ᶠ[𝓝 y] F.cover.read k u) :
    F'.cover.read (T'.carry m l) (fun z => Y (proj z) (v z)) ∘ move m =ᶠ[𝓝 y]
      F'.cover.read l fun z => Y (proj z) (u z) := by
  obtain ⟨O, hO, hOo, hyO⟩ : ∃ O : Set (Cover I X), (∀ z ∈ O,
      ((F.cover.read (T.carry m k) v ∘ move m) z = F.cover.read k u z ∧ z ∈ (move m).source) ∧
        z ∈ T.cover.source k ∧ z ∈ T'.cover.source l) ∧ IsOpen O ∧ y ∈ O :=
    eventually_nhds_iff.1 <| by
      filter_upwards [huv, (move m).open_source.mem_nhds h, (T.cover.isOpen_source k).mem_nhds hk,
        (T'.cover.isOpen_source l).mem_nhds hl] with z h1 h2 h3 h4 using ⟨⟨h1, h2⟩, h3, h4⟩
  have h1 : EqOn (F'.cover.read (T'.carry m l) (fun z => Y (proj z) (v z)) ∘ move m)
      (F'.cover.read l fun z => Y (proj z) (u z)) O := by
    refine EqOn.of_subset_closure (s := O ∩ regular) (fun z hz => ?_)
      ((hY v hv (T'.carry m l)).continuousOn.comp ((move m).continuousOn.mono fun z hz =>
        (hO z hz).1.2) fun z hz => T'.mem_source_carry (hO z hz).1.2 (hO z hz).2.2)
      ((hY u hu l).continuousOn.mono fun z hz => (hO z hz).2.2) inter_subset_left
      (dense_regular.open_subset_closure_inter hOo)
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hO z hz.1
    have hz' : IsMatched m z := ⟨h3, .inl hz.2⟩
    have h6 : v (move m z) = u z := (F.cover.turn k z).injective <| by
      conv_lhs => rw [← F.turn_carry hz' h4]
      exact h2
    simp only [Function.comp_apply, InstantonKnot.MetricBundle.read, F'.turn_carry hz' h5,
      proj_move m h3, h6]
  exact eventually_of_mem (hOo.mem_nhds hyO) h1

variable [MeasurableSpace X] [BorelSpace X] {S : X → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ i (y : Cover I X), T'.cover.frame i y = ∑ l, S (proj y) i l • T.cover.frame l y)
  (hSm : ∀ i l, StronglyMeasurable fun x => S x i l)
  (hSb : ∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i l, |S x i l| ≤ C)
include hS hSm hSb

/-- **The product rule for fields of linear maps**, for any two metrics, on the manifold over the
orbifold. -/
theorem exists_deriv_field : ∃ R : Fin n → X → V →L[ℝ] W, (∀ i, StronglyMeasurable (R i)) ∧
    (∀ K, IsCompact K → ∃ C, ∀ x ∈ K, ∀ i, ‖R i x‖ ≤ C) ∧
      ∀ y (u : Cover I X → V), F.cover.IsDiffAt u y →
        F'.cover.IsDiffAt (fun z => Y (proj z) (u z)) y ∧
          ∀ i, F'.cover.deriv i (fun z => Y (proj z) (u z)) y =
            ∑ l, S (proj y) i l • Y (proj y) (F.cover.deriv l u y) + R i (proj y) (u y) := by
  obtain ⟨R, hR, hRb, hd⟩ := InstantonKnot.MetricBundle.exists_deriv_field (F := F.cover)
    (F' := F'.cover) (S := S ∘ proj) hS
    (fun i l => (hSm i l).comp_measurable continuous_proj.measurable) (fun K hK =>
      (hSb _ (hK.image continuous_proj)).imp fun C hC x hx => hC _ (mem_image_of_mem _ hx)) hY
  -- the field is one on the orbifold
  have key (i : Fin n) (y : Cover I X) : R i y = R i (lift (proj y)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    have h := isMatched_base y
    set z : Cover I X := lift (proj y)
    have hk := T.cover.mem_source_index z
    have hl := T'.cover.mem_source_index z
    have hk' := T.mem_source_carry h.1 hk
    obtain ⟨u, hu, h1⟩ := F.cover.exists_read_eventuallyEq hk (F.cover.turn (T.cover.index z) z p)
    obtain ⟨v, hv, h2⟩ := F.cover.exists_read_eventuallyEq hk' (F.cover.turn (T.cover.index z) z p)
    have h3 : F.cover.read (T.carry (base y) (T.cover.index z)) v ∘ move (base y) =ᶠ[𝓝 z]
        F.cover.read (T.cover.index z) u := by
      filter_upwards [h1, ((move (base y)).continuousAt h.1).eventually h2] with w h1 h2
      exact h2.trans h1.symm
    have hu0 : u z = p := (F.cover.turn _ z).injective h1.self_of_nhds
    have hv0 : v (move (base y) z) = p := (F.cover.turn (T.cover.index z) z).injective <| by
      conv_lhs => rw [← F.turn_carry h hk]
      exact h2.self_of_nhds
    have h4 (i) := deriv_cover_move h hk (hu.isDiffAt z) (hv.isDiffAt _) h3 i
    have h5 := deriv_cover_move h hl ((hY u hu).isDiffAt z) ((hY v hv).isDiffAt _)
      (read_field_eventuallyEq hY h.1 hk hl hu hv h3) i
    rw [(hd _ v (hv.isDiffAt _)).2 i, (hd _ u (hu.isDiffAt _)).2 i] at h5
    have hp : proj (move (base y) z) = proj z := proj_move _ h.1
    simp only [h4, hu0, hv0, Function.comp_apply, hp, add_right_inj] at h5
    exact (congrArg (R i · p) (move_base y)).symm.trans h5
  refine ⟨fun i x => R i (lift x), fun i => (hR i).comp_measurable measurable_lift,
    fun K hK => ?_, fun y u hu => ⟨(hd y u hu).1, fun i => ?_⟩⟩
  · obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
    obtain ⟨C, hC⟩ := hRb L hL
    refine ⟨C, fun x hx i => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hKL hx
    exact (congrArg norm (key i y)).symm.trans_le (hC y (interior_subset hy) i)
  · exact ((hd y u hu).2 i).trans (congrArg (fun L : V →L[ℝ] W => _ + L (u y)) (key i y))

/-- The term of order zero vanishes where the covariant derivatives agree. -/
theorem exists_deriv_field_of_isCompact {K : Set X} (hK : IsCompact K)
    (h : ∀ y, proj y ∉ K → ∀ u, F.cover.IsSmooth u → ∀ i, F'.cover.deriv i
      (fun z => Y (proj z) (u z)) y = ∑ l, S (proj y) i l • Y (proj y) (F.cover.deriv l u y)) :
    ∃ R : Fin n → X → V →L[ℝ] W, (∀ i, StronglyMeasurable (R i)) ∧ (∃ C, ∀ x i, ‖R i x‖ ≤ C) ∧
      (∀ x ∉ K, ∀ i, R i x = 0) ∧ ∀ y (u : Cover I X → V), F.cover.IsDiffAt u y → ∀ i,
        F'.cover.deriv i (fun z => Y (proj z) (u z)) y =
          ∑ l, S (proj y) i l • Y (proj y) (F.cover.deriv l u y) + R i (proj y) (u y) := by
  obtain ⟨R, hR, hRb, hd⟩ := exists_deriv_field hY hS hSm hSb
  have h0 (x) (hx : x ∉ K) (i) : R i x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    set y : Cover I X := lift x
    have hy : proj y = x := proj_lift x
    obtain ⟨u, hu, h1⟩ := F.cover.exists_read_eventuallyEq (T.cover.mem_source_index y)
      (F.cover.turn (T.cover.index y) y v)
    have h2 : u y = v := (F.cover.turn (T.cover.index y) y).injective h1.self_of_nhds
    have h3 := (hd y u (hu.isDiffAt y)).2 i
    rw [h y (hy.symm ▸ hx) u hu, left_eq_add, h2, hy] at h3
    exact h3
  obtain ⟨C, hC⟩ := hRb K hK
  refine ⟨R, hR, ⟨max C 0, fun x i => ?_⟩, h0, fun y u hu => (hd y u hu).2⟩
  by_cases hx : x ∈ K
  · exact (hC x hx i).trans (le_max_left _ _)
  · rw [h0 x hx, norm_zero]
    exact le_max_right _ _

end FurtherProofs.Orbifold.MetricBundle
