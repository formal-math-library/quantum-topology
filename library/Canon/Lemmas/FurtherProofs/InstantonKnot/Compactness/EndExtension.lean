/-
Extension of gauge transformations along cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.OuterExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.CylinderTube

/-!
# Extending gauge transformations along a cylindrical end

A cylindrical end contains a tube which goes to infinity, and there is a gauge along the tube.  So
if all components of a manifold have ends, gauge transformations which are defined near a small hole
extend to the whole complement of the hole.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.isSmoothAt_iff`: smooth sections on an end in a
  gauge of the slice.
* `FurtherProofs.InstantonKnot.IsEndSystem.hasOuterExtension`: extension from small holes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)}

/-- **Smooth sections on an end** in a gauge of the slice. -/
theorem MetricFrame.End.isSmoothAt_iff {e : T.End J} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {F' : MetricBundle e.frame V} (hF : F'.cylinder.IsIdentification F e.map) {l : e.frame.Index}
    {x : M} (hx : x ∈ e.map.target) (hl : (e.map.symm x).2 ∈ e.frame.source l) (v : M → V) :
    F.IsSmoothAt v x ↔
      ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => F'.turn l (e.map.symm y).2 (v y)) x := by
  set p := e.map.symm x with hp
  have hps : p ∈ e.map.source := e.map.map_target hx
  have hpx : e.map p = x := e.map.right_inv hx
  have h1 := hF.contMDiffAt_read_comp_iff (f := v) hps (T.mem_source_index (e.map p))
    (show p ∈ e.frame.cylinder.source l from hl)
  rw [hpx] at h1
  refine h1.symm.trans ⟨fun h => ?_, fun h => ?_⟩
  · refine (ContMDiffAt.comp x h (hpx ▸ hF.contMDiffAt_symm hps)).congr_of_eventuallyEq ?_
    filter_upwards [e.map.open_target.mem_nhds hx] with y hy
    exact congrArg (fun z => F'.turn l (e.map.symm y).2 (v z)) (e.map.right_inv hy).symm
  · rw [← hpx] at h
    refine (ContMDiffAt.comp p h (hF.contMDiffAt hps)).congr_of_eventuallyEq ?_
    filter_upwards [e.map.open_source.mem_nhds hps] with q hq
    exact congrArg (fun z : ℝ × e.Slice => F'.turn l z.2 (v (e.map q))) (e.map.left_inv hq).symm

variable [FiniteDimensional ℝ E'] [J.Boundaryless]

/-- Gauge transformations extend from small holes at some points of a cylindrical end which goes to
infinity. -/
private theorem exists_hasOuterExtension {e : T.End J}
    (he : ∀ c : ℝ, 0 < c → IsClosed (e.map '' {p | c ≤ e.sign * p.1})) {F : QuaternionBundle T}
    {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.toMetricBundle.IsIdentification F.toMetricBundle e.map) {y₀ : e.Slice}
    {V : Set e.Slice} (hV : V ∈ 𝓝 y₀) :
    ∃ x ∈ e.map.target, (e.map.symm x).2 ∈ V ∧ F.HasOuterExtension x := by
  set l := e.frame.index y₀
  have hss (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  -- the end with positive times
  let r : (ℝ × e.Slice) ≃ₜ (ℝ × e.Slice) :=
    { toFun := fun p => (e.sign * p.1, p.2)
      invFun := fun p => (e.sign * p.1, p.2)
      left_inv := fun p => Prod.ext (hss _) rfl
      right_inv := fun p => Prod.ext (hss _) rfl }
  have hr (p : ℝ × e.Slice) : r p = (e.sign * p.1, p.2) := rfl
  let j := r.toOpenPartialHomeomorph.trans e.map
  have hrs : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      fun p : ℝ × e.Slice => (e.sign * p.1, p.2) :=
    (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  have hjs (p : ℝ × e.Slice) : p ∈ j.source ↔ 0 < p.1 := by
    simp [j, e.mem_source_map, hr, hss]
  have hjt : j.target = e.map.target := by simp [j]
  have hc (c : ℝ) (hc : 0 < c) : IsClosed (j '' {p | c ≤ p.1}) := by
    convert he c hc using 1
    ext x
    refine ⟨fun ⟨p, hp, hpx⟩ => ⟨r p, ?_, hpx⟩, fun ⟨p, hp, hpx⟩ => ⟨r p, hp, ?_⟩⟩
    · exact hp.trans_eq (hss _).symm
    · exact (congrArg e.map (r.left_inv p : r (r p) = p)).trans hpx
  obtain ⟨c, hc, hc'⟩ := PropertyP.exists_isTube_of_end (I := I) (G := TrivialGroup M) (J := J)
    (j := j) (fun p hp => ((hF.contMDiffAt hp.2).comp p (hrs p)).contMDiffWithinAt)
    (fun x hx => (hrs.contMDiffAt.comp x (hF.contMDiffOn_symm.contMDiffAt
      (e.map.open_target.mem_nhds (hjt ▸ hx)))).contMDiffWithinAt) hjs hc
    (inter_mem ((e.frame.isOpen_source l).mem_nhds (e.frame.mem_source_index y₀)) hV)
    fun g _ _ _ _ _ => Subsingleton.elim g 1
  have h0 := hc' _ (c.map_target (hc.subset_target ⟨by simp, by simp⟩ : 0 ∈ c.target))
  exact ⟨_, hjt ▸ h0.1, h0.2.2, QuaternionBundle.hasOuterExtension_of_isTube hc
    (t := fun x => F'.turn l (e.map.symm x).2) (fun x => F'.turn_one l _)
    fun v y hy => e.isSmoothAt_iff hF (hjt ▸ (hc' y hy).1) (hc' y hy).2.1 v⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- **Gauge transformations extend from small holes** at all points of a manifold with cylindrical
ends, if all components have ends. -/
theorem IsEndSystem.hasOuterExtension (h : IsEndSystem τ Φ)
    (hτ : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < τ y) {F : QuaternionBundle T}
    {F' : ∀ k, QuaternionBundle (Φ k).frame}
    (hF : ∀ k, (F' k).cylinder.toMetricBundle.IsIdentification F.toMetricBundle (Φ k).map) (x : M) :
    F.HasOuterExtension x := by
  by_contra hx
  have hU : IsClopen {x : M | F.HasOuterExtension x}ᶜ :=
    QuaternionBundle.isClopen_hasOuterExtension.compl
  obtain ⟨y, hy, hy0⟩ := hτ _ hU ⟨x, hx⟩
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
  have hk (p : ℝ × (Φ k).Slice) (hp : 0 < (Φ k).sign * p.1) : p ∈ (Φ k).map.source :=
    ((Φ k).mem_source_map p).2 hp
  -- the lines on the end lie in one component
  have hline (s t : ℝ) (y : (Φ k).Slice) (hs : 0 < (Φ k).sign * s) (ht : 0 < (Φ k).sign * t)
      (h1 : ¬F.HasOuterExtension ((Φ k).map (s, y))) :
      ¬F.HasOuterExtension ((Φ k).map (t, y)) := by
    have h2 : IsPreconnected ((fun t => (Φ k).map (t, y)) '' {t | 0 < (Φ k).sign * t}) := by
      refine (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul (Φ k).sign)
        0).isPreconnected.image _ fun t ht => ContinuousAt.continuousWithinAt ?_
      exact ContinuousAt.comp (f := fun t => (t, y)) ((Φ k).map.continuousAt (hk (t, y) ht))
        (Continuous.prodMk_left y).continuousAt
    exact h2.subset_isClopen hU ⟨_, ⟨s, hs, rfl⟩, h1⟩ ⟨t, ht, rfl⟩
  have hs : 0 < (Φ k).sign * (Φ k).sign := (Φ k).sign_mul_self.symm ▸ one_pos
  have hV : {y | ¬F.HasOuterExtension ((Φ k).map ((Φ k).sign, y))} ∈ 𝓝 p.2 :=
    ContinuousAt.comp (f := fun y => ((Φ k).sign, y)) ((Φ k).map.continuousAt (hk _ hs))
      (Continuous.prodMk_right _).continuousAt (hU.2.mem_nhds
        (hline p.1 _ p.2 (((Φ k).mem_source_map p).1 hp) hs hy))
  have hc (c : ℝ) (hc : 0 < c) : IsClosed ((Φ k).map '' {p | c ≤ (Φ k).sign * p.1}) := by
    convert (isClosed_le (continuous_const (y := c)) h.contMDiff.continuous).sdiff
      (isOpen_biUnion fun m (_ : m ≠ k) => (Φ m).map.open_target) using 1
    ext x
    refine ⟨?_, fun ⟨hx, hxk⟩ => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := hk p (hc.trans_le hp)
      refine ⟨hp.trans_eq (h.apply_map k p hp').symm, fun h1 => ?_⟩
      obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (h.disjoint hm) hpm ((Φ k).map.map_source hp')
    · obtain ⟨m, q, hq, rfl⟩ := h.exists_map_eq (hc.trans_le hx)
      obtain rfl : m = k := by
        by_contra hm
        exact hxk (mem_biUnion (show m ∈ {m | m ≠ k} from hm) ((Φ m).map.map_source hq))
      exact ⟨q, hx.trans_eq (h.apply_map m q hq), rfl⟩
  obtain ⟨x, hx, hxV, h1⟩ := exists_hasOuterExtension hc (hF k) hV
  have h2 := hline _ ((Φ k).map.symm x).1 _ hs
    (((Φ k).mem_source_map _).1 ((Φ k).map.map_target hx)) hxV
  rw [Prod.mk.eta, (Φ k).map.right_inv hx] at h2
  exact h2 h1

end FurtherProofs.InstantonKnot
