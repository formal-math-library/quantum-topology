/-
Points of a leaf plane slide to the leaf planes nearby.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Development
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHomotopy
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlane

/-!
# Sliding the points of a leaf plane

If points of some leaf planes tend to a point of a leaf plane, then all points of this plane are
limits of points of the planes nearby, and near points are limits of near points.

## Main results

* `IsCoveringMap.exists_path_of_homotopic`: a path that closes up two lifted ones has a lift.
* `GraphManifold.IsLeafPlane.exists_slides_subset`, `GraphManifold.IsLeafPlane.exists_slides`: the
  points nearby.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

/-- If two paths with the same beginning become homotopic in the base of a covering with the help of
a path between the images of their ends, then this path lifts to one between their ends. -/
theorem IsCoveringMap.exists_path_of_homotopic {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p) {a b c : E} {γ : Path a b}
    {δ : Path a c} {e : Path (p b) (p c)}
    (h : ((γ.map hp.continuous).trans e).Homotopic (δ.map hp.continuous)) :
    ∃ d : Path b c, ∀ t, p (d t) = e t := by
  have h1 := hp.monodromy_trans_apply (.mk (γ.map hp.continuous)) (.mk e) ⟨a, rfl⟩
  have h2 : hp.monodromy (.mk (γ.map hp.continuous)) ⟨a, rfl⟩ = ⟨b, rfl⟩ := hp.monodromy_map (.mk γ)
  have h3 : hp.monodromy (.mk (δ.map hp.continuous)) ⟨a, rfl⟩ = ⟨c, rfl⟩ := hp.monodromy_map (.mk δ)
  rw [h2, ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 h, h3] at h1
  exact ⟨⟨hp.liftPath e b e.source, hp.liftPath_zero .., (congrArg Subtype.val h1).symm⟩,
    congrFun (hp.liftPath_lifts e b e.source)⟩

namespace FurtherProofs.GraphManifold

universe u

/-- Paths tend to a path locally uniformly exactly when they do so uniformly. -/
theorem Leafwise.tendstoPath_iff {Y : Type*} [PseudoMetricSpace Y] {J : Type*} {l : Filter J}
    {p : J → I → Y} {γ : I → Y} (hγ : Continuous γ) :
    TendstoPath l p γ ↔ ∀ ε > 0, ∀ᶠ u in l, ∀ t, dist (p u t) (γ t) < ε := by
  refine ⟨fun h ε hε => ?_, fun h t => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · have := isCompact_univ.mem_prod_nhdsSet_of_forall (l := l)
      (s := {z : J × I | dist (p z.1 z.2) (γ z.2) < ε}) fun t _ =>
        ((h t).dist ((hγ.tendsto t).comp tendsto_snd)).eventually_lt_const (by simpa using hε)
    exact (Eventually.curry (p := fun z => dist (p z.1 z.2) (γ z.2) < ε) this).mono fun _ h t =>
      h.self_of_nhdsSet t (mem_univ t)
  · filter_upwards [(h (ε / 2) (half_pos hε)).prod_inl (𝓝 t),
      ((Metric.tendsto_nhds.1 (hγ.tendsto t)) (ε / 2) (half_pos hε)).prod_inr l] with z h1 h2
    linarith [dist_triangle (p z.1 z.2) (γ z.2) (γ t), h1 z.2]

namespace IsLeafPlane

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {p : ℂ → Y}

/-- A path in a leaf lifts to the leaf plane. -/
theorem exists_lift (hp : IsLeafPlane F p) {x : ℂ} {w : Leafwise F}
    (d : Path (Leafwise.of F (p x)) w) :
    ∃ (y : ℂ) (e : Path x y), ∀ t, Leafwise.of F (p (e t)) = d t :=
  ⟨_, ⟨IsCoveringMap.liftPath hp d x d.source, IsCoveringMap.liftPath_zero hp _ _ _, rfl⟩,
    fun t => congrFun (IsCoveringMap.liftPath_lifts hp d x d.source) t⟩

variable {J : Type*} {l : Filter J} {q : J → ℂ → Y}

/-- A path in a leaf plane is a limit of paths in the leaf planes nearby. -/
theorem exists_tendsto_lifts (hS : IsCoorientation F S) (hp : IsLeafPlane F p)
    (hq : ∀ j, IsLeafPlane F (q j)) {a b : ℂ} {x : J → ℂ}
    (hx : Tendsto (fun j => q j (x j)) l (𝓝 (p a))) (e : Path a b) :
    ∃ (z : J → ℂ) (P : ∀ j, Path (x j) (z j)),
      Leafwise.TendstoPath l (fun j r => q j (P j r)) fun r => p (e r) := by
  have he : IsLeafMap F (e.map hp.continuous) :=
    (Leafwise.continuous_of_comp_iff.1 (hp.continuous_of.comp e.continuous)).2
  obtain ⟨b', d, hd⟩ := Leafwise.exists_tendstoPath hS he hx
  choose z P hP using fun j => (hq j).exists_lift (d j)
  refine ⟨z, P, ?_⟩
  have h : (fun j r => (Leafwise.of F).symm (d j r)) = fun j r => q j (P j r) :=
    funext fun j => funext fun r => by rw [← hP, Equiv.symm_apply_apply]
  rwa [h] at hd

/-- **Sliding.**  The points of a leaf plane are limits of points of the leaf planes nearby,
together with the paths that join them. -/
theorem exists_slides_subset (hS : IsCoorientation F S) (hp : IsLeafPlane F p)
    (hq : ∀ j, IsLeafPlane F (q j)) {a : ℂ} {x : J → ℂ}
    (hx : Tendsto (fun j => q j (x j)) l (𝓝 (p a))) :
    ∃ s : ℂ → J → ℂ, s a = x ∧ (∀ b, Tendsto (fun j => q j (s b j)) l (𝓝 (p b))) ∧
      ∀ (b c : ℂ) (δ : Path b c) (W : Set Y), IsOpen W → (∀ t, p (δ t) ∈ W) →
        ∀ᶠ j in l, ∃ d : Path (s b j) (s c j), ∀ t, q j (d t) ∈ W := by
  have key : ∀ b, ∃ (e : Path a b) (z : J → ℂ) (P : ∀ j, Path (x j) (z j)),
      Leafwise.TendstoPath l (fun j r => q j (P j r)) (fun r => p (e r)) ∧ (b = a → z = x) :=
    fun b => by
      by_cases hb : b = a
      · subst hb
        exact ⟨.refl _, x, fun j => .refl _, fun t => hx.comp tendsto_fst, fun _ => rfl⟩
      · obtain ⟨z, P, hP⟩ := exists_tendsto_lifts hS hp hq hx (Path.segment a b)
        exact ⟨_, z, P, hP, fun h => absurd h hb⟩
  choose e z P hP hz using key
  have hzt : ∀ b, Tendsto (fun j => q j (z b j)) l (𝓝 (p b)) := fun b => by
    simpa using (hP b).apply 1
  refine ⟨z, hz a rfl, hzt, fun b c δ W hW hδ => ?_⟩
  obtain ⟨w, R, hR⟩ := exists_tendsto_lifts hS hp hq (hzt b) δ
  have hhom : IsLeafHomotopic F (((e b).trans δ).map hp.continuous) ((e c).map hp.continuous) := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic ((e b).trans δ) (e c)
    exact ⟨H.map ⟨p, hp.continuous⟩, hp.isLeafMap.comp H.continuous⟩
  have hlim : Leafwise.TendstoPath l (fun j => ((P b j).trans (R j)).map (hq j).continuous)
      (((e b).trans δ).map hp.continuous) :=
    (Leafwise.tendstoPath_iff (Path.continuous _)).2 fun ε hε => by
      filter_upwards [
        (Leafwise.tendstoPath_iff (hp.continuous.comp (e b).continuous)).1 (hP b) ε hε,
        (Leafwise.tendstoPath_iff (hp.continuous.comp δ.continuous)).1 hR ε hε] with j h1 h2 t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs
      exacts [h1 _, h2 _]
  have hl : ∀ {j} {u v : ℂ} (γ : Path u v), IsLeafMap F (γ.map (hq j).continuous) :=
    fun {j} _ _ γ => (hq j).isLeafMap.comp γ.continuous
  filter_upwards [hR.eventually_forall isCompact_univ hW fun t _ => hδ t, hhom.eventually_exists hS
    (fun j => hl _) (fun j => hl (P c j)) hlim (hP c) (hW.mem_nhds (by simpa using hδ 1))]
    with j hd ⟨c', hc', hcW, hcP⟩
  obtain ⟨d, hdc⟩ := IsCoveringMap.exists_path_of_homotopic (hq j) (γ := (P b j).trans (R j))
    (δ := P c j) (e := Leafwise.path c' hc') (by
      have := (Leafwise.isLeafHomotopic_iff ((hl _).trans hc') (hl _)).1 hcP
      rwa [Leafwise.path_trans (hl _) hc'] at this)
  refine ⟨(R j).trans d, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hd _ (mem_univ _)
  · exact hcW ⟨_, congrArg (Leafwise.of F).symm (hdc _).symm⟩

/-- **Sliding.**  The points of a leaf plane are limits of points of the leaf planes nearby, and
near points are limits of near points. -/
theorem exists_slides (hS : IsCoorientation F S) (hp : IsLeafPlane F p)
    (hq : ∀ j, IsLeafPlane F (q j)) {a : ℂ} {x : J → ℂ}
    (hx : Tendsto (fun j => q j (x j)) l (𝓝 (p a))) :
    ∃ s : ℂ → J → ℂ, s a = x ∧ (∀ b, Tendsto (fun j => q j (s b j)) l (𝓝 (p b))) ∧
      ∀ r b c, IsNear p r b c → ∀ᶠ j in l, IsNear (q j) r (s b j) (s c j) := by
  obtain ⟨s, hs, hb, h⟩ := exists_slides_subset hS hp hq hx
  refine ⟨s, hs, hb, fun r b c hbc => ?_⟩
  obtain ⟨ρ, hρ, δ, hδ⟩ := hbc.exists_lt hp.continuous
  filter_upwards [h b c δ (⋃ t, Metric.ball (p (δ t)) ((r - ρ) / 2))
    (isOpen_iUnion fun t => Metric.isOpen_ball) fun t => mem_iUnion.2
      ⟨t, Metric.mem_ball_self (half_pos (sub_pos.2 hρ))⟩] with j ⟨d, hd⟩
  refine ⟨d, fun t u => ?_⟩
  obtain ⟨t', ht⟩ := mem_iUnion.1 (hd t)
  obtain ⟨u', hu⟩ := mem_iUnion.1 (hd u)
  rw [Metric.mem_ball] at ht hu
  linarith [dist_triangle4_right (q j (d t)) (q j (d u)) (p (δ t')) (p (δ u')), hδ t' u']

end IsLeafPlane

end FurtherProofs.GraphManifold
