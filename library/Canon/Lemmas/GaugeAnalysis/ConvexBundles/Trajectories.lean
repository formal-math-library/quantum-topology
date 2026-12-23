/-
The trajectories of the instanton complex do not depend on the atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.FlowLines
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Generators
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Index
import Canon.Lemmas.GaugeAnalysis.WebTrajectoryClass
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Trajectories and the charts of an atlas

Data for the instanton homology of one marked bifold on two atlases, with the same metric and
perturbation, have the same trajectories between generators, up to isomorphism and translation in
time.

## Main definitions

* `InstantonWeb.MarkedConnection.PathIso`: isomorphisms of paths of marked connections.
* `InstantonWeb.IsIndexOne`: trajectories of index one.

## Main results

* `InstantonWeb.exists_isIndexOne_part`: trajectories over some charts are restrictions.
* `InstantonWeb.FloerData.exists_unparametrisedTrajectory_equiv`: two atlases.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

namespace MarkedConnection

variable {n : ℕ} {A : BifoldAtlas n I M S}

/-- Two paths of marked connections are isomorphic after a translation in time. -/
def PathIso (γ γ' : ℝ → MarkedConnection A U w) : Prop :=
  ∃ τ s, ∀ t, (γ (t + s)).IsIso (γ' t) τ

/-- Isomorphism of paths is an equivalence relation. -/
theorem equivalence_pathIso : Equivalence (PathIso (A := A) (U := U) (w := w)) where
  refl γ := ⟨fun _ _ => 1, 0, fun t => by simpa using BifoldConnection.isIso_refl _⟩
  symm := fun ⟨τ, s, h⟩ => ⟨fun i x => star (τ i x), -s, fun t => by
    have := BifoldConnection.isIso_symm (h (t + -s))
    rwa [neg_add_cancel_right] at this⟩
  trans := fun ⟨τ, s, h⟩ ⟨τ', s', h'⟩ => ⟨fun i x => τ' i x * τ i x, s' + s, fun t => by
    rw [← add_assoc]
    exact BifoldConnection.isIso_trans (h (t + s')) (h' t)⟩

variable {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ) (hi : κ.Injective)

/-- Paths of connections on marked bundles are isomorphic exactly if their restrictions are. -/
theorem pathIso_part_iff {c c' : MarkedConnection A U w} {B B' : ℝ → FrameOneForm A}
    (hB : ∀ t, c.bundle.IsConnection (B t)) (hB' : ∀ t, c'.bundle.IsConnection (B' t)) :
    PathIso (fun t => (c.withForm ⟨B t, hB t⟩).part hκ hi)
      (fun t => (c'.withForm ⟨B' t, hB' t⟩).part hκ hi) ↔
        PathIso (fun t => c.withForm ⟨B t, hB t⟩) fun t => c'.withForm ⟨B' t, hB' t⟩ := by
  constructor
  · rintro ⟨σ, s, hσ⟩
    obtain ⟨τ, hτ, rfl⟩ := exists_isBundleIso_part hi (hσ 0).1
    exact ⟨τ, s, fun t => (isIso_part_iff hκ hi (c := c.withForm ⟨B (t + s), hB _⟩)
      (c' := c'.withForm ⟨B' t, hB' t⟩) hτ).1 (hσ t)⟩
  · rintro ⟨τ, s, hτ⟩
    exact ⟨_, s, fun t => (isIso_part_iff hκ hi (hτ t).1).2 (hτ t)⟩

end MarkedConnection

section Part

variable {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {π : Perturbation A U w}
  {c : MarkedConnection A U w} {β : FrameOneForm A} {B : ℝ → FrameOneForm A}

/-- The path `B` is a trajectory of index one from `c` to `β`. -/
structure IsIndexOne (g : BifoldMetric A) (π : Perturbation A U w) (c : MarkedConnection A U w)
    (β : FrameOneForm A) (B : ℝ → FrameOneForm A) : Prop where
  /-- The start is critical. -/
  start : c.form ∈ criticalForms g π c.spin
  /-- The end is critical. -/
  stop : β ∈ criticalForms g π c.spin
  /-- The path is a trajectory. -/
  isFlowLine : IsFlowLine g π c.spin c.form β B
  /-- Its index is one. -/
  hasIndex : HasIndex g π c.spin B 1

variable [IsManifold I ∞ M] [T2Space M] {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ)
  (hi : κ.Injective) (ho : A.IsOriented)

include ho in
/-- Trajectories of index one restrict to some charts. -/
theorem IsIndexOne.part (h : IsIndexOne g π c β B) :
    IsIndexOne (g.part hκ) (π.onAtlas (A.part hκ)) (c.part hκ hi) (β ∘ κ) fun t => B t ∘ κ := by
  have hL := c.spin.part_isCompatible hκ hi
  exact ⟨(mem_criticalSet_part_iff c.isConnection hL π g ho).2 h.start,
    (mem_criticalSet_part_iff h.stop.1 hL π g ho).2 h.stop,
    (isFlowLine_part_iff hL π g ho h.isFlowLine.1 c.isConnection h.stop.1).2 h.isFlowLine,
    (hasIndex_part_iff h.isFlowLine.1 hL π g ho).2 h.hasIndex⟩

include ho in
/-- Trajectories of index one over some charts are restrictions, up to isomorphism, if the charts
have convex domains. -/
theorem exists_isIndexOne_part (hA : ∀ i, Convex ℝ (A.domain i))
    {d : MarkedConnection (A.part hκ) U w} {β' : FrameOneForm (A.part hκ)}
    {B' : ℝ → FrameOneForm (A.part hκ)}
    (h : IsIndexOne (g.part hκ) (π.onAtlas (A.part hκ)) d β' B') :
    ∃ (c : MarkedConnection A U w) (β : FrameOneForm A) (B : ℝ → FrameOneForm A),
      ∃ h' : IsIndexOne g π c β B, (c.part hκ hi).IsIso d (fun _ _ => 1) ∧
        ((c.withForm ⟨β, h'.stop.1⟩).part hκ hi).IsIso (d.withForm ⟨β', h.stop.1⟩) (fun _ _ => 1) ∧
        ∀ t, ((c.withForm ⟨B t, h'.isFlowLine.1 t⟩).part hκ hi).IsIso
          (d.withForm ⟨B' t, h.isFlowLine.1 t⟩) fun _ _ => 1 := by
  obtain ⟨P, α, hα, L, hL'⟩ := d
  obtain ⟨Q, rfl⟩ := exists_part_eq hκ hi (fun i _ => hA i) P
  obtain ⟨α, hα', rfl⟩ := exists_isConnection_part hα
  obtain ⟨β, hβ, rfl⟩ := exists_isConnection_part h.stop.1
  have hL : (L.ofPart hi).IsCompatible (L.ofPart hi) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  obtain ⟨B, hB, rfl⟩ := exists_isFlowLine_part hL π g ho hα' hβ h.isFlowLine
  have h1 : ((L.ofPart hi).part hκ hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1 :=
    (SpinLift.isCompatible_ofPart_iff hi (τ := fun _ _ => 1)).1
      ((L.ofPart hi).part_isCompatible hκ hi)
  refine ⟨⟨Q, α, hα', L.ofPart hi, (SpinLift.isMarking_ofPart_iff hi).2 hL'⟩, β, B,
    ⟨(mem_criticalSet_part_iff hα' hL π g ho).1 h.start,
      (mem_criticalSet_part_iff hβ hL π g ho).1 h.stop, hB,
      (hasIndex_part_iff hB.1 hL π g ho).1 h.hasIndex⟩, ?_, ?_, fun t => ?_⟩
  all_goals exact ⟨BifoldConnection.isBundleIso_refl _, BifoldConnection.carries_refl _, h1⟩

end Part

namespace FloerData

open MarkedConnection

variable {a b : FloerData I S U w}

variable [IsManifold I ∞ M] [T2Space M]

/-- **The trajectories do not depend on the atlas**: over two atlases the same data have as many
trajectories of index one between corresponding classes. -/
theorem exists_unparametrisedTrajectory_equiv (h : a.IsSame b)
    {e : a.CriticalClass ≃ b.CriticalClass} (he : ∀ (c : a.CriticalPoint) (c' : b.CriticalPoint),
      c.1.Corresponds h.isJoined h.isJoined' c'.1 → e (Quot.mk _ c) = Quot.mk _ c')
    (x y : a.CriticalClass) :
    Nonempty (a.UnparametrisedTrajectory x y ≃ b.UnparametrisedTrajectory (e x) (e y)) := by
  let C := a.atlas.joint b.atlas h.isJoined h.isJoined'
  have hC : ∀ i, Convex ℝ (C.domain i) := Sum.rec a.convex_domain b.convex_domain
  let π := a.perturbation.onAtlas C
  have hπa : π.onAtlas a.atlas = a.perturbation :=
    (a.perturbation.onAtlas_onAtlas C _).trans a.perturbation.onAtlas_self
  have hπb : π.onAtlas b.atlas = b.perturbation :=
    (a.perturbation.onAtlas_onAtlas C _).trans h.perturbation_eq.symm
  let R : a.Trajectory x y → b.Trajectory (e x) (e y) → Prop := fun T T' =>
    ∃ (d : MarkedConnection C U w) (F : ℝ → FrameOneForm C) (hF : ∀ t, d.bundle.IsConnection (F t)),
      PathIso (fun t => (d.withForm ⟨F t, hF t⟩).left) (trajectorySlice a T) ∧
        PathIso (fun t => (d.withForm ⟨F t, hF t⟩).right) (trajectorySlice b T')
  have h1 := equivalence_pathIso (A := a.atlas) (U := U) (w := w)
  have h2 := equivalence_pathIso (A := b.atlas) (U := U) (w := w)
  refine (exists_equiv_of_surjective (V := a.UnparametrisedTrajectory x y)
    (W := b.UnparametrisedTrajectory (e x) (e y)) Quot.mk_surjective Quot.mk_surjective R
      (fun T => ?_) (fun T => ?_) (fun hT hT' => ?_) fun hT hT' => ?_).elim fun f _ => ⟨f⟩
  · obtain ⟨hx, β, hy, hflow, hind, ex, ey⟩ := T.2
    have h3 : IsIndexOne a.metric (π.onAtlas a.atlas) T.1.1 β T.1.2 :=
      hπa.symm ▸ ⟨hx, hy, hflow, hind⟩
    obtain ⟨c, α, F, h4, e1, e2, e3⟩ := exists_isIndexOne_part (A := C) (κ := Sum.inl)
      (g := h.agrees.joint) a.atlas.exists_chart Sum.inl_injective h.isOriented hC h3
    have h5 : IsIndexOne b.metric b.perturbation c.right (α ∘ Sum.inr) fun t => F t ∘ Sum.inr :=
      hπb ▸ h4.part (A := C) (κ := Sum.inr) b.atlas.exists_chart Sum.inr_injective h.isOriented
    refine ⟨⟨(c.right, fun t => F t ∘ Sum.inr), h5.start, _, h5.stop, h5.isFlowLine, h5.hasIndex,
      ?_, ?_⟩, c, F, h4.isFlowLine.1, ⟨fun _ _ => 1, 0, fun t => ?_⟩, h2.refl _⟩
    · exact ex ▸ (he ⟨T.1.1, hx⟩ ⟨c.right, h5.start⟩ ⟨c, ⟨_, e1⟩, equivalence_isIso.refl _⟩).symm
    · exact ey ▸ (he ⟨T.1.1.withForm ⟨β, hy.1⟩, hy⟩ ⟨(c.withForm ⟨α, h4.stop.1⟩).right, h5.stop⟩
        ⟨c.withForm ⟨α, h4.stop.1⟩, ⟨_, e2⟩, equivalence_isIso.refl _⟩).symm
    · simp only [add_zero]
      exact e3 t
  · obtain ⟨hx, β, hy, hflow, hind, ex, ey⟩ := T.2
    have h3 : IsIndexOne b.metric (π.onAtlas b.atlas) T.1.1 β T.1.2 :=
      hπb.symm ▸ ⟨hx, hy, hflow, hind⟩
    obtain ⟨c, α, F, h4, e1, e2, e3⟩ := exists_isIndexOne_part (A := C) (κ := Sum.inr)
      (g := h.agrees.joint) b.atlas.exists_chart Sum.inr_injective h.isOriented hC h3
    have h5 : IsIndexOne a.metric a.perturbation c.left (α ∘ Sum.inl) fun t => F t ∘ Sum.inl :=
      hπa ▸ h4.part (A := C) (κ := Sum.inl) a.atlas.exists_chart Sum.inl_injective h.isOriented
    refine ⟨⟨(c.left, fun t => F t ∘ Sum.inl), h5.start, _, h5.stop, h5.isFlowLine, h5.hasIndex,
      e.injective ?_, e.injective ?_⟩, c, F, h4.isFlowLine.1, h1.refl _, ⟨fun _ _ => 1, 0,
        fun t => ?_⟩⟩
    · exact (he ⟨c.left, h5.start⟩ ⟨T.1.1, hx⟩ ⟨c, equivalence_isIso.refl _, _, e1⟩).trans ex
    · exact (he ⟨(c.withForm ⟨α, h4.stop.1⟩).left, h5.stop⟩ ⟨T.1.1.withForm ⟨β, hy.1⟩, hy⟩
        ⟨c.withForm ⟨α, h4.stop.1⟩, equivalence_isIso.refl _, _, e2⟩).trans ey
    · simp only [add_zero]
      exact e3 t
  · refine (unparametrisedTrajectory_eq_iff a _ _).trans
      (Iff.trans ?_ (unparametrisedTrajectory_eq_iff b _ _).symm)
    obtain ⟨d, F, hF, e1, e1'⟩ := hT
    obtain ⟨d', F', hF', e2, e2'⟩ := hT'
    have h3 := (pathIso_part_iff (A := C) (κ := Sum.inl) a.atlas.exists_chart Sum.inl_injective
      hF hF').trans (pathIso_part_iff (A := C) (κ := Sum.inr) b.atlas.exists_chart
        Sum.inr_injective hF hF').symm
    exact ⟨fun e => h2.trans (h2.symm e1') (h2.trans (h3.1 (h1.trans e1 (h1.trans e (h1.symm e2))))
      e2'), fun e => h1.trans (h1.symm e1) (h1.trans (h3.2 (h2.trans e1' (h2.trans e
        (h2.symm e2')))) e2)⟩
  · obtain ⟨d, F, hF, e1, e1'⟩ := hT
    exact ⟨d, F, hF, e1, h2.trans e1' ((unparametrisedTrajectory_eq_iff b _ _).1 hT')⟩

end FloerData

end InstantonWeb
