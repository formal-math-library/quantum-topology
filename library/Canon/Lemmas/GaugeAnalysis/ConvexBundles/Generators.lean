/-
The generators of the instanton complex do not depend on the atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CriticalPoints
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointConnections
import Canon.Lemmas.GaugeAnalysis.WebCriticalClass
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses

/-!
# Generators and the charts of an atlas

Data for the instanton homology of one marked bifold on two atlases, with the same metric and
perturbation, have the same generators.

## Main definitions

* `InstantonWeb.FloerData.IsSame`: the same data on two atlases.

## Main results

* `InstantonWeb.FloerData.exists_criticalClass_equiv`: the bijection of the generators.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis

noncomputable section

namespace InstantonWeb

/-- The sets of values of two maps are in bijection if corresponding elements have equal values
under the one exactly if they have under the other. -/
theorem exists_equiv_of_surjective {X Y V W : Type*} {p : X → V} {q : Y → W} (hp : p.Surjective)
    (hq : q.Surjective) (R : X → Y → Prop) (hX : ∀ x, ∃ y, R x y) (hY : ∀ y, ∃ x, R x y)
    (h : ∀ {x x' y y'}, R x y → R x' y' → (p x = p x' ↔ q y = q y'))
    (h' : ∀ {x y y'}, R x y → q y = q y' → R x y') :
    ∃ e : V ≃ W, ∀ x y, e (p x) = q y ↔ R x y := by
  choose f hf using hX
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  refine ⟨Equiv.ofBijective (fun v => q (f (s v))) ⟨fun v v' e => ?_, fun w => ?_⟩, fun x y => ?_⟩
  · rw [← hs v, ← hs v']
    exact (h (hf _) (hf _)).2 e
  · obtain ⟨y, rfl⟩ := hq w
    obtain ⟨x, hx⟩ := hY y
    exact ⟨p x, (h (hf _) hx).1 (hs (p x))⟩
  · exact ⟨fun e => h' (hf x) (((h (hf x) (hf _)).1 (hs (p x)).symm).trans e),
      fun hy => (h (hf _) hy).1 (hs (p x))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

/-- The data `a` and `b` on two atlases of one bifold are the same: orientation, metric and
perturbation. -/
structure FloerData.IsSame (a b : FloerData I S U w) : Prop where
  /-- The atlases are atlases of one bifold. -/
  isJoined : a.atlas.IsJoined b.atlas
  /-- The same from the second to the first. -/
  isJoined' : b.atlas.IsJoined a.atlas
  /-- They are oriented in the same way. -/
  isOriented : (a.atlas.joint b.atlas isJoined isJoined').IsOriented
  /-- The metrics are the same. -/
  agrees : a.metric.Agrees isJoined isJoined' b.metric
  /-- The perturbations are the same. -/
  perturbation_eq : b.perturbation = a.perturbation.onAtlas b.atlas

variable [IsManifold I ∞ M] [T2Space M]

/-- **Corresponding marked connections are critical together.** -/
theorem MarkedConnection.Corresponds.mem_criticalSet_iff {A B : BifoldAtlas 3 I M S}
    {h : A.IsJoined B} {h' : B.IsJoined A} {g : BifoldMetric A} {g' : BifoldMetric B}
    (hg : g.Agrees h h' g') (ho : (A.joint B h h').IsOriented) (π : Perturbation A U w)
    {c : MarkedConnection A U w} {c' : MarkedConnection B U w} (hc : c.Corresponds h h' c') :
    c'.form ∈ criticalForms g' (π.onAtlas B) c'.spin ↔ c.form ∈ criticalForms g π c.spin := by
  obtain ⟨d, ⟨τ, hτ⟩, ⟨σ, hσ⟩⟩ := hc
  let π' := π.onAtlas (A.joint B h h')
  have h1 : d.left.form ∈ criticalForms g (π'.onAtlas A) d.left.spin ↔ _ :=
    mem_criticalSet_part_iff (A := A.joint B h h') (κ := Sum.inl) (hκ := A.exists_chart)
      d.isConnection (d.spin.part_isCompatible _ Sum.inl_injective) π' hg.joint ho
  have h2 : d.right.form ∈ criticalForms g' (π'.onAtlas B) d.right.spin ↔ _ :=
    mem_criticalSet_part_iff (A := A.joint B h h') (κ := Sum.inr) (hκ := B.exists_chart)
      d.isConnection (d.spin.part_isCompatible _ Sum.inr_injective) π' hg.joint ho
  rw [Perturbation.onAtlas_onAtlas] at h1 h2
  rw [mem_criticalSet_iff_of_isIso _ _ hσ, h2, ← h1, Perturbation.onAtlas_self,
    mem_criticalSet_iff_of_isIso _ _ hτ]

namespace FloerData

variable {a b : FloerData I S U w}

/-- **The generators do not depend on the atlas**: over two atlases the same data have the same
classes of critical points. -/
theorem exists_criticalClass_equiv (h : a.IsSame b) : ∃ e : a.CriticalClass ≃ b.CriticalClass,
    ∀ (c : a.CriticalPoint) (c' : b.CriticalPoint), e (Quot.mk _ c) = Quot.mk _ c' ↔
      c.1.Corresponds h.isJoined h.isJoined' c'.1 := by
  have hc : ∀ {c : MarkedConnection a.atlas U w} {c' : MarkedConnection b.atlas U w},
      c.Corresponds h.isJoined h.isJoined' c' → (c'.form ∈ criticalForms b.metric b.perturbation
        c'.spin ↔ c.form ∈ criticalForms a.metric a.perturbation c.spin) := fun hc => by
    rw [h.perturbation_eq]
    exact hc.mem_criticalSet_iff h.agrees h.isOriented _
  let R : a.CriticalPoint → b.CriticalPoint → Prop := fun c c' =>
    c.1.Corresponds h.isJoined h.isJoined' c'.1
  refine exists_equiv_of_surjective Quot.mk_surjective Quot.mk_surjective R
    (fun c => ?_) (fun c => ?_) (fun h1 h2 => ?_) fun h1 h2 => ?_
  · obtain ⟨d, hd⟩ := MarkedConnection.exists_left_isIso (h := h.isJoined) (h' := h.isJoined')
      b.convex_domain c.1
    have h1 : c.1.Corresponds h.isJoined h.isJoined' d.right :=
      ⟨d, ⟨_, hd⟩, MarkedConnection.equivalence_isIso.refl _⟩
    exact ⟨⟨d.right, (hc h1).2 c.2⟩, h1⟩
  · obtain ⟨d, hd⟩ := MarkedConnection.exists_right_isIso (h := h.isJoined) (h' := h.isJoined')
      a.convex_domain c.1
    have h1 : d.left.Corresponds h.isJoined h.isJoined' c.1 :=
      ⟨d, MarkedConnection.equivalence_isIso.refl _, _, hd⟩
    exact ⟨⟨d.left, (hc h1).1 c.2⟩, h1⟩
  · exact (criticalClass_eq_iff a _ _).trans ((h1.exists_isIso_iff h2).trans
      (criticalClass_eq_iff b _ _).symm)
  · exact h1.trans ((criticalClass_eq_iff b _ _).1 h2)

end FloerData

end InstantonWeb
