/-
Connections on a bundle over a composite of two cobordisms.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartConnections

/-!
# Connections over a composite

A bundle over a composite of two cobordisms which consists of bundles over these has a connection:
the mean of the connections over the two cobordisms and of a static one on the neck.

## Main results

* `FurtherProofs.FoamMaps.Composite.exists_neckBump`: the weights.
* `FurtherProofs.FoamMaps.Composite.exists_isConnection`: the connection.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function InstantonWeb GaugeAnalysis.WebProductCylinder
open FurtherProofs.Orbifold.Official (IsConnectionIn exists_isConnection_of_charts
  isFree_iff_of_isLift)
open GaugeAnalysis (isOpen_setOf_isFree)

noncomputable section

namespace FurtherProofs.FoamMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {S R : Set W}
  {A : BifoldAtlas n I W S} {B : BifoldAtlas n I W R} {P : BifoldBundle A} {P' : BifoldBundle B}
  {F : FrameOneForm A} {C : FrameOneForm B} {κ : Type*} {k : κ → A.Index} {l : κ → B.Index}

/-- A connection in charts which are charts of another bifold. -/
theorem IsLocalCharts.isConnectionIn
    (h : IsLocalCharts A B k l fun a => .ofSet _ (A.isOpen_domain (k a))) (hC : P'.IsConnection C)
    (hP : ∀ {a b x y}, A.IsRegularPoint (k a) x → A.IsRegularPoint (k b) y →
      A.chart (k a) x = A.chart (k b) y →
        P.transition (k a) (k b) x y = P'.transition (l a) (l b) x y)
    (hF : ∀ a, F (k a) = C (l a)) : IsConnectionIn P (range k) F := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ μ
    exact hF a ▸ (hC.1 (l a) μ).mono (h.target_subset a)
  · rintro _ ⟨a, rfl⟩ x μ
    exact hF a ▸ hC.2.2.1 (l a) x μ
  · rintro _ _ U ψ r ⟨a, rfl⟩ ⟨b, rfl⟩ hψ hr hf μ
    have e : (fun t => P.transition (k a) (k b) t (ψ t)) =ᶠ[𝓝 r]
        fun t => P'.transition (l a) (l b) t (ψ t) := by
      filter_upwards [hψ.1.mem_nhds hr, (isOpen_setOf_isFree _).mem_nhds hf] with t ht ht'
      exact hP ⟨hψ.2.1 ht, ht'⟩ ⟨hψ.2.2.1 ht, (isFree_iff_of_isLift hψ ht).2 ht'⟩
        (hψ.2.2.2.2 t ht).symm
    rw [hF, hF, pderiv, e.fderiv_eq, show P.transition (k a) (k b) r (ψ r) = _ from e.self_of_nhds]
    exact hC.2.2.2 _ _ _ _ (h.isLift hψ) r ⟨hψ.2.1 hr, hr, hψ.2.2.1 hr⟩
      (h.isFree (hψ.2.1 hr) hf) μ

/-- The charts of a part. -/
theorem IsPart.isLocalCharts {j : W → W} {e : B.Index → A.Index} (h : IsPart B A j e) :
    IsLocalCharts A B e id fun i => .ofSet _ (A.isOpen_domain (e i)) where
  contDiffOn _ := contDiffOn_id
  contDiffOn_symm _ := contDiffOn_id
  target_subset i := (h.domain_eq i).subset
  isFree {i x} _ hf := by rwa [h.axes_eq] at hf
  chart_eq {i l x y} hx hy e := h.injective
    ((h.chart_eq i ((h.domain_eq i).subset hx)).symm.trans (e.trans
      (h.chart_eq l ((h.domain_eq l).subset hy))))

end

namespace Composite

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 3 I M S'}
  {A'' : BifoldAtlas 3 I M S''} {g : BifoldMetric A} {π : Perturbation A U w}
  {g' : BifoldMetric A'} {π' : Perturbation A' U' w'} {g'' : BifoldMetric A''}
  {π'' : Perturbation A'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism g π g' π' S₁ U₁ w₁} {Y : CylinderCobordism g' π' g'' π'' S₂ U₂ w₂}
  {Z : CylinderCobordism g π g'' π'' S₃ U₃ w₃} (h : Composite X Y Z)

/-- A smooth function which is one near the middle of the neck and zero off the neck. -/
theorem exists_neckBump : ∃ ρ : ℝ × M → ℝ,
    (∀ i, ContDiffOn ℝ ∞ (fun x => ρ (Z.atlas.chart i x)) (Z.atlas.domain i)) ∧
      (∀ m ∈ tsupport ρ, m.1 ∈ h.middle '' Ioo (-1) 1) ∧
        ∀ m ∈ tsupport fun m => 1 - ρ m, m.1 ≠ h.middle 0 := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun i x hx => isEmptyElim (Z.atlas.chart i x).2, fun m => isEmptyElim m.2,
      fun m => isEmptyElim m.2⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := extend (fun s : Ioo (-1 : ℝ) 1 => h.middle s) (fun s => χ s) fun _ => 0
  have hn := h.isPiece_middle
  have hj : Injective fun s : Ioo (-1 : ℝ) 1 => h.middle s := fun s t e => by
    have h1 := hn.injOn (x₁ := (s.1, y₀)) (x₂ := (t.1, y₀)) ⟨s.2, trivial⟩ ⟨t.2, trivial⟩
      (Prod.ext e rfl)
    exact Subtype.ext (congrArg Prod.fst h1)
  have h1 {s : ℝ} (hs : s ∈ Ioo (-1) 1) : f (h.middle s) = χ s := hj.extend_apply _ _ ⟨s, hs⟩
  have hI {s : ℝ} (hs : s ∈ Icc (-(1 / 2)) (1 / 2)) : s ∈ Ioo (-1) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 : IsClosed (h.middle '' Icc (-(1 / 2)) (1 / 2)) := by
    refine (isCompact_Icc.image_of_continuousOn fun s hs => ?_).isClosed
    have h3 : Tendsto (Prod.map h.middle id) (𝓝 (s, y₀)) (𝓝 (h.middle s, y₀)) :=
      (hn.nhds_eq (hI hs) y₀).ge
    exact ((continuous_fst.tendsto _).comp (h3.comp ((Continuous.prodMk_left y₀).tendsto
      s))).mono_left nhdsWithin_le_nhds
  have h3 {τ : ℝ} (hτ : τ ∉ h.middle '' Icc (-(1 / 2)) (1 / 2)) : f τ = 0 := by
    by_cases h4 : ∃ s : Ioo (-1 : ℝ) 1, h.middle s = τ
    · obtain ⟨s, rfl⟩ := h4
      rw [h1 s.2]
      refine χ.zero_of_le_dist (le_of_not_ge fun h5 => hτ ⟨s, ?_, rfl⟩)
      rwa [← Metric.mem_closedBall, Real.closedBall_eq_Icc, zero_sub, zero_add] at h5
    · exact extend_apply' _ _ _ h4
  refine ⟨fun m => f m.1, fun i x hx => ?_, fun m hm => ?_, fun m hm e => ?_⟩
  · by_cases h4 : (Z.atlas.chart i x).1 ∈ h.middle '' Icc (-(1 / 2)) (1 / 2)
    · obtain ⟨s, hs, e⟩ := h4
      obtain ⟨j, z, hz, hy⟩ := A'.exists_chart (Z.atlas.chart i x).2
      obtain ⟨V, ψ, hV, hxV, -, -, hm, hψ, hc⟩ := Z.atlas.exists_lift i _ x hx (timeCons s z)
        (hn.timeCons_mem (hI hs) hz) ((hn.chart_timeCons j (hI hs) hz).trans (Prod.ext e hy)).symm
      refine (((χ.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 4)).contDiff).comp_contDiffOn hψ).congr fun t ht => ?_).contDiffAt
          (hV.mem_nhds hxV) |>.contDiffWithinAt
      have h5 := (hn.domain_eq j).subset (hm ht)
      rw [← hc t ht, chart_of_isPiece hn h5.1 h5.2]
      exact h1 h5.1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [(continuous_fst.continuousAt.comp ((Z.atlas.continuousOn_chart i).continuousAt
        ((Z.atlas.isOpen_domain i).mem_nhds hx))).eventually (h2.isOpen_compl.mem_nhds h4)]
        with t ht using h3 ht
  · exact image_mono (fun s hs => hI hs) (closure_minimal (s := support fun m : ℝ × M => f m.1)
      (t := Prod.fst ⁻¹' (h.middle '' Icc (-(1 / 2)) (1 / 2)))
        (fun m hm => by_contra fun h4 => hm (h3 h4)) (h2.preimage continuous_fst) hm)
  · obtain ⟨τ, y⟩ := m
    obtain rfl : τ = h.middle 0 := e
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hm
    rw [show (h.middle 0, y) = Prod.map h.middle id (0, y) from rfl,
      hn.nhds_eq (hI (by norm_num)) y]
    have h4 := continuous_fst.tendsto ((0 : ℝ), y)
    refine eventually_map.2 ?_
    filter_upwards [h4.eventually χ.eventuallyEq_one,
      h4.eventually (Ioo_mem_nhds neg_one_lt_zero one_pos)] with q hq hq'
    exact sub_eq_zero.2 ((h1 hq').trans hq).symm

/-- The charts of the first part at the earlier points. -/
theorem exists_chart_early {m : ℝ × M} (hm : m.1 < h.middle 0) :
    ∃ i, ∃ x ∈ Z.atlas.domain (h.index (.inl i)), Z.atlas.chart (h.index (.inl i)) x = m := by
  obtain ⟨t, ht⟩ := h.range_early.superset hm
  obtain ⟨i, x, hx, e⟩ := X.atlas.exists_chart (t, m.2)
  exact ⟨i, x, (h.isPart_early.domain_eq i).superset hx,
    (h.isPart_early.chart_eq i hx).trans (e ▸ Prod.ext ht rfl)⟩

/-- The charts of the second part at the later points. -/
theorem exists_chart_late {m : ℝ × M} (hm : h.middle 0 < m.1) :
    ∃ i, ∃ x ∈ Z.atlas.domain (h.index (.inr (.inl i))),
      Z.atlas.chart (h.index (.inr (.inl i))) x = m := by
  obtain ⟨t, ht⟩ := h.range_late.superset hm
  obtain ⟨i, x, hx, e⟩ := Y.atlas.exists_chart (t, m.2)
  exact ⟨i, x, (h.isPart_late.domain_eq i).superset hx,
    (h.isPart_late.chart_eq i hx).trans (e ▸ Prod.ext ht rfl)⟩

/-- **The connection.** -/
theorem exists_isConnection {c₁ : MarkedConnection X.atlas U₁ w₁} {β : MarkedConnection A' U' w'}
    {c₂ : MarkedConnection Y.atlas U₂ w₂} {P : BifoldBundle Z.atlas}
    (hP : P.transition = h.frames c₁ β c₂) : ∃ B, P.IsConnection B := by
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := h.exists_neckBump
  let f := Sum.elim c₁.form (Sum.elim c₂.form fun i => form β.form (none, i))
  have hf (a) : (f ∘ h.index.symm) (h.index a) = f a := congrArg f (h.index.symm_apply_apply a)
  have h1 (a b x y) := congrFun₂ (hP ▸ h.frames_index (c₁ := c₁) (β := β) (c₂ := c₂) a b) x y
  have h2 := h.isPart_early.isLocalCharts.isConnectionIn c₁.isConnection (fun _ _ _ => h1 _ _ _ _)
    fun a => hf (.inl a)
  have h3 := h.isPart_late.isLocalCharts.isConnectionIn c₂.isConnection (fun _ _ _ => h1 _ _ _ _)
    fun a => hf (.inr (.inl a))
  have h4 := (isLocalCharts_neck h.isPiece_middle).isConnectionIn (isConnection_form β.isConnection)
    (fun _ _ _ => h1 _ _ _ _) fun a => hf (.inr (.inr a))
  refine (exists_isConnection_of_charts (K := fun b => cond b _ _)
    (B := fun _ => f ∘ h.index.symm) (ρ := fun b => cond b ρ fun m => 1 - ρ m)
      (Bool.rec (h2.union h3 ?_) h4) (Bool.rec (fun i => contDiffOn_const.sub (hρ i)) hρ)
        (fun m => by simp) (Bool.rec (fun m hm => ?_) fun m hm => ?_)).imp fun _ h => h.1
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x hx y hy e
    exact ((h.chart_early_lt hx).trans (h.lt_chart_late hy)).ne (congrArg Prod.fst e)
  · rcases (hρ1 m hm).lt_or_gt with h6 | h6
    · obtain ⟨i, x, hx, e⟩ := h.exists_chart_early h6
      exact ⟨_, .inl ⟨i, rfl⟩, x, hx, e⟩
    · obtain ⟨i, x, hx, e⟩ := h.exists_chart_late h6
      exact ⟨_, .inr ⟨i, rfl⟩, x, hx, e⟩
  · obtain ⟨s, hs, e⟩ := hρ0 m hm
    obtain ⟨i, x, hx, e'⟩ := A'.exists_chart m.2
    exact ⟨_, ⟨i, rfl⟩, timeCons s x, h.isPiece_middle.timeCons_mem hs hx,
      (h.isPiece_middle.chart_timeCons i hs hx).trans (Prod.ext e e')⟩

end Composite

end FurtherProofs.FoamMaps
