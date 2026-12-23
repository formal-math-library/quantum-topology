/-
Phases along smooth curves near points that have conical charts.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConePhase
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UniformSpace.Compact

/-!
# Phases near a singular point with a conical chart

Let `q : R → M` be a map to a Hausdorff space, with smooth curves in `R` and an open set `I` of
regular points of `M`.  A conical chart at a point of `M` is a map of a cone to `R` whose classes
fill the regular points near that point.  When the singular points have conical charts, phases
along the smooth curves of `R` that come from functions near the regular points come from
continuous functions near all points.

## Main definitions

* `FurtherTheory.Faithful.Tip.IsConeChart`: conical charts.
* `FurtherTheory.Faithful.Tip.HasConeChart`: points with a conical chart.
* `FurtherTheory.Faithful.Tip.IsLocalPhase`: phases that come from functions near regular points.

## Main results

* `FurtherTheory.Faithful.Tip.IsLocalPhase.exists_function`: they come from functions near all
  points.
* `FurtherTheory.Faithful.Tip.HasConeChart.eventually_eq`: a function that is locally constant at
  the regular points is locally constant.
* `FurtherTheory.Faithful.Tip.isPreconnected_of_hasConeChart`: the regular points of a connected
  space form a connected set.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R M : Type*} [TopologicalSpace M]
  {q : R → M} {S : (ℝ → R) → Prop} {I : Set M} {m₀ : M}

/-- The points of a cone in a ball form a connected set. -/
theorem SmoothCone.isPreconnected_inter_ball {K : Set W} (hK : SmoothCone K) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (K ∩ ball (0 : W) r) := by
  have hpos : ∀ y : W, 0 < r + ‖y‖ := fun y => add_pos_of_pos_of_nonneg hr (norm_nonneg y)
  have hc : Continuous fun y : W => (r / (r + ‖y‖)) • y :=
    (continuous_const.div (continuous_const.add continuous_norm) fun y => (hpos y).ne').smul
      continuous_id
  have h : K ∩ ball (0 : W) r = (fun y : W => (r / (r + ‖y‖)) • y) '' K := by
    ext z
    constructor
    · rintro ⟨hz, hzr⟩
      have h1 : 0 < r - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hzr)
      refine ⟨(r / (r - ‖z‖)) • z, hK.smul_mem _ (div_pos hr h1) z hz, ?_⟩
      have h2 : r / (r + ‖(r / (r - ‖z‖)) • z‖) * (r / (r - ‖z‖)) = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hr h1).le]
        field_simp
        ring
      simp only [smul_smul, h2, one_smul]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hK.smul_mem _ (div_pos hr (hpos y)) y hy, ?_⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr (hpos y)).le,
        div_mul_eq_mul_div, div_lt_iff₀ (hpos y)]
      nlinarith [norm_nonneg y]
  exact h ▸ hK.isPreconnected.image _ hc.continuousOn

/-- The tip is a limit point of a cone. -/
theorem SmoothCone.zero_mem_closure {K : Set W} (hK : SmoothCone K) (h : K.Nonempty) :
    (0 : W) ∈ closure K := by
  obtain ⟨y, hy⟩ := h
  refine mem_closure_of_tendsto (f := fun s : ℝ => s • y) (b := 𝓝[>] 0) ?_
    (eventually_nhdsWithin_of_forall fun s hs => hK.smul_mem s hs y hy)
  have h1 : Tendsto (fun s : ℝ => s • y) (𝓝 0) (𝓝 ((0 : ℝ) • y)) :=
    (continuous_id.smul continuous_const).tendsto 0
  rw [zero_smul] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- A cone that is parametrised by an open part of a convex set. -/
theorem smoothCone_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → W}
    (hf : ContDiff ℝ ∞ f) {U C : Set V} (hU : IsOpen U) (hC : Convex ℝ C)
    (hUC : IsPreconnected (U ∩ C)) {g : W → V}
    (hg : ∀ v ∈ U ∩ C, g (f v) = v ∧ ContinuousAt g (f v))
    (hs : ∀ s : ℝ, 0 < s → ∀ v ∈ U ∩ C, s • f v ∈ f '' (U ∩ C)) : SmoothCone (f '' (U ∩ C)) where
  smul_mem := by
    rintro s h _ ⟨v, hv, rfl⟩
    exact hs s h v hv
  isPreconnected := hUC.image f hf.continuous.continuousOn
  eventually_isLinked := by
    rintro _ ⟨v, hv, rfl⟩ O hO
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hU.mem_nhds hv.1) (hf.continuous.continuousAt hO))
    have h1 : ∀ᶠ z in 𝓝 (f v), g z ∈ ball v ε := (hg v hv).2 (by
      rw [(hg v hv).1]
      exact ball_mem_nhds v hε)
    filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds]
    rintro _ ⟨w, hw, rfl⟩ hwv
    rw [(hg w hw).1] at hwv
    refine ⟨fun t => f (v + t • (w - v)), hf.comp (by fun_prop), by simp, by simp, fun t ht => ?_⟩
    have h2 : v + t • (w - v) ∈ ball v ε ∩ C :=
      ((convex_ball v ε).inter hC).add_smul_sub_mem ⟨mem_ball_self hε, hv.2⟩ ⟨hwv, hw.2⟩ ht
    exact ⟨⟨_, ⟨(hεU h2.1).1, h2.2⟩, rfl⟩, (hεU h2.1).2⟩

variable (q S I m₀) in
/-- A conical chart at the point `m₀`: a map `G` to `R` of a ball in the cone `K`, continuous up to
its limit points and smooth along smooth curves, whose values on `K` are over regular points and
those at other limit points are not; these values fill the regular points near `m₀`, and two points
with values over one point have this property after every contraction. -/
structure IsConeChart (K : Set W) (r : ℝ) (G : W → R) : Prop where
  smoothCone : SmoothCone K
  nonempty : K.Nonempty
  pos : 0 < r
  smooth : ∀ w : ℝ → W, ContDiff ℝ ∞ w → (∀ t, w t ∈ ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) →
    S fun t => G (w t)
  continuousOn : ContinuousOn (fun y => q (G y)) (closure K ∩ ball (0 : W) r)
  mem_iff : ∀ y ∈ closure K ∩ ball (0 : W) r, q (G y) ∈ I ↔ y ∈ K
  apply_zero : q (G 0) = m₀
  nhdsWithin_le : 𝓝[I] m₀ ≤ map (fun y => q (G y)) (𝓝[K] 0)
  homogeneous : ∀ y ∈ K ∩ ball (0 : W) r, ∀ z ∈ K ∩ ball (0 : W) r, q (G y) = q (G z) →
    ∀ s ∈ Ioc (0 : ℝ) 1, q (G (s • y)) = q (G (s • z))

namespace IsConeChart

variable {K : Set W} {r : ℝ} {G : W → R}

/-- A conical chart may be restricted to a smaller ball. -/
theorem mono (h : IsConeChart q S I m₀ K r G) {r' : ℝ} (h0 : 0 < r') (hr : r' ≤ r) :
    IsConeChart q S I m₀ K r' G where
  smoothCone := h.smoothCone
  nonempty := h.nonempty
  pos := h0
  smooth := fun w hw hwK => h.smooth w hw fun t => ⟨ball_subset_ball hr (hwK t).1, (hwK t).2⟩
  continuousOn := h.continuousOn.mono (inter_subset_inter_right _ (ball_subset_ball hr))
  mem_iff := fun y hy => h.mem_iff y ⟨hy.1, ball_subset_ball hr hy.2⟩
  apply_zero := h.apply_zero
  nhdsWithin_le := h.nhdsWithin_le
  homogeneous := fun y hy z hz => h.homogeneous y ⟨hy.1, ball_subset_ball hr hy.2⟩ z
    ⟨hz.1, ball_subset_ball hr hz.2⟩

/-- The tip is a limit point of the cone. -/
theorem zero_mem_closure (h : IsConeChart q S I m₀ K r G) : (0 : W) ∈ closure K :=
  h.smoothCone.zero_mem_closure h.nonempty

/-- The chart is continuous at the tip. -/
theorem tendsto (h : IsConeChart q S I m₀ K r G) :
    Tendsto (fun y => q (G y)) (𝓝[closure K] 0) (𝓝 m₀) := by
  have h1 := h.continuousOn 0 ⟨h.zero_mem_closure, mem_ball_self h.pos⟩
  rw [ContinuousWithinAt, h.apply_zero,
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ h.pos))] at h1
  exact h1

/-- A small ball of the cone is mapped into a given neighbourhood. -/
theorem exists_mono (h : IsConeChart q S I m₀ K r G) {O : Set M} (hO : O ∈ 𝓝 m₀) :
    ∃ r', IsConeChart q S I m₀ K r' G ∧ ∀ y ∈ closure K ∩ ball (0 : W) r', q (G y) ∈ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhdsWithin_iff.1 (h.tendsto hO)
  exact ⟨min ε r, h.mono (lt_min hε h.pos) (min_le_right _ _), fun y hy =>
    hεO ⟨ball_subset_ball (min_le_left _ _) hy.2, hy.1⟩⟩

/-- The cone has points near the tip. -/
theorem neBot (h : IsConeChart q S I m₀ K r G) : (𝓝[K] (0 : W)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 h.zero_mem_closure

/-- A singular point with a conical chart is a limit of regular points. -/
theorem mem_closure (h : IsConeChart q S I m₀ K r G) : m₀ ∈ closure I := by
  have := h.neBot
  refine mem_closure_of_tendsto (h.tendsto.mono_left (nhdsWithin_mono _ subset_closure)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : W) h.pos)]
    with y hy hyr using (h.mem_iff y ⟨subset_closure hy, hyr⟩).2 hy

/-- All points near a point with a conical chart are values at limit points of the cone. -/
theorem nhds_le [FiniteDimensional ℝ W] [T2Space M] (hI : Dense I)
    (h : IsConeChart q S I m₀ K r G) : 𝓝 m₀ ≤ map (fun y => q (G y)) (𝓝[closure K] 0) := by
  have := FiniteDimensional.proper ℝ W
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 (mem_map.1 hU)
  have hδ : 0 < min ε r := lt_min hε h.pos
  have hsub : closedBall (0 : W) (min ε r / 2) ⊆ ball 0 ε ∩ ball 0 r := fun y hy => by
    have h1 := closedBall_subset_ball (half_lt_self hδ) hy
    exact ⟨ball_subset_ball (min_le_left _ _) h1, ball_subset_ball (min_le_right _ _) h1⟩
  have hC : IsCompact ((fun y => q (G y)) '' (closure K ∩ closedBall 0 (min ε r / 2))) :=
    ((isCompact_closedBall _ _).inter_left isClosed_closure).image_of_continuousOn
      (h.continuousOn.mono (inter_subset_inter_right _ fun y hy => (hsub hy).2))
  obtain ⟨V, hV, hm, hVI⟩ := mem_nhdsWithin.1 (h.nhdsWithin_le (image_mem_map
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds (0 : W) (half_pos hδ))))))
  refine mem_of_superset (hV.mem_nhds hm) fun m hmV => ?_
  obtain ⟨y, hy, rfl⟩ := closure_minimal
    (hVI.trans (image_mono (inter_subset_inter_left _ subset_closure))) hC.isClosed
      (hI.open_subset_closure_inter hV hmV)
  exact hεU ⟨(hsub hy.2).1, hy.1⟩

end IsConeChart

variable (q S I m₀) in
/-- The point `m₀` has a conical chart. -/
def HasConeChart : Prop :=
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (K : Set W) (r : ℝ) (G : W → R), IsConeChart q S I m₀ K r G

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

variable (q) in
/-- Over `U` the phases along curves are the function `g` up to locally constant factors. -/
def GivesPhases (Ph : (ℝ → R) → (ℝ → A) → Prop) (U : Set M) (g : M → A) : Prop :=
  ∀ γ e, Ph γ e → ∀ t, q (γ t) ∈ U → ∀ᶠ s in 𝓝 t, e s / g (q (γ s)) = e t / g (q (γ t))

variable (q S I) in
/-- Phases along the smooth curves over `O` that come, near every regular point, from a function. -/
structure IsLocalPhase (O : Set M) (Ph : (ℝ → R) → (ℝ → A) → Prop) : Prop where
  exists_phase : ∀ γ, S γ → (∀ t, q (γ t) ∈ O) → ∃ e : ℝ → A, Continuous e ∧ Ph γ e
  exists_local : ∀ m ∈ O ∩ I, ∃ U ∈ 𝓝 m, ∃ g : M → A, GivesPhases q Ph U g

/-- Phases over a set are phases over its subsets. -/
theorem IsLocalPhase.mono {O O' : Set M} {Ph : (ℝ → R) → (ℝ → A) → Prop}
    (h : IsLocalPhase q S I O Ph) (hO : O' ⊆ O) : IsLocalPhase q S I O' Ph :=
  ⟨fun γ hγ hγO => h.exists_phase γ hγ fun t => hO (hγO t), fun m hm =>
    h.exists_local m ⟨hO hm.1, hm.2⟩⟩

/-- Quotients of three functions. -/
theorem div_eq_div_of_div_eq {A : Type*} [CommGroup A] {a b c a' b' c' : A}
    (h : a / b = a' / b') (h' : a / c = a' / c') : b / c = b' / c' := by
  rw [← div_div_div_cancel_left c b a, ← div_div_div_cancel_left c' b' a', h, h']

/-- A function on the cone of a chart gives the phases along the smooth curves in the cone. -/
def IsPhaseFunction (G : W → R) (K : Set W) (r : ℝ) (Ph : (ℝ → R) → (ℝ → A) → Prop) (b : W → A) :
    Prop :=
  ∀ w : ℝ → W, ContDiff ℝ ∞ w → (∀ t, w t ∈ ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) →
    ∀ e, Ph (fun t => G (w t)) e → ∀ t, w t ∈ K → ∀ᶠ s in 𝓝 t, e s / b (w s) = e t / b (w t)

namespace IsConeChart

variable {K : Set W} {r : ℝ} {G : W → R} {O : Set M} {Ph : (ℝ → R) → (ℝ → A) → Prop} {b : W → A}

/-- The phases along the curves of a conical chart come from a function with a limit at the tip. -/
theorem exists_isPhaseFunction [IsTopologicalGroup A] [T2Space A] [CompleteSpace W]
    (h : IsConeChart q S I m₀ K r G) (hO : ∀ y ∈ closure K ∩ ball (0 : W) r, q (G y) ∈ O)
    (hP : IsLocalPhase q S I O Ph) :
    ∃ b : W → A, (∃ l, Tendsto b (𝓝[K] 0) (𝓝 l)) ∧ IsPhaseFunction G K r Ph b := by
  have hcl : ∀ {w : ℝ → W}, (∀ t, w t ∈ ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) →
      ∀ t, w t ∈ closure K ∩ ball (0 : W) r := fun hw t =>
    ⟨(hw t).2.elim (fun h0 => h0 ▸ h.zero_mem_closure) fun h0 => subset_closure h0, (hw t).1⟩
  have hS : IsPhaseSystem K r fun (w : ℝ → W) (e : ℝ → A) =>
      (∀ t, w t ∈ ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K)) ∧ Ph (fun t => G (w t)) e := by
    refine ⟨fun w hw hwK => ?_, fun y hy => ?_⟩
    · obtain ⟨e, he, hPh⟩ := hP.exists_phase _ (h.smooth w hw hwK) fun t => hO _ (hcl hwK t)
      exact ⟨e, he, hwK, hPh⟩
    · have hy' : y ∈ closure K ∩ ball (0 : W) r := ⟨subset_closure hy.1, hy.2⟩
      obtain ⟨U, hU, g, hg⟩ := hP.exists_local _ ⟨hO y hy', (h.mem_iff y hy').2 hy.1⟩
      obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h.continuousOn y hy' hU)
      exact ⟨V, hV, fun z => g (q (G z)), fun w e he t ht => hg _ e he.2 t
        (hVU ⟨ht, hcl he.1 t⟩)⟩
  obtain ⟨b, hl, hb⟩ := hS.exists_function h.smoothCone h.pos
  exact ⟨b, hl, fun w hw hwK e he => hb w e ⟨hwK, he⟩ hw hwK⟩

/-- Along two curves over one curve of classes, a function that gives the phases changes by the same
factor. -/
theorem div_eq_of_eq (h : IsConeChart q S I m₀ K r G)
    (hO : ∀ y ∈ closure K ∩ ball (0 : W) r, q (G y) ∈ O) (hP : IsLocalPhase q S I O Ph)
    (hb : IsPhaseFunction G K r Ph b) {w w' : ℝ → W} (hw : ContDiff ℝ ∞ w) (hw' : ContDiff ℝ ∞ w')
    (hwK : ∀ t, w t ∈ K ∩ ball (0 : W) r) (hwK' : ∀ t, w' t ∈ K ∩ ball (0 : W) r)
    (heq : ∀ t, q (G (w t)) = q (G (w' t))) (s t : ℝ) :
    b (w s) / b (w' s) = b (w t) / b (w' t) := by
  have hcl : ∀ y ∈ K ∩ ball (0 : W) r, y ∈ closure K ∩ ball (0 : W) r := fun y hy =>
    ⟨subset_closure hy.1, hy.2⟩
  have h1 := fun t => (⟨(hwK t).2, Or.inr (hwK t).1⟩ : w t ∈ ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K))
  have h1' := fun t =>
    (⟨(hwK' t).2, Or.inr (hwK' t).1⟩ : w' t ∈ ball (0 : W) r ∧ (w' t = 0 ∨ w' t ∈ K))
  obtain ⟨e, -, he⟩ := hP.exists_phase _ (h.smooth w hw h1) fun t => hO _ (hcl _ (hwK t))
  obtain ⟨e', -, he'⟩ := hP.exists_phase _ (h.smooth w' hw' h1') fun t => hO _ (hcl _ (hwK' t))
  refine eq_of_eventually_eq (f := fun t => b (w t) / b (w' t)) (J := univ) isPreconnected_univ
    (fun t _ => ?_) (mem_univ s) (mem_univ t)
  obtain ⟨U, hU, g, hg⟩ := hP.exists_local _
    ⟨hO _ (hcl _ (hwK t)), (h.mem_iff _ (hcl _ (hwK t))).2 (hwK t).1⟩
  have h2 := hg _ e he t (mem_of_mem_nhds hU)
  have h2' := hg _ e' he' t (heq t ▸ mem_of_mem_nhds hU)
  filter_upwards [h2, h2', hb w hw h1 e he t (hwK t).1, hb w' hw' h1' e' he' t (hwK' t).1]
    with s hs hs' hbs hbs'
  rw [← heq s, ← heq t] at hs'
  have h3 := div_eq_div_of_div_eq hs hbs
  have h3' := div_eq_div_of_div_eq hs' hbs'
  exact div_eq_div_of_div_eq h3 h3'

/-- A function that gives the phases depends only on the class. -/
theorem eq_of_mk_eq [IsTopologicalGroup A] [T2Space A] (h : IsConeChart q S I m₀ K r G)
    (hO : ∀ y ∈ closure K ∩ ball (0 : W) r, q (G y) ∈ O) (hP : IsLocalPhase q S I O Ph)
    (hb : IsPhaseFunction G K r Ph b) {l : A} (hl : Tendsto b (𝓝[K] 0) (𝓝 l)) {y z : W}
    (hy : y ∈ K ∩ ball (0 : W) r) (hz : z ∈ K ∩ ball (0 : W) r) (hyz : q (G y) = q (G z)) :
    b y = b z := by
  let φ : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.add (contDiff_id.pow 2)).inv fun t => by positivity
  have hφ0 : ∀ t, φ t ∈ Ioc (0 : ℝ) 1 := fun t => ⟨by positivity, inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (sq_nonneg t))⟩
  have hmem : ∀ {x : W}, x ∈ K ∩ ball (0 : W) r → ∀ t, φ t • x ∈ K ∩ ball (0 : W) r := fun hx t =>
    ⟨h.smoothCone.smul_mem _ (hφ0 t).1 _ hx.1, by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hφ0 t).1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ0 t).2).trans_lt
        (mem_ball_zero_iff.1 hx.2)⟩
  have hlim : ∀ {x : W}, x ∈ K ∩ ball (0 : W) r →
      Tendsto (fun t => b (φ t • x)) atTop (𝓝 l) := fun {x} hx => by
    refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (hmem hx t).1⟩)
    have h1 : Tendsto φ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
    simpa only [zero_smul] using h1.smul_const x
  have key := h.div_eq_of_eq hO hP hb (hφ.smul contDiff_const) (hφ.smul contDiff_const) (hmem hy)
    (hmem hz) (fun t => h.homogeneous y hy z hz hyz _ (hφ0 t))
  have h1 : Tendsto (fun t => b (φ t • y) / b (φ t • z)) atTop (𝓝 (l / l)) :=
    (hlim hy).div' (hlim hz)
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun t => key 0 t)
  rw [div_self', eq_comm, div_eq_one] at h2
  simpa [φ] using h2

/-- A function that gives the phases is, along linked points, a local function up to a constant. -/
theorem div_eq_of_isLinked (h : IsConeChart q S I m₀ K r G)
    (hO : ∀ y ∈ closure K ∩ ball (0 : W) r, q (G y) ∈ O) (hP : IsLocalPhase q S I O Ph)
    (hb : IsPhaseFunction G K r Ph b) {U : Set M} {g : M → A}
    (hg : GivesPhases q Ph U g) {V : Set W}
    (hV : ∀ y ∈ K ∩ V, y ∈ ball (0 : W) r ∧ q (G y) ∈ U) {y z : W}
    (hyz : IsLinked (K ∩ V) y z) : b y / g (q (G y)) = b z / g (q (G z)) := by
  obtain ⟨p, hp, rfl, rfl, hpK⟩ := hyz
  let w : ℝ → W := fun t => p (Real.smoothTransition t)
  have hw : ContDiff ℝ ∞ w := hp.comp Real.smoothTransition.contDiff
  have hwV : ∀ t, w t ∈ K ∩ V := fun t => hpK _
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hwK : ∀ t, w t ∈ ball (0 : W) r ∧ (w t = 0 ∨ w t ∈ K) := fun t =>
    ⟨(hV _ (hwV t)).1, Or.inr (hwV t).1⟩
  obtain ⟨e, -, he⟩ := hP.exists_phase _ (h.smooth w hw hwK) fun t =>
    hO _ ⟨subset_closure (hwV t).1, (hwK t).1⟩
  have key := eq_of_eventually_eq (f := fun t => b (w t) / g (q (G (w t)))) (J := univ)
    isPreconnected_univ (fun t _ => by
      filter_upwards [hb w hw hwK e he t (hwV t).1, hg _ e he t (hV _ (hwV t)).2] with s hs hs'
      exact div_eq_div_of_div_eq hs hs') (mem_univ 0) (mem_univ 1)
  simpa [w, Real.smoothTransition.zero, Real.smoothTransition.one] using key

/-- Near the tip of a conical chart the phases come from a function of the regular points, which is
near each of them a given function up to a constant. -/
theorem exists_function [IsTopologicalGroup A] [T2Space A] [FiniteDimensional ℝ W] [T2Space M]
    (hI : IsOpen I) (h : IsConeChart q S I m₀ K r G)
    (hO : ∀ y ∈ closure K ∩ ball (0 : W) r, q (G y) ∈ O) (hP : IsLocalPhase q S I O Ph) :
    ∃ V ∈ 𝓝 m₀, ∃ g : M → A, (∃ l, Tendsto g (𝓝[I] m₀) (𝓝 l)) ∧ ∀ m ∈ V ∩ I, ∀ U ∈ 𝓝 m,
      ∀ g' : M → A, GivesPhases q Ph U g' → ∀ᶠ m' in 𝓝 m, g m' / g' m' = g m / g' m := by
  have hproper : ProperSpace W := FiniteDimensional.proper ℝ W
  have hcomplete := FiniteDimensional.complete ℝ W
  obtain ⟨b, ⟨l, hl⟩, hb⟩ := h.exists_isPhaseFunction hO hP
  classical
  let g : M → A := fun m =>
    if hm : ∃ y ∈ K ∩ ball (0 : W) r, q (G y) = m then b hm.choose else 1
  have hg : ∀ y ∈ K ∩ ball (0 : W) r, g (q (G y)) = b y := fun y hy => by
    have hm : ∃ z ∈ K ∩ ball (0 : W) r, q (G z) = q (G y) := ⟨y, hy, rfl⟩
    simp only [g, dif_pos hm]
    exact h.eq_of_mk_eq hO hP hb hl hm.choose_spec.1 hy hm.choose_spec.2
  have hsmall : K ∩ closedBall (0 : W) (r / 2) ∈ 𝓝[K] (0 : W) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos h.pos)))
  have hsub : closedBall (0 : W) (r / 2) ⊆ ball (0 : W) r :=
    closedBall_subset_ball (half_lt_self h.pos)
  obtain ⟨V, hV, hVI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h.nhdsWithin_le (image_mem_map hsmall))
  refine ⟨interior V, interior_mem_nhds.2 hV, g, ⟨l, ?_⟩, fun m hm U hU g' hg' => ?_⟩
  · refine Tendsto.mono_left (tendsto_map'_iff.2 (hl.congr' ?_)) h.nhdsWithin_le
    filter_upwards [hsmall] with y hy using (hg y ⟨hy.1, hsub hy.2⟩).symm
  · refine mem_iff_ultrafilter.2 fun u hu => ?_
    have hIV : ∀ m' ∈ interior V ∩ I, ∃ y ∈ K ∩ closedBall (0 : W) (r / 2), q (G y) = m' :=
      fun m' hm' => hVI ⟨interior_subset hm'.1, hm'.2⟩
    choose! σ hσ hσm using hIV
    have huV : interior V ∩ I ∈ u := hu ((isOpen_interior.inter hI).mem_nhds hm)
    have hcpt : IsCompact (closedBall (0 : W) (r / 2) ∩ closure K) :=
      (isCompact_closedBall _ _).inter_right isClosed_closure
    obtain ⟨y, hy, hyu⟩ := hcpt.ultrafilter_le_nhds' (u.map σ)
      (Ultrafilter.mem_map.2 (mem_of_superset huV fun m' hm' =>
        ⟨(hσ m' hm').2, subset_closure (hσ m' hm').1⟩))
    have hyr : y ∈ closure K ∩ ball (0 : W) r := ⟨hy.2, hsub hy.1⟩
    have hσu : Tendsto σ u (𝓝[K] y) := tendsto_nhdsWithin_iff.2
      ⟨hyu, mem_of_superset huV fun m' hm' => (hσ m' hm').1⟩
    have hym : q (G y) = m := by
      have h1 : Tendsto (fun m' => q (G (σ m'))) u (𝓝 (q (G y))) :=
        (h.continuousOn y hyr).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hyu, mem_of_superset huV fun m' hm' =>
            ⟨subset_closure (hσ m' hm').1, hsub (hσ m' hm').2⟩⟩)
      have h2 : Tendsto (fun m' : M => m') u (𝓝 (q (G y))) :=
        h1.congr' (mem_of_superset huV fun m' hm' => hσm m' hm')
      exact tendsto_nhds_unique h2 hu
    have hyK : y ∈ K := (h.mem_iff y hyr).1 (hym ▸ hm.2)
    obtain ⟨N, hN, hNU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (h.continuousOn y hyr (hym ▸ hU))
    have hN' : N ∩ ball (0 : W) r ∈ 𝓝 y := inter_mem hN (isOpen_ball.mem_nhds hyr.2)
    have h3 := hσu.eventually (h.smoothCone.eventually_isLinked y hyK _ hN')
    filter_upwards [huV, h3] with m' hm' hm''
    have h4 := h.div_eq_of_isLinked hO hP hb hg' (fun z hz => ⟨hz.2.2, hNU
      ⟨hz.2.1, subset_closure hz.1, hz.2.2⟩⟩) hm''
    rw [← hg _ ⟨hyK, hyr.2⟩, hym, ← hg _ ⟨(hσ m' hm').1, hsub (hσ m' hm').2⟩, hσm m' hm'] at h4
    exact h4.symm

end IsConeChart

/-- When all points have conical charts, the regular points are dense. -/
theorem dense_of_hasConeChart (hS : ∀ m, HasConeChart q S I m) : Dense I := fun m => by
  obtain ⟨W, _, _, _, K, r, G, h⟩ := hS m
  exact h.mem_closure

/-- **Phases near a singular point come from a function.**  When all points have conical charts,
phases along smooth curves that come from functions near every regular point come from a continuous
function near every point. -/
theorem IsLocalPhase.exists_function [IsTopologicalGroup A] [T2Space A] [T2Space M] {O : Set M}
    {Ph : (ℝ → R) → (ℝ → A) → Prop} (hI : IsOpen I) (hS : ∀ m, HasConeChart q S I m)
    (hO : O ∈ 𝓝 m₀) (hP : IsLocalPhase q S I O Ph) :
    ∃ V ∈ 𝓝 m₀, ∃ g : M → A, ContinuousOn g V ∧ ∀ m ∈ V ∩ I, ∀ U ∈ 𝓝 m, ∀ g' : M → A,
      GivesPhases q Ph U g' → ∀ᶠ m' in 𝓝 m, g m' / g' m' = g m / g' m := by
  obtain ⟨W, _, _, _, K, r, G, h⟩ := hS m₀
  obtain ⟨r', h', hr'⟩ := h.exists_mono (interior_mem_nhds.2 hO)
  have hP' := hP.mono (interior_subset (s := O))
  obtain ⟨V, hV, g, -, hg⟩ := h'.exists_function hI hr' hP'
  set V' := interior V ∩ interior O
  have hV' : IsOpen V' := isOpen_interior.inter isOpen_interior
  have hlim : ∀ m ∈ V', ∃ l, Tendsto g (𝓝[I] m) (𝓝 l) := by
    intro m hm
    obtain ⟨W₁, _, _, _, K₁, r₁, G₁, h₁⟩ := hS m
    obtain ⟨r₂, h₂, hr₂⟩ := h₁.exists_mono (hV'.mem_nhds hm)
    have hcomplete := FiniteDimensional.complete ℝ W₁
    have hb : HasPhases K₁ r₂ fun y => g (q (G₁ y)) := by
      intro w hw hwK
      have hcl : ∀ t, w t ∈ closure K₁ ∩ ball (0 : W₁) r₂ := fun t =>
        ⟨(hwK t).2.elim (fun h0 => h0 ▸ h₂.zero_mem_closure) fun h0 => subset_closure h0, (hwK t).1⟩
      obtain ⟨e, he, hPh⟩ := hP'.exists_phase _ (h₂.smooth w hw hwK) fun t => (hr₂ _ (hcl t)).2
      refine ⟨e, he, fun t ht => ?_⟩
      have hmI := (h₂.mem_iff _ (hcl t)).2 ht
      obtain ⟨U, hU, g', hg'⟩ := hP'.exists_local _ ⟨(hr₂ _ (hcl t)).2, hmI⟩
      have h3 : Tendsto (fun s => q (G₁ (w s))) (𝓝 t) (𝓝 (q (G₁ (w t)))) :=
        (h₂.continuousOn _ (hcl t)).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hw.continuous.tendsto t, Eventually.of_forall hcl⟩)
      filter_upwards [hg' _ e hPh t (mem_of_mem_nhds hU), h3.eventually
        (hg _ ⟨interior_subset (hr₂ _ (hcl t)).1, hmI⟩ U hU g' hg')] with s hs hs'
      exact (div_div_div_cancel_right (e s) _ _).symm.trans
        ((congrArg₂ (· / ·) hs hs').trans (div_div_div_cancel_right (e t) _ _))
    obtain ⟨l, hl⟩ := hb.exists_tendsto h₂.smoothCone h₂.pos
    exact ⟨l, (tendsto_map'_iff.2 hl).mono_left h₂.nhdsWithin_le⟩
  have hcl : V' ⊆ closure I := fun m _ => dense_of_hasConeChart hS m
  have heq : ∀ m ∈ V' ∩ I, extendFrom I g m = g m := fun m hm => by
    obtain ⟨l, hl⟩ := hlim m hm.1
    have h1 := hl
    rw [hI.nhdsWithin_eq hm.2] at h1
    rw [extendFrom_eq (hcl hm.1) hl]
    exact tendsto_nhds_unique (h1.mono_left (pure_le_nhds m)) (tendsto_pure_nhds g m)
  refine ⟨V', hV'.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hV, mem_interior_iff_mem_nhds.2 hO⟩,
    extendFrom I g, continuousOn_extendFrom hcl hlim, fun m hm U hU g' hg' => ?_⟩
  filter_upwards [hg m ⟨interior_subset hm.1.1, hm.2⟩ U hU g' hg',
    (hV'.inter hI).mem_nhds hm] with m' h1 h2
  rw [heq m hm, heq m' h2, h1]

/-- **A function that is locally constant at the regular points is locally constant.** -/
theorem HasConeChart.eventually_eq {B : Type*} [TopologicalSpace B] [T2Space B] {u : M → B}
    {V : Set M} (hI : Dense I) (h : HasConeChart q S I m₀) (hV : V ∈ 𝓝 m₀) (hu : ContinuousOn u V)
    (huI : ∀ m ∈ V ∩ I, ∀ᶠ m' in 𝓝 m, u m' = u m) : ∀ᶠ m in 𝓝 m₀, u m = u m₀ := by
  obtain ⟨W, _, _, _, K, r, G, h⟩ := h
  obtain ⟨r', h', hr'⟩ := h.exists_mono (interior_mem_nhds.2 hV)
  have hconst : ∀ y ∈ K ∩ ball (0 : W) r', ∀ z ∈ K ∩ ball (0 : W) r', u (q (G y)) = u (q (G z)) :=
    fun y hy z hz => (h'.smoothCone.isPreconnected_inter_ball h'.pos).induction₂
      (fun y z => u (q (G y)) = u (q (G z))) (fun y hy => by
        have hy' : y ∈ closure K ∩ ball (0 : W) r' := ⟨subset_closure hy.1, hy.2⟩
        have h1 : Tendsto (fun z => q (G z)) (𝓝[K ∩ ball (0 : W) r'] y) (𝓝 (q (G y))) :=
          (h'.continuousOn y hy').mono (inter_subset_inter_left _ subset_closure)
        exact (h1.eventually (huI _ ⟨interior_subset (hr' y hy'), (h'.mem_iff y hy').2 hy.1⟩)).mono
          fun _ h => h.symm)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hy hz
  have := h'.neBot
  have hmem : K ∩ ball (0 : W) r' ∈ 𝓝[K] (0 : W) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ h'.pos))
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem hmem
  obtain ⟨V', hV', hVI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h'.nhdsWithin_le (image_mem_map hmem))
  have key : ∀ m ∈ interior V' ∩ interior V, u m = u (q (G y)) := fun m hm => by
    have h1 : ContinuousAt u m := hu.continuousAt (mem_interior_iff_mem_nhds.1 hm.2)
    have h2 : m ∈ closure (interior V' ∩ I) :=
      hI.open_subset_closure_inter isOpen_interior hm.1
    have h3 : (𝓝[interior V' ∩ I] m).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := interior V' ∩ I)))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun m' hm' => ?_))
    obtain ⟨z, hz, rfl⟩ := hVI ⟨interior_subset hm'.1, hm'.2⟩
    exact hconst y hy z hz
  have h0 : m₀ ∈ interior V' ∩ interior V :=
    ⟨mem_interior_iff_mem_nhds.2 hV', mem_interior_iff_mem_nhds.2 hV⟩
  filter_upwards [(isOpen_interior.inter isOpen_interior).mem_nhds h0] with m hm
  rw [key m hm, key m₀ h0]

/-- A space whose points have conical charts is locally connected. -/
theorem locallyConnectedSpace_of_hasConeChart (hS : ∀ m, HasConeChart q S I m) :
    LocallyConnectedSpace M := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun m O hO => ?_
  obtain ⟨W, _, _, _, K, r, G, h⟩ := hS m
  obtain ⟨r', h', hr'⟩ := h.exists_mono hO
  have hmem : K ∩ ball (0 : W) r' ∈ 𝓝[K] (0 : W) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ h'.pos))
  obtain ⟨V, hV, hVI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h'.nhdsWithin_le (image_mem_map hmem))
  have hC : IsPreconnected ((fun y => q (G y)) '' (K ∩ ball (0 : W) r')) :=
    (h'.smoothCone.isPreconnected_inter_ball h'.pos).image _
      (h'.continuousOn.mono (inter_subset_inter_left _ subset_closure))
  refine ⟨(fun y => q (G y)) '' (K ∩ ball (0 : W) r') ∪ interior V ∩ O,
    mem_of_superset (inter_mem (interior_mem_nhds.2 hV) hO) subset_union_right,
    hC.subset_closure subset_union_left (union_subset subset_closure fun m' hm' => ?_),
    union_subset ?_ inter_subset_right⟩
  · exact closure_mono (fun z hz => hVI ⟨interior_subset hz.1, hz.2⟩)
      ((dense_of_hasConeChart hS).open_subset_closure_inter isOpen_interior hm'.1)
  · rintro _ ⟨y, hy, rfl⟩
    exact hr' y ⟨subset_closure hy.1, hy.2⟩

/-- In a connected space whose points have conical charts the regular points form a connected
set. -/
theorem isPreconnected_of_hasConeChart [PreconnectedSpace M] (hS : ∀ m, HasConeChart q S I m) :
    IsPreconnected I := by
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  have hne : ∀ m, (𝓝[I] m).NeBot := fun m =>
    mem_closure_iff_nhdsWithin_neBot.1 (dense_of_hasConeChart hS m)
  have key : ∀ m, ∃ c, ∀ᶠ m' in 𝓝[I] m, f m' = c := fun m => by
    obtain ⟨W, _, _, _, K, r, G, h⟩ := hS m
    have := h.neBot
    have hmem : K ∩ ball (0 : W) r ∈ 𝓝[K] (0 : W) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ h.pos))
    obtain ⟨z, hz⟩ := Filter.nonempty_of_mem hmem
    have hsub := inter_subset_inter_left (ball (0 : W) r) (subset_closure (s := K))
    have hc : ContinuousOn (fun y => f (q (G y))) (K ∩ ball (0 : W) r) :=
      hf.comp (h.continuousOn.mono hsub) fun w hw => (h.mem_iff w (hsub hw)).2 hw.1
    refine ⟨f (q (G z)), h.nhdsWithin_le (mem_map.2 (mem_of_superset hmem fun w hw => ?_))⟩
    exact (h.smoothCone.isPreconnected_inter_ball h.pos).constant hc hw hz
  choose c hc using key
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun m =>
    (eventually_nhds_nhdsWithin.2 (hc m)).mono fun m' h => by
      have := hne m'
      obtain ⟨z, h1, h2⟩ := ((hc m').and h).exists
      exact h1.symm.trans h2
  have h1 : ∀ m ∈ I, f m = c m := fun m hm => (hc m).self_of_nhdsWithin hm
  rw [h1 x hx, h1 y hy]
  exact hloc.apply_eq_of_preconnectedSpace x y

end FurtherTheory.Faithful.Tip

end
