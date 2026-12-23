/-
Bundles for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConnection

/-!
# Bundles for a family of metrics

A bundle for each metric of a smooth family is a smooth family of bundles if the potentials in the
gauges are smooth in the parameter and the point together.  The bundles of one-forms of a smooth
family are a smooth family, and on compact sets there is one bound for the curvature of all bundles
near one of them.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily B`: smooth families of bundles.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.isFamily_stretch`: one bundle for all
  metrics.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.forms`: the bundles of one-forms.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.contMDiffAt_gaugeCurvature`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.exists_norm_curvatureMap_le`: the curvature.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Functions which are continuous at a point are bounded near it. -/
theorem exists_eventually_norm_le {X W : Type*} [TopologicalSpace X] [SeminormedAddCommGroup W]
    {g : X → W} {x₀ : X} (hg : ContinuousAt g x₀) : ∃ C : ℝ≥0, ∀ᶠ x in 𝓝 x₀, ‖g x‖ ≤ C :=
  ⟨‖g x₀‖₊ + 1, (hg.norm.eventually_lt_const (lt_add_one _)).mono fun _ hx => hx.le⟩

/-- Bounds near each point of a compact set, for parameters near a given one, give a common
bound. -/
theorem _root_.IsCompact.exists_eventually_forall {P M : Type*} [TopologicalSpace P]
    [TopologicalSpace M] {K : Set M} (hK : IsCompact K) {p : ℝ≥0 → P → M → Prop}
    (hp : ∀ {C C'}, C ≤ C' → ∀ s x, p C s x → p C' s x) {s₀ : P}
    (h : ∀ x ∈ K, ∃ C, ∀ᶠ z : P × M in 𝓝 (s₀, x), p C z.1 z.2) :
    ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, p C s x := by
  refine hK.induction_on (p := fun K => ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, p C s x) ⟨0, by simp⟩
    (fun K K' hK ⟨C, hC⟩ => ⟨C, hC.mono fun s hs x hx => hs x (hK hx)⟩)
    (fun K K' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', (hC.and hC').mono fun s hs x hx => hx.elim
      (fun hx => hp (le_max_left _ _) s x (hs.1 x hx))
      fun hx => hp (le_max_right _ _) s x (hs.2 x hx)⟩) fun x hx => ?_
  obtain ⟨C, hC⟩ := h x hx
  rw [nhds_prod_eq] at hC
  obtain ⟨U, hU, W, hW, h'⟩ := mem_prod_iff.1 hC
  exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, C, mem_of_superset hU fun s hs y hy =>
    h' (mk_mem_prod hs hy)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The connections of the bundles `B s` for the metrics `G s` depend smoothly on the parameter and
the point together. -/
def MetricBundle.IsFamily (B : ∀ s, MetricBundle (T.stretch (G s)) V) : Prop :=
  ∀ (k : T.Index) (i : Fin n) (p : V), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞
    (fun z : P × M => (B z.1).gaugeForm k i z.2 p) (univ ×ˢ T.source k)

/-- The potentials of a bundle for another metric. -/
theorem MetricBundle.gaugeForm_stretch (F : MetricBundle T V) (G : T.Stretch) (k : T.Index)
    (i : Fin n) (x : M) (p : V) : (F.stretch G).gaugeForm k i x p =
      ∑ l, G.turned k x i l • F.gaugeForm k l x p := by
  refine ((F.stretch G).gaugeForm_apply k i x p).trans ?_
  simp only [gaugeForm_apply]
  rw [sum_smul_sum_smul, G.turned_mul_turn, ← sum_smul_sum_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (fun q : V => T.turn k x i j • q) ?_
  show (∑ l, G.toFun x j l • F.form k l x) p = _
  rw [LinearMap.sum_apply]
  rfl

/-- **One bundle for the metrics of a smooth family.** -/
theorem MetricFrame.IsSmoothFamily.isFamily_stretch (hG : IsSmoothFamily G)
    (F : MetricBundle T V) : MetricBundle.IsFamily fun s => F.stretch (G s) := fun k i p => by
  simp only [MetricBundle.gaugeForm_stretch]
  refine contMDiffOn_finsetSum fun l _ => (hG k i l).smul ?_
  simp only [MetricBundle.gaugeForm_apply]
  exact (F.contMDiffOn_form k l p).comp contMDiffOn_snd fun z hz => hz.2

namespace MetricBundle

omit [FiniteDimensional ℝ V] in
/-- A matrix which acts on two indices, and the way back. -/
private theorem sum_sum_smul_of_mul_eq_one {A B : Matrix (Fin n) (Fin n) ℝ} (h : B * A = 1)
    {v w : Fin n → Fin n → V} (hw : ∀ i j, ∑ l, ∑ m, (A i l * A j m) • v l m = w i j)
    (p q : Fin n) : v p q = ∑ i, B p i • ∑ j, B q j • w i j := by
  have h1 (u : Fin n → V) (p : Fin n) : ∑ i, B p i • ∑ l, A i l • u l = u p := by
    rw [sum_smul_sum_smul, h]
    simp [Matrix.one_apply]
  have h2 (i j : Fin n) : w i j = ∑ m, A j m • ∑ l, A i l • v l m := by
    rw [← hw, Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  simp only [h2, h1]

/-- The curvature is bounded by that in a gauge. -/
theorem norm_curvatureMap_le [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (F : MetricBundle T V) {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin n) :
    ‖F.curvatureMap i j x‖ ≤ ∑ a, ∑ b, ‖F.gaugeCurvature k a b x‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR (a b : Fin n) (v : V) : ‖(T.turn k x).transpose a b • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (T.abs_turn_apply_le k x b a)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [← (F.turn k x).norm_map, sum_sum_smul_of_mul_eq_one (T.transpose_mul_turn k x)
    (v := fun a b => F.turn k x (F.curvatureMap a b x p))
    (fun i j => F.sum_turn_curvatureMap hk i j p), Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => (hR i a _).trans ?_
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun b _ => (hR j b _).trans ?_
  exact ((F.gaugeCurvature k a b x).le_opNorm _).trans_eq (by rw [(F.turn k x).norm_map])

namespace IsFamily

variable {B : ∀ s, MetricBundle (T.stretch (G s)) V}

/-- The trivial bundles for the metrics of a family. -/
theorem trivial : IsFamily fun s => MetricBundle.trivial (T.stretch (G s)) V := fun k i p =>
  (contMDiffOn_const (c := 0)).congr fun z _ =>
    ((MetricBundle.trivial (T.stretch (G z.1)) V).gaugeForm_apply k i z.2 p).trans
      (Finset.sum_eq_zero fun _ _ => smul_zero _)

variable (hB : IsFamily B)
include hB

/-- The sums of the bundles of two smooth families. -/
theorem prod {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {B' : ∀ s, MetricBundle (T.stretch (G s)) V'} (hB' : IsFamily B') :
    IsFamily fun s => (B s).prod (B' s) := fun k i p => by
  refine ((WithLp.prodContinuousLinearEquiv 2 ℝ V V').symm.contDiff.contMDiff.comp_contMDiffOn
    ((hB k i p.fst).prodMk_space (hB' k i p.snd))).congr fun z _ =>
      WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (congrArg WithLp.fst (((B z.1).prod (B' z.1)).gaugeForm_apply k i z.2 p)).trans
      ((map_sum (WithLp.fstL 2 ℝ V V') _ _).trans ((B z.1).gaugeForm_apply k i z.2 p.fst).symm)
  · exact (congrArg WithLp.snd (((B z.1).prod (B' z.1)).gaugeForm_apply k i z.2 p)).trans
      ((map_sum (WithLp.sndL 2 ℝ V V') _ _).trans ((B' z.1).gaugeForm_apply k i z.2 p.snd).symm)

/-- The potentials of a smooth family of bundles are smooth. -/
theorem contMDiffAt_gaugeForm {k : T.Index} {z : P × M} (hz : z.2 ∈ T.source k) (i : Fin n) :
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun z : P × M => (B z.1).gaugeForm k i z.2) z :=
  contMDiffAt_clm_of_apply fun p => (hB k i p).contMDiffAt
    ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds ⟨mem_univ _, hz⟩)

variable [FiniteDimensional ℝ E]

/-- **The bundles of one-forms of a smooth family** are a smooth family. -/
theorem forms (hG : MetricFrame.IsSmoothFamily G) : IsFamily fun s => (B s).forms := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro k i p
  refine (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2 fun j =>
    ((hB k i (p j)).sub (contMDiffOn_finsetSum fun m _ =>
      (hG.contMDiffOn_leviCivita k i j m).smul (contMDiffOn_const (c := p m)))).congr fun z _ =>
        (B z.1).forms_gaugeForm_apply k i z.2 p j)

/-- **The curvature of a smooth family of bundles** in a gauge is smooth. -/
theorem contMDiffAt_gaugeCurvature (hG : MetricFrame.IsSmoothFamily G) {k : T.Index} {z : P × M}
    (hz : z.2 ∈ T.source k) (i j : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun z : P × M => (B z.1).gaugeCurvature k i j z.2) z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hO := (isOpen_univ.prod (T.isOpen_source k)).mem_nhds (⟨mem_univ z.1, hz⟩ : z ∈ univ ×ˢ _)
  have h1 (i j : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun z : P × M =>
      (frameDeriv ((T.stretch (G z.1)).gauge k) i ((B z.1).gaugeForm k j) z.2 : V →L[ℝ] V)) z :=
    contMDiffAt_clm_of_apply fun p => by
      refine ((hG.contMDiffOn_frameDeriv (hB k j p) i).contMDiffAt hO).congr_of_eventuallyEq ?_
      filter_upwards [hO] with y hy
      exact (frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ V p)
        (((B y.1).contMDiffAt_gaugeForm hy.2 j).mdifferentiableAt (by simp))).symm
  have h2 := hB.contMDiffAt_gaugeForm hz
  have h3 (i j m : Fin n) := (hG.contMDiffOn_bracket k i j m).contMDiffAt hO
  exact (((h1 i j).sub (h1 j i)).add (((h2 i).clm_comp (h2 j)).sub ((h2 j).clm_comp (h2 i)))).sub
    (contMDiffAt_finsetSum fun m _ => (h3 i j m).smul (h2 m))

/-- **The curvature of a smooth family of bundles** has one bound on a compact set for all
parameters near a given one. -/
theorem exists_norm_curvatureMap_le [BoundarylessManifold I M] (hG : MetricFrame.IsSmoothFamily G)
    {K : Set M} (hK : IsCompact K) (s₀ : P) :
    ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ i j, ‖(B s).curvatureMap i j x‖ ≤ C := by
  refine hK.exists_eventually_forall (p := fun C s x => ∀ i j, ‖(B s).curvatureMap i j x‖ ≤ C)
    (fun h _ _ h' i j => (h' i j).trans h) fun x _ => ?_
  have hk := T.mem_source_index x
  have h1 := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
    (hB.contMDiffAt_gaugeCurvature hG (z := (s₀, x)) hk i j).continuousAt
  obtain ⟨C, hC⟩ := exists_eventually_norm_le h1
  refine ⟨n * (n * C), ?_⟩
  filter_upwards [hC, (isOpen_univ.prod (T.isOpen_source _)).mem_nhds
    (⟨mem_univ _, hk⟩ : (s₀, x) ∈ univ ×ˢ T.source (T.index x))] with z hz hz' i j
  have h2 (a b : Fin n) : ‖(B z.1).gaugeCurvature (T.index x) a b z.2‖ ≤ C :=
    ((norm_le_pi_norm (fun b => (B z.1).gaugeCurvature (T.index x) a b z.2) b).trans
      (norm_le_pi_norm (fun a b => (B z.1).gaugeCurvature (T.index x) a b z.2) a)).trans hz
  exact ((B z.1).norm_curvatureMap_le hz'.2 i j).trans
    ((Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h2 a b).trans_eq (by simp))

end IsFamily

end MetricBundle

end FurtherProofs.InstantonKnot
