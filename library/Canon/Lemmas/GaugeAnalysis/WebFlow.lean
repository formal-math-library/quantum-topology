/-
Elementary properties of the trajectories of a marked bifold: unique ends, constant trajectories,
translation in time, and the order of the degrees of goodness.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Trajectories and their ends

A trajectory determines its ends, a constant one joins a critical connection to itself and to
nothing else, and a translate in time of a trajectory is a trajectory with the same ends.  A
perturbation that is good up to an index is good up to every smaller one.

## Main results

* `GaugeAnalysis.ends_unique_of_isFlowLine`: a trajectory determines its ends.
* `GaugeAnalysis.isFlowLine_const_iff`: the constant trajectories are the critical connections, each
  from itself to itself.
* `GaugeAnalysis.isFlowLine_comp_add`: translation in time carries trajectories to trajectories.
* `GaugeAnalysis.isGoodUpTo_mono`: goodness passes to smaller indices.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- A path of pairs that is exponentially small for large negative, or large positive, times
tends to zero at each point of a chart. -/
theorem tendsto_of_isExpSmall {T : Set ℝ} {u : ℝ → FramePair A} (h : IsExpSmall T u)
    {l : Filter ℝ} (hT : T ∈ l) (hl : Tendsto (fun t : ℝ => |t|) l atTop) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    Tendsto (fun t => (u t).2 i x μ) l (𝓝 0) := by
  obtain ⟨δ, hδ, hb⟩ := h
  obtain ⟨c, hc⟩ := hb i {x} isCompact_singleton (singleton_subset_iff.2 hx) 0
  have hlim : Tendsto (fun t : ℝ => c * Real.exp (-δ * |t|)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul c
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hT] with t ht
  simpa [norm_iteratedFDeriv_zero] using (hc t ht x rfl).2 μ

/-- Two forms, zero outside the charts and equal to the limit of one path, are equal. -/
theorem eq_of_isExpSmall {T : Set ℝ} {l : Filter ℝ} [l.NeBot] (hT : T ∈ l)
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) {B : ℝ → FrameOneForm A} {α α' : FrameOneForm A}
    (hα : ∀ i, ∀ x ∉ A.domain i, α i x = 0) (hα' : ∀ i, ∀ x ∉ A.domain i, α' i x = 0)
    (h : IsExpSmall T fun t => ((0 : FrameZeroForm A), B t - α))
    (h' : IsExpSmall T fun t => ((0 : FrameZeroForm A), B t - α')) : α = α' := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · funext μ
    have e := (tendsto_of_isExpSmall h' hT hl hx μ).sub (tendsto_of_isExpSmall h hT hl hx μ)
    rw [sub_zero] at e
    refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_const_nhds.congr fun t => ?_) e)
    show α i x μ - α' i x μ = B t i x μ - α' i x μ - (B t i x μ - α i x μ)
    abel
  · rw [hα i x hx, hα' i x hx]

variable {g : BifoldMetric A} {π : Perturbation A U w} {P : BifoldBundle A}
  {L : SpinLift P (U \ (S ∪ w))}

/-- A trajectory determines the connections that it joins. -/
theorem ends_unique_of_isFlowLine {α β α' β' : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (hα : P.IsConnection α) (hβ : P.IsConnection β) (hα' : P.IsConnection α')
    (hβ' : P.IsConnection β') (h : IsFlowLine g π L α β B) (h' : IsFlowLine g π L α' β' B) :
    α = α' ∧ β = β' :=
  ⟨eq_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hα.2.1 hα'.2.1 h.2.2.2.1 h'.2.2.2.1,
    eq_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hβ.2.1 hβ'.2.1 h.2.2.2.2
      h'.2.2.2.2⟩

/-- The constant path at a form is a trajectory only from that form to itself, and only when it is
critical. -/
theorem isFlowLine_const_iff {α β C : FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) :
    IsFlowLine g π L α β (fun _ => C) ↔ C ∈ criticalForms g π L ∧ α = C ∧ β = C := by
  constructor
  · intro h
    have hC := h.1 0
    have hsmall : ∀ T, IsExpSmall T fun _ : ℝ => ((0 : FrameZeroForm A), C - C) := fun T =>
      ⟨1, one_pos, fun i K _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩
    refine ⟨⟨hC, fun i x hx => funext fun μ => ?_⟩, ?_, ?_⟩
    · simpa using h.2.2.1 0 i μ x hx
    · exact eq_of_isExpSmall (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hα.2.1 hC.2.1 h.2.2.2.1
        (hsmall _)
    · exact eq_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hβ.2.1 hC.2.1 h.2.2.2.2
        (hsmall _)
  · rintro ⟨⟨hC, hv⟩, rfl, rfl⟩
    refine ⟨fun _ => hC, fun i μ => ?_, fun t i μ x hx => ?_, ?_, ?_⟩
    · exact (hC.1 i μ).comp contDiff_snd.contDiffOn fun p hp => hp.2
    · simpa using congrFun (hv i x hx) μ
    all_goals exact ⟨1, one_pos, fun i K _ _ k => ⟨0, fun t _ x _ => ⟨by simp, fun μ => by simp⟩⟩⟩

/-- A half-line of exponential smallness is kept by a translation in time, for paths that are
smooth. -/
theorem isExpSmall_comp_add {T : Set ℝ} {v : ℝ → FrameOneForm A} (s : ℝ)
    (hT : ∀ t ∈ T, t + s ∉ T → |t + s| ≤ |s| ∧ |t| ≤ |s|)
    (hv : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => v p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (h : IsExpSmall T fun t => ((0 : FrameZeroForm A), v t)) :
    IsExpSmall T fun t => ((0 : FrameZeroForm A), v (t + s)) := by
  obtain ⟨δ, hδ, hb⟩ := h
  refine ⟨δ, hδ, fun i C hC hsub k => ?_⟩
  obtain ⟨c, hc⟩ := hb i C hC hsub k
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ A.domain i) := isOpen_univ.prod (A.isOpen_domain i)
  have hcont : ∀ μ, ContinuousOn (iteratedFDeriv ℝ k fun p : ℝ × Coord 3 => v p.1 i p.2 μ)
      (univ ×ˢ A.domain i) := fun μ =>
    ((hv i μ).continuousOn_iteratedFDerivWithin (m := k) (WithTop.coe_le_coe.2 le_top)
      hopen.uniqueDiffOn).congr fun p hp => (iteratedFDerivWithin_of_isOpen k hopen hp).symm
  choose D hD using fun μ => (isCompact_Icc (a := -|s|) (b := |s|)).prod hC
    |>.exists_bound_of_continuousOn ((hcont μ).mono (prod_mono (subset_univ _) hsub))
  refine ⟨(max c 0 + ∑ μ, max (D μ) 0) * Real.exp (δ * |s|), fun t ht x hx => ⟨?_, fun μ => ?_⟩⟩
  · simp only [Pi.zero_apply, iteratedFDeriv_fun_zero, norm_zero]
    have : 0 ≤ ∑ μ, max (D μ) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    have := le_max_right c 0
    positivity
  have hsum : max (D μ) 0 ≤ ∑ ν, max (D ν) 0 :=
    Finset.single_le_sum (f := fun ν => max (D ν) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ μ)
  have e : ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => v (p.1 + s) i p.2 μ) (t, x)‖ =
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => v p.1 i p.2 μ) (t + s, x)‖ := by
    have := iteratedFDeriv_comp_add_right' (𝕜 := ℝ) (f := fun p : ℝ × Coord 3 => v p.1 i p.2 μ)
      k ((s, 0) : ℝ × Coord 3)
    simp only [Prod.fst_add, Prod.snd_add, add_zero] at this
    rw [congrFun this (t, x)]
    simp
  have hexp : ∀ r, |t| ≤ |r| + |s| →
      Real.exp (-δ * |r|) ≤ Real.exp (δ * |s|) * Real.exp (-δ * |t|) := fun r hr => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  refine e.trans_le ?_
  by_cases hts : t + s ∈ T
  · calc _ ≤ c * Real.exp (-δ * |t + s|) := (hc (t + s) hts x hx).2 μ
      _ ≤ max c 0 * Real.exp (-δ * |t + s|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ (max c 0 + ∑ ν, max (D ν) 0) * (Real.exp (δ * |s|) * Real.exp (-δ * |t|)) := by
        refine mul_le_mul ?_ (hexp _ ?_) (Real.exp_pos _).le ?_
        · linarith [le_max_right (D μ) 0]
        · simpa using abs_sub (t + s) s
        · linarith [le_max_right (D μ) 0, le_max_right c 0]
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := hT t ht hts
    calc _ ≤ D μ := hD μ (t + s, x) ⟨abs_le.1 h1, hx⟩
      _ ≤ (max c 0 + ∑ ν, max (D ν) 0) * (Real.exp (δ * |s|) * Real.exp (-δ * |t|)) := by
        have h3 : (1 : ℝ) ≤ Real.exp (δ * |s|) * Real.exp (-δ * |t|) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        nlinarith [le_max_left (D μ) 0, le_max_right c 0, le_max_right (D μ) 0]
      _ = _ := by ring

/-- A translate in time of a trajectory is a trajectory between the same connections. -/
theorem isFlowLine_comp_add {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (hα : P.IsConnection α) (hβ : P.IsConnection β) (h : IsFlowLine g π L α β B) (s : ℝ) :
    IsFlowLine g π L α β fun t => B (t + s) := by
  have hshift : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B (p.1 + s) i p.2 μ)
      (univ ×ˢ A.domain i) := fun i μ =>
    (h.2.1 i μ).comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨mem_univ _, hp.2⟩
  have hsub : ∀ {γ : FrameOneForm A}, P.IsConnection γ → ∀ i μ,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (B p.1 - γ) i p.2 μ) (univ ×ˢ A.domain i) :=
    fun hγ i μ => (h.2.1 i μ).sub ((hγ.1 i μ).comp contDiff_snd.contDiffOn fun p hp => hp.2)
  refine ⟨fun t => h.1 (t + s), hshift, fun t i μ x hx => ?_, ?_, ?_⟩
  · rw [deriv_comp_add_const (f := fun r => B r i x μ)]
    exact h.2.2.1 (t + s) i μ x hx
  · exact isExpSmall_comp_add (v := fun t => B t - α) s
      (fun t (ht : t ≤ 0) hts => by
        rw [mem_Iic, not_le] at hts
        refine ⟨?_, ?_⟩ <;>
          rw [abs_of_pos (show 0 < s by linarith)] <;> rw [abs_le] <;> constructor <;> linarith)
      (hsub hα) h.2.2.2.1
  · exact isExpSmall_comp_add (v := fun t => B t - β) s
      (fun t (ht : 0 ≤ t) hts => by
        rw [mem_Ici, not_le] at hts
        refine ⟨?_, ?_⟩ <;>
          rw [abs_of_neg (show s < 0 by linarith)] <;> rw [abs_le] <;> constructor <;> linarith)
      (hsub hβ) h.2.2.2.2

/-- A perturbation that is good up to the index `k` is good up to every smaller index. -/
theorem isGoodUpTo_mono {j k : ℤ} (hjk : j ≤ k) (h : IsGoodUpTo g π k) : IsGoodUpTo g π j :=
  fun B f g' hf hg c hc => (h B f g' hf hg c hc).imp_right fun h' β hβ b hb d hd =>
    h' β hβ b hb d (hd.trans hjk)

end GaugeAnalysis

end
