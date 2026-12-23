/-
Chains of strips and broken trajectories.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.BrokenTrajectory
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Chains of strips and broken trajectories

A map of the strip `[0, 1] × ℝ` is a path in the space of the maps of `[0, 1]`.  In this way the
convergence of maps of the strip to a chain, `FloerAnalysis.IsChainLimit`, is the official
convergence of paths to a broken trajectory, `Published2.BrokenTrajectory.ConvergesToBroken`.

## Main definitions

* `Published2.Links.BrokenTrajectory.levels hf`: the map `f` of the strip as a path.

## Main results

* `Published2.Links.BrokenTrajectory.exists_isChainLimit_iff`: chains of maps of the strip.
* `Published2.Links.BrokenTrajectory.convergesToBroken_comp_iff`: embeddings keep the convergence.
-/

open Filter Set Topology FloerAnalysis FloerAnalysis.CornerBreaking

namespace Published2.Links.BrokenTrajectory

section Levels

variable {X : Type*} [TopologicalSpace X]

/-- A map of the strip `[0, 1] × ℝ` as a path in the space of the maps of `[0, 1]`: at the time `t`
it is the map `s ↦ f (s, t)`. -/
def levels {f : ℝ × ℝ → X} (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) : C(ℝ, C(Icc (0 : ℝ) 1, X)) :=
  ContinuousMap.curry ⟨fun q => f (q.2, q.1), hf.comp_continuous (by fun_prop) fun q =>
    ⟨q.2.2, trivial⟩⟩

@[simp]
theorem levels_apply {f : ℝ × ℝ → X} (hf : ContinuousOn f (Icc 0 1 ×ˢ univ)) (t : ℝ)
    (s : Icc (0 : ℝ) 1) : levels hf t s = f (s, t) := rfl

end Levels

section Embedding

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {φ : P → Q}

/-- An embedding keeps and reflects the convergence to a broken trajectory. -/
theorem convergesToBroken_comp_iff (hφ : IsEmbedding φ) {I : ℕ → Set ℝ} {u : ℕ → ℝ → P} {k : ℕ}
    {g : Fin (k + 1) → P} {w : Fin k → ℝ → P} :
    BrokenTrajectory.ConvergesToBroken I (fun n t => φ (u n t)) (fun i => φ (g i))
      (fun i t => φ (w i t)) ↔ BrokenTrajectory.ConvergesToBroken I u g w := by
  have key {α : Type} {F : Filter α} {h : α → P} {x : P} :
      Tendsto (fun a => φ (h a)) F (𝓝 (φ x)) ↔ Tendsto h F (𝓝 x) := hφ.tendsto_nhds_iff.symm
  have near (x : P) (S : Set P → Prop) (hS : ∀ ⦃U V⦄, U ⊆ V → S U → S V) :
      (∀ U ∈ 𝓝 (φ x), S (φ ⁻¹' U)) ↔ ∀ V ∈ 𝓝 x, S V := by
    refine ⟨fun h V hV => ?_, fun h U hU => h _ (hφ.continuous.continuousAt hU)⟩
    rw [hφ.nhds_eq_comap, mem_comap] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    exact hS hUV (h U hU)
  simp only [BrokenTrajectory.ConvergesToBroken, hφ.injective.ne_iff, key]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun τ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun i => near (g i) (fun U => ∃ T, ∀ᶠ n in atTop, ∀ t ∈ I n,
        (∀ j : Fin k, j.castSucc < i → τ j n + T ≤ t) →
          (∀ j : Fin k, i ≤ j.castSucc → t ≤ τ j n - T) → u n t ∈ U) fun U V hUV => ?_
  exact fun ⟨T, hT⟩ => ⟨T, hT.mono fun n hn t ht h h' => hUV (hn t ht h h')⟩

end Embedding

variable {W : Type*} [MetricSpace W] {f : ℕ → ℝ × ℝ → W} {k : ℕ} {p : Fin (k + 1) → W}
  {v : Fin k → ℝ × ℝ → W}

/-- **Maps `f n` of the strip converge to a chain of non-constant maps exactly when they converge to
a broken trajectory in the official sense**, as paths in the space of the maps of `[0, 1]`. -/
theorem exists_isChainLimit_iff (hf : ∀ n, ContinuousOn (f n) (Icc 0 1 ×ˢ univ))
    (hv : ∀ i, ContinuousOn (v i) (Icc 0 1 ×ˢ univ)) :
    ((∀ i, ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v i z ≠ p i.castSucc) ∧
        ∃ c, IsChainLimit f k p v c) ↔
      BrokenTrajectory.ConvergesToBroken (fun _ => univ) (fun n => levels (hf n))
        (fun i => .const _ (p i)) fun i => levels (hv i) := by
  have hne (i : Fin k) (h : Tendsto (levels (hv i)) atBot (𝓝 (.const _ (p i.castSucc)))) :
      (∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v i z ≠ p i.castSucc) ↔
        ∃ s t, levels (hv i) s ≠ levels (hv i) t := by
    rw [← exists_ne_iff h]
    constructor
    · rintro ⟨⟨s, t⟩, hs, hz⟩
      exact ⟨t, fun h => hz (DFunLike.congr_fun h ⟨s, hs.1⟩)⟩
    · rintro ⟨t, ht⟩
      obtain ⟨s, hs⟩ := DFunLike.ne_iff.1 ht
      exact ⟨(s, t), ⟨s.2, trivial⟩, hs⟩
  constructor
  · rintro ⟨hn, c, h⟩
    have hbot (i : Fin k) : Tendsto (levels (hv i)) atBot (𝓝 (.const _ (p i.castSucc))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨R, hR⟩ := h.end_bot i ε hε
      filter_upwards [eventually_le_atBot (-R)] with t ht
      exact (ContinuousMap.dist_lt_iff hε).2 fun s => hR (s, t) ⟨s.2, ht⟩
    have htop (i : Fin k) : Tendsto (levels (hv i)) atTop (𝓝 (.const _ (p i.succ))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨R, hR⟩ := h.end_top i ε hε
      filter_upwards [eventually_ge_atTop R] with t ht
      exact (ContinuousMap.dist_lt_iff hε).2 fun s => hR (s, t) ⟨s.2, ht⟩
    refine ⟨fun _ => ordConnected_univ, fun i => ⟨(hne i (hbot i)).1 (hn i), hbot i, htop i⟩,
      fun i n => c n i, h.gap, fun _ _ => .of_forall fun _ => subset_univ _, fun i =>
        (translatesTo_iff (γ := fun n => levels (hf n)) (τ := fun n => c n i)).2
          ⟨(levels (hv i)).continuous, fun L δ hδ => ?_⟩, fun i U hU => ?_⟩
    · filter_upwards [h.tendsto i L δ hδ] with n hn t ht
      refine (ContinuousMap.dist_le hδ.le).2 fun s => ?_
      have := hn (s, t) ⟨s.2, ht⟩
      simpa [add_comm] using this.le
    · obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
      obtain ⟨R, hR⟩ := h.neck ε hε
      refine ⟨R, hR.mono fun n hn t _ h₁ h₂ => hU ?_⟩
      exact (ContinuousMap.dist_lt_iff hε).2 fun s => hn i (s, t) ⟨s.2, trivial⟩ h₁ h₂
  · rintro ⟨-, hw, τ, gap, -, conv, near⟩
    refine ⟨fun i => (hne i (hw i).2.1).2 (hw i).1, fun n i => τ i n, gap, fun i R ε hε => ?_,
      fun i ε hε => ?_, fun i ε hε => ?_, fun ε hε => ?_⟩
    · have h := (translatesTo_iff (γ := fun n => levels (hf n)) (τ := τ i) (v := levels (hv i))).1
        (conv i)
      filter_upwards [h.2 R _ (half_pos hε)] with n hn z hz
      have := (ContinuousMap.dist_apply_le_dist ⟨z.1, hz.1⟩).trans (hn z.2 hz.2)
      rw [add_comm] at this
      exact this.trans_lt (half_lt_self hε)
    · obtain ⟨a, ha⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 (hw i).2.1 ε hε)
      refine ⟨-a, fun z hz => (ContinuousMap.dist_lt_iff hε).1 (ha z.2 ?_) ⟨z.1, hz.1⟩⟩
      simpa using hz.2
    · obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hw i).2.2 ε hε)
      exact ⟨a, fun z hz => (ContinuousMap.dist_lt_iff hε).1 (ha z.2 hz.2) ⟨z.1, hz.1⟩⟩
    · choose T hT using fun j => near j _ (Metric.ball_mem_nhds _ hε)
      obtain ⟨R, hR⟩ := Finite.bddAbove_range T
      refine ⟨R, (eventually_all.2 hT).mono fun n hn j z hz h₁ h₂ => ?_⟩
      have hj : T j ≤ R := hR ⟨j, rfl⟩
      exact (ContinuousMap.dist_lt_iff hε).1 (hn j z.2 trivial (fun i hi => by linarith [h₁ i hi])
        fun i hi => by linarith [h₂ i hi]) ⟨z.1, hz.1⟩

end Published2.Links.BrokenTrajectory
