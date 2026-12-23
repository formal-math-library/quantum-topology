/-
Convergence to broken trajectories: subsequences, images, constant sequences and pairs.
-/
import Canon.Published2.BrokenTrajectory

/-!
# Convergence to broken trajectories

Subsequences and images under injective maps converge again; a path with limits at both ends is the
limit of its constant sequence; a pair of paths, of which the second is followed later and later,
breaks into the two.
-/

open Filter Set Topology

namespace Published2.BrokenTrajectory

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {I : ℕ → Set ℝ} {u : ℕ → ℝ → Y}
  {k : ℕ} {g : Fin (k + 1) → Y} {w : Fin k → ℝ → Y}

/-- Subsequences have the same broken limit. -/
theorem ConvergesToBroken.comp (h : ConvergesToBroken I u g w) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ConvergesToBroken (I ∘ φ) (u ∘ φ) g w := by
  obtain ⟨h1, h2, τ, h3, h4, h5, h6⟩ := h
  have hφ' := hφ.tendsto_atTop
  refine ⟨fun n => h1 _, h2, fun i => τ i ∘ φ, fun i j hij => (h3 i j hij).comp hφ',
    fun i T => hφ'.eventually (h4 i T), fun i t => ?_, fun i U hU => ?_⟩
  · exact (h5 i t).comp ((hφ'.comp tendsto_fst).prodMk tendsto_snd)
  · obtain ⟨T, hT⟩ := h6 i U hU
    exact ⟨T, hφ'.eventually hT⟩

/-- A continuous injective map preserves the convergence to a broken trajectory. -/
theorem ConvergesToBroken.map (h : ConvergesToBroken I u g w) {F : Y → Z} (hF : Continuous F)
    (hi : F.Injective) :
    ConvergesToBroken I (fun n t => F (u n t)) (F ∘ g) fun i t => F (w i t) := by
  obtain ⟨h1, h2, τ, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun i => ?_, τ, h3, h4, fun i t => (hF.tendsto _).comp (h5 i t), fun i U hU =>
    h6 i _ (hF.continuousAt hU)⟩
  obtain ⟨⟨s, t, hst⟩, ha, hb⟩ := h2 i
  exact ⟨⟨s, t, hi.ne hst⟩, (hF.tendsto _).comp ha, (hF.tendsto _).comp hb⟩

/-- If of two paths the second is followed later and later, the pair breaks into the first path and
then the second. -/
theorem convergesToBroken_prod {v : ℝ → Y} {v' : ℝ → Z} (hv : Continuous v) (hv' : Continuous v')
    {a b : Y} {a' b' : Z} (ha : Tendsto v atBot (𝓝 a)) (hb : Tendsto v atTop (𝓝 b))
    (ha' : Tendsto v' atBot (𝓝 a')) (hb' : Tendsto v' atTop (𝓝 b')) (hc : ∃ s t, v s ≠ v t)
    (hc' : ∃ s t, v' s ≠ v' t) :
    ConvergesToBroken (fun _ => univ) (fun (n : ℕ) (t : ℝ) => (v t, v' (t - n)))
      ![(a, a'), (b, a'), (b, b')] ![fun t => (v t, a'), fun t => (b, v' t)] := by
  refine ⟨fun _ => ordConnected_univ, ?_, ![fun _ => 0, fun n => n], ?_, by simp, ?_, ?_⟩
  · obtain ⟨s, t, hst⟩ := hc
    obtain ⟨s', t', hst'⟩ := hc'
    refine Fin.forall_fin_two.2 ⟨⟨⟨s, t, fun h => hst (congrArg Prod.fst h)⟩, ?_, ?_⟩,
      ⟨s', t', fun h => hst' (congrArg Prod.snd h)⟩, ?_, ?_⟩
    · exact ha.prodMk_nhds tendsto_const_nhds
    · exact hb.prodMk_nhds tendsto_const_nhds
    · exact tendsto_const_nhds.prodMk_nhds ha'
    · exact tendsto_const_nhds.prodMk_nhds hb'
  · simp [Fin.forall_fin_two, tendsto_natCast_atTop_atTop]
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · have h1 : Tendsto (fun p : ℕ × ℝ => p.2 + 0) (atTop ×ˢ 𝓝 t) (𝓝 t) := by
        simpa using tendsto_snd
      have h2 : Tendsto (fun p : ℕ × ℝ => p.2 + 0 - p.1) (atTop ×ˢ 𝓝 t) atBot :=
        h1.add_atBot (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp tendsto_fst))
      exact ((hv.tendsto t).comp h1).prodMk_nhds (ha'.comp h2)
    · have h1 : Tendsto (fun p : ℕ × ℝ => p.2 + p.1) (atTop ×ˢ 𝓝 t) atTop :=
        tendsto_snd.add_atTop (tendsto_natCast_atTop_atTop.comp tendsto_fst)
      have h2 : Tendsto (fun p : ℕ × ℝ => p.2 + p.1 - p.1) (atTop ×ˢ 𝓝 t) (𝓝 t) := by
        simpa using tendsto_snd
      exact (hb.comp h1).prodMk_nhds ((hv'.tendsto t).comp h2)
  · refine Fin.forall_fin_succ.2 ⟨fun U hU => ?_, Fin.forall_fin_two.2
      ⟨fun U hU => ?_, fun U hU => ?_⟩⟩ <;> obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
    · obtain ⟨T₁, h₁⟩ := eventually_atBot.1 (ha hA)
      obtain ⟨T₂, h₂⟩ := eventually_atBot.1 (ha' hB)
      refine ⟨max (-T₁) (-T₂), .of_forall fun n t _ _ h => hAB ⟨h₁ t ?_, h₂ (t - n) ?_⟩⟩
      · have : t ≤ 0 - max (-T₁) (-T₂) := h 0 (by decide)
        linarith [le_max_left (-T₁) (-T₂)]
      · have : t ≤ n - max (-T₁) (-T₂) := h 1 (by decide)
        linarith [le_max_right (-T₁) (-T₂)]
    · obtain ⟨T₁, h₁⟩ := eventually_atTop.1 (hb hA)
      obtain ⟨T₂, h₂⟩ := eventually_atBot.1 (ha' hB)
      refine ⟨max T₁ (-T₂), .of_forall fun n t _ h h' => hAB ⟨h₁ t ?_, h₂ (t - n) ?_⟩⟩
      · have : 0 + max T₁ (-T₂) ≤ t := h 0 (by decide)
        linarith [le_max_left T₁ (-T₂)]
      · have : t ≤ n - max T₁ (-T₂) := h' 1 (by decide)
        linarith [le_max_right T₁ (-T₂)]
    · obtain ⟨T₁, h₁⟩ := eventually_atTop.1 (hb hA)
      obtain ⟨T₂, h₂⟩ := eventually_atTop.1 (hb' hB)
      refine ⟨max T₁ T₂, .of_forall fun n t _ h _ => hAB ⟨h₁ t ?_, h₂ (t - n) ?_⟩⟩
      · have : 0 + max T₁ T₂ ≤ t := h 0 (by decide)
        linarith [le_max_left T₁ T₂]
      · have : n + max T₁ T₂ ≤ t := h 1 (by decide)
        linarith [le_max_right T₁ T₂]

/-- A path that is not constant, with limits at both ends, is the limit of its constant sequence. -/
theorem convergesToBroken_const {v : ℝ → Y} (hv : Continuous v) {a b : Y}
    (ha : Tendsto v atBot (𝓝 a)) (hb : Tendsto v atTop (𝓝 b)) (hc : ∃ s t, v s ≠ v t) :
    ConvergesToBroken (fun _ => univ) (fun _ => v) ![a, b] ![v] := by
  refine ⟨fun _ => ordConnected_univ, Fin.forall_fin_one.2 ⟨hc, ha, hb⟩, ![fun _ => 0], ?_, by simp,
    Fin.forall_fin_one.2 fun t => ?_, Fin.forall_fin_two.2 ⟨fun U hU => ?_, fun U hU => ?_⟩⟩
  · exact fun i j hij => absurd (Subsingleton.elim i j) hij.ne
  · have h : Tendsto (fun p : ℕ × ℝ => p.2 + 0) (atTop ×ˢ 𝓝 t) (𝓝 t) := by
      simpa using tendsto_snd
    exact (hv.tendsto t).comp h
  · obtain ⟨T, hT⟩ := eventually_atBot.1 (ha hU)
    exact ⟨-T, .of_forall fun n t _ _ h => hT t (by simpa using h 0 (by decide))⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (hb hU)
    exact ⟨T, .of_forall fun n t _ h _ => hT t (by simpa using h 0 (by decide))⟩

end Published2.BrokenTrajectory
