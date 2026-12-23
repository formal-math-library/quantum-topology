import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkIsomorphisms

/-!
# Local sections of maps that are fibre bundles

If a map from a family of manifolds with walls is a fibre bundle over a set, then through every
point over this set there is a local section, and the points nearby move along these sections to the
fibre over a given point.

## Main results

* `HigherFusion.FramedFamily.IsFibreBundle.exists_sections`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

/-- **Local sections of a map that is a fibre bundle.**  Near the point `b` of `S` the points over
`S` move along sections to the fibre over `b`, and the sections through the points of this fibre are
smooth and keep the walls. -/
theorem FramedFamily.IsFibreBundle.exists_sections {Q : ParameterSpace} {W : FramedFamily Q} {N : ℕ}
    {f : Q.Points W.dim → Fin N → ℝ} {S : Set (Q.Points N)} (h : (W.fibres f).IsFibreBundle S)
    (hf : Q.IsSmoothOn f W.space) {b : Q.Points N} (hb : b ∈ S) :
    ∃ O ∈ 𝓝[S] b, O ⊆ S ∧ ∃ (τ : Q.Points W.dim → Fin W.dim → ℝ)
      (σ : Q.Points W.dim → Q.Points N → Q.Points W.dim),
      Q.IsSmoothOn τ {y ∈ W.space | (f y, y.2) ∈ O} ∧
        (∀ y ∈ W.space, (f y, y.2) ∈ O → (τ y, b.2) ∈ W.space ∧ f (τ y, b.2) = b.1 ∧
          σ (τ y, b.2) (f y, y.2) = y) ∧
            ∀ e ∈ W.space, (f e, e.2) = b → σ e b = e ∧
              (∀ c ∈ O, σ e c ∈ W.space ∧ (f (σ e c), (σ e c).2) = c ∧ τ (σ e c) = e.1 ∧
                (σ e c ∈ W.wall ↔ e ∈ W.wall)) ∧
                ∃ g : (Fin N → ℝ) × Q.Vec → Fin W.dim → ℝ,
                  (∀ᶠ v in 𝓝 (Q.toVec b), ContDiffAt ℝ ∞ g v) ∧
                    ∀ᶠ c in 𝓝[S] b, σ e c = (g (Q.toVec c), c.2) := by
  obtain ⟨O, hO, τ, σ, hτs, hσs, hτ, hσ⟩ := h b hb
  have hbO : b ∈ O ∩ S := ⟨mem_of_mem_nhds hO, hb⟩
  have hy : ∀ y ∈ W.space, (f y, y.2) ∈ O ∩ S → (τ (y.1, f y, y.2), b) ∈ (W.fibres f).space ∧
      (σ (τ (y.1, f y, y.2), b), b) ∈ (W.fibres f).space ∧
        τ (σ (τ (y.1, f y, y.2), b), b) = τ (y.1, f y, y.2) ∧
          σ (τ (y.1, f y, y.2), f y, y.2) = y.1 := fun y hy hyO => by
    obtain ⟨h1, h2, -⟩ := hτ (y.1, f y, y.2) ⟨hy, rfl⟩ hyO
    obtain ⟨h3, h4⟩ := hσ (τ (y.1, f y, y.2), b) h1 hbO
    exact ⟨h1, h3, h4, h2⟩
  refine ⟨O ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hO) self_mem_nhdsWithin, inter_subset_right,
    fun y => σ (τ (y.1, f y, y.2), b), fun e c => (σ (τ (e.1, b), c), c.2), ?_, ?_, ?_⟩
  · refine hσs.comp (hτs.comp (a := Prod.fst) (g := fun y => (f y, y.2))
      (ParameterSpace.isSmoothOn_fst _) ((hf.mono fun y hy => hy.1).prodMk fun _ _ =>
        ⟨Prod.snd, .of_forall fun _ => contDiffAt_snd, .of_forall fun _ => rfl⟩) fun y hy => ?_)
          (g := fun _ => b) (fun _ _ => ⟨_, .of_forall fun _ => contDiffAt_const,
            .of_forall fun _ => rfl⟩) fun y hyO => ?_
    · exact ⟨⟨hy.1, rfl⟩, hy.2⟩
    · exact ⟨(hy y hyO.1 hyO.2).1, hbO⟩
  · intro y hyW hyO
    obtain ⟨h1, h2, h3, h4⟩ := hy y hyW hyO
    exact ⟨h2.1, h2.2, Prod.ext ((congrArg (fun e => σ (e, f y, y.2)) h3).trans h4) rfl⟩
  · rintro e he rfl
    obtain ⟨h1, -, -, h2⟩ := hy e he hbO
    have h3 := hτ (e.1, f e, e.2) ⟨he, rfl⟩ hbO
    refine ⟨Prod.ext h2 rfl, fun c hc => ?_, ?_⟩
    · obtain ⟨h4, h5⟩ := hσ (τ (e.1, f e, e.2), c) h1 hc
      have h6 : f (σ (τ (e.1, f e, e.2), c), c.2) = c.1 := h4.2
      have h7 := hτ (σ (τ (e.1, f e, e.2), c), c) h4 hc
      refine ⟨h4.1, Prod.ext h6 rfl, ?_, ?_⟩
      · change σ (τ (σ (τ (e.1, f e, e.2), c), f (σ (τ (e.1, f e, e.2), c), c.2), c.2), _) = _
        rw [h6]
        exact (congrArg (fun a => σ (a, f e, e.2)) h5).trans h2
      · have h8 := h7.2.2
        rw [h5] at h8
        exact ⟨fun h => (h3.2.2.1 (h8.2 ⟨h, h6⟩)).1, fun h => (h8.1 (h3.2.2.2 ⟨h, rfl⟩)).1⟩
    · obtain ⟨g, hg, hgσ⟩ := hσs (τ (e.1, f e, e.2), f e, e.2) ⟨h1, hbO⟩
      refine ⟨fun v => g (τ (e.1, f e, e.2), v), ?_, ?_⟩
      · filter_upwards [(Continuous.prodMk_right (τ (e.1, f e, e.2))).continuousAt.eventually hg]
          with v hv
        exact ContDiffAt.comp v hv (contDiffAt_const.prodMk contDiffAt_id)
      · have ht : Tendsto (fun c => (τ (e.1, f e, e.2), c)) (𝓝[S] (f e, e.2))
            (𝓝[{w | (w.1, f e, e.2) ∈ (W.fibres f).space ∧ w.2 ∈ O ∩ S}]
              (τ (e.1, f e, e.2), f e, e.2)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((Continuous.prodMk_right _).tendsto _).mono_left
            nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with c hc hcO
          exact ⟨h1, hcO, hc⟩
        filter_upwards [ht.eventually hgσ] with c hc
        exact Prod.ext hc rfl

end HigherFusion

end
