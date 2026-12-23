/-
A diagram of genus one by a bend of the surface of a diagram of genus zero.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Bending a sphere

The surface of a diagram of genus zero is bent off the basepoint. The two circles of the bend meet
once and do not separate the new surface, so they make a diagram of genus one with the same
basepoint.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_bentDiagram`: the diagram.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis Canon.BirthModel Bridge.Stable
  FloerAnalysis.Grid FloerAnalysis.BendLevel FloerAnalysis.Diag
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The bend of a sphere** off the basepoint is the surface of a diagram of genus one. -/
theorem exists_bentDiagram (D : AnalyticDiagram o) (hg : D.genus = 0) {V : Set M}
    {ψ : OpenPartialHomeomorph M Space} (hB : IsBendIn D.upperBodyᶜ V ψ)
    (hwψ : D.inclusion D.basepoint ∉ ψ.source) :
    ∃ E : AnalyticDiagram o, E.genus = 1 ∧ E.lowerBody = closure V ∧ E.upperBody = Vᶜ ∧
      (range fun i => range (E.inclusion ∘ E.lower i)) = {ψ.symm '' range (ovalLoop 1 1)} ∧
      (range fun i => range (E.inclusion ∘ E.upper i)) = {ψ.symm '' range (ovalLoop (-1) 2)} ∧
      E.inclusion E.basepoint = D.inclusion D.basepoint ∧
      IsPreconnected (frontier V \ ψ.symm '' ovals) := by
  have hsc := D.isDiagram.complexStructure
  have := SmoothEmbedding.isManifold_real D.Surface
  have hH : Manifold3.IsHeegaardSplitting 0 D.lowerBody D.upperBody := hg ▸ hsc.isHeegaardSplitting
  have hcl := closure_compl_snd hH
  have hs₀ : Manifold3.IsSmoothHeegaardSplitting 0 (closure D.upperBodyᶜ) D.upperBodyᶜᶜ := by
    rw [hcl, compl_compl]
    exact isSmoothHeegaardSplitting_of_isEmbedding hH hsc.contMDiff hsc.isEmbedding
      hsc.injective_mfderiv hsc.range_eq
  have hs := hB.isSmoothHeegaardSplitting o hs₀
  obtain ⟨X, _, _, _, _, _, oX, C, hC, hCi, hoX, h₁, h₂, hlev, htype⟩ := hB.exists_collar o hs
  have hinter : closure V ∩ Vᶜ = frontier V := hB.closure_inter_compl
  have hcemb : IsEmbedding (level C) := (Continuous.isClosedEmbedding
    (hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (hCi e)).isEmbedding
  obtain ⟨a, ha, hac⟩ := hB.exists_circle hC hCi hlev (σ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
  obtain ⟨b, hb, hbc⟩ := hB.exists_circle hC hCi hlev (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
  have himg : ∀ (c : Circle → X) (σ : ℝ) (i : Fin 3),
      (∀ u, level C (c u) = ψ.symm (ovalLoop σ i u)) →
        range (level C ∘ c) = ψ.symm '' range (ovalLoop σ i) := fun c σ i hc =>
    (congrArg range (funext hc)).trans (range_comp _ _)
  -- the basepoint
  have hwH : D.inclusion D.basepoint ∈ D.lowerBody ∩ D.upperBody :=
    hsc.range_eq.le (mem_range_self _)
  obtain ⟨v, hv⟩ : D.inclusion D.basepoint ∈ range (level C) := hlev.ge <| hinter ▸
    ⟨(hB.closure_iff_out hwψ).2 (hcl.symm ▸ hwH.1), by
      rw [mem_compl_iff, hB.mem_iff_out _ hwψ, mem_compl_iff, not_not]
      exact hwH.2⟩
  have hoffC : ∀ t : Set Space, D.inclusion D.basepoint ∉ ψ.symm '' t := by
    rintro t ⟨x, -, hx⟩
    exact hwψ (hx ▸ ψ.map_target (hB.mem_target x))
  -- the complements of the circles are connected
  have hS := hsc.isHeegaardSplitting.isConnected_inter
  rw [← hsc.range_eq, ← image_univ] at hS
  have : ConnectedSpace D.Surface := connectedSpace_iff_univ.2 ⟨⟨D.basepoint, mem_univ _⟩,
    hsc.isEmbedding.toIsInducing.isPreconnected_image.1 hS.isPreconnected⟩
  have : T2Space D.Surface := hsc.isEmbedding.t2Space
  obtain ⟨p₀, hp₀⟩ : ψ.symm 0 ∈ range D.inclusion := by
    rw [hsc.range_eq, ← frontier_compl_snd hH, mem_frontier_iff_flat hB.mem_maximalAtlas
      (fun x hx => (hB.mem_iff x hx).1) (ψ.map_target (hB.mem_target 0)),
      ψ.right_inv (hB.mem_target 0)]
    simp [flat]
  have hconn : IsPreconnected (frontier D.upperBodyᶜ \ {ψ.symm 0}) := by
    rw [frontier_compl_snd hH, ← hsc.range_eq, ← hp₀]
    exact isPreconnected_range_sdiff_singleton hsc.isEmbedding p₀
  have hcc : ∀ t : Set Space, t ⊆ ovals → ∀ x ∈ (closure V ∩ Vᶜ) \ ψ.symm '' t,
      D.inclusion D.basepoint ∈ connectedComponentIn ((closure V ∩ Vᶜ) \ ψ.symm '' t) x := by
    intro t ht x hx
    rw [hinter] at hx ⊢
    rw [(hB.isPreconnected_frontier_sdiff hconn ht).connectedComponentIn hx]
    exact ⟨hlev.le ⟨v, hv⟩, hoffC t⟩
  have : Nonempty (Fin (1 + 1 - 1)) := ⟨⟨0, by norm_num⟩⟩
  have : Subsingleton (Fin (1 + 1 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hsetA : Manifold3.circleSet (fun _ : Fin (1 + 1 - 1) => level C ∘ a) =
      ψ.symm '' range (ovalLoop 1 1) := by
    rw [Manifold3.circleSet, iUnion_const, himg a _ _ hac]
  have hsetB : Manifold3.circleSet (fun _ : Fin (1 + 1 - 1) => level C ∘ b) =
      ψ.symm '' range (ovalLoop (-1) 2) := by
    rw [Manifold3.circleSet, iUnion_const, himg b _ _ hbc]
  have hpointed : Manifold3.IsPointedHeegaardDiagram 1 1 (closure V) Vᶜ
      (fun _ : Fin (1 + 1 - 1) => level C ∘ a) (fun _ => level C ∘ b) (level C ∘ ![v]) := by
    have hwv : level C ∘ ![v] = ![D.inclusion D.basepoint] := funext fun i => by
      simp [hv, Subsingleton.elim i 0]
    rw [hwv]
    refine ⟨hs.isHeegaardSplitting, fun _ => hcemb.comp ha.isEmbedding,
      fun _ => hcemb.comp hb.isEmbedding,
      fun _ => by rw [hinter, ← hlev]; exact range_comp_subset_range _ _,
      fun _ => by rw [hinter, ← hlev]; exact range_comp_subset_range _ _,
      fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun _ => ?_, fun _ => ?_, ?_, one_pos, injective_of_subsingleton _, fun i => ?_, ?_, ?_⟩
    · obtain ⟨G, hG, hGV, hG', hGc⟩ := hB.exists_lower_disc
      exact ⟨G, hG, hGV, hG', fun ζ u e => (hGc ζ u e).trans (hac u).symm⟩
    · obtain ⟨G, hG, hGV, hG', hGc⟩ := hB.exists_upper_disc
      exact ⟨G, hG, hGV, hG', fun ζ u e => (hGc ζ u e).trans (hbc u).symm⟩
    · rw [hsetA, hsetB, ← himg a _ _ hac, ← himg b _ _ hbc, hinter, ← hlev, range_comp, range_comp,
        ← image_inter hcemb.injective]
      rintro _ ⟨x, ⟨⟨s, rfl⟩, t, ht⟩, rfl⟩
      obtain ⟨c, -, hxc, hc0, hca, hcb⟩ :=
        hB.exists_axes_chart hC hCi hlev ha hb hac hbc ht.symm
      exact exists_isCrossingChart_of_axes hcemb hxc hc0 hca hcb
    · rw [Matrix.cons_val_fin_one, hsetA, hsetB]
      exact ⟨hinter.ge (hlev.le ⟨v, hv⟩), fun h => h.elim (hoffC _) (hoffC _)⟩
    · intro x hx
      rw [hsetA] at hx ⊢
      exact ⟨0, hcc _ (subset_union_left.trans ovals_eq.le) x hx, fun _ _ => Subsingleton.elim _ _⟩
    · intro x hx
      rw [hsetB] at hx ⊢
      exact ⟨0, hcc _ (subset_union_right.trans ovals_eq.le) x hx,
        fun _ _ => Subsingleton.elim _ _⟩
  have hsd : IsSmoothDiagram o 1 1 oX C (closure V) Vᶜ (fun _ => a) (fun _ => b) ![v] :=
    ⟨htype, hC, hCi, hoX, h₁, h₂, hlev.trans hinter.symm, fun _ => ha, fun _ => hb,
      fun _ _ s t e => hB.exists_axes_chart hC hCi hlev ha hb hac hbc e, hpointed⟩
  obtain ⟨E, hE, hQ, -⟩ := hsd.exists_analyticDiagram_over
  obtain ⟨q1, q2, q3, q4, q5⟩ := hQ (fun _ H H' α β z => H = closure V ∧ H' = Vᶜ ∧
      (range fun i => range (α i)) = {ψ.symm '' range (ovalLoop 1 1)} ∧
      (range fun i => range (β i)) = {ψ.symm '' range (ovalLoop (-1) 2)} ∧
      z = D.inclusion D.basepoint)
    ⟨rfl, rfl, range_const.trans (congrArg singleton (himg a _ _ hac)),
      range_const.trans (congrArg singleton (himg b _ _ hbc)), hv⟩
  exact ⟨E, hE, q1, q2, q3, q4, q5, hB.isPreconnected_frontier_sdiff hconn subset_rfl⟩

end FurtherTheory.FloerNaturality.Placement

end
