/-
The Heegaard diagram of a bent surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LevelCharts
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendOvals
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentDiagram.BendIn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentDiagram.Circles

/-!
# The diagram of a bent surface

The bend of a Heegaard surface is a Heegaard surface of the next genus. A Heegaard diagram whose
circles are off the chart of the bend, together with the two ovals of the bend, is one of the bent
surface. The symmetry of the bend exchanges its two sides, so that one of them is enough.

## Main results

* `FurtherProofs.KuperbergFramed.IsBentSurface.isHeegaardDiagram`.
-/

open Set Metric Function Topology Canon.BirthModel FloerAnalysis.Grid
open FloerAnalysis.BendLevel (ovalLoop)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h h' : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M} {ψ : OpenPartialHomeomorph M Space} {d e : ℝ}

/-- The oval of a bend is a continuous curve. -/
theorem continuous_bendOval (hd : d = 1 ∨ d = -1) : Continuous (bendOval d) := by
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  refine bendMorse.continuousOn_symm.comp_continuous (by fun_prop) fun z => ?_
  obtain ⟨h1, h2⟩ := bendMorse_bendOval hd2 z
  exact h2 ▸ bendMorse.map_source h1

/-- The points where a function is not positive are limits of those where it is negative, when its
zeros are regular. -/
theorem closure_neg_of_regular (hc : Continuous h)
    (hr : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) :
    closure {p | h p < 0} = {p | h p ≤ 0} := by
  refine Subset.antisymm (closure_lt_subset_le hc continuous_const) fun p hp => ?_
  rcases (show h p ≤ 0 from hp).lt_or_eq with hlt | h0
  · exact subset_closure hlt
  · by_contra hn
    refine hr p h0 (IsLocalMin.mfderiv_eq_zero ?_)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with q hq
    rw [h0]
    exact not_lt.1 fun hlt => hq (subset_closure hlt)

/-- The two ovals are exchanged by the symmetry of the bend, and so are the sides of the surface. -/
theorem IsBentSurface.flip [IsManifold (𝓡 3) ∞ M] (hb : IsBentSurface h h' ψ) :
    IsBentSurface (fun p => -h p) (fun p => -h' p)
      (ψ.transHomeomorph bendFlip.toHomeomorph) := by
  have hflat : ∀ p, flat 1 (-1) (bendFlip p) = -flat 1 (-1) p := fun p => by
    simp [flat]
    ring
  have hneg : ∀ {f : M → ℝ}, (∀ p, f p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p ≠ 0) →
      ∀ p, -f p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => -f p) p ≠ 0 := fun {f} hf p hp h0 => by
    refine hf p (neg_eq_zero.1 hp) ?_
    rw [← neg_eq_zero, ← mfderiv_neg]
    exact h0
  have hball : ∀ {r : ℝ} {y : Space}, y ∈ closedBall 0 r → bendFlip y ∈ closedBall 0 r :=
    fun hy => by rwa [mem_closedBall_zero_iff, bendFlip.norm_map, ← mem_closedBall_zero_iff]
  refine ⟨hb.contMDiff.neg, hneg hb.regular, hb.contMDiff_bent.neg, hneg hb.regular_bent,
    Canon.transHomeomorph_mem_maximalAtlas_of_contDiff hb.mem_maximalAtlas _ bendFlip.contDiff
      bendFlip.symm.contDiff, fun y hy => hb.closedBall_subset (hball hy), fun y hy => ?_,
      fun y hy => ?_, fun p hp => ?_⟩
  · show SignType.sign (-h (ψ.symm (bendFlip y))) = _
    rw [Left.sign_neg, hb.sign_eq _ (hball hy), hflat, Left.sign_neg, neg_neg]
  · show SignType.sign (-h' (ψ.symm (bendFlip y))) = _
    rw [Left.sign_neg, hb.sign_bent _ (hball hy), height_bendFlip, Left.sign_neg, neg_neg]
  · show SignType.sign (-h' p) = SignType.sign (-h p)
    rw [Left.sign_neg, Left.sign_neg, hb.sign_out p]
    rintro ⟨y, hy, rfl⟩
    exact hp ⟨bendFlip y, hball hy, congrArg ψ.symm (bendFlip.symm_apply_apply y)⟩

variable [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]

/-- The lower half of the diagram of a bent surface. -/
theorem IsBentSurface.isAttachingCircles (hb : IsBentSurface h h' ψ)
    (o : Manifold.Orientation (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g {p | h p ≤ 0} {p | 0 ≤ h p})
    (ha : Manifold3.IsAttachingCircles {p | h p ≤ 0} {p | 0 ≤ h p} α)
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hd : d = 1 ∨ d = -1) :
    Manifold3.IsHeegaardSplitting (g + 1) {p | h' p ≤ 0} {p | 0 ≤ h' p} ∧
      Manifold3.IsAttachingCircles {p | h' p ≤ 0} {p | 0 ≤ h' p}
        (Fin.cons (fun z => ψ.symm (bendOval d z)) α) := by
  obtain ⟨S, _, _, _, _, ι, hι⟩ :=
    exists_isSurfaceComplexStructure o hb.contMDiff hb.regular hs
  have hcompl : ∀ f : M → ℝ, {p | f p < 0}ᶜ = {p | 0 ≤ f p} := fun f => by
    ext p
    simp
  have hcl' := closure_neg_of_regular hb.contMDiff_bent.continuous hb.regular_bent
  have hU : {p | 0 ≤ h p}ᶜ = {p | h p < 0} := by rw [← hcompl, compl_compl]
  have hflat := isFlatSide_compl_snd hs hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq
  have hcl := closure_compl_snd hs
  have hfr := hι.range_eq.trans (frontier_compl_snd hs).symm
  rw [hU] at hflat hcl hfr
  obtain ⟨φ, hB, hφs, hφ⟩ := hb.exists_isBendIn hflat
  have : ConnectedSpace M := hs.connectedSpace
  have hs' := (hB.isSmoothHeegaardSplitting o (by
    rw [hcl, hcompl]
    exact isSmoothHeegaardSplitting_of_isEmbedding hs hι.contMDiff hι.isEmbedding
      hι.injective_mfderiv hι.range_eq)).isHeegaardSplitting
  obtain ⟨hi, hr, -⟩ := range_bendOval hd
  have hnorm : ∀ y ∈ range (ovalLoop 1 1), ‖y‖ ≤ 46 := by
    rintro _ ⟨u, rfl⟩
    exact (norm_ovalDisc_le (by norm_num) _ _).trans (by norm_num)
  have hr' : range (fun z => ψ.symm (bendOval d z)) = φ.symm '' range (ovalLoop 1 1) := by
    rw [image_congr fun y hy => hφ y (hnorm y hy), ← hr]
    exact range_comp ψ.symm (bendOval d)
  have ht : ∀ z, bendOval d z ∈ ψ.target := fun z => hb.closedBall_subset
    (mem_closedBall_zero_iff.2 ((hnorm _ (hr ▸ mem_range_self z)).trans (by norm_num)))
  have hc : IsEmbedding fun z => ψ.symm (bendOval d z) :=
    ((ψ.continuousOn_symm.comp_continuous (continuous_bendOval hd) ht).isClosedEmbedding
      fun z w hzw => hi (ψ.symm.injOn (ht z) (ht w) hzw)).isEmbedding
  have key := isAttachingCircles_bend hB o hs' hι.isEmbedding hfr (α := α)
    (by rwa [hcl, hcompl]) (fun i => (hα i).mono_left hφs) hc hr'
  rw [hcl', hcompl] at hs' key
  exact ⟨hs', key⟩

/-- **The diagram of a bent surface**: the circles of the old diagram, off the chart of the bend,
and the two ovals. -/
theorem IsBentSurface.isHeegaardDiagram (hb : IsBentSurface h h' ψ)
    (o : Manifold.Orientation (𝓡 3) M)
    (hD : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α β)
    (hα : ∀ i, Disjoint ψ.source (range (α i))) (hβ : ∀ j, Disjoint ψ.source (range (β j)))
    (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1) :
    Manifold3.IsHeegaardDiagram (g + 1) {p | h' p ≤ 0} {p | 0 ≤ h' p}
      (Fin.cons (fun z => ψ.symm (bendOval d z)) α)
      (Fin.cons (fun z => ψ.symm (bendFlip (bendOval e z))) β) := by
  obtain ⟨hs, ha, hb'⟩ := Manifold3.isHeegaardDiagram_iff.1 hD
  obtain ⟨hs', ha'⟩ := hb.isAttachingCircles o hs ha hα hd
  have hneg : ∀ f : M → ℝ, {p | -f p ≤ 0} = {p | 0 ≤ f p} ∧ {p | 0 ≤ -f p} = {p | f p ≤ 0} :=
    fun f => by simp
  have key := (hb.flip.isAttachingCircles o (α := β) (d := e) (by
    rw [(hneg h).1, (hneg h).2]
    exact hs.symm) (by rwa [(hneg h).1, (hneg h).2]) hβ he).2
  rw [(hneg h').1, (hneg h').2] at key
  exact Manifold3.isHeegaardDiagram_iff.2 ⟨hs', ha', key⟩

end FurtherProofs.KuperbergFramed
