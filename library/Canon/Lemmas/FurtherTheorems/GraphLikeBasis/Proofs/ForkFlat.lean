/-
Flat vectors over states off a fork disc.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatExists
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredFork
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlidPairs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VerticalFramings

/-!
# Flat vectors over states off a fork disc

If flat bands over the curves of a planar handlebody are a state of the graph off a fork disc, then
their vector is the flat vector of the graph with straight strands on the two edges of the fork.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsForkDisc.symm`: the edges of a fork may be exchanged.
* `FurtherTheorems.GraphLikeBasis.IsForkState.isFlatVector`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein Skein.StripGraph
open TemperleyLiebB (Diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool} {ρ : F → ℝ} {c : ℝ → F}
  {B : Set F}

/-- **The two edges of a fork disc may be exchanged**, if the rim is run through backwards. -/
theorem IsForkDisc.symm (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) :
    IsForkDisc G h₂ h₁ h₃ ρ (fun t => c (-t)) B := by
  have him : ∀ a b : ℝ, (fun t => c (-t)) '' Icc a b = c '' Icc (-b) (-a) := fun a b => by
    rw [← image_image c, image_neg_eq_neg, neg_Icc]
  obtain ⟨a, b, ha, hab, hb, h1, h2⟩ := hB.ends
  exact
    { homeomorph := hB.homeomorph
      nonneg := hB.nonneg
      vertex := hB.vertex
      left := hB.right
      right := hB.left
      stick := hB.stick
      strips := fun e h h' => hB.strips e h' h
      discs := hB.discs
      isRimArc :=
        { contMDiff := hB.isRimArc.contMDiff.comp contDiff_neg.contMDiff
          mfderiv_ne_zero := fun t h => by
            have h' := ((hB.isRimArc.contMDiff.comp contDiff_neg.contMDiff).mdifferentiable
              (by simp) (- -t)).hasMFDerivAt.comp (-t)
                (differentiableAt_id.neg.mdifferentiableAt (x := -t)).hasMFDerivAt
            refine hB.isRimArc.mfderiv_ne_zero (-t) ((h'.congr_of_eventuallyEq
              (.of_forall fun s => congrArg c (neg_neg s).symm)).mfderiv.trans ?_)
            rw [neg_neg]
            exact (congrArg (ContinuousLinearMap.comp · _) h).trans
              (ContinuousLinearMap.zero_comp _)
          eq_zero := fun t => hB.isRimArc.eq_zero _
          injOn := fun s hs t ht h => neg_injective (hB.isRimArc.injOn
            ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ ⟨neg_le_neg ht.2, by linarith [ht.1]⟩ h) }
      rim := by rw [him, neg_neg, hB.rim]
      ends := ⟨-b, -a, neg_lt_neg hb, neg_lt_neg hab, by linarith, by
        rw [him, neg_neg, neg_neg, h2], by rw [him, neg_neg, h1]⟩
      off := fun h hh h' h'' => by
        rw [him, neg_neg]
        exact hB.off h hh h'' h'
      mem_nhdsWithin := fun t ht => hB.mem_nhdsWithin _ ⟨neg_lt_neg ht.2, by linarith [ht.1]⟩ }

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {i₁ i₂ : Fin P.count} {p : ℕ} {A : ℂˣ}
  {σ : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)} {g : ℕ} {loop : Fin g → Fin nE} {n : Fin g → ℕ}
  {s : Finset (Σ i, Fin (n i))}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Flat tangles over states of the graph have flat vectors. -/
theorem IsCollaredState.isFlatVector {T : Set H.toBordismB.carrier}
    (h : IsCollaredState G P H κ (fun q => loop q.1) s σ D T)
    (hT : P.IsTangle H.toBordismB.outCollar T) :
    IsFlatVector G loop H κ σ D s (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩) := by
  obtain ⟨C, Z, l, K, hC, hZ, hl, hF⟩ := h
  exact ⟨C, Z, l, T, K, hT, hC, hZ, hl, hT.isRelFramingOf hF.framing.isRelFramingOf, hF.curves,
    hF.levels, rfl⟩

/-- **Flat bands over a state off the fork disc** have the flat vector of the graph with straight
strands on the two edges of the fork. -/
theorem IsForkState.isFlatVector (hu : HasUniqueValues p A)
    (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃) {U : Set ℂ} (ψ : F ≃ₜ U)
    (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (hpoint : ∀ h ∈ G.pointEnds, σ h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, σ h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * σ h.1 ≤ ∑ h' ∈ G.halfEdges v, σ h'.1)
    (hD₁ : D h₁.1 = Diagram.id _) (hD₂ : D h₂.1 = Diagram.id _) {C : Set F}
    (hC : IsForkState G h₁ h₂ h₃ B σ D C) {Z : (Σ i, Fin (n i)) → Set F} {l : (Σ i, Fin (n i)) → ℝ}
    {T K : Set H.toBordismB.carrier}
    (hZ : ∀ q ∈ s, 0 < l q ∧ ∃ D', G.IsTangleState (Pi.single (loop q.1) 1) D' (Z q))
    (hl : InjOn l s) (hF : IsFlatFraming P H κ s Z l C T K)
    (hT : P.IsTangle H.toBordismB.outCollar T) :
    IsFlatVector G loop H κ σ D s (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩) := by
  obtain ⟨C', Z', l', T', K', hK', hC', hZ', hl', hcur, hlevs⟩ :=
    hκ.exists_collaredTangle hloop hpoint heven hadm D s
  have hF' : IsFlatFraming P H κ s Z' l' C' T' K' := ⟨hK', hcur, hlevs⟩
  have hT' := hK'.isTangle
  have hκc := hκ.contMDiff.continuous
  obtain ⟨-, hZc⟩ := hF.isCompact hκc (fun q hq => (hZ q hq).1) hl
  obtain ⟨-, hZc'⟩ := hF'.isCompact hκc (fun q hq => (hZ' q hq).1) hl'
  obtain ⟨ε₁, hε₁, hv, hrim⟩ := hF.exists_isVertical hκ.injective hd hlev fun q hq => (hZ q hq).1
  obtain ⟨ε₂, hε₂, hv', -⟩ := hF'.exists_isVertical hκ.injective hd hlev fun q hq => (hZ' q hq).1
  -- both are states of a graph with the edges of the fork along the collar
  obtain ⟨ε₃, hε₃, h₃⟩ := hC.exists_isTangleState hκ hρ hr h0 hi₁ hi₂ hB hf hD₁ hD₂ hε₁ hv hrim
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_isTangleState_collared hκ hρ hr h0 hi₁ hi₂ hB hf hC' hD₁ hD₂ hε₂
    hv'
  obtain ⟨ε₅, hε₅, h₅⟩ := exists_isTangleState_circles hκ hρ hr h0 hi₁ hi₂ hB hf
    (fun q _ => hloop q.1) hZc fun q hq => (hZ q hq).2
  obtain ⟨ε₆, hε₆, h₆⟩ := exists_isTangleState_circles hκ hρ hr h0 hi₁ hi₂ hB hf
    (fun q _ => hloop q.1) hZc' fun q hq => (hZ' q hq).2
  obtain ⟨ε, δ, β, f, G', hε, hp, hG, hκ'⟩ := hB.exists_isCollaredGraph hf hκ hρ hr h0 hd hlev hi₁
    hi₂ (lt_min (lt_min hε₃ hε₄) (lt_min hε₅ hε₆))
  simp only [lt_min_iff] at hε
  obtain ⟨⟨hε₃', hε₄'⟩, hε₅', hε₆'⟩ := hε
  have hflat : IsFlatVector G' loop H κ σ D s
      (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩) :=
    IsCollaredState.isFlatVector ⟨C, Z, l, K, h₃ ε δ β f G' hε₃' hp hG,
      fun q hq => ⟨(hZ q hq).1, h₅ ε δ β f G' hε₅' hp hG q hq⟩, hl, hF⟩ hT
  have hflat' : IsFlatVector G' loop H κ σ D s
      (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩) :=
    IsCollaredState.isFlatVector ⟨C', Z', l', K', h₄ ε δ β f G' hε₄' hp hG,
      fun q hq => ⟨(hZ' q hq).1, h₆ ε δ β f G' hε₆' hp hG q hq⟩, hl', hF'⟩ hT'
  rw [hflat.unique hu hκ' ψ (by rwa [hG.ends]) (fun h hh => ?_) hflat']
  · exact IsCollaredState.isFlatVector ⟨C', Z', l', K', hC', hZ', hl', hF'⟩ hT'
  · rw [hG.ends]
    refine hpoint h (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [← halfEdges_congr hG.ends, ← hG.ends]
    exact (Finset.mem_filter.1 hh).2

end FurtherTheorems.GraphLikeBasis
