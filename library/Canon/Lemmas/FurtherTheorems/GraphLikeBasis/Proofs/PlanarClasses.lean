/-
Flat vectors of planar handlebodies without coloured points from homotopic curves.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedFlat
import Canon.Lemmas.Skein.StripGraph.Final
import Canon.WRT.IntegralLattice.Proofs.SkeinVectorMap

/-!
# Closed flat tangles in planar handlebodies

In a planar handlebody whose graph has no coloured points a closed flat tangle has the flat vector
of the coloured graph as soon as its curves at level zero have the class of a state in the skein
algebra, and its circles the classes of the loops.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.isFlatVector_of_classes`.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A loop of a banded graph has an element of the skein algebra. -/
theorem exists_isColouredSkein_single {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {nV nE : ℕ} (G : StripGraph F nV nE) {e : Fin nE}
    (he : G.ends e false = G.ends e true) : ∃ z, G.IsColouredSkein o A (Pi.single e 1) z := by
  have key : ∀ v, ∑ h ∈ G.halfEdges v, (Pi.single e 1 : Fin nE → ℕ) h.1 =
      if G.ends e true = v then 2 else 0 := fun v => by
    rw [StripGraph.halfEdges, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single_of_mem e (Finset.mem_univ e) fun e' _ h' => by simp [h'],
      Fintype.sum_bool, he, Pi.single_eq_same]
    split_ifs <;> rfl
  refine (StripGraph.existsUnique_isColouredSkein G o A _ (fun v h hh => ?_) fun v => ?_).exists
  · rw [key]
    rcases eq_or_ne h.1 e with h1 | h1
    · rw [if_pos, h1, Pi.single_eq_same]
      have h2 : G.ends h.1 h.2 = v := (Finset.mem_filter.1 hh).2
      rw [h1] at h2
      cases h3 : h.2 <;> simp_all
    · simp [h1]
  · rw [key]
    split_ifs <;> decide

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {p : ℕ} {A : ℂˣ}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {nV nE g g' : ℕ} {G : StripGraph F nV nE}
  {loop : Fin g → Fin nE} {point : Fin nV → ℕ} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}

/-- **The flat vector of curves with the classes of a state and of circles**, in a planar handlebody
without coloured points. -/
theorem IsFlatPresentation.isFlatVector_of_classes
    (hκ : IsFlatPresentation G o point (BandedPoints.empty S) H κ) (hp : 3 ≤ p)
    (hA : orderOf A = 2 * p) (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g'))
    (hl : Injective loop) (hends : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    {n : Fin g → ℕ} {s : Finset (Σ i, Fin (n i))} {w : PointStateSpace p A (BandedPoints.empty S)}
    (hw : IsFlatVector G loop H κ colour D s w) {l : (Σ i, Fin (n i)) → ℝ} (hl0 : ∀ q ∈ s, 0 ≤ l q)
    (hli : InjOn l {q ∈ s | l q ≠ 0}) {C : Set F} {Z : (Σ i, Fin (n i)) → Set F}
    {T K : Set H.toBordismB.carrier}
    (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) {k : ℕ} (hk : k = 0)
    {ξ : Fin k → ℝ → H.toBordismB.carrier} (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ ξ T K)
    (hKC : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q})
    (hflat : κ '' T ⊆ univ ×ˢ insert 0 (l '' s)) (hCc : IsClosed C)
    (hZc : ∀ q ∈ s, l q = 0 → IsClosed (Z q)) (hZC : ∀ q ∈ s, l q = 0 → Disjoint (Z q) C)
    (hZZ : {q | q ∈ s ∧ l q = 0}.PairwiseDisjoint Z)
    (hC : ∀ C₀, G.IsTangleState colour D C₀ →
      ∀ V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (V₀ : Set (F × ℝ)) = C₀ ×ˢ Icc (-1) 1 →
        (V : Set (F × ℝ)) = C ×ˢ Icc (-1) 1 → SkeinModule.mk (thickenedOrientation o) ℂ A V₀ =
          SkeinModule.mk (thickenedOrientation o) ℂ A V)
    (hZ : ∀ q ∈ s, ∀ D' Z₀, G.IsTangleState (Pi.single (loop q.1) 1) D' Z₀ →
      ∀ V₀ V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (V₀ : Set (F × ℝ)) = Z₀ ×ˢ Icc (-1) 1 →
        (V : Set (F × ℝ)) = Z q ×ˢ Icc (-1) 1 → SkeinModule.mk (thickenedOrientation o) ℂ A V₀ =
          SkeinModule.mk (thickenedOrientation o) ℂ A V) :
    IsFlatVector G loop H κ colour D s
      (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩) := by
  have hv : ∀ v, (G.halfEdges v).card ≠ 1 := fun v hv => by
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (hv ▸ one_pos)
    obtain rfl : G.ends h.1 h.2 = v := (Finset.mem_filter.1 hh).2
    obtain ⟨i, -⟩ := hκ.points h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    exact i.elim0
  obtain ⟨ρ, hρ, hr, hc, hd⟩ := hκ.range_eq
  obtain ⟨ι, Θ, hι, hΘ, hΘ0, hΘb, hΘi, hκι⟩ :=
    exists_innerMap hκ.contMDiff hκ.injective hκ.preserves hρ hr hc hd
  obtain ⟨Φ, hΦ⟩ := exists_isSkeinVectorMap (p := p) hp hA H hH
  choose z hz using fun i => exists_isColouredSkein_single o A G (hends i)
  refine GraphLikeBasis.isFlatVector_of_classes (Φ := Φ.comp (SkeinModule.map ..)) hv hl hends
    hκ.contMDiff hκ.injective (fun y => (hκ.preserves y).bijective_mfderiv.injective)
    (fun T hT n b hb hTb L hL => mk_eq_skeinVector hΦ hι hΘ hΘ0 hΘb hΘi hκι hT hb hTb hL) hz hw hl0
    hli hT hk hK hKC hflat hCc hZc hZC hZZ hC fun q hq W hW => ?_
  obtain ⟨D', Z', hZ', W', hW', he⟩ := exists_isState_of_isColouredSkein_single (hz q.1)
  rw [he]
  exact hZ q hq D' Z' ((FurtherTheory.GraphPoints.isTangleState_iff_isState hv _ _ _).2 hZ') W' W
    hW' hW

end FurtherTheorems.GraphLikeBasis
