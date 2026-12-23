/-
The graph-like basis of a surface without coloured points.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedGraphLike
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VectorsExist
import Canon.WRT.IntegralLattice.Proofs.LollipopBasis

/-!
# The graph-like basis without points

Without coloured points the graph-like vectors are those of the lollipop-tree basis of the
integral lattice.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_basis_of_count_eq_zero`.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A surface with no banded points is the surface without banded points. -/
theorem eq_empty_of_count_eq_zero {S : ExtendedSurface} {P : BandedPoints S} (h : P.count = 0) :
    P = BandedPoints.empty S := by
  obtain ⟨n, γ, c, _, _, _⟩ := P
  obtain rfl : n = 0 := h
  obtain rfl : γ = fun i => i.elim0 := funext fun i => i.elim0
  obtain rfl : c = fun i => i.elim0 := funext fun i => i.elim0
  rfl

/-- **The graph-like basis of a surface without points.** -/
theorem exists_basis_of_count_eq_zero (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ) (hg : 1 ≤ g)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsGraphLikeTree G loop)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsFlatPresentation G o point P H κ) (h0 : P.count = 0) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  have hex := fun σ (hσ : σ ∈ lollipopColourings G loop p point) =>
    exists_isFlatVector_halfStickColouring hG hκ hσ A (n := loopExponent G loop σ)
  obtain rfl := eq_empty_of_count_eq_zero h0
  have hv : ∀ v, (G.halfEdges v).card ≠ 1 := fun v hv => by
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (hv ▸ one_pos)
    obtain rfl : G.ends h.1 h.2 = v := (Finset.mem_filter.1 hh).2
    obtain ⟨i, -⟩ := hκ.points h (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    exact i.elim0
  have hlol : IsLollipopTree G loop := hG.resolve_right fun h => by omega
  have hset : lollipopColourings G loop p point = lollipopColourings G loop p := by
    ext σ
    simp [lollipopColourings, hv]
  rw [hset] at hex ⊢
  obtain ⟨ρ, hρ, hr, hc, hd⟩ := hκ.range_eq
  obtain ⟨ι, Θ, hι, hΘ, hΘ0, hΘb, hΘi, hκι⟩ :=
    exists_innerMap hκ.contMDiff hκ.injective hκ.preserves hρ hr hc hd
  obtain ⟨hx, Φ, hΦ, hb⟩ := exists_lollipopBasis_proved p hp hp₅ A hA g hg F o G loop hlol hv S E H
    hH ι hι.1 hι.2.1 hι.2.2.1 hι.2.2.2
  choose x hx _ using fun σ : lollipopColourings G loop p => hx σ σ.2
  obtain ⟨b, hb⟩ := hb x hx
  refine ⟨b, fun σ v => ?_⟩
  rw [hb]
  exact isFlatGraphVector_iff_eq_skeinVector (Φ := Φ.comp (Skein.SkeinModule.map ..)) hv
    hκ.contMDiff hκ.injective (fun y => (hκ.preserves y).bijective_mfderiv.injective)
    (fun T hT n b hb hTb L hL => mk_eq_skeinVector hΦ hι hΘ hΘ0 hΘb hΘi hκι hT hb hTb hL)
    (hex σ σ.2) (hx σ) v

end FurtherTheorems.GraphLikeBasis
