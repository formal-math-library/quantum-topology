/-
The vectors of a sphere with one coloured point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OnePointCount
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.WidePoint
import Canon.WRT.IntegralLattice.Proofs.Freeness

/-!
# A sphere with one coloured point

No colouring of a graph in a ball has one leg, unless the leg has the colour zero; then the point
has no strands and counts for nothing.

## Main results

* `FurtherTheorems.GraphLikeBasis.subsingleton_of_count_eq_one`: a point of another colour.
* `FurtherTheorems.GraphLikeBasis.exists_linearMap_of_colour_eq_zero`: points of colour zero.
-/

open scoped Manifold ContDiff
open BordismB Function Module Set WRT WRT.PointStateSpace
open Canon.BHMVPlanar (LegPath)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}

/-- **A sphere with one coloured point** has no vectors, unless the colour is zero. -/
theorem subsingleton_of_count_eq_one (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hS : Surface.IsOfType S.surface.carrier 0 0 0)
    {P : BandedPoints S} (h1 : P.count = 1)
    (hP : ∀ i, Even (P.colour i) ∧ P.colour i ≠ 0 ∧ P.colour i + 2 ≤ p) :
    Subsingleton (PointStateSpace p A P) := by
  obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have := hS.connectedSpace
  have hP' : ∀ i, Even (P.colour i) ∧ P.colour i < 2 * m := fun i => ⟨(hP i).1, by
    obtain ⟨⟨a, ha⟩, -, h⟩ := hP i; omega⟩
  obtain ⟨n, b, -⟩ := exists_basis_lattice_proved _ hp hp₅ A hA S P fun i =>
    ⟨(hP i).1, by obtain ⟨⟨a, ha⟩, h⟩ := hP' i; omega⟩
  have := Module.Finite.of_basis b
  rw [← Module.finrank_eq_zero_iff_of_free (R := ℂ), finrank_eq_card_legPath (by omega) hA hS P hP',
    Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨x, _, hx⟩ => ?_⟩
  obtain ⟨h0, hl, h⟩ := (Finset.mem_filter.1 hx).2
  let i : Fin P.count := ⟨0, by omega⟩
  have hi := h (Fin.natAdd 0 i)
  rw [show (Fin.natAdd 0 i).castSucc = 0 from Fin.ext (by simp [i]), h0,
    show (Fin.natAdd 0 i).succ = Fin.last _ from Fin.ext (by simp [i, h1]), hl, Fin.append_right,
    Canon.TL.truncatedCG] at hi
  have := (hP i).2.1
  split_ifs at hi
  omega

/-- Points of colour zero have no strands, so their tangles are links. -/
theorem isTangle_iff_of_colour_eq_zero {P Q : BandedPoints S} (hP : ∀ i, P.colour i = 0)
    (hQ : ∀ i, Q.colour i = 0) {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {L : Set X} :
    P.IsTangle c L ↔ Q.IsTangle c L := by
  have h : ∀ {P : BandedPoints S}, (∀ i, P.colour i = 0) →
      ((BandedPoints.empty S).IsTangle c L ↔ P.IsTangle c L) := fun {P} hP =>
    BandedPoints.IsStrandMap.isTangle_iff (P := BandedPoints.empty S)
      (f := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (.of_intervals (fun i => i.elim0) fun i _ hN k => (Fin.elim0 (hN.symm.trans (hP i) ▸ k)))
  exact (h hP).symm.trans (h hQ)

/-- **Points of colour zero count for nothing.** -/
theorem exists_linearMap_of_colour_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {P Q : BandedPoints S} (hP : ∀ i, P.colour i = 0) (hQ : ∀ i, Q.colour i = 0) :
    ∃ U : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A Q,
      ∀ F, U (mk p A F) = mk p A ⟨F.1, F.2.1, F.2.2.1,
        (isTangle_iff_of_colour_eq_zero hP hQ).1 F.2.2.2⟩ := by
  obtain ⟨T, hT⟩ := exists_rawMap (P := P) (Q := Q) hp hA
    (fun F => ⟨F.1, F.2.1, F.2.2.1, (isTangle_iff_of_colour_eq_zero hP hQ).1 F.2.2.2⟩)
    fun t => ⟨⟨t.1, t.2.1, t.2.2.1, (isTangle_iff_of_colour_eq_zero hQ hP).1 t.2.2.2⟩, fun F =>
      testValue_eq_of_isGluedValue_iff hp hA fun z => Iff.rfl⟩
  obtain ⟨U, hU⟩ := exists_stateMap (FurtherNotions.PointAction.toState p A Q ∘ₗ T)
    fun F ⟨i, k, _⟩ => Fin.elim0 (hP i ▸ k)
  exact ⟨U, fun F => (LinearMap.congr_fun hU (FurtherNotions.PointAction.rawMk p A F)).trans
    (congrArg _ (hT F))⟩

end FurtherTheorems.GraphLikeBasis
