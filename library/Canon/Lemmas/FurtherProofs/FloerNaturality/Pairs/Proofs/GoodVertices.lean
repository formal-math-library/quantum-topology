/-
Vertices whose circles, surface and data are standard on a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.TrivialMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.CirclesPushedOff

/-!
# Good vertices

A vertex that is standard on a disc is so on every smaller disc.  When isotopies carry a system of
families of circles to itself, it has a vertex that is standard on a given disc.

## Main results

* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.shrunk`: smaller discs.
* `FurtherProofs.FloerNaturality.CircleVertex.exists_isGood`: good vertices exist.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L N : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E}

/-- **Smaller discs**: a vertex that is good for a disc is good for every smaller one. -/
theorem CircleVertex.IsGood.shrunk {u : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood L) {l : ℝ}
    (hN : IsShrunkCoordinate N.coord L.coord l) : u.IsGood N where
  lower i t h := hu.lower i t ((hN.mem_source _).1 h).1
  upper i t h := hu.upper i t ((hN.mem_source _).1 h).1
  strong := hu.strong
  isKeptBy x h := hu.isKeptBy x ((hN.mem_source x).1 h).1
  isQuiet x := fun ⟨a, ha, h⟩ => hu.isQuiet x ⟨a, ha, ((hN.mem_source a).1 h).1⟩

/-- **Good vertices exist** for the discs in larger ones. -/
theorem CircleVertex.exists_isGood (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
    (hN : IsShrunkCoordinate N.coord L.coord (1 / 2)) (v : CircleVertex m f S Q a₀ b₀) :
    ∃ u : CircleVertex m f S Q a₀ b₀, u.IsGood N := by
  obtain ⟨u, hu⟩ := v.exists_minus hQ hR
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isotopy_closedDisc L (c := ![u.lower, u.upper]) fun i => by
    fin_cases i
    exacts [u.isLower, u.isUpper]
  obtain ⟨X, hX, hX'⟩ := exists_motion (E := E) (K := univ) (Φ := Φ) ⟨hΦ.contMDiff, hΦ.apply_zero,
    fun _ _ h => (h (mem_univ _)).elim, fun t x hx => hΦ.eq_of_notMem t x fun h =>
      disjoint_left.1 L.disjoint h.1 (.inr hx)⟩
  have hs := (H X hX').setting_pair hu
  have hl : ∀ i t, X.family u.lower i t ∉ L.closedDisc := fun i t h => hΦ' 0 i t (hX ▸ h)
  have hu' : ∀ i t, X.family u.upper i t ∉ L.closedDisc := fun i t h => hΦ' 1 i t (hX ▸ h)
  have hsub := NeckPlace.source_subset_closedDisc hN
  obtain ⟨Δ, hΔ⟩ := exists_data_closedDisc L (hQ.isSided hs).choose fun i => by
    fin_cases i
    exacts [hl, hu']
  let D := FloerAnalysis.Isotopy.withCircles (X.isDiagramFamily u.isLower)
    (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)
  let A : AnalyticData D := Δ.pairData 0 1 (by decide)
  obtain ⟨P, h, h', -⟩ := exists_common (D := D) {x | x.1 ∈ S (X.family u.lower) (X.family u.upper)}
    (.refl E.Surface) A A A
  exact ⟨⟨_, _, _, _, _, (H X hX').lower u.related_lower, (H X hX').upper u.related_upper,
    hQ.of_minus hs, .refl E.Surface, ⟨A, P, h', h⟩⟩, fun i t h => hl i t (hsub h),
      fun i t h => hu' i t (hsub h), hs,
        NeckPlace.isKeptBy_refl, fun x ⟨a, ha, haN⟩ => hΔ x ⟨a, ha, hsub haN⟩⟩

end FurtherProofs.FloerNaturality
