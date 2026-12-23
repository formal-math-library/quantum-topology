/-
A third family of circles for the data of a good vertex.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.DiscReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NestedPlaces
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThirdFamilies

/-!

Let the circles, the surface and the data of a vertex be standard on a disc. Then there is a third
family, related to its upper circles and off a smaller disc, with data of all three families that
are standard there and for which the paths of the given data are paths of the data.

## Main results

* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.exists_thirdFamily`: the third family.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L M : NeckPlace E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
  (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)

include hQ hR H in
/-- **A third family** for the circles and the data of a good vertex. -/
theorem CircleVertex.IsGood.exists_thirdFamily (hM : IsShrunkCoordinate M.coord L.coord (1 / 4))
    {u : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood L) :
    ∃ b : CircleFamily E, Q .minus ![u.lower, u.upper, b] {0} {1, 2} ∧
      AreEquivalentFamilies (E.w m) b₀ b ∧ M.Misses b ∧
      ∃ (h : AreFamilies E ![u.lower, u.upper, b]) (Δ : MultiAnalyticData h.multi),
        M.IsQuietSet Δ.nearDiagonal ∧ ∀ (Z : MarkedSurface E.Surface)
          (J : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace Z.Carrier E.d)),
          (markedData (D := withCircles u.isLower u.isUpper u.crosses) Z u.path.1).IsPath J →
            (markedData (D := withCircles u.isLower u.isUpper u.crosses) Z
              (Δ.pairData 0 1 (by decide))).IsPath J := by
  obtain ⟨L₁, h₁, h₂⟩ := NeckPlace.exists_between (r := 1 / 2) (l := 1 / 2)
    (show IsShrunkCoordinate M.coord L.coord (1 / 2 * (1 / 2)) by convert hM; norm_num)
    (by norm_num) (by norm_num)
  have hs : ∀ x ∈ (L₁.coord.coord 0).source, x ∈ (L.coord.coord 0).source := fun x hx =>
    ((h₁.mem_source x).1 hx).1
  obtain ⟨⟨_, b⟩, -, hb, -, hbL, ⟨h, -⟩, -⟩ := hR.exists_notMem hQ H u.related_lower u.related_upper
    u.related_lower u.related_upper hu.strong hu.strong hu.lower hu.upper hu.lower hu.upper
  obtain ⟨Φ, hΦ, hΔ⟩ := FloerNaturality.exists_thirdFamily h₂ (hQ.isSided h).choose (fun i => by
      fin_cases i
      exacts [fun i t h => hu.lower i t (hs _ h), fun i t h => hu.upper i t (hs _ h),
        fun i t h => hbL i t (NeckPlace.source_subset_closedDisc h₁ h)])
    (i := 0) (j := 1) (by decide) (A := u.path.1)
    fun x ⟨a, ha, haL⟩ => hu.isQuiet x ⟨a, ha, hs _ haL⟩
  obtain ⟨⟨_, _, _⟩, rfl, hX⟩ := exists_motion (E := E) (K := univ) (Φ := Φ) ⟨hΦ.contMDiff,
    hΦ.apply_zero, hΦ.eq_of_notMem, fun t x hx => hΦ.eq_of_mem t x (.inl (.inl hx))⟩
  have h' := (H _ hX).setting h
  have e : (fun i k => Φ 1 ∘ ![u.lower, u.upper, b] i k) =
      ![u.lower, u.upper, fun k => Φ 1 ∘ b k] := by
    funext i
    fin_cases i
    exacts [funext₂ fun i t => hΦ.eq_of_mem 1 _ (.inl (.inr (.inl (mem_iUnion.2 ⟨i, t, rfl⟩)))),
      funext₂ fun i t => hΦ.eq_of_mem 1 _ (.inl (.inr (.inr (mem_iUnion.2 ⟨i, t, rfl⟩)))), rfl]
  rw [e] at h' hΔ
  obtain ⟨hF, Δ, hΔ, -, -, hΔ'⟩ := hΔ
  refine ⟨_, h', (H _ hX).upper hb, fun i t h => ?_, hF, Δ, hΔ, hΔ'⟩
  have h : Φ 1 (b i t) ∈ (M.coord.coord 0).source := h
  rw [show Φ 1 (b i t) = b i t from (Φ 1).injective (hΦ.eq_of_mem 1 _ (.inr h))] at h
  exact hbL i t (NeckPlace.source_subset_closedDisc h₁ ((h₂.mem_source _).1 h).1)

end FurtherProofs.FloerNaturality
