/-
Reference families of circles off a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.GoodVertices

/-!
# References off a disc

When isotopies carry a system of families of circles to itself, there are references off a closed
disc for the strong settings off a larger one.  With data that are standard on the closed disc they
give vertices that are good for every smaller disc.

## Main results

* `FurtherProofs.FloerNaturality.HasReferences.exists_notMem`: references off a closed disc.
* `FurtherProofs.FloerNaturality.CircleVertex.isGood_of_closedDisc`: vertices that are standard
  on a closed disc.
* `FurtherProofs.FloerNaturality.exists_lowPath_isRegularPath`: regular paths of two of several
  families.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {L N : NeckPlace E} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E}

/-- **References off a closed disc** for two strong settings off a larger one. -/
theorem HasReferences.exists_notMem (hR : HasReferences m Q a₀ b₀) (hQ : IsSidedClass m S Q)
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S Q a₀ b₀ S Q a₀ b₀)
    {a b a' b' : CircleFamily E} (ha : AreEquivalentFamilies (E.w m) a₀ a)
    (hb : AreEquivalentFamilies (E.w m) b₀ b) (ha' : AreEquivalentFamilies (E.w m) a₀ a')
    (hb' : AreEquivalentFamilies (E.w m) b₀ b') (h : Q .minus ![a, b] {0} {1})
    (h' : Q .minus ![a', b'] {0} {1}) (hLa : L.Misses a) (hLb : L.Misses b) (hLa' : L.Misses a')
    (hLb' : L.Misses b') :
    ∃ p : CircleFamily E × CircleFamily E, AreEquivalentFamilies (E.w m) a₀ p.1 ∧
      AreEquivalentFamilies (E.w m) b₀ p.2 ∧ (∀ i t, p.1 i t ∉ L.closedDisc) ∧
        (∀ i t, p.2 i t ∉ L.closedDisc) ∧ (Q .minus ![a, b, p.2] {0} {1, 2} ∧
          Q .minus ![p.1, a, p.2] {0, 1} {2}) ∧ Q .minus ![a', b', p.2] {0} {1, 2} ∧
            Q .minus ![p.1, a', p.2] {0, 1} {2} := by
  obtain ⟨R, hR, hp, key⟩ := hR
  obtain ⟨p, ⟨hp, hp'⟩, h, h'⟩ := (hp.and (((key .minus a a b b ha hb).1 h).and
    ((key .minus a' a' b' b' ha' hb').1 h'))).exists
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isotopy_closedDisc L (c := ![p.1, p.2]) fun i => by
    fin_cases i
    exacts [(hQ.isSided h.2).choose.isDiagramFamily 0, (hQ.isSided h.2).choose.isDiagramFamily 2]
  obtain ⟨X, hX, hX'⟩ := exists_motion (E := E) (K := univ) (Φ := Φ) ⟨hΦ.contMDiff, hΦ.apply_zero,
    fun _ _ h => (h (mem_univ _)).elim, fun t x hx => hΦ.eq_of_notMem t x fun h =>
      disjoint_left.1 L.disjoint h.1 (.inr hx)⟩
  have hfix : ∀ {a : CircleFamily E}, L.Misses a → X.family a = a := fun {a} ha =>
    funext₂ fun i t => (congrArg (· (a i t)) hX).trans (hΦ.eq_of_notMem 1 _ fun h => ha i t h.1)
  have hC := H X hX'
  refine ⟨(X.family p.1, X.family p.2), hC.lower hp, hC.upper hp', fun i t h => hΦ' 0 i t (hX ▸ h),
    fun i t h => hΦ' 1 i t (hX ▸ h), ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [hfix hLa, hfix hLb] using hC.setting_triple h.1
  · simpa only [hfix hLa] using hC.setting_triple h.2
  · simpa only [hfix hLa', hfix hLb'] using hC.setting_triple h'.1
  · simpa only [hfix hLa'] using hC.setting_triple h'.2

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Vertices that are standard on a closed disc** are good for the smaller discs. -/
theorem CircleVertex.isGood_of_closedDisc (hN : IsShrunkCoordinate N.coord L.coord (1 / 2))
    {u : CircleVertex m f S Q a₀ b₀} (hl : ∀ i t, u.lower i t ∉ L.closedDisc)
    (hu : ∀ i t, u.upper i t ∉ L.closedDisc) (hs : Q .minus ![u.lower, u.upper] {0} {1})
    (hk : L.IsKeptBy u.surface) (hA : ∀ x : SymmetricProductSpace E.Surface E.d,
      (∃ a ∈ SymmetricProductSpace.points x, a ∈ L.closedDisc) → x ∈ u.path.1.nearDiagonal) :
    u.IsGood N :=
  have hsub := NeckPlace.source_subset_closedDisc hN
  ⟨fun i t h => hl i t (hsub h), fun i t h => hu i t (hsub h), hs,
    fun x hx => hk x (L.closedDisc_subset (hsub hx)), fun x ⟨a, ha, h⟩ => hA x ⟨a, ha, hsub h⟩⟩

/-- **Two of several families** have a regular path over every marked surface. -/
theorem exists_lowPath_isRegularPath {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j : Fin n} (hij : i ≠ j) (S : Set (D.Generator i j)) (Z : MarkedSurface D.Surface) :
    ∃ r : LowPath (D := D.pair i j hij) (Δ.pairData i j hij) 3 S Z,
      (markedMultiData Z Δ).IsRegularPath 3 i j hij r.1 := by
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  exact ⟨⟨P, (isNearlySymmetricPathFor_markedMultiData Z Δ hij).1 hP.path,
    isLowRegular_of_isRegularPath hP _⟩, hP⟩

end FurtherProofs.FloerNaturality
