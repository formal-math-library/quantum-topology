/-
Cycles of glued diagrams that give homotopy equivalences without chords.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Based
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.ScaledSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# Unit cycles

Fix a left piece `L` with a set `eL` of its generators, the chord-free part, with a matrix `dA`.
A right piece `H` has a unit cycle when at every regular path near a split path of the glued
diagram the pairs of these generators with those of `H` form a split quotient of the hat complex
and some cycle gives there a homotopy equivalence from `dA` to the chord-free differential of `H`.
A split path joins a path of the two capped pieces of `H`, good for both, to the complex structure
of the left piece; it switches in a small set of left tuples around the marked ones.

The marks are chosen first, so that they can avoid a given closed nowhere dense set; the bound on
the right path depends on the marks and on the data of the capped pieces, the bound on the switch
on the right path.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsFreeRegular`, `IsRegularBothWays`: regular paths.
* `FloerTheory.BorderedUniqueness.IsGoodRight`: right paths good for both idempotents.
* `FloerTheory.BorderedUniqueness.switchSet`: the left tuples at which a split path switches.
* `FloerTheory.BorderedUniqueness.HasUnitCycleWith`: unit cycles over some right paths.
* `FloerTheory.BorderedUniqueness.HasUnitCycle`: right pieces with a unit cycle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The non-constant discs of the path `J` in classes of index at most one that avoid the
basepoints are regular, in the Sobolev space with exponent four. -/
def IsFreeRegular (D : BasedDiagram)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  ∀ (x y : D.Generator) (ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1) (μ : ℤ),
    μ ≤ 1 → IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 ψ,
      (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc 4 J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u

/-- All non-constant discs of the path `J` are regular, in both readings. -/
def IsRegularBothWays (D : BasedDiagram)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  (∀ x y u, IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J u → (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc 4 J (TR.lowerTorus D) (TR.upperTorus D) x y u) ∧
    ∀ x y u, IsWhitneyDisk (TR.upperTorus D) (TR.lowerTorus D) x y u →
      IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) u →
        (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc 4 (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) (TR.upperTorus D)
          (TR.lowerTorus D) x y u

/-- A right path: the complex structure at tuples with a point outside the core, and for both
idempotents a path of the given data whose free discs of index at most one are regular. -/
def IsGoodRight (D : (i : Fin 2) → AnalyticData (cappedBased L H i))
    (J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ SymmetricProductSpace.points z, a ∉ rightCore L H) →
      ∀ v : Fin H.genus → ℂ, J s z v = Complex.I • v) ∧
    ∀ i, (D i).IsPath J ∧ IsFreeRegular (cappedBased L H i) J

/-- The left tuples at which a split path switches: those with a marked point, with a repeated
point or with a point outside the interior of the left core. -/
def switchSet (M : Set (GluedSurface L H)) :
    Set (SymmetricProductSpace (gluedBased L H).Surface L.genus) :=
  {q | (∃ a ∈ SymmetricProductSpace.points q, a ∈ M ∨ a ∉ interior (leftCore L H)) ∨
    ¬ (SymmetricProductSpace.points q).Nodup}

/-- **Unit cycles over some right paths.**  Marks can be chosen off given nowhere dense sets so
that, for data of both right diagrams with finite marks that contain them and avoid a further such
set, which misses the basepoint, and for any right path in `G` good for these and near enough the
complex structure, every split path with a small switch has a neighbourhood in which each regular
path has, on the pairs of a chord-free generator `eL a` and a generator of `H`, a split quotient
and a cycle that is a homotopy equivalence there onto the generators with these idempotents. -/
def HasUnitCycleWith {A : Type} [Fintype A] [DecidableEq A] (eL : A → L.Generator)
    (dA : Matrix A A (ZMod 2))
    (G : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))) : Prop :=
  ∀ [Fintype (gluedBased L H).Generator] [Fintype (MatchedGenerator L H eL)]
    [DecidableEq (MatchedGenerator L H eL)],
    ∃ (e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
        (gluedBased L H).Generator),
      (∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) ∧
      ∀ X : Set (GluedSurface L H), IsClosed X → interior X = ∅ →
        ∃ Q F : Set (GluedSurface L H), Q.Finite ∧ IsClosed F ∧ interior F = ∅ ∧
          gluedBasepoint L H ∉ F ∧ Disjoint Q (X ∪ F) ∧
          Q ⊆ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) ∧
          ∀ (M : Set (GluedSurface L H)) (D₁ : (i : Fin 2) → AnalyticData (cappedBased L H i)),
            Q ⊆ M → Disjoint M F → (∀ i, (D₁ i).marked = M) →
            ∃ N ∈ 𝓝 (complexStructurePath
                (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
              ∀ J₁ ∈ G ∩ N, IsGoodRight L H D₁ J₁ →
              ∃ W, IsOpen W ∧ switchSet L H M ⊆ W ∧
                ∀ (U : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus))
                  (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
                    (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
                  (D : AnalyticData (gluedBased L H)),
                  IsOpen U → switchSet L H M ⊆ U → U ⊆ W → D.marked = M → D.IsPath P →
                  IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H) (rightCore L H) J₁
                    U P →
                  ∃ O, IsOpen O ∧ P ∈ O ∧
                    ∀ J ∈ O, D.IsPath J → IsRegularBothWays (gluedBased L H) J →
                    ∃ dR : Matrix (MatchedGenerator L H eL) (MatchedGenerator L H eL) (ZMod 2),
                      IsIdemCompatible (matchedIdem L H) (matchedIdem L H) dR ∧
                      IsSplitQuotient e (hatMatrix (gluedBased L H) J) dA dR ∧
                      HasEquivalenceCycle e (hatMatrix (gluedBased L H) J) dA dR

/-- **Unit cycles.**  The right piece has them over all right paths. -/
def HasUnitCycle {A : Type} [Fintype A] [DecidableEq A] (eL : A → L.Generator)
    (dA : Matrix A A (ZMod 2)) : Prop :=
  HasUnitCycleWith L H eL dA univ

end FloerTheory.BorderedUniqueness

end
