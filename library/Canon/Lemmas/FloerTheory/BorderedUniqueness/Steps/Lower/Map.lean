/-
The map of one half of a slide of lower circles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData

/-!
# The map of a half slide

A slide of lower circles is undone through a middle family.  Each half is a triple of two families
numbered as the glued lower circles and of the glued upper circles, with a point `θ` of the two
families at the first vertex.  A family selects one on each capped piece and one on the piece left
to it.  A half has marks off a given thin set such that, for data with such marks and good right
paths near the complex structure, there are a family of triangles of the two capped pieces as near
the complex structure as wanted and, at regular paths near the split paths, a chain map of the
glued hat complexes that has no entry into the numbered pairs from elsewhere and is there the
count of these triangles on the second coordinate.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.cappedSelect`, `leftSelect`: the selected circles.
* `FloerTheory.BorderedUniqueness.Lower.IsLowerTriple`: the triples of a half.
* `FloerTheory.BorderedUniqueness.Lower.IsGoodPiece`: good right paths of a family.
* `FloerTheory.BorderedUniqueness.Lower.HasLowerMap`: the maps.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The members of a family numbered as the glued lower circles that are in the capped piece of
`i`. -/
abbrev cappedSelect {T : Type*} (b : Fin (L.genus + H.genus) → T) (i : Fin 2) (k : Fin H.genus) :
    T :=
  b (pieceLower L H i (.inr k))

/-- The members that are left to the capped piece of `i`. -/
abbrev leftSelect {T : Type*} (b : Fin (L.genus + H.genus) → T) (i : Fin 2) (k : Fin L.genus) :
    T :=
  b (pieceLower L H i (.inl k))

/-- **The triple of a half slide**: two families and the upper circles, as families of the glued
diagram and, selected, of the capped pieces and of the pieces left to them. -/
structure IsLowerTriple (b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H) : Prop where
  /-- The first family. -/
  fst : IsDiagramFamily (gluedBased L H) b
  /-- The second family. -/
  snd : IsDiagramFamily (gluedBased L H) b'
  /-- The families cross. -/
  crosses : CurveFamily.Crosses b b'
  /-- The first crosses the upper circles. -/
  crosses_fst : CurveFamily.Crosses b (gluedBased L H).upper
  /-- The second crosses the upper circles. -/
  crosses_snd : CurveFamily.Crosses b' (gluedBased L H).upper
  /-- There is no common point. -/
  inter : circleSet b ∩ circleSet b' ∩ circleSet (gluedBased L H).upper = ∅
  /-- The first on the capped pieces. -/
  capped_fst : ∀ i, IsDiagramFamily (cappedBased L H i) (cappedSelect b i)
  /-- The second on the capped pieces. -/
  capped_snd : ∀ i, IsDiagramFamily (cappedBased L H i) (cappedSelect b' i)
  /-- The first on the pieces left to them. -/
  left_fst : ∀ i, IsDiagramFamily (leftBased L H i) (leftSelect b i)
  /-- The second on the pieces left to them. -/
  left_snd : ∀ i, IsDiagramFamily (leftBased L H i) (leftSelect b' i)

namespace IsLowerTriple

variable {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H} (h : IsLowerTriple b b')
  (i : Fin 2)

include h

/-- The selected families cross. -/
theorem capped_crosses :
    CurveFamily.Crosses (cappedSelect b i) (cappedSelect b' i) ∧
      CurveFamily.Crosses (cappedSelect b i) (cappedBased L H i).upper ∧
      CurveFamily.Crosses (cappedSelect b' i) (cappedBased L H i).upper ∧
      circleSet (cappedSelect b i) ∩ circleSet (cappedSelect b' i) ∩
        circleSet (cappedBased L H i).upper = ∅ := by
  have hup : ∀ k, (gluedBased L H).upper (pieceUpper L H (.inr k)) = (cappedBased L H i).upper k :=
    fun k => upper_pieceUpper L H _
  refine ⟨fun k l s t e => h.crosses _ _ s t e, fun k l s t e => ?_, fun k l s t e => ?_, ?_⟩
  · rw [← hup l] at e ⊢
    exact h.crosses_fst _ _ s t e
  · rw [← hup l] at e ⊢
    exact h.crosses_snd _ _ s t e
  · refine eq_empty_of_forall_notMem fun p ⟨⟨hb, hb'⟩, hu⟩ => ?_
    refine eq_empty_iff_forall_notMem.1 h.inter p ⟨⟨?_, ?_⟩, ?_⟩
    · exact iUnion_subset (fun k => subset_iUnion (fun q => range (b q)) _) hb
    · exact iUnion_subset (fun k => subset_iUnion (fun q => range (b' q)) _) hb'
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨_, (congrArg range (hup k)).symm.subset hk⟩

/-- The families left to a capped piece cross. -/
theorem left_crosses :
    CurveFamily.Crosses (leftSelect b i) (leftSelect b' i) ∧
      CurveFamily.Crosses (leftSelect b i) (leftBased L H i).upper ∧
      CurveFamily.Crosses (leftSelect b' i) (leftBased L H i).upper ∧
      circleSet (leftSelect b i) ∩ circleSet (leftSelect b' i) ∩
        circleSet (leftBased L H i).upper = ∅ := by
  have hup : ∀ k, (gluedBased L H).upper (pieceUpper L H (.inl k)) = (leftBased L H i).upper k :=
    fun k => upper_pieceUpper L H _
  refine ⟨fun k l s t e => h.crosses _ _ s t e, fun k l s t e => ?_, fun k l s t e => ?_, ?_⟩
  · rw [← hup l] at e ⊢
    exact h.crosses_fst _ _ s t e
  · rw [← hup l] at e ⊢
    exact h.crosses_snd _ _ s t e
  · refine eq_empty_of_forall_notMem fun p ⟨⟨hb, hb'⟩, hu⟩ => ?_
    refine eq_empty_iff_forall_notMem.1 h.inter p ⟨⟨?_, ?_⟩, ?_⟩
    · exact iUnion_subset (fun k => subset_iUnion (fun q => range (b q)) _) hb
    · exact iUnion_subset (fun k => subset_iUnion (fun q => range (b' q)) _) hb'
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨_, (congrArg range (hup k)).symm.subset hk⟩

/-- The glued triple. -/
abbrev glued : FarFloer.Based.MultiDiagram 3 :=
  withTriple h.fst h.snd (isDiagramFamily_upper (gluedBased L H)) h.crosses h.crosses_snd
    h.crosses_fst h.inter

/-- The triple on the capped piece of `i`. -/
abbrev piece : FarFloer.Based.MultiDiagram 3 :=
  withTriple (h.capped_fst i) (h.capped_snd i) (isDiagramFamily_upper (cappedBased L H i))
    (h.capped_crosses i).1 (h.capped_crosses i).2.2.1 (h.capped_crosses i).2.1
    (h.capped_crosses i).2.2.2

/-- The diagram at the second vertex. -/
abbrev source : BasedDiagram :=
  withCircles h.snd (isDiagramFamily_upper (gluedBased L H)) h.crosses_snd

/-- The diagram at the third vertex. -/
abbrev target : BasedDiagram :=
  withCircles h.fst (isDiagramFamily_upper (gluedBased L H)) h.crosses_fst

/-- The diagram at the second vertex on the capped piece of `i`. -/
abbrev pieceSource : BasedDiagram :=
  withCircles (h.capped_snd i) (isDiagramFamily_upper (cappedBased L H i))
    (h.capped_crosses i).2.2.1

/-- The diagram at the third vertex on the capped piece of `i`. -/
abbrev pieceTarget : BasedDiagram :=
  withCircles (h.capped_fst i) (isDiagramFamily_upper (cappedBased L H i))
    (h.capped_crosses i).2.1

/-- The triple on the piece left to that of `i`. -/
abbrev left : FarFloer.Based.MultiDiagram 3 :=
  withTriple (h.left_fst i) (h.left_snd i) (isDiagramFamily_upper (leftBased L H i))
    (h.left_crosses i).1 (h.left_crosses i).2.2.1 (h.left_crosses i).2.1 (h.left_crosses i).2.2.2

end IsLowerTriple

/-- **A good right path of a family**: the complex structure at tuples with a point outside the
core, and for both capped pieces a path of the data whose free discs of index at most one are
regular. -/
def IsGoodPiece {b : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hb : ∀ i, IsDiagramFamily (cappedBased L H i) (cappedSelect b i))
    (hbu : ∀ i, CurveFamily.Crosses (cappedSelect b i) (cappedBased L H i).upper)
    (D : (i : Fin 2) → AnalyticData
      (withCircles (hb i) (isDiagramFamily_upper (cappedBased L H i)) (hbu i)))
    (J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)) : Prop :=
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ a ∈ points z, a ∉ rightCore L H) →
      ∀ v : Fin H.genus → ℂ, J s z v = Complex.I • v) ∧
    ∀ i, (D i).IsPath J ∧
      IsFreeRegular (withCircles (hb i) (isDiagramFamily_upper (cappedBased L H i)) (hbu i)) J

/-- **The map of a half slide** through `θ`, from the pairs numbered by `e` over the capped
generators `r` to those numbered by `e'` over `r'`. -/
def HasLowerMap {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (h : IsLowerTriple b b') (θ : Fin (L.genus + H.genus) → GluedSurface L H) {A : Type}
    [DecidableEq A] (eL : A → L.Generator) {Y Y' : Type}
    (t : Y → ZMod 2) (t' : Y' → ZMod 2)
    (r : Y → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (r' : Y' → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (e : {p : A × Y // chosenIdem L eL p.1 = t p.2} → h.source.Generator)
    (e' : {p : A × Y' // chosenIdem L eL p.1 = t' p.2} → h.target.Generator) :
    Prop :=
  ∀ X : Set (GluedSurface L H), IsClosed X → interior X = ∅ →
    ∃ Q : Set (GluedSurface L H), Q.Finite ∧
      Disjoint Q (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
    ∀ (M : Set (GluedSurface L H))
      (D : (i : Fin 2) → AnalyticData (h.pieceSource i))
      (D' : (i : Fin 2) → AnalyticData (h.pieceTarget i))
      (Δ : (i : Fin 2) → MultiAnalyticData (h.piece i)),
      M.Finite → Q ⊆ M →
      Disjoint M (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper) →
      (∀ i, (D i).marked = M) → (∀ i, (D' i).marked = M) →
      (∀ i, (Δ i).marked = M ∧ (Δ i).nearDiagonal = (Δ 0).nearDiagonal ∧
        (Δ i).metric = (Δ 0).metric) →
      (Δ 0).metric = (D 0).metric → (Δ 0).metric = (D' 0).metric →
      (Δ 0).nearDiagonal ⊆ (D 0).nearDiagonal ∩ (D' 0).nearDiagonal →
    ∃ T : ℝ, 1 ≤ T ∧
    ∀ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∃ N ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
    ∀ J J' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus),
      J ∈ N → J' ∈ N →
      IsGoodPiece h.capped_snd (fun i => (h.capped_crosses i).2.2.1) D J →
      IsGoodPiece h.capped_fst (fun i => (h.capped_crosses i).2.1) D' J' →
    ∃ KR ∈ O, (∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
        (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i) (range ∘ (cappedBased L H i).upper)
        M (Δ i).nearDiagonal (Δ i).metric
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)) J J' T
        KR) ∧
    ∃ Vs, IsOpen Vs ∧ switchSet L H M ⊆ Vs ∧
    ∀ (χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ)
      (V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)),
      ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      IsOpen V₁ →
      SymmetricProductSpace.mk '' {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆
        V₁ →
      (∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁) →
      (∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) →
      (∀ x ∈ V₁, χ x = 0) → (∀ x ∉ Vs, χ x = 1) →
    let P := blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ J
    let P' := blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
      (disjoint_leftPart_rightPart L H) χ J'
    ∀ (E : AnalyticData h.source)
      (E' : AnalyticData h.target),
      E.marked = M → E'.marked = M → E.IsPath P → E'.IsPath P' →
    ∃ OP, IsOpen OP ∧ P ∈ OP ∧ ∃ OP', IsOpen OP' ∧ P' ∈ OP' ∧
    ∀ J₀ ∈ OP, ∀ J₂ ∈ OP', E.IsPath J₀ → E'.IsPath J₂ →
      IsRegularBothWays h.source
        J₀ →
      IsRegularBothWays h.target
        J₂ →
    ∀ [Fintype h.source.Generator]
      [Fintype h.target.Generator],
    ∃ (F : Matrix h.source.Generator
        h.target.Generator (ZMod 2))
      (G : Matrix Y Y' (ZMod 2)),
      IsIdemCompatible t t' G ∧
      (∀ y y', (r y).1 = (r' y').1 → G y y' = ((rigidTriangles (S := (gluedBased L H).Surface)
          (range ∘ cappedSelect b (r y).1) (range ∘ cappedSelect b' (r y).1)
          (range ∘ (cappedBased L H (r y).1).upper) (cappedBased L H (r y).1).w KR
          (SymmetricProductSpace.mk (cappedSelect θ (r y).1)) (r y).2 (r' y').2).ncard : ZMod 2)) ∧
      hatMatrix h.source J₀ * F =
        F * hatMatrix h.target J₂ ∧
      (∀ x, x ∉ range e → ∀ q, F x (e' q) = 0) ∧
      ∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0

end FloerTheory.BorderedUniqueness.Lower

end
