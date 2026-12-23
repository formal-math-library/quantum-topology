import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanSpread
import Canon.Lemmas.LanglandsSpectral.SL.RanCones
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripsOverVertex

/-!
# Arrows for the round trips of spectral localisation over the Ran space

Let `ev : Maps(X_dR, W) × Ran ⟶ W_Ran` be evaluation and `p` the projection to `Maps(X_dR, W)`.
Counits of pullbacks are classes of edges of sheaves.  An edge from a pullback along `ev` to one
along `p` gives over the powers of the curve an arrow from the evaluation of the spread-out section
to the section that forgets the tuples.

## Main definitions and results

* `LanglandsSpectral.exists_edge_counit`: counits as edges;
* `LanglandsSpectral.ι₀_sectionArrow_tuplesCone`, `LanglandsSpectral.ι₁_sectionArrow_tuplesCone`:
  the ends of the arrow;
* `LanglandsSpectral.IsCouniversalOnPowers`: couniversal arrows over the powers of the curve.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

open InfinityCat.MapEdge

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (W : Prestack k)

/-- The map of `W_{X^I}` to the prestack over the Ran space. -/
abbrev spreadRangeAt (I : SurjectionIndex.{u}) :
    spreadPrestack X W (ULift.down I).carrier ⟶ ranSpread X W :=
  spreadRange X W (ULift.down I).carrier

/-- The map of the local systems with tuples to those with finite subsets. -/
abbrev withTuplesRangeAt (I : SurjectionIndex.{u}) :
    localSystemsWithTuples X W (ULift.down I).carrier ⟶
      Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  withTuplesRange X W (ULift.down I).carrier

/-- The homotopy category of sheaves on a prestack. -/
abbrev sheavesHo (Y : Prestack k) :=
  ((truncation 2).obj (Prestack.QCoh Y : SSet.{u + 1})).HomotopyCategory

/-- Pullback on homotopy categories of sheaves. -/
abbrev pullbackHo {Y Z : Prestack k} (f : Y ⟶ Z) : sheavesHo Z ⥤ sheavesHo Y :=
  Truncated.mapHomotopyCategory ((truncation 2).map (Prestack.underlyingPullback f))

/-- The class of an edge of sheaves. -/
abbrev edgeHo {Y : Prestack k} {a b : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} (θ : Edge a b) :
    (HomotopyCategory.mk a : sheavesHo Y) ⟶ HomotopyCategory.mk b :=
  HomotopyCategory.homMk θ.toTruncated

/-- Precomposition of an arrow out of a pullback with the pullbacks of arrows. -/
abbrev pullbackThen {Y Z : Prestack k} (f : Y ⟶ Z) {g : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {b : sheavesHo Y} (η : (pullbackHo f).obj (HomotopyCategory.mk g) ⟶ b) (Z' : sheavesHo Z)
    (φ : Z' ⟶ HomotopyCategory.mk g) : (pullbackHo f).obj Z' ⟶ b :=
  (pullbackHo f).map φ ≫ η

/-- The value of the counit at a sheaf is the class of an edge with the same properties. -/
theorem exists_edge_counit {Y Z : Prestack k} (f : Y ⟶ Z) {G : sheavesHo Y ⥤ sheavesHo Z}
    (a : pullbackHo f ⊣ G) (x : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (Q : ∀ M : sheavesHo Y, (M ⟶ HomotopyCategory.mk x) → Prop)
    (hQ : Q _ (a.counit.app (HomotopyCategory.mk x))) :
    ∃ (g : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
      (θ : Edge ((Prestack.underlyingPullback f).app _ g) x),
      (∀ Z', Function.Bijective (pullbackThen f (edgeHo θ) Z')) ∧ Q _ (edgeHo θ) := by
  have : Quasicategory (Prestack.QCoh Y : SSet.{u + 1}) := Prestack.quasicategory_qcoh _
  have key : ∀ (M : sheavesHo Z) (η : (pullbackHo f).obj M ⟶ HomotopyCategory.mk x),
      (∀ Z' : sheavesHo Z, Function.Bijective fun φ : Z' ⟶ M => (pullbackHo f).map φ ≫ η) →
      Q _ η → ∃ (g : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
        (θ : Edge ((Prestack.underlyingPullback f).app _ g) x),
        (∀ Z', Function.Bijective (pullbackThen f (edgeHo θ) Z')) ∧ Q _ (edgeHo θ) := by
    intro M η hη hQη
    obtain ⟨g, rfl⟩ := HomotopyCategory.mk_surjective M
    obtain ⟨θ, hθ⟩ := TwoCells.exists_homMk_eq
      (x := (Prestack.underlyingPullback f).app _ g) (y := x) η
    subst hθ
    exact ⟨g, θ, hη, hQη⟩
  exact key _ _ (fun Z' => (congrArg Function.Bijective (funext fun φ =>
    a.homEquiv_counit _ _ φ)).mp (a.homEquiv Z' _).symm.bijective) hQ

section Cones

variable {W₀ Y₀ : Prestack k} (ev₀ : Y₀ ⟶ W₀) (p₀ : Y₀ ⟶ localSystems X W)
  (s : ∀ I : SurjectionIndex.{u}, spreadPrestack X W (ULift.down I).carrier ⟶ W₀)
  (hs : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    spreadDiagonal X W (ULift.down f).toFun ≫ s I = s J)
  (t : ∀ I : SurjectionIndex.{u}, localSystemsWithTuples X W (ULift.down I).carrier ⟶ Y₀)
  (ht : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
    tupleChange X W (ULift.down f).toFun ≫ t I = t J)
  {C : SSet.{u + 1}} (F : restrictionFamily (sheavesWithTuples X W) ⟶ C)

omit [IsProper X.hom] in
/-- An arrow out of a pullback along `ev₀` starts at the evaluation of the spread-out section. -/
theorem ι₀_sectionArrow_tuplesCone (hsq : ∀ I : SurjectionIndex.{u},
      restrictToTuple X W (ULift.down I).carrier ≫ s I = t I ≫ ev₀)
    {g : (Prestack.QCoh W₀ : SSet.{u + 1}) _⦋0⦌} {y : (Prestack.QCoh Y₀ : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((Prestack.underlyingPullback ev₀).app _ g) y) :
    ι₀ ≫ sectionArrow (tuplesCone X W t ht) θ ≫ F =
      ((lift (SSet.const g) (𝟙 surjectionBase.{u}) ≫ spreadCone X W s hs) ≫
        evaluationPullback X W) ≫ F := by
  rw [reassoc_of% ι₀_sectionArrow (tuplesCone X W t ht) θ]
  simp [reassoc_of% spreadCone_evaluationPullback X W s hs t ht ev₀ hsq]

omit [IsProper X.hom] in
/-- An arrow into a pullback along `p₀` ends at the section forgetting the tuples. -/
theorem ι₁_sectionArrow_tuplesCone
    (htp : ∀ I : SurjectionIndex.{u}, t I ≫ p₀ = forgetTuple X W (ULift.down I).carrier)
    {y : (Prestack.QCoh Y₀ : SSet.{u + 1}) _⦋0⦌}
    {d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge y ((Prestack.underlyingPullback p₀).app _ d)) :
    ι₁ ≫ sectionArrow (tuplesCone X W t ht) θ ≫ F =
      (lift (SSet.const d) (𝟙 surjectionBase.{u}) ≫ forgetPullback X W) ≫ F := by
  rw [reassoc_of% ι₁_sectionArrow (tuplesCone X W t ht) θ]
  simp [← tuplesCone_forgetPullback X W t ht p₀ htp]

end Cones

/-- An arrow over the Ran space is couniversal on the powers of the curve. -/
def IsCouniversalOnPowers {d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌}
    {g : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge ((Prestack.underlyingPullback (ranEvaluation X W)).app _ g)
      ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
        (Prestack.ranSpace X))).app _ d)) : Prop :=
  ∀ (I : SurjectionIndex.{u})
    (m : Edge (((evaluationTransformation X W).app I).app _
        (((spreadConeTransformation X W (spreadRangeAt X W)
          fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective).app I).app _ g))
      (((tuplesConeTransformation X W (withTuplesRangeAt X W)
          fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective).app I).app _
        ((Prestack.underlyingPullback (Prestack.prod.fst (localSystems X W)
          (Prestack.ranSpace X))).app _ d))),
    m.edge = ((tuplesConeTransformation X W (withTuplesRangeAt X W)
      fun f => tupleChange_withTuplesRange X W (ULift.down f).surjective).app I).app _ θ.edge →
    ∀ Z : ((truncation 2).obj ((spreadSheaves X W).obj I)).HomotopyCategory,
      Function.Bijective fun φ : Z ⟶ HomotopyCategory.mk
          (((spreadConeTransformation X W (spreadRangeAt X W)
            fun f => spreadDiagonal_spreadRange X W (ULift.down f).surjective).app I).app _ g) =>
        (Truncated.mapHomotopyCategory ((truncation 2).map
          ((evaluationTransformation X W).app I))).map φ ≫
            HomotopyCategory.homMk m.toTruncated

end LanglandsSpectral

end
