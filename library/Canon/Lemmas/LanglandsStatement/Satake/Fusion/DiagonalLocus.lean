import Canon.Lemmas.LanglandsStatement.Satake.Fusion.GrassmannianPrestack
import Canon.Lemmas.FurtherNotions.SectionLocus.FiniteEquations

/-!
# The part of the Grassmannian of a torus over the diagonal of the square of a curve

The points of `Gr_{T,X²}` with equal coordinates in `X` are cut out, together with the points that
avoid them.  The rational ones are those over the diagonal, and every section takes the pairs of
different points of the curve to points that avoid them.

## Main definitions

* `LanglandsStatement.equalLocus`: the points with equal coordinates.

## Main results

* `LanglandsStatement.cutOut_equalLocus`: they are cut out.
* `LanglandsStatement.mem_equalLocus_iff`: the rational ones.
* `LanglandsStatement.pairSection_mem_avoiding`: the values of a section off the diagonal.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.ClassicalPrestack AlgebraicGeometry.BeilinsonDrinfeld
open LanglandsSatake.Torus LanglandsTheory.Kashiwara

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

variable (M X) in
/-- The points of `Gr_{T,X²}` over all algebras whose two coordinates in `X` are equal. -/
def equalLocus : Set (pairPrestack M X).obj :=
  {a | coord (Point.x a.2) ⟨false⟩ = coord (Point.x a.2) ⟨true⟩}

/-- The coordinates of the image of a point under a map of algebras. -/
theorem coord_of_hom {a b : (pairPrestack M X).obj} (f : a ⟶ b) (i : ULift.{u} Bool) :
    coord (Point.x b.2) i = (algSpec (CommRingCat.of k)).map f.1.op ≫ coord (Point.x a.2) i := by
  rw [← coord_comp]
  exact congrArg (fun y => coord (Point.x y) i) f.2.symm

/-- Images of points with equal coordinates have equal coordinates. -/
theorem mem_equalLocus_of_hom {a b : (pairPrestack M X).obj} (f : a ⟶ b)
    (h : a ∈ equalLocus M X) : b ∈ equalLocus M X :=
  (coord_of_hom f _).trans ((congrArg (_ ≫ ·) h).trans (coord_of_hom f _).symm)

/-- **The points with equal coordinates are cut out**, together with the points that avoid
them. -/
theorem cutOut_equalLocus [LocallyOfFiniteType X.hom] :
    CutOut (pairPrestack M X) (equalLocus M X) (avoiding _ (equalLocus M X)) :=
  cutOut_avoiding fun a =>
    (LanglandsTheory.exists_finset_testHom_comp_eq_iff (coord (Point.x a.2) ⟨false⟩)
      (coord (Point.x a.2) ⟨true⟩)).imp fun _ ht b φ =>
        (Eq.congr (coord_of_hom φ _) (coord_of_hom φ _)).trans (ht b.1 φ.1)

/-- A rational point lies over the diagonal if and only if its coordinates are equal. -/
theorem mem_equalLocus_iff {y : PairPoint M X} :
    (⟨CommAlgCat.of k k, y⟩ : (pairPrestack M X).obj) ∈ equalLocus M X ↔ y ∈ equalPairs M X := by
  have : IsIso (algebraPoint k).left := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ((Over.forget _).map (algebraPoint k)) := this
  have : IsIso (algebraPoint k) := isIso_of_reflects_iso _ (Over.forget _)
  change _ ↔ coord (algebraPoint k ≫ Point.x y) _ = coord (algebraPoint k ≫ Point.x y) _
  rw [coord_comp, coord_comp, cancel_epi]
  rfl

/-- **A section of `Gr_{T,X²}` takes the pairs of different points of the curve to points that
avoid those with equal coordinates.** -/
theorem pairSection_mem_avoiding {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    {z : (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
      (power X (ULift.{u} Bool)))).obj}
    (hz : Set.range (show _ ⟶ power X (ULift.{u} Bool) from z.2).left ⊆ differentPairs X) :
    (pairSection s).obj z ∈ avoiding (pairPrestack M X) (equalLocus M X) := fun b f hb h => by
  have : Nontrivial (b.1 : Type u) := hb
  let z' : (algSpec (CommRingCat.of k)).obj (op z.1) ⟶ power X (ULift.{u} Bool) := z.2
  let g : (algSpec (CommRingCat.of k)).obj (op b.1) ⟶ power X (ULift.{u} Bool) :=
    (algSpec (CommRingCat.of k)).map f.1.op ≫ z'
  have hg : ∀ i, coord (Point.x b.2) i = coord g i := fun i =>
    (coord_of_hom f i).trans ((congrArg (fun z => (algSpec (CommRingCat.of k)).map f.1.op ≫
      coord z i) (Category.comp_id z')).trans (coord_comp _ z' i).symm)
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of b.1)) := inferInstance
  have hp : g.left p ∈ differentPairs X := hz ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  refine hp ⟨(coord g ⟨false⟩).left p, ?_⟩
  have e : g ≫ lift (coord (𝟙 (power X (ULift.{u} Bool))) ⟨false⟩) (coord (𝟙 _) ⟨true⟩) =
      coord g ⟨false⟩ ≫ lift (𝟙 X) (𝟙 X) := by
    rw [comp_lift, comp_lift, ← coord_comp, ← coord_comp, Category.comp_id, Category.comp_id,
      ← hg, ← hg, show coord (Point.x b.2) ⟨false⟩ = coord (Point.x b.2) ⟨true⟩ from h]
  exact ((Scheme.Hom.comp_apply _ _ _).symm.trans congr(($e).left p).symm).trans
    (Scheme.Hom.comp_apply _ _ _)

end LanglandsStatement

end
