import Canon.LanglandsStatement.PerverseCrystal
import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.SectionValues
import Canon.Lemmas.ClassicalLanglands.Curve.DiagonalCharts
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints

/-!
# The Grassmannian of a torus over the square of a curve as a prestack

D-modules on the Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` are crystals on it as a prestack.  An
open set of rational points is the set of points of an open part, and a section over `X²` is a
morphism from the square of the curve.

## Main definitions

* `LanglandsStatement.setPrestack`: a functor of sets on algebras as a prestack in groupoids.
* `LanglandsStatement.openPart`: the open part with given rational points.
* `LanglandsStatement.IsIntermediateExtensionFrom`: intermediate extensions of perverse crystals.
* `LanglandsStatement.pairPrestack`: the Grassmannian `Gr_{T,X²}`.
* `LanglandsStatement.powerSection`, `LanglandsStatement.pairSection`: sections over powers of `X`.
* `LanglandsStatement.differentPairs`: the pairs of different points of the curve.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry CartesianMonoidalCategory SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat AlgebraicGeometry.BeilinsonDrinfeld

namespace LanglandsStatement

section Functor

variable {k : Type u} [CommRing k] (F : CommAlgCat.{u} k ⥤ Type (u + 1))

/-- A functor of sets on algebras as a prestack in groupoids: its category of elements. -/
def setPrestack : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (CategoryOfElements.π F)
  exists_lift a S f := ⟨⟨S, F.map f a.2⟩, ⟨f, rfl⟩,
    IsHomLift.map (CategoryOfElements.π F) (CategoryOfElements.homMk a ⟨S, F.map f a.2⟩ f rfl)⟩
  isStronglyCocartesian {a b} φ := isStronglyCocartesian_of_unique _ φ fun {c} g φ' h => by
    have h' : φ'.val = φ.val ≫ g := h
    refine ⟨CategoryOfElements.homMk b c g ?_, ⟨rfl, CategoryOfElements.ext F _ _ h'.symm⟩,
      fun χ hχ => CategoryOfElements.ext F _ _ hχ.1⟩
    rw [← φ.2, ← φ'.2, h']
    exact (Functor.map_comp_apply F φ.val g a.2).symm

variable {F} in
/-- A natural map of functors of sets as a morphism of prestacks. -/
def setPrestackMap {G : CommAlgCat.{u} k ⥤ Type (u + 1)} (α : F ⟶ G) :
    (setPrestack F).toBasedCategory ⥤ᵇ (setPrestack G).toBasedCategory where
  toFunctor := CategoryOfElements.map α
  w := rfl

variable {F} in
/-- Rational points of `F` as points of its prestack. -/
def rationalPoints (Z : Set (F.obj (CommAlgCat.of k k))) : Set (setPrestack F).obj :=
  (fun y => ⟨CommAlgCat.of k k, y⟩) '' Z

/-- A point of `F` avoids a set `Z` of rational points if it lies in the closure of `Z` over no
algebra but zero. -/
def avoids (Z : Set (F.obj (CommAlgCat.of k k))) : ObjectProperty (setPrestack F).obj := fun a =>
  ∀ ⦃R : CommAlgCat.{u} k⦄ (f : a.1 ⟶ R), F.map f a.2 ∈ (pointsClosure F Z).obj R → Subsingleton R

variable {F}

/-- Images of points that avoid a set avoid it. -/
theorem avoids.map {Z : Set (F.obj (CommAlgCat.of k k))} {a b : (setPrestack F).obj} (f : a ⟶ b)
    (h : avoids F Z a) : avoids F Z b := fun R g hg => h (f.1 ≫ g) (by
  rwa [Functor.map_comp_apply, show F.map f.1 a.2 = b.2 from f.2])

/-- The open part of `F` with the rational points `V`, for a set `V` that is open in the Zariski
topology: the points that avoid the complement of `V`. -/
def openPart (V : Set (F.obj (CommAlgCat.of k k))) : ClassicalPrestack k :=
  restrictPoints (setPrestack F) (avoids F Vᶜ) avoids.map

/-- The inclusion of an open part. -/
def openPartι (V : Set (F.obj (CommAlgCat.of k k))) :
    (openPart V).toBasedCategory ⥤ᵇ (setPrestack F).toBasedCategory :=
  restrictPointsι (setPrestack F) (avoids F Vᶜ) avoids.map

end Functor

section Extension

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

/-- All rational points of a point `a` of `Y` go to points of `Z`, up to isomorphism. -/
def HasPointsIn (Y : ClassicalPrestack k) (a : Y.obj) (Z : Set Y.obj) : Prop :=
  ∀ b, Nonempty (Y.p.obj b ≅ CommAlgCat.of k k) → Nonempty (a ⟶ b) → ∃ c ∈ Z, Nonempty (b ≅ c)

/-- A perverse crystal `N` on `Y` is the **intermediate extension** `j_!*` of its restriction to the
open complement `j` of a closed set `i` of rational points `Z` if `i^* N` lies in perverse degrees
at most `-1` and `i^! N` in perverse degrees at least `1`.  The first says that there are no maps
from `N` to coconnective crystals supported in `Z` but zero, the second is read off the smooth
charts in `Z`, as coconnectivity is.

See more: bbd-faisceaux-pervers p.56 -/
def IsIntermediateExtensionFrom (Y : ClassicalPrestack k) (Z : Set Y.obj)
    (N : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsPerverse Y N ∧
    (∀ G ∈ perverseCoconnective Y, IsSupportedIn Y G Z → Subsingleton (hoObj N ⟶ hoObj G)) ∧
    ∀ d y, IsSmoothQuasiFiniteChart Y d y → HasPointsIn Y (deRhamPointObject Y y) Z →
      ∀ n ≥ -(d : ℤ), ValueVanishes Y N y n

end Extension

section Pair

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

variable (M X) in
/-- The **Beilinson–Drinfeld Grassmannian** `Gr_{T,X²}` of the torus as a prestack. -/
abbrev pairPrestack : ClassicalPrestack k :=
  setPrestack (grassmannian X (torusScheme k M) (ULift.{u} Bool))

/-- A section of `Gr_{T,X^J}` over the power `X^J` as a morphism of prestacks. -/
def powerSection {J : Type u} [Finite J]
    (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X J))))) :
    (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (power X J))).toBasedCategory ⥤ᵇ
      (setPrestack (grassmannian X (torusScheme k M) J)).toBasedCategory where
  toFunctor :=
    { obj z := ⟨z.1, LanglandsSatake.sectionPoint s z.2⟩
      map f := CategoryOfElements.homMk _ _ f.1
        ((Point.map_map _ _ _).trans (congrArg (Point.map · _) f.2))
      map_id _ := rfl
      map_comp _ _ := rfl }
  w := rfl

/-- A section of `Gr_{T,X²}` over `X²` as a morphism of prestacks. -/
abbrev pairSection (s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))) :
    (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
      (power X (ULift.{u} Bool)))).toBasedCategory ⥤ᵇ (pairPrestack M X).toBasedCategory :=
  powerSection s

variable (X) in
/-- The open part of `X²` of the pairs of different points. -/
def differentPairs : (power X (ULift.{u} Bool)).left.Opens :=
  (lift (coord (𝟙 (power X (ULift.{u} Bool))) ⟨false⟩) (coord (𝟙 _) ⟨true⟩)).left ⁻¹ᵁ
    diagonalComplement X

variable (M X) in
/-- The rational points of `Gr_{T,X²}` over the diagonal of `X²`. -/
def equalPairs : Set (PairPoint M X) :=
  {y | y.coordinate false = y.coordinate true}

end Pair

end LanglandsStatement

end
