import Canon.ClassicalLanglands.BeilinsonDrinfeld.Factorisation
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.GrassmannianPrestack
import Canon.Lemmas.LanglandsStatement.Torus.GraphFrames
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredLocus

/-!
# The points of the Grassmannian of a torus over two separate points of the curve

The graphs of two points of a curve are disjoint when the pair is off the diagonal.  So the
restriction of `Gr_{T,X²}` to pairs with disjoint graphs, on which the factorisation isomorphism is
defined, covers the part over the pairs of different points of the curve.

## Main definitions

* `AlgebraicGeometry.BeilinsonDrinfeld.separatedι`: the inclusion of the restriction.
* `LanglandsStatement.pairCoordinates`: the pair under a point of `Gr_{T,X²}`.

## Main results

* `LanglandsStatement.isBlockSeparated_iff_range_subset`: pairs with disjoint graphs.
* `LanglandsStatement.coversLocus_separatedι`: they cover the part over different points.
-/

universe u

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open DerivedGeometry.ClassicalPrestack AlgebraicGeometry.BeilinsonDrinfeld
open LanglandsTheory.Kashiwara (pointsLandingIn)
open SatakeTheory (CoversLocus)

noncomputable section

namespace AlgebraicGeometry.BeilinsonDrinfeld

/-- The inclusion of the points of `Gr_J` with separate blocks of coordinates. -/
def separatedι {k : CommRingCat.{u}} (X : Over (Spec k)) [IsSeparated X.hom] (G : Over (Spec k))
    [GrpObj G] {I J : Type u} [Finite J] (φ : J → I) :
    separatedGrassmannian X G φ ⟶ grassmannian X G J where
  app _ := ↾fun a => a.1
  naturality _ _ _ := rfl

end AlgebraicGeometry.BeilinsonDrinfeld

namespace LanglandsStatement

section Coordinates

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))}

/-- The pair of the coordinates of a point of `X²`. -/
theorem comp_lift_coord (x : T ⟶ power X (ULift.{u} Bool)) :
    x ≫ lift (coord (𝟙 _) ⟨false⟩) (coord (𝟙 _) ⟨true⟩) =
      lift (coord x ⟨false⟩) (coord x ⟨true⟩) := by
  simp [← coord_comp]

variable [IsSeparated X.hom]

/-- **The graphs of two points are disjoint** when the pair is off the diagonal. -/
theorem isBlockSeparated_iff_range_subset {x : T ⟶ power X (ULift.{u} Bool)} :
    IsBlockSeparated id x ↔ Set.range x.left ⊆ differentPairs X := by
  have key : Disjoint (Set.range (graph (coord x ⟨false⟩)).left)
      (Set.range (graph (coord x ⟨true⟩)).left) ↔ Set.range x.left ⊆ differentPairs X := by
    rw [Set.disjoint_left, Set.forall_mem_range, Set.range_subset_iff]
    refine forall_congr' fun t => ?_
    have h := (mem_offGraphs (x := tuple fun _ : PUnit.{u + 1} => coord x ⟨true⟩)).symm.trans
      (mem_offGraphs_iff_forall _ ((graph (coord x ⟨false⟩)).left t))
    simp only [coord_tuple, forall_const] at h
    refine h.trans (Iff.of_eq (congrArg (fun f : T ⟶ X ⊗ X => f.left t ∈ diagonalComplement X)
      (?_ : graph (coord x ⟨false⟩) ≫ X ◁ coord x ⟨true⟩ = x ≫ lift _ _)))
    rw [comp_lift_coord]
    simp [graph]
  refine ⟨fun h => key.1 (h _ _ (by simp)), fun h => ?_⟩
  rintro ⟨_ | _⟩ ⟨_ | _⟩ hne
  exacts [(hne rfl).elim, key.2 h, (key.2 h).symm, (hne rfl).elim]

/-- **The coordinates of a point over a reduced scheme are equal** when the pair is on the
diagonal. -/
theorem coord_eq_of_range_subset [AlgebraicGeometry.IsReduced T.left]
    {x : T ⟶ power X (ULift.{u} Bool)} (h : Set.range x.left ⊆ (differentPairs X)ᶜ) :
    coord x ⟨false⟩ = coord x ⟨true⟩ := by
  have : IsImmersion ((lift (𝟙 X) (𝟙 X)).left ≫ (fst X X).left) := by
    rw [← Over.comp_left, lift_fst, Over.id_left]
    infer_instance
  have := IsImmersion.of_comp (lift (𝟙 X) (𝟙 X)).left (fst X X).left
  obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (lift (𝟙 X) (𝟙 X))
    (x ≫ lift (coord (𝟙 _) ⟨false⟩) (coord (𝟙 _) ⟨true⟩)) (by
      rintro _ ⟨t, rfl⟩
      exact not_not.1 (h ⟨t, rfl⟩))
  rw [comp_lift_coord, comp_lift, Category.comp_id] at ht
  have h₁ := congrArg (· ≫ fst X X) ht
  have h₂ := congrArg (· ≫ snd X X) ht
  simp only [lift_fst, lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

end Coordinates

section Pair

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

variable (M X) in
/-- The point of `X²` under a point of `Gr_{T,X²}`. -/
def pairCoordinates : (pairPrestack M X).toBasedCategory ⥤ᵇ (ofFunctor
    ((Scheme.schemePoints (CommRingCat.of k)).obj (power X (ULift.{u} Bool)))).toBasedCategory where
  toFunctor :=
    { obj a := ⟨a.1, Point.x a.2⟩
      map f := CategoryOfElements.homMk _ _ f.1 (congrArg Point.x f.2)
      map_id _ := rfl
      map_comp _ _ := rfl }
  w := rfl

/-- **The points with separate coordinates cover the part over different points.** -/
theorem coversLocus_separatedι : CoversLocus (setPrestackMap (separatedι X (torusScheme k M) id))
    (pointsLandingIn (pairCoordinates M X) (differentPairs X)) where
  mem b _ := isBlockSeparated_iff_range_subset.1 b.2.2
  exists_smooth a ha _ p := ⟨⟨a.1, ⟨a.2, isBlockSeparated_iff_range_subset.2 ha⟩⟩, 𝟙 a,
    (pairPrestack M X).p.map_id a ▸ ⟨RingHom.Smooth.id _, p, rfl⟩⟩

/-- The points with separate coordinates have the maps of all points. -/
theorem bijective_map_separatedι (a b : (setPrestack
      (separatedGrassmannian X (torusScheme k M) (id : ULift.{u} Bool → _))).obj) :
    Function.Bijective ((setPrestackMap (separatedι X (torusScheme k M) id)).map : (a ⟶ b) → _) :=
  ⟨fun _ _ e => CategoryOfElements.ext _ _ _ (congrArg (pairPrestack M X).p.map e),
    fun f => ⟨CategoryOfElements.homMk a b f.1 (Subtype.ext f.2), rfl⟩⟩

end Pair

end LanglandsStatement

end
