import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme

/-!
# The tuples of points as the de Rham prestack of a power

For a finite set `ι` of labels a tuple of points is a point of the power `X^ι`, naturally in the
labels.  So `(X^ι)_dR` is isomorphic to the de Rham prestack of the functor of points of `X^ι`,
with the diagonals going to those of the powers.

## Main definitions and results

* `LanglandsStatement.tuplesToPower`: the comparison, with
  `LanglandsStatement.isPointwiseEquivalence_tuplesToPower`.
* `LanglandsStatement.tuplesToPower_naturality`: it commutes with the diagonals.
-/

universe v u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld Simplicial Opposite
  Limits DerivedGeometry InfinityCat
open DerivedGeometry.Prestack (schemeDeRham)

noncomputable section

namespace LanglandsStatement

/-- Functors to a category of elements are equal if they agree on objects and after projection. -/
private theorem elementsFunctor_ext {C D : Type*} [Category C] [Category D] {F : D ⥤ Type*}
    {G H : C ⥤ F.Elements} (h : ∀ a, G.obj a = H.obj a)
    (hπ : G ⋙ CategoryOfElements.π F = H ⋙ CategoryOfElements.π F) : G = H :=
  CategoryTheory.Functor.ext h fun a b f => (CategoryOfElements.π F).map_injective (by
    have := CategoryTheory.Functor.congr_hom hπ f
    simp only [Functor.comp_map] at this
    rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map])

/-- The nerve of a composite of functors. -/
private theorem nerveMap_comp {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    (F : C ⥤ D) (G : D ⥤ E) : nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) :=
  rfl

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u) [Finite ι]

/-- The points of the power over commutative algebras. -/
abbrev powerPoints : CommAlgCat.{u} k ⥤ Type u :=
  (Scheme.schemePoints (CommRingCat.of k)).obj (power X ι)

/-- A tuple of points as a point of the power. -/
def tuplesElements : (tupleFunctor X ι).Elements ⥤ (powerPoints X ι).Elements where
  obj a := ⟨a.1, tuple a.2.down⟩
  map {a b} f := ⟨f.1, (power_hom_ext fun i => by
    change coord (_ ≫ tuple a.2.down) i = coord (tuple (fun j => _ ≫ a.2.down j)) i
    exact (coord_comp _ _ _).trans
      ((congrArg (_ ≫ ·) (coord_tuple _ i)).trans
        (coord_tuple (fun j => (specOver.map f.1).unop ≫ a.2.down j) i).symm)).trans (congrArg (fun z => tuple z.down) f.2)⟩

/-- A point of the power as a tuple of points. -/
def powerElements : (powerPoints X ι).Elements ⥤ (tupleFunctor X ι).Elements where
  obj a := ⟨a.1, ULift.up (coord a.2)⟩
  map {a b} f := ⟨f.1, (ULift.ext _ _ (funext fun i => (coord_comp _ a.2 i).symm)).trans
    (congrArg (fun z => ULift.up (coord z)) f.2)⟩

/-- A tuple of points and the point of the power lie over the same algebra. -/
private theorem tuplesElements_comp_π :
    tuplesElements X ι ⋙ CategoryOfElements.π _ = CategoryOfElements.π _ :=
  rfl

/-- A point of the power and its tuple of points lie over the same algebra. -/
private theorem powerElements_comp_π :
    powerElements X ι ⋙ CategoryOfElements.π _ = CategoryOfElements.π _ :=
  rfl

/-- The two functors are inverse. -/
theorem tuplesElements_powerElements : tuplesElements X ι ⋙ powerElements X ι = 𝟭 _ :=
  elementsFunctor_ext
    (fun a => congrArg (Sigma.mk a.1) (ULift.ext _ _ (funext (coord_tuple a.2.down))))
    ((Functor.assoc _ _ _).trans ((congrArg (tuplesElements X ι ⋙ ·)
      (powerElements_comp_π X ι)).trans ((tuplesElements_comp_π X ι).trans
        (Functor.id_comp _).symm)))

/-- The two functors are inverse. -/
theorem powerElements_tuplesElements : powerElements X ι ⋙ tuplesElements X ι = 𝟭 _ :=
  elementsFunctor_ext
    (fun a => congrArg (Sigma.mk a.1) (power_hom_ext (coord_tuple (coord a.2))))
    ((Functor.assoc _ _ _).trans ((congrArg (powerElements X ι ⋙ ·)
      (tuplesElements_comp_π X ι)).trans ((powerElements_comp_π X ι).trans
        (Functor.id_comp _).symm)))

/-- The comparison lies over the algebras of the elements. -/
theorem range_condition :
    (pullback.snd (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (tupleFunctor X ι))) ≫ nerveMap (tuplesElements X ι)) ≫
        (ClassicalPrestack.ofFunctor (powerPoints X ι)).pointsProjection =
      pullback.fst (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (tupleFunctor X ι))) ≫ animatedAlgebras.reducedPiZero k :=
  (Category.assoc _ _ _).trans pullback.condition.symm

/-- The map from `(X^ι)_dR` to the de Rham prestack of the power. -/
def tuplesToPower : tuplesDeRham X ι ⟶ (schemeDeRham k).obj (power X ι) :=
  ObjectProperty.homMk (Over.homMk
    ((isPullback_fibreProduct _ _).lift _ _ (range_condition X ι))
    (IsPullback.lift_snd _ _ _ _))

/-- The comparison is an isomorphism on points. -/
theorem isIso_points_tuplesToPower : IsIso (Prestack.Hom.points (tuplesToPower X ι)) := by
  let sq := isPullback_fibreProduct (ClassicalPrestack.ofFunctor (powerPoints X ι)).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  have h₁ : nerveMap (tuplesElements X ι) ≫ nerveMap (powerElements X ι) = 𝟙 _ :=
    (nerveMap_comp _ _).trans (congrArg nerveMap (tuplesElements_powerElements X ι))
  have h₂ : nerveMap (powerElements X ι) ≫ nerveMap (tuplesElements X ι) = 𝟙 _ :=
    (nerveMap_comp _ _).trans (congrArg nerveMap (powerElements_tuplesElements X ι))
  have h₃ : (ClassicalPrestack.ofFunctor (powerPoints X ι)).pointsProjection =
      nerveMap (powerElements X ι) ≫ nerveMap (CategoryOfElements.π (tupleFunctor X ι)) := rfl
  let ψ : ((schemeDeRham k).obj (power X ι)).points ⟶ (tuplesDeRham X ι).points :=
    pullback.lift
      ((fibreProduct (ClassicalPrestack.ofFunctor (powerPoints X ι)).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ CartesianMonoidalCategory.snd _ _)
      (((fibreProduct (ClassicalPrestack.ofFunctor (powerPoints X ι)).pointsProjection
        (animatedAlgebras.reducedPiZero k)).ι ≫ CartesianMonoidalCategory.fst _ _) ≫
          nerveMap (powerElements X ι))
      (sq.w.symm.trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm))
  refine ⟨ψ, pullback.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((IsPullback.lift_snd _ _ _ _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm))

/-- The comparison is a pointwise equivalence. -/
theorem isPointwiseEquivalence_tuplesToPower :
    Prestack.IsPointwiseEquivalence (tuplesToPower X ι) :=
  have := isIso_points_tuplesToPower X ι
  Prestack.isPointwiseEquivalence_of_rlp (MorphismProperty.rlp_of_isIso _ _)

variable {ι} {κ : Type u} [Finite κ] (φ : ι → κ)

/-- **The comparison commutes with the diagonals.** -/
theorem tuplesToPower_naturality :
    tuplesDiagonal X φ ≫ tuplesToPower X ι =
      tuplesToPower X κ ≫ (schemeDeRham k).map (powerMap X φ) := by
  have h : NatTrans.mapElements (tupleDiagonal X φ) ⋙ tuplesElements X ι =
      tuplesElements X κ ⋙
        CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X φ)) :=
    elementsFunctor_ext (fun a => congrArg (Sigma.mk a.1) (power_hom_ext fun i =>
      (coord_tuple (a.2.down ∘ φ) i).trans
        ((coord_comp_powerMap φ (tuple a.2.down) i).trans (coord_tuple _ (φ i))).symm))
      (Eq.trans (b := CategoryOfElements.π (tupleFunctor X κ)) rfl rfl)
  let sq := isPullback_fibreProduct (ClassicalPrestack.ofFunctor (powerPoints X ι)).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.hom_ext ?_ ?_))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (elementsOverMap_snd _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((nerveMap_comp _ _).trans
      (congrArg nerveMap h)).trans (nerveMap_comp _ _).symm)).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (CategoryOfElements.map
      ((Scheme.schemePoints (CommRingCat.of k)).map (powerMap X φ))))
      (IsPullback.lift_fst (isPullback_fibreProduct _ _) _ _ (range_condition X κ)).symm).trans
        (Category.assoc _ _ _)))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans
      ((elementsOverMap_fst _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Over.w ((schemeDeRham k).map (powerMap X φ)).hom)).trans
          (IsPullback.lift_snd _ _ _ _))).symm))

end LanglandsStatement

end
