import Canon.Lemmas.CharacterVariety.GLOneRepresentations
import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationAlgebra
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# The universal representation algebra of a group

The homomorphisms of a group `Γ` into the points of an affine group scheme are classified by an
algebra.  One version takes the group scheme as a commutative Hopf algebra, the other as the
algebraic group of the equations of a subgroup `G` of `GL_n(k)`.  For every Hopf algebra whose
functor of points is that of `G` the two algebras are isomorphic, and the isomorphism carries the
map that classifies a homomorphism in one version to the one that classifies it in the other.

## Main results

* `Published2.Links.RepresentationAlgebra.equiv`: the isomorphism of the two algebras.
* `Published2.Links.RepresentationAlgebra.lift_comp_equiv`: the classifying maps agree.
* `Published2.Links.RepresentationAlgebra.exists_hopfAlgebra`: every subgroup has such a Hopf
  algebra.
-/

universe u

open CategoryTheory Matrix Matrix.GeneralLinearGroup

noncomputable section

namespace Published2.Links.RepresentationAlgebra

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type u} [Field k]

/-- The functor of points of the algebraic group of a subgroup of `GL_n(k)`. -/
def pointsFunctor (G : Subgroup (GL n k)) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of (points G A)
  map f := GrpCat.ofHom (pointsMap f.hom)

variable {G : Subgroup (GL n k)} {O : Type u} [CommRing O] [HopfAlgebra k O]
  (e : Canon.affineGroupPoints k O ≅ pointsFunctor G) {Γ : Type u} [Group Γ]

/-- A homomorphism into the points of the Hopf algebra, as one into the points of `G`. -/
def toPointsHom {R : CommAlgCat.{u} k} (ρ : Γ →* (Canon.affineGroupPoints k O).obj R) :
    Γ →* points G R :=
  (e.hom.app R).hom.comp ρ

/-- A homomorphism into the points of `G`, as one into the points of the Hopf algebra. -/
def ofPointsHom {R : CommAlgCat.{u} k} (ρ : Γ →* points G R) :
    Γ →* (Canon.affineGroupPoints k O).obj R :=
  (e.inv.app R).hom.comp ρ

/-- Extension of scalars commutes with the passage to the points of `G`. -/
theorem pointsMap_app {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (x : (Canon.affineGroupPoints k O).obj R) :
    pointsMap f.hom ((e.hom.app R).hom x) =
      (e.hom.app S).hom ((Canon.affineGroupPoints k O).map f x) :=
  (ConcreteCategory.congr_hom (e.hom.naturality f) x).symm

/-- The point of the Hopf algebra at a point of `G` goes back to it. -/
theorem app_ofPointsHom {R : CommAlgCat.{u} k} (ρ : Γ →* points G R) (γ : Γ) :
    (e.hom.app R).hom (ofPointsHom e ρ γ) = ρ γ :=
  ConcreteCategory.congr_hom (e.inv_hom_id_app R) (ρ γ)

/-- The points of `G` determine those of the Hopf algebra. -/
theorem app_injective (R : CommAlgCat.{u} k) : Function.Injective (e.hom.app R).hom :=
  Function.LeftInverse.injective (g := (e.inv.app R).hom)
    fun x => ConcreteCategory.congr_hom (e.hom_inv_id_app R) x

/-- The map between the two algebras that classifies the universal representation carries
classifying maps to classifying maps. -/
theorem lift_comp_lift {R : CommAlgCat.{u} k} (ρ : Γ →* (Canon.affineGroupPoints k O).obj R) :
    (RepresentationAlgebra.lift (toPointsHom e ρ)).comp
      (Canon.HomAlgebra.lift (R := CommAlgCat.of k (RepresentationAlgebra Γ G))
        (ofPointsHom e RepresentationAlgebra.universalRep)) = Canon.HomAlgebra.lift ρ := by
  refine Canon.HomAlgebra.eq_lift fun γ => app_injective e R ?_
  let L : CommAlgCat.of k (RepresentationAlgebra Γ G) ⟶ R :=
    CommAlgCat.ofHom (RepresentationAlgebra.lift (toPointsHom e ρ))
  let Ψ : Canon.HomAlgebra.alg k O Γ ⟶ CommAlgCat.of k (RepresentationAlgebra Γ G) :=
    CommAlgCat.ofHom (Canon.HomAlgebra.lift (R := CommAlgCat.of k (RepresentationAlgebra Γ G))
      (ofPointsHom e RepresentationAlgebra.universalRep))
  change (e.hom.app R).hom ((Canon.affineGroupPoints k O).map (Ψ ≫ L) _) = _
  rw [Functor.map_comp, ConcreteCategory.comp_apply, Canon.HomAlgebra.map_lift_universal,
    ← pointsMap_app, app_ofPointsHom]
  exact RepresentationAlgebra.pointsMap_lift_universalRep _ γ

/-- The map between the two algebras that classifies the universal homomorphism carries
classifying maps to classifying maps. -/
theorem lift_comp_lift' {R : CommAlgCat.{u} k} (ρ : Γ →* points G R) :
    (Canon.HomAlgebra.lift (ofPointsHom e ρ)).comp
      (RepresentationAlgebra.lift (toPointsHom e Canon.HomAlgebra.universal)) =
        RepresentationAlgebra.lift ρ := by
  refine (RepresentationAlgebra.comp_lift _ _).trans
    (congrArg RepresentationAlgebra.lift (MonoidHom.ext fun γ => ?_))
  refine (pointsMap_app e (CommAlgCat.ofHom (Canon.HomAlgebra.lift (ofPointsHom e ρ)) :
    Canon.HomAlgebra.alg k O Γ ⟶ R) (Canon.HomAlgebra.universal γ)).trans ?_
  rw [Canon.HomAlgebra.map_lift_universal, app_ofPointsHom]

variable (Γ) in
/-- **The two universal representation algebras are isomorphic.** -/
def equiv : Canon.HomAlgebra k O Γ ≃ₐ[k] RepresentationAlgebra Γ G :=
  AlgEquiv.ofAlgHom
    (Canon.HomAlgebra.lift (R := CommAlgCat.of k (RepresentationAlgebra Γ G))
      (ofPointsHom e RepresentationAlgebra.universalRep))
    (RepresentationAlgebra.lift (toPointsHom e Canon.HomAlgebra.universal))
    ((lift_comp_lift' e _).trans RepresentationAlgebra.lift_universalRep)
    ((lift_comp_lift e _).trans (Canon.HomAlgebra.eq_lift fun γ => by
      exact ConcreteCategory.congr_hom ((Canon.affineGroupPoints k O).map_id _) _).symm)

/-- **The classifying maps agree**: the isomorphism carries the map that classifies a homomorphism
into the points of `G` to the map that classifies it as a homomorphism into the points of the Hopf
algebra. -/
theorem lift_comp_equiv {R : CommAlgCat.{u} k} (ρ : Γ →* (Canon.affineGroupPoints k O).obj R) :
    (RepresentationAlgebra.lift (toPointsHom e ρ)).comp (equiv e Γ).toAlgHom =
      Canon.HomAlgebra.lift ρ :=
  lift_comp_lift e ρ

/-- The points of `G` in an algebra are the maps out of the algebra that classifies the
homomorphisms of `ℤ`. -/
def pointEquiv (G : Subgroup (GL n k)) (A : Type*) [CommRing A] [Algebra k A] :
    (RepresentationAlgebra (Multiplicative ℤ) G →ₐ[k] A) ≃ points G A where
  toFun f := pointsMap f (RepresentationAlgebra.universalRep (.ofAdd 1))
  invFun M := RepresentationAlgebra.lift (zpowersHom (points G A) M)
  left_inv f := by
    have h := RepresentationAlgebra.comp_lift f
      (RepresentationAlgebra.universalRep (Γ := Multiplicative ℤ) (G := G))
    rw [RepresentationAlgebra.lift_universalRep] at h
    refine Eq.trans (congrArg RepresentationAlgebra.lift ?_) h.symm
    exact (zpowersHom (points G A)).apply_symm_apply
      ((pointsMap f).comp RepresentationAlgebra.universalRep)
  right_inv M := (RepresentationAlgebra.pointsMap_lift_universalRep _ _).trans
    ((zpowersHom (points G A)).symm_apply_apply M)

/-- The functor of points of `G` is represented by the algebra that classifies the homomorphisms
of `ℤ`. -/
def representableBy (G : Subgroup (GL n k)) :
    ((unopUnop _ ⋙ pointsFunctor G) ⋙ forget GrpCat).RepresentableBy
      (Opposite.op (CommAlgCat.of k (RepresentationAlgebra (Multiplicative ℤ) G))) where
  homEquiv {A} :=
    (opEquiv _ _).trans ((ConcreteCategory.homEquiv).trans (pointEquiv G A.unop))
  homEquiv_comp _ _ := rfl

open scoped MonObj in
/-- The convolution product of two points is their product in the cogroup algebra. -/
theorem ofHom_op_mul {X : (CommAlgCat.{u} k)ᵒᵖ} [GrpObj X] {R : CommAlgCat.{u} k}
    (x y : WithConv (X.unop →ₐ[k] R)) :
    (CommAlgCat.ofHom (x * y).ofConv).op =
      ((CommAlgCat.ofHom x.ofConv).op * (CommAlgCat.ofHom y.ofConv).op : Opposite.op R ⟶ X) := by
  refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun c => ?_))
  rw [Hom.mul_def]
  refine (AlgHom.convMul_apply x y c).trans ?_
  rw [unop_comp, CommAlgCat.hom_comp, CommAlgCat.lift_unop_hom]
  rfl

/-- A group functor that is represented by an algebra is the functor of points of a Hopf
algebra. -/
theorem exists_hopfAlgebra_of_representableBy {F : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {X : (CommAlgCat.{u} k)ᵒᵖ} (α : ((unopUnop _ ⋙ F) ⋙ forget GrpCat).RepresentableBy X) :
    ∃ (O : Type u) (_ : CommRing O) (_ : HopfAlgebra k O),
      Nonempty (Canon.affineGroupPoints k O ≅ F) := by
  let _ : GrpObj X := GrpObj.ofRepresentableBy X _ α
  refine ⟨X.unop, inferInstance, inferInstance, ⟨NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { toFun x := α.homEquiv (CommAlgCat.ofHom x.ofConv).op
      invFun M := .toConv (α.homEquiv.symm M).unop.hom
      left_inv x := congrArg (fun f : Opposite.op R ⟶ X => WithConv.toConv f.unop.hom)
        (α.homEquiv.symm_apply_apply _)
      right_inv M := α.homEquiv.apply_symm_apply M
      map_mul' x y := (congrArg α.homEquiv (ofHom_op_mul x y)).trans
        (((yonedaGrpObjIsoOfRepresentableBy X _ α).hom.app
          (Opposite.op (Opposite.op R))).hom.map_mul _ _) }) fun {R S} f => ?_⟩⟩
  refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
  exact α.homEquiv_comp f.op (CommAlgCat.ofHom x.ofConv).op

/-- Every subgroup of `GL_n(k)` has a Hopf algebra with the same functor of points: the coordinate
ring of its algebraic group. -/
theorem exists_hopfAlgebra (G : Subgroup (GL n k)) :
    ∃ (O : Type u) (_ : CommRing O) (_ : HopfAlgebra k O),
      Nonempty (Canon.affineGroupPoints k O ≅ pointsFunctor G) :=
  exists_hopfAlgebra_of_representableBy (representableBy G)

end Published2.Links.RepresentationAlgebra

end
