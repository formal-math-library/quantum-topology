/-
The chains on the homeomorphisms of a manifold of dimension 0 act on its blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.ConstantAction
import Canon.Lemmas.FurtherProofs.BlobAction.PointBlobMaps
import Canon.Lemmas.StatementNotions.PLHomeoGroup.Inverses

/-!
# Families of homeomorphisms in dimension 0

A manifold of dimension `0` is discrete.  So its piecewise-linear families of homeomorphisms over
the standard simplices are constant, and their action on the blob complex is strict.

## Main definitions

* `FurtherProofs.BlobAction.pointHomeoGroup X`: the simplicial group of homeomorphisms.
* `FurtherProofs.BlobAction.conjugate e`: the map of the simplicial groups of two homeomorphic
  manifolds.
* `FurtherProofs.BlobAction.PointRelations.homeoAction U X`: the action on the blob complex.

## Main results

* `FurtherProofs.BlobAction.member_eq_member`: the families are constant.
-/

open CategoryTheory Opposite PLBlob

universe w

noncomputable section

namespace FurtherProofs.BlobAction

variable {X Z : Manifold 0}

/-- The piecewise-linear families of homeomorphisms of a manifold of dimension `0` over a standard
simplex. -/
def pointFamilies (n : ℕ) (X : Manifold 0) : Subgroup (stdSimplex ℝ (Fin (n + 1)) → (X ≃ₜ X)) where
  carrier := {f | IsPLFamily (fun t => f t) ∧ IsPLFamily fun t => (f t).symm}
  mul_mem' hf hg := ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  one_mem' := ⟨isPL_id.isPLFamily, isPL_id.isPLFamily⟩
  inv_mem' hf := ⟨hf.2, hf.1⟩

/-- The **simplicial group of homeomorphisms** of a manifold `X` of dimension `0`: its simplices are
the piecewise-linear families of homeomorphisms over the standard simplices. -/
def pointHomeoGroup (X : Manifold 0) : SimplicialObject GrpCat.{0} where
  obj j := GrpCat.of (pointFamilies j.unop.len X)
  map θ := GrpCat.ofHom
    { toFun f := ⟨fun t => f.1 (stdSimplex.map θ.unop.toOrderHom t),
        f.2.1.comp_param (isPL_stdSimplex_map _), f.2.2.comp_param (isPL_stdSimplex_map _)⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id _ := GrpCat.hom_ext <| MonoidHom.ext fun f => Subtype.ext <| funext fun t =>
    congrArg f.1 (stdSimplex.map_id_apply t)
  map_comp θ η := GrpCat.hom_ext <| MonoidHom.ext fun f => Subtype.ext <| funext fun t =>
    congrArg f.1 (stdSimplex.map_comp_apply η.unop.toOrderHom θ.unop.toOrderHom t).symm

/-- A member of a family of homeomorphisms. -/
def member {j : SimplexCategoryᵒᵖ} (f : (pointHomeoGroup X).obj j)
    (t : stdSimplex ℝ (Fin (j.unop.len + 1))) : X.Homeo X where
  toHomeomorph := f.1 t
  isPL_toFun := f.2.1.isPL t
  isPL_invFun := f.2.2.isPL t

/-- **Families of homeomorphisms are constant** in dimension `0`. -/
theorem member_eq_member {j : SimplexCategoryᵒᵖ} (f : (pointHomeoGroup X).obj j)
    (t t' : stdSimplex ℝ (Fin (j.unop.len + 1))) : member f t = member f t' := by
  have := PLTopology.discreteTopology_zero X
  have : PreconnectedSpace (stdSimplex ℝ (Fin (j.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  refine PLHomeo.ext fun x => ?_
  let p (t : stdSimplex ℝ (Fin (j.unop.len + 1))) :
    (stdSimplex ℝ (Fin (j.unop.len + 1)) ×ˢ X.carrier : Set _) := ⟨(t.1, x.1), t.2, x.2⟩
  have h : Continuous fun t => f.1 t x :=
    (IsPL.continuous f.2.1).comp (show Continuous p by fun_prop)
  exact PreconnectedSpace.constant this h

/-- A homeomorphism carries the homeomorphisms of one manifold to those of the other one. -/
def conjugate (e : X.Homeo Z) : pointHomeoGroup X ⟶ pointHomeoGroup Z where
  app _ := GrpCat.ofHom
    { toFun f := ⟨fun t => e.toHomeomorph.symm.trans ((f.1 t).trans e.toHomeomorph),
        e.isPL.isPLFamily.comp (f.2.1.comp e.symm.isPL.isPLFamily),
        e.isPL.isPLFamily.comp (f.2.2.comp e.symm.isPL.isPLFamily)⟩
      map_one' := Subtype.ext <| funext fun _ => Homeomorph.ext fun x => e.apply_symm_apply x
      map_mul' f _ := Subtype.ext <| funext fun t => Homeomorph.ext fun _ =>
        congrArg (fun y => e (f.1 t y)) (e.symm_apply_apply _).symm }
  naturality _ _ _ := rfl

namespace PointRelations

variable {S : SystemOfFields 0} {K : Type w} [CommRing K] (U : PointRelations S K)

/-- The **action of homeomorphisms** on the blob complex: they carry the blobs, the fields and their
labels along.  A family of homeomorphisms acts as its first member. -/
def homeoAction (X : Manifold 0) (j : SimplexCategoryᵒᵖ) :
    (pointHomeoGroup X).obj j →* End (U.blobComplex X) where
  toFun f := U.push (member f (stdSimplex.vertex 0))
  map_one' := U.push_refl
  map_mul' f g := U.push_trans (member g (stdSimplex.vertex 0)) (member f (stdSimplex.vertex 0))

/-- The action is compatible with the simplicial operators. -/
def strictAction (X : Manifold 0) : StrictAction (pointHomeoGroup X ⋙ forget₂ GrpCat MonCat)
    (constantComplex (U.blobComplex X)) where
  act j := U.homeoAction X j
  act_map {i _} _ f := (Category.comp_id _).trans
    ((congrArg U.push (member_eq_member (j := i) f _ _)).trans (Category.id_comp _).symm)

theorem homeoAction_conjugate (e : X.Homeo Z) (j : SimplexCategoryᵒᵖ)
    (f : (pointHomeoGroup X).obj j) : (U.homeoAction X j f : U.blobComplex X ⟶ _) ≫ U.push e =
      U.push e ≫ (U.homeoAction Z j ((conjugate e).app j f) : U.blobComplex Z ⟶ _) := by
  refine (U.push_trans (member f (stdSimplex.vertex 0)) e).symm.trans
    ((congrArg U.push (PLHomeo.ext fun x => ?_)).trans
      (U.push_trans e (member ((conjugate e).app j f) (stdSimplex.vertex 0))))
  exact congrArg (fun y => e (f.1 (stdSimplex.vertex 0) y)) (e.symm_apply_apply x).symm

end PointRelations

end FurtherProofs.BlobAction

end
