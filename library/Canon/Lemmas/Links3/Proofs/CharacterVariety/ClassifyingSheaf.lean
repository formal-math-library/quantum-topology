/-
Sheaves on the character stack of the trivial group and representations.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.AssociatedSheaf
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterStack.Basic
import Canon.Published3.CharacterStack.ClassifyingSheaf

/-!
# Sheaves on the character stack of the trivial group

For the trivial group the character stack of an affine group scheme `G = Spec H` is the classifying
stack of `G`. The proofs attach to a quasi-coherent sheaf on it the representation on its fibre, and
identify the sheaf of this representation with the given one. The official fibre representation
is a comodule over `H`.

## Main results

* `Published3.Links.ClassifyingSheaf.toRep_eq`: the representation on the fibre is the official one.
* `Published3.Links.ClassifyingSheaf.repSheafToRepIso_eq`: the identification of the sheaf of this
  representation with the given sheaf is the one of the official equivalence.
-/

open CategoryTheory AffineGroup
open Canon (AlgebraicRep CharacterStackPoint CharacterStackQCoh)
open scoped TensorProduct

universe u

noncomputable section

namespace Published3.Links.ClassifyingSheaf

open AssociatedSheaf TrivialPoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- Representations on a module are equal if all group elements act in the same way. -/
theorem mk_eq {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : ModuleCat.{u} k}
    {a b : ∀ R, G.obj R →* (R ⊗[k] V ≃ₗ[R] R ⊗[k] V)} (h : ∀ R g x, a R g x = b R g x) (ha hb) :
    AlgebraicRep.mk V a ha = AlgebraicRep.mk V b hb := by
  obtain rfl : a = b := funext fun R => MonoidHom.ext fun g => LinearEquiv.ext (h R g)
  rfl

variable (F : (representationPrestack (points k H) PUnit.{u + 1}).QCoh)

/-- The identifications of the module at a trivial representation with the extension of the fibre
are the same. -/
theorem fibreEquiv_eq (R : CommAlgCat.{u} k) (x : R ⊗[k] At F (triv k H PUnit k)) :
    CharacterStackPoint.fibreEquiv ((toStack (points k H) PUnit).obj F) R x = frame R F x := by
  induction x with
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul r m =>
    exact (CharacterStackPoint.fromFibre_tmul ((toStack (points k H) PUnit).obj F) R r m).trans
      (frame_tmul F r m).symm

/-- The actions of the group elements on the extensions of the fibre are the same. -/
theorem fibreAction_eq (R : CommAlgCat.{u} k) (g : Points k H R)
    (x : R ⊗[k] At F (triv k H PUnit k)) :
    CharacterStackPoint.fibreAction ((toStack (points k H) PUnit).obj F) R g x =
      (ComodulePoints.translate (coact F) g).liftBaseChange R x := by
  apply (frame R F).injective
  have h1 := CharacterStackPoint.fibreEquiv_fibreAction ((toStack (points k H) PUnit).obj F) R g x
  have h2 := res_arrow_frame F (AlgHom.id k R) g x
  rw [AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply] at h2
  refine (fibreEquiv_eq F R _).symm.trans (h1.trans (Eq.trans ?_ h2))
  exact congrArg (res F (arrow PUnit (AlgHom.id k R) g)) (fibreEquiv_eq F R x)

/-- **The representation on the fibre** is the official one. -/
theorem toRep_eq : CharacterStackPoint.toRep ((toStack (points k H) PUnit).obj F) =
    (repEquivalence k H).functor.obj ((fibreRepresentation PUnit).obj F) :=
  mk_eq (fibreAction_eq F) _ _

/-- The module at a point is identified with the extension of the fibre by the trivial
representation over the same algebra. -/
theorem res_frame_eq {p : RepresentationPoint (points k H) PUnit.{u + 1}}
    (φ : triv k H PUnit p.ring ⟶ p) (hφ : RepresentationPoint.Hom.map φ = 𝟙 p.ring)
    (h : RepresentationPoint.Hom.elt φ = 1)
    (x : p.ring ⊗[k] At F (triv k H PUnit k)) :
    res F φ (frame p.ring F x) =
      frameAt F (base p) x := by
  have key : arrow PUnit (Algebra.ofId k p.ring) 1 ≫ φ = base p := by
    refine RepresentationPoint.Hom.ext (CommAlgCat.hom_ext ?_) ?_
    · exact (Subsingleton.elim _ _ : (_ : k →ₐ[k] p.ring) = _)
    · change RepresentationPoint.Hom.elt φ * _ = 1
      rw [h, one_mul]
      exact map_one _
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r m =>
    rw [frame_tmul, frameAt_tmul, ← key, ← res_res]
    refine (res_smul F φ r _).trans ?_
    rw [hφ]
    rfl

/-- The identification of the sheaf of the fibre with the given sheaf is the official one. -/
theorem repSheafToRepIso_apply (p : CharacterStackPoint (points k H) PUnit.{u + 1})
    (x : p.ring ⊗[k] At F (triv k H PUnit k)) :
    (CharacterStackPoint.repSheafToRepIso ((toStack (points k H) PUnit).obj F)).hom.hom.app
        (.op (.op p)) x =
      ((classifyingSheafEquivalence PUnit).unitIso.inv.app F).1
        (RepresentationPrestack.pointEquiv p) x :=
  (congrArg (res F (RepresentationPrestack.homEquiv _ p (CharacterStackPoint.toPoint p)))
    (fibreEquiv_eq F p.ring x)).trans
      (res_frame_eq F (p := RepresentationPrestack.pointEquiv p) _ rfl rfl x)

/-- The map of sheaves between two equal representations on a module is the identity. -/
theorem repSheaf_eqToHom_app {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : ModuleCat.{u} k}
    {a b : ∀ R, G.obj R →* (R ⊗[k] V ≃ₗ[R] R ⊗[k] V)} {ha hb}
    (h : AlgebraicRep.mk V a ha = AlgebraicRep.mk V b hb)
    (p : CharacterStackPoint G PUnit.{u + 1}) (x : p.ring ⊗[k] V) :
    ((CharacterStackPoint.repSheaf PUnit).map (eqToHom h)).hom.app (.op (.op p)) x = x := by
  cases h
  exact LinearMap.congr_fun LinearMap.baseChange_id x

/-- **The identification of the sheaf of the representation on the fibre with the given sheaf** is
the one of the official equivalence. -/
theorem repSheafToRepIso_eq :
    CharacterStackPoint.repSheafToRepIso ((toStack (points k H) PUnit).obj F) =
      (CharacterStackPoint.repSheaf PUnit).mapIso (eqToIso (toRep_eq F)) ≪≫
        (toStack (points k H) PUnit).mapIso
          ((classifyingSheafEquivalence PUnit).unitIso.app F).symm := by
  refine Iso.ext (CharacterStackPoint.qcoh_hom_ext fun X =>
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  refine (repSheafToRepIso_apply F X.unop.unop x).trans ?_
  have h := repSheaf_eqToHom_app (toRep_eq F) X.unop.unop x
  exact congrArg (((classifyingSheafEquivalence PUnit).unitIso.inv.app F).1
    (RepresentationPrestack.pointEquiv X.unop.unop)) h.symm

end Published3.Links.ClassifyingSheaf

end
