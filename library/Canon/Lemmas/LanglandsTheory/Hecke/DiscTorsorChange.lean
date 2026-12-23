import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap
import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.AffineGroup.Torsor.Modification

/-!
# An affine torsor on a disc over all parameters

Let `x` be an `R`-point of `X^I` and `T` an affine torsor on the disc of `x`, not assumed to come
from the curve.  Over each algebra under `R` its base changes to the disc and to the punctured disc
are affine torsors with a map between them, and changes of parameters act on them functorially.

## Main definitions

* `LanglandsTheory.Hecke.diskTorsor`, `LanglandsTheory.Hecke.diskPunctured`: the base changes, with
  the map `LanglandsTheory.Hecke.diskRestrict`.
* `LanglandsTheory.Hecke.diskChange`, `LanglandsTheory.Hecke.diskPuncturedChange`: changes of
  parameters.

## Main results

* `LanglandsTheory.Hecke.diskPuncturedChange_id`, `LanglandsTheory.Hecke.diskPuncturedChange_comp`
* `LanglandsTheory.Hecke.diskPuncturedChange_comm`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra ClassicalLanglands

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {C : Type u} [CommRing C] [Algebra k C]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}

/-- The map from the functions on the disc over the parameters. -/
abbrev toDisc (f : R →ₐ[k] A) : discRing x →ₐ[k] discRing (paramTuple x f) :=
  discHom (y := paramTuple x f) fun _ => rfl

variable (T : AffineTorsor k H (discRing x)) (f : R →ₐ[k] A)

/-- The torsor on the disc over an algebra under the parameters. -/
def diskTorsor : AffineTorsor k H (discRing (paramTuple x f)) :=
  T.baseChange (toDisc f)

/-- The map to the torsor on the disc over an algebra under the parameters. -/
def toDiskTorsor : AffineTorsor.Hom (toDisc f) T (diskTorsor T f) :=
  T.baseChangeHom (toDisc f)

/-- The torsor on the punctured disc over an algebra under the parameters. -/
def diskPunctured : AffineTorsor k H (puncturedRing (paramTuple x f)) :=
  (diskTorsor T f).baseChange
    (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))

/-- The functions on the torsor on the punctured disc over those on the disc. -/
instance diskPuncturedAlgebra :
    Algebra (discRing (paramTuple x f)) (diskPunctured T f).A :=
  ((algebraMap (puncturedRing (paramTuple x f)) (diskPunctured T f).A).comp
    (algebraMap (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))).toAlgebra

instance : IsScalarTower (discRing (paramTuple x f)) (puncturedRing (paramTuple x f))
    (diskPunctured T f).A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The map from the torsor on the disc to that on the punctured disc. -/
def diskRestrict : AffineTorsor.Hom
    (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))
    (diskTorsor T f) (diskPunctured T f) :=
  (diskTorsor T f).baseChangeHom _

variable {f} {g : A →ₐ[k] B} {f' : R →ₐ[k] B} (hg : g.comp f = f')

theorem toDisc_comp : (discHom (paramTuple_comp (x := x) hg)).comp (toDisc f) = toDisc f' :=
  discHom_comp _ _ _ hg

theorem existsUnique_diskChange : ∃! φ :
    AffineTorsor.Hom (discHom (paramTuple_comp hg)) (diskTorsor T f) (diskTorsor T f'),
      φ.toAlgHom.comp (toDiskTorsor T f).toAlgHom = (toDiskTorsor T f').toAlgHom :=
  (toDiskTorsor T f).existsUnique_extend (χ' := toDisc f')
    (fun b => (DFunLike.congr_fun (toDisc_comp hg) b).symm) (toDiskTorsor T f')

/-- The change of parameters of the torsors on the discs. -/
def diskChange :
    AffineTorsor.Hom (discHom (paramTuple_comp hg)) (diskTorsor T f) (diskTorsor T f') :=
  (existsUnique_diskChange T hg).choose

theorem diskChange_toDiskTorsor :
    (diskChange T hg).toAlgHom.comp (toDiskTorsor T f).toAlgHom = (toDiskTorsor T f').toAlgHom :=
  (existsUnique_diskChange T hg).choose_spec.1

/-- The map from the disc to the punctured disc over new parameters. -/
abbrev discToNewPunctured : discRing (paramTuple x f) →ₐ[k] puncturedRing (paramTuple x f') :=
  (IsScalarTower.toAlgHom k (discRing (paramTuple x f')) (puncturedRing (paramTuple x f'))).comp
    (discHom (paramTuple_comp hg))

theorem existsUnique_diskPuncturedChange : ∃! φ :
    AffineTorsor.Hom (puncturedHom (paramTuple_comp hg)) (diskPunctured T f) (diskPunctured T f'),
      φ.toAlgHom.comp (diskRestrict T f).toAlgHom =
        ((diskRestrict T f').comp (diskChange T hg) (χ := discToNewPunctured hg)
          fun _ => rfl).toAlgHom :=
  (diskRestrict T f).existsUnique_extend
    (fun b => (puncturedHom_algebraMap (paramTuple_comp hg) b).symm) _

/-- The change of parameters of the torsors on the punctured discs. -/
def diskPuncturedChange :
    AffineTorsor.Hom (puncturedHom (paramTuple_comp hg)) (diskPunctured T f) (diskPunctured T f') :=
  (existsUnique_diskPuncturedChange T hg).choose

/-- The changes of parameters commute with restriction to the punctured discs. -/
theorem diskPuncturedChange_comm (a : (diskTorsor T f).A) :
    (diskRestrict T f').toAlgHom ((diskChange T hg).toAlgHom a) =
      (diskPuncturedChange T hg).toAlgHom ((diskRestrict T f).toAlgHom a) :=
  (DFunLike.congr_fun (existsUnique_diskPuncturedChange T hg).choose_spec.1 a).symm

theorem diskChange_apply (a : T.A) :
    (diskChange T hg).toAlgHom ((toDiskTorsor T f).toAlgHom a) =
      (toDiskTorsor T f').toAlgHom a :=
  DFunLike.congr_fun (diskChange_toDiskTorsor T hg) a

/-- Along the identity of the parameters the change on the punctured discs is the identity. -/
theorem diskPuncturedChange_id {g : A →ₐ[k] A} (hid : g = AlgHom.id k A) (hg : g.comp f = f)
    (a : (diskPunctured T f).A) : (diskPuncturedChange T hg).toAlgHom a = a := by
  subst hid
  let E : AffineTorsor.Hom (discHom (paramTuple_comp (x := x) hg)) (diskTorsor T f) (diskTorsor T f) :=
    { toAlgHom := AlgHom.id k _
      isEquivariant := (AffineTorsor.Hom.id _).isEquivariant
      map_algebraMap := fun b => by rw [discHom_id]; rfl }
  have h : diskChange T hg = E := (toDiskTorsor T f).extend_unique
    ((diskChange_toDiskTorsor T hg).trans (AlgHom.id_comp _).symm)
  let E' : AffineTorsor.Hom (puncturedHom (paramTuple_comp (x := x) hg)) (diskPunctured T f)
      (diskPunctured T f) :=
    { toAlgHom := AlgHom.id k _
      isEquivariant := (AffineTorsor.Hom.id _).isEquivariant
      map_algebraMap := fun b => by rw [puncturedHom_id]; rfl }
  have h' : diskPuncturedChange T hg = E' := (diskRestrict T f).extend_unique
    (AlgHom.ext fun b => (diskPuncturedChange_comm T hg b).symm.trans (by rw [h]; rfl))
  rw [h']
  rfl

variable {g' : B →ₐ[k] C} {f'' : R →ₐ[k] C} (hg' : g'.comp f' = f'') {g'' : A →ₐ[k] C}
  (h : g''.comp f = f'')

/-- The changes of parameters on the discs compose. -/
theorem diskChange_comp (hgg : g'.comp g = g'') (a : (diskTorsor T f).A) :
    (diskChange T hg').toAlgHom ((diskChange T hg).toAlgHom a) = (diskChange T h).toAlgHom a := by
  have e : (diskChange T hg').comp (diskChange T hg) (χ := discHom (paramTuple_comp h))
      (fun b => (DFunLike.congr_fun (discHom_comp (paramTuple_comp hg) (paramTuple_comp hg')
        (paramTuple_comp h) hgg) b).symm) = diskChange T h :=
    (toDiskTorsor T f).extend_unique (AlgHom.ext fun b => by
      exact (congrArg (diskChange T hg').toAlgHom (diskChange_apply T hg b)).trans
        ((diskChange_apply T hg' b).trans (diskChange_apply T h b).symm))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) a

/-- The changes of parameters on the punctured discs compose. -/
theorem diskPuncturedChange_comp (hgg : g'.comp g = g'') (a : (diskPunctured T f).A) :
    (diskPuncturedChange T hg').toAlgHom ((diskPuncturedChange T hg).toAlgHom a) =
      (diskPuncturedChange T h).toAlgHom a := by
  have e : (diskPuncturedChange T hg').comp (diskPuncturedChange T hg)
      (χ := puncturedHom (paramTuple_comp h))
      (fun b => (DFunLike.congr_fun (puncturedHom_comp (paramTuple_comp hg) (paramTuple_comp hg')
        (paramTuple_comp h) hgg) b).symm) = diskPuncturedChange T h :=
    (diskRestrict T f).extend_unique (AlgHom.ext fun b => by
      exact (congrArg (diskPuncturedChange T hg').toAlgHom
          (diskPuncturedChange_comm T hg b).symm).trans
        ((diskPuncturedChange_comm T hg' _).symm.trans
          ((congrArg (diskRestrict T f'').toAlgHom (diskChange_comp T hg hg' h hgg b)).trans
            (diskPuncturedChange_comm T h b))))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) a

end LanglandsTheory.Hecke
