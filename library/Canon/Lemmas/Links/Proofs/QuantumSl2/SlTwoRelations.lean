import Canon.Models.QuantumSl2.Bridge
import Mathlib.Data.Matrix.Basis

/-!
# The defining relations of `U_q(sl₂)` and of `U_q(g)` for one simple root

`UqSl2.Rel` lists the defining relations of `U_q(sl₂)` in the letters `E, F, K, K⁻¹`, over a field.
`QuantumGroup.UqAt.Rel` lists the relations of `U_q(g)` for a Cartan matrix `(a_ij)` and integers
`d_i`, over a commutative ring. With one simple root, Cartan matrix `(2)` and `d = 1` its relations
are those of `UqSl2.Rel`, letter by letter, apart from trivial relations `x = x`. So the two lists
of relations identify the same elements of the free algebra.

## Main definitions

* `Published.Links.SlTwoRelations.letterEquiv`: the bijection of the letters.
* `Published.Links.SlTwoRelations.freeEquiv`: the isomorphism of the free algebras.

## Main results

* `Published.Links.SlTwoRelations.rel_iff`: the relations of `UqSl2.Rel` are the relations of
  `QuantumGroup.UqAt.Rel` with different sides.
* `Published.Links.SlTwoRelations.mk_eq_mk_iff`: the two lists of relations identify the same
  elements of the free algebra.
-/

noncomputable section

open FreeAlgebra UqSl2.LibraryPresentation

namespace Published.Links.SlTwoRelations

universe u

variable {k : Type u} [Field k] {q : kˣ} {a b : FreeAlgebra k UqSl2.Gen}

/-- The bijection of the letters `E, F, K, K⁻¹` with the letters `E_i, F_i, K_i, K_i⁻¹` for the
single index `i`. -/
def letterEquiv : UqSl2.Gen ≃ QuantumGroup.Gen Unit where
  toFun := toGen
  invFun := ofGen
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

variable (k) in
/-- The isomorphism of the free algebras that renames the letters. -/
def freeEquiv : FreeAlgebra k UqSl2.Gen ≃ₐ[k] FreeAlgebra k (QuantumGroup.Gen Unit) :=
  AlgEquiv.ofAlgHom (FreeAlgebra.lift k fun g => ι k (letterEquiv g))
    (FreeAlgebra.lift k fun g => ι k (letterEquiv.symm g))
    (FreeAlgebra.hom_ext (funext fun g => by simp))
    (FreeAlgebra.hom_ext (funext fun g => by simp))

@[simp]
theorem freeEquiv_ι (g : UqSl2.Gen) : freeEquiv k (ι k g) = ι k (letterEquiv g) := by
  simp [freeEquiv]

@[simp]
theorem freeEquiv_symm_ι (g : QuantumGroup.Gen Unit) :
    (freeEquiv k).symm (ι k g) = ι k (letterEquiv.symm g) := by
  simp [freeEquiv]

/-- The two sides of a relation of `UqSl2.Rel` are different elements of the free algebra. -/
theorem ne_of_rel (h : UqSl2.Rel q a b) : a ≠ b := by
  intro hab
  have key (f : UqSl2.Gen → Matrix (Fin 2) (Fin 2) k) :=
    congrArg (fun M => M 0 0) (congrArg (FreeAlgebra.lift k f) hab)
  cases h with
  | K_Kinv => simpa using key 0
  | Kinv_K => simpa using key 0
  | K_E =>
    simpa using key fun g => match g with
      | .K => .single 0 1 1
      | .E => .single 1 0 1
      | _ => 0
  | K_F =>
    simpa using key fun g => match g with
      | .K => .single 0 1 1
      | .F => .single 1 0 1
      | _ => 0
  | E_F =>
    simpa using key fun g => match g with
      | .K => 1
      | _ => 0

/-- **The relations agree.** The relations of `UqSl2.Rel` are the relations of
`QuantumGroup.UqAt.Rel` for one simple root whose two sides differ. -/
theorem rel_iff : UqSl2.Rel q a b ↔
    QuantumGroup.UqAt.Rel (.of fun _ _ => 2) 1 q (freeEquiv k a) (freeEquiv k b) ∧ a ≠ b := by
  refine ⟨fun h => ⟨?_, ne_of_rel h⟩, fun ⟨h, hab⟩ => ?_⟩
  · let A : Matrix Unit Unit ℤ := .of fun _ _ => 2
    cases h with
    | K_Kinv =>
      simpa [letterEquiv, toGen] using QuantumGroup.UqAt.Rel.K_Kinv (A := A) (d := 1) (q := q) ()
    | Kinv_K =>
      simpa [letterEquiv, toGen] using QuantumGroup.UqAt.Rel.Kinv_K (A := A) (d := 1) (q := q) ()
    | K_E =>
      simpa [letterEquiv, toGen, A] using
        QuantumGroup.UqAt.Rel.K_E (A := A) (d := 1) (q := q) () ()
    | K_F =>
      simpa [letterEquiv, toGen, A] using
        QuantumGroup.UqAt.Rel.K_F (A := A) (d := 1) (q := q) () ()
    | E_F =>
      simpa [letterEquiv, toGen, A] using
        QuantumGroup.UqAt.Rel.E_F (A := A) (d := 1) (q := q) ()
  · generalize ha : freeEquiv k a = x at h
    generalize hb : freeEquiv k b = y at h
    obtain rfl := (freeEquiv k).symm_apply_eq.2 ha.symm
    obtain rfl := (freeEquiv k).symm_apply_eq.2 hb.symm
    cases h with
    | K_Kinv => simpa [letterEquiv, ofGen] using UqSl2.Rel.K_Kinv (q := q)
    | Kinv_K => simpa [letterEquiv, ofGen] using UqSl2.Rel.Kinv_K (q := q)
    | K_K => exact absurd rfl hab
    | K_E => simpa [letterEquiv, ofGen] using UqSl2.Rel.K_E (q := q)
    | K_F => simpa [letterEquiv, ofGen] using UqSl2.Rel.K_F (q := q)
    | E_F => simpa [letterEquiv, ofGen] using UqSl2.Rel.E_F (q := q)
    | E_F_ne i j h => exact absurd rfl h
    | serre_E i j h => exact absurd rfl h
    | serre_F i j h => exact absurd rfl h

/-- The isomorphism of the two algebras carries the class of an element of the free algebra to the
class of its renaming. -/
theorem equivUqsl2_mk (a : FreeAlgebra k UqSl2.Gen) :
    UqSl2.equivUqsl2 q (RingQuot.mkAlgHom k (UqSl2.Rel q) a) =
      RingQuot.mkAlgHom k (QuantumGroup.UqAt.Rel (.of fun _ _ => 2) 1 q) (freeEquiv k a) := by
  suffices h : (UqSl2.equivUqsl2 q).toAlgHom.comp (RingQuot.mkAlgHom k (UqSl2.Rel q)) =
      (RingQuot.mkAlgHom k _).comp (freeEquiv k).toAlgHom from DFunLike.congr_fun h a
  exact FreeAlgebra.hom_ext (funext fun g => by
    simp [lgen, QuantumGroup.UqAt.gen, letterEquiv])

/-- **The relations identify the same elements.** Two elements of the free algebra are equal modulo
the relations `UqSl2.Rel` exactly when their renamings are equal modulo the relations
`QuantumGroup.UqAt.Rel` for one simple root. -/
theorem mk_eq_mk_iff :
    RingQuot.mkAlgHom k (UqSl2.Rel q) a = RingQuot.mkAlgHom k (UqSl2.Rel q) b ↔
      RingQuot.mkAlgHom k (QuantumGroup.UqAt.Rel (.of fun _ _ => 2) 1 q) (freeEquiv k a) =
        RingQuot.mkAlgHom k (QuantumGroup.UqAt.Rel (.of fun _ _ => 2) 1 q) (freeEquiv k b) := by
  rw [← equivUqsl2_mk, ← equivUqsl2_mk, (UqSl2.equivUqsl2 q).injective.eq_iff]

end Published.Links.SlTwoRelations
