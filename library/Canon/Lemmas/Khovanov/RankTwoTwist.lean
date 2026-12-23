/-
The commutative Frobenius algebras that are free of rank two.
-/
import Canon.Khovanov.RankTwoFrobenius
import Canon.Lemmas.Checks.FrobeniusTwist
import Canon.Lemmas.Frobenius.RankTwoUniversal

/-!
# Frobenius algebras of rank two

Khovanov shows that every Frobenius system of rank two comes from one universal system by a change
of the ground ring and a twist.  Here is this theorem over a fixed ring.

## Main results

* `KhovanovB.nonempty_basis_iff_exists_twist_iso`: the commutative Frobenius algebras that are free
  of rank two are the twists of the algebras `KhovanovB.rankTwoFrobenius h t`.

## See more

* M. Khovanov, *Link homology and Frobenius extensions*
-/

universe u

namespace KhovanovB

variable {R : Type u} [CommRing R]

/-- **The Frobenius algebras of rank two.**  A commutative Frobenius algebra is free of rank two if
and only if it is isomorphic to a twist of the algebra `R[X]/(X² - hX - t)` with the counit and the
comultiplication of `KhovanovB.rankTwoFrobenius h t`, for some `h` and `t`. -/
theorem nonempty_basis_iff_exists_twist_iso (F : CommFrobAlgCat.{u, u} R) :
    Nonempty (Module.Basis (Fin 2) R F.carrier) ↔
      ∃ (h t : R) (y : (rankTwoFrobenius h t).carrierˣ),
        Nonempty ((rankTwoFrobenius h t).twist y ≅ F) := by
  constructor
  · rintro ⟨b⟩
    obtain ⟨h, t, ⟨e⟩⟩ := RankTwoFrobenius.exists_algEquiv_quadraticAlgebra b
    obtain ⟨y, ⟨i, -⟩, -⟩ := Checks.FrobeniusTwist.existsUnique_twist_iso (rankTwoFrobenius h t) F e
    exact ⟨h, t, y, ⟨i⟩⟩
  · rintro ⟨h, t, y, ⟨i⟩⟩
    let f : ((rankTwoFrobenius h t).twist y).carrier →ₐc[R] F.carrier := i.hom
    let g : F.carrier →ₐc[R] ((rankTwoFrobenius h t).twist y).carrier := i.inv
    have hgf : ∀ a, g (f a) = a := fun a =>
      DFunLike.congr_fun (F := _ →ₐc[R] ((rankTwoFrobenius h t).twist y).carrier) i.hom_inv_id a
    have hfg : ∀ a, f (g a) = a := fun a =>
      DFunLike.congr_fun (F := _ →ₐc[R] F.carrier) i.inv_hom_id a
    exact ⟨(QuadraticAlgebra.basis t h).map
      { (f : ((rankTwoFrobenius h t).twist y).carrier →ₗ[R] F.carrier) with
        invFun := g
        left_inv := hgf
        right_inv := hfg }⟩

end KhovanovB
