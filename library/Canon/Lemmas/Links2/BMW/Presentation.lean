import Canon.Published2.BMWPresentation

/-!
# The presented Birman–Murakami–Wenzl algebras

Expressions that a defining relation relates are equal in the algebra, and homomorphisms are
determined by their values at the generating symbols.
-/

namespace Published2.BMWPresentation

variable {R A : Type*} [CommRing R] {P : Parameters R} {n : ℕ}

/-- Expressions that a defining relation relates stand for the same element. -/
theorem BMWAlgebra.mk_eq_mk {x y : FreeAlgebra R (Generator n)} (h : Rel P n x y) :
    mk P n x = mk P n y :=
  RingQuot.mkAlgHom_rel R h

variable [Semiring A] [Algebra R A]

/-- Homomorphisms with the same values at the generating symbols are equal. -/
theorem BMWAlgebra.algHom_ext {f g : BMWAlgebra P n →ₐ[R] A}
    (h : ∀ x, f (mk P n (FreeAlgebra.ι R x)) = g (mk P n (FreeAlgebra.ι R x))) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext h))

/-- The homomorphism given by values of the generating symbols has these values. -/
theorem lift_mk_ι (f : {f : Generator n → A //
      ∀ x y, Rel P n x y → FreeAlgebra.lift R f x = FreeAlgebra.lift R f y}) (x : Generator n) :
    lift P n f (BMWAlgebra.mk P n (FreeAlgebra.ι R x)) = f.1 x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end Published2.BMWPresentation
