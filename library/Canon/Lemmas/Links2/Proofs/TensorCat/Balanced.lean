import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.TensorCat.CBalancedFunctor

/-!
# Balanced functors on a product and in curried form

A balanced functor out of a right module category `M` and a left module category `N` is given as a
functor `M ⥤ N ⥤ L` with balancing isomorphisms (`Canon.BalancedFunctor`) or as a functor
`M × N ⥤ L` with one natural isomorphism (`TensorCat.CBalancedFunctor`).  Currying is a bijection
between the two.

## Main results

* `Published2.Links.TensorCat.balancedFunctorEquiv`: the bijection.
* `Published2.Links.TensorCat.balancedFunctorEquiv_functor`,
  `Published2.Links.TensorCat.balancedFunctorEquiv_balancing`: it keeps the functor of two
  variables and the balancing isomorphisms.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction Prod

namespace Published2.Links.TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Two balanced functors on a product category are equal if their functors are equal and their
balancing isomorphisms are. -/
theorem cBalancedFunctor_ext {A B : CBalancedFunctor k C M N L} (h : A.functor = B.functor)
    (hb : ∀ m c n, A.balancing.hom.app ((m, c), n) = eqToHom (by rw [h]) ≫
      B.balancing.hom.app ((m, c), n) ≫ eqToHom (by rw [h])) : A = B := by
  obtain ⟨F, hF, a, hp, ht⟩ := A
  obtain ⟨G, hG, b, hp', ht'⟩ := B
  obtain rfl : F = G := h
  obtain rfl : a = b := Iso.ext (NatTrans.ext (funext fun x => by simpa using hb x.1.1 x.1.2 x.2))
  rfl

/-- Two balanced functors in curried form are equal if their functors are equal and their balancing
isomorphisms are. -/
theorem balancedFunctor_ext {A B : Canon.BalancedFunctor k C M N L} (h : A.toFunctor = B.toFunctor)
    (hb : ∀ m c n, (A.balance m c n).hom = eqToHom (by rw [h]) ≫
      (B.balance m c n).hom ≫ eqToHom (by rw [h])) : A = B := by
  obtain ⟨F, _, _, a⟩ := A
  obtain ⟨G, _, _, b⟩ := B
  obtain rfl : F = G := h
  obtain rfl : a = b := funext fun m => funext fun c => funext fun n =>
    Iso.ext (by simpa using hb m c n)
  rfl

/-- The balanced functor on the product category of a balanced functor in curried form. -/
def uncurryBalanced (B : Canon.BalancedFunctor k C M N L) : CBalancedFunctor k C M N L where
  functor := Functor.uncurry.obj B.toFunctor
  isRightExactBilinear := by
    rw [Functor.curry_obj_uncurry_obj]
    exact (BalancedFunctor.ofOther B).isRightExactBilinear
  balancing := NatIso.ofComponents (fun x => B.balance x.1.1 x.1.2 x.2) fun f =>
    (Category.assoc _ _ _).trans
      ((BalancedFunctor.ofOther B).balancing_naturality f.1.1 f.1.2 f.2)
  pentagon m c c' n := by simpa using (B.pentagon m c c' n).symm
  triangle m n := by simpa using B.triangle m n

/-- The balanced functor in curried form of a balanced functor on the product category. -/
def curryBalanced (B : CBalancedFunctor k C M N L) : Canon.BalancedFunctor k C M N L where
  toFunctor := Functor.curry.obj B.functor
  rightExactLinear_left m := isRightExactLinear_iff_other.1 (B.isRightExactBilinear.1 m)
  rightExactLinear_right n := isRightExactLinear_iff_other.1 (B.isRightExactBilinear.2 n)
  balance m c n := B.balancing.app ((m, c), n)
  balance_naturality_left {m m'} f c n := by
    simpa using B.balancing.hom.naturality (X := ((m, c), n)) (Y := ((m', c), n))
      ((f ×ₘ 𝟙 c) ×ₘ 𝟙 n)
  balance_naturality_middle m c c' g n := by
    simpa using B.balancing.hom.naturality (X := ((m, c), n)) (Y := ((m, c'), n))
      ((𝟙 m ×ₘ g) ×ₘ 𝟙 n)
  balance_naturality_right m c n n' h := by
    simpa using B.balancing.hom.naturality (X := ((m, c), n)) (Y := ((m, c), n'))
      ((𝟙 m ×ₘ 𝟙 c) ×ₘ h)
  pentagon m c c' n := (B.pentagon m c c' n).symm
  triangle m n := B.triangle m n

/-- Balanced functors in curried form are the same as balanced functors on the product category. -/
def balancedFunctorEquiv : Canon.BalancedFunctor k C M N L ≃ CBalancedFunctor k C M N L where
  toFun := uncurryBalanced
  invFun := curryBalanced
  left_inv B := balancedFunctor_ext (Functor.curry_obj_uncurry_obj B.toFunctor) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  right_inv B := cBalancedFunctor_ext (Functor.uncurry_obj_curry_obj B.functor) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The two forms of a balanced functor have the same functor of two variables. -/
theorem balancedFunctorEquiv_functor (B : Canon.BalancedFunctor k C M N L) :
    Functor.curry.obj (balancedFunctorEquiv B).functor = B.toFunctor :=
  Functor.curry_obj_uncurry_obj B.toFunctor

/-- The two forms of a balanced functor have the same balancing isomorphisms. -/
theorem balancedFunctorEquiv_balancing (B : Canon.BalancedFunctor k C M N L) (m : M) (c : C)
    (n : N) : (balancedFunctorEquiv B).balancing.app ((m, c), n) = B.balance m c n :=
  rfl

end Published2.Links.TensorCat
