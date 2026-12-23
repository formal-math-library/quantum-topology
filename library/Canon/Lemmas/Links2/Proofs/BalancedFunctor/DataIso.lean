/-
Isomorphisms of balanced functors, with and without exactness.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataConj
import Canon.Published2.BalancedFunctor.Whisker

/-!
# Isomorphisms of balanced functors

The proof works with functors of two variables with a balancing of which no exactness is asked
(`TensorCat.BalancedData`), and it inverts, composes and postcomposes their isomorphisms by hand.
The library has the category of balanced functors, with the isomorphisms of that category.

A balanced functor has an underlying functor with a balancing. The isomorphisms of two balanced
functors are the isomorphisms of the underlying data, and the three operations agree.

## Main results

* `Published2.Links.BalancedFunctor.isoEquiv`: the isomorphisms on both sides are the same.
* `Published2.Links.BalancedFunctor.isoEquiv_symm`,
  `Published2.Links.BalancedFunctor.isoEquiv_trans`,
  `Published2.Links.BalancedFunctor.isoEquiv_whiskerRight`: so are inverses, composites and the
  isomorphisms followed by a functor.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Published2.Links.BalancedFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {L' : Type u} [Category.{v} L'] [Preadditive L'] [Linear k L']

/-- The functor of two variables and the balancing that underlie a balanced functor. -/
def toData (B : TensorCat.BalancedFunctor k C M N L) : TensorCat.BalancedData C M N L where
  functor := B.functor
  balancing := B.balancing
  balancing_naturality := B.balancing_naturality
  pentagon := B.pentagon
  triangle := B.triangle

/-- The isomorphisms of two balanced functors, in the category of balanced functors, are the
isomorphisms of the underlying functors of two variables with a balancing. -/
def isoEquiv (B B' : TensorCat.BalancedFunctor k C M N L) :
    (B ≅ B') ≃ (toData B).Iso (toData B') where
  toFun e :=
    { iso := fun m n => ((TensorCat.BalancedFunctor.functorIso e).app m).app n
      naturality_left := fun f n => by
        have h := congrArg (fun t => NatTrans.app t n) (e.hom.natTrans.naturality f)
        exact h
      naturality_right := fun m _ _ g => (e.hom.natTrans.app m).naturality g
      comm := e.hom.comm }
  invFun d := TensorCat.BalancedFunctor.isoMk
    (NatIso.ofComponents (fun m => NatIso.ofComponents (d.iso m) (d.naturality_right m))
      fun f => by
        ext n
        exact d.naturality_left f n) d.comm
  left_inv e := by
    apply Iso.ext
    apply TensorCat.BalancedFunctor.Hom.ext
    ext m n
    rfl
  right_inv d := by
    obtain ⟨iso, _, _, _⟩ := d
    congr 1

/-- The components of the isomorphism of the data are those of the isomorphism of the balanced
functors. -/
theorem isoEquiv_iso {B B' : TensorCat.BalancedFunctor k C M N L} (e : B ≅ B') (m : M) (n : N) :
    ((isoEquiv B B' e).iso m n).hom = (e.hom.natTrans.app m).app n :=
  rfl

/-- The inverse of the proof (`TensorCat.BalancedData.Iso.symm`) is the inverse isomorphism in the
category of balanced functors. -/
theorem isoEquiv_symm {B B' : TensorCat.BalancedFunctor k C M N L} (e : B ≅ B') :
    isoEquiv B' B e.symm = (isoEquiv B B' e).symm :=
  rfl

/-- The composite of the proof (`TensorCat.BalancedData.Iso.trans`) is the composite isomorphism in
the category of balanced functors. -/
theorem isoEquiv_trans {B B' B'' : TensorCat.BalancedFunctor k C M N L} (e : B ≅ B')
    (e' : B' ≅ B'') :
    isoEquiv B B'' (e ≪≫ e') = (isoEquiv B B' e).trans (isoEquiv B' B'' e') :=
  rfl

/-- The isomorphism followed by a functor of the proof (`TensorCat.BalancedData.Iso.postcomp`) is
the image under whiskering with that functor (`Published2.BalancedFunctor.whiskerRight`). -/
theorem isoEquiv_whiskerRight {B B' : TensorCat.BalancedFunctor k C M N L} (e : B ≅ B')
    (G : L ⥤ L') (hG : TensorCat.IsRightExactLinear k G) :
    isoEquiv _ _ ((Published2.BalancedFunctor.whiskerRight G hG).mapIso e) =
      (isoEquiv B B' e).postcomp G :=
  rfl

end Published2.Links.BalancedFunctor
