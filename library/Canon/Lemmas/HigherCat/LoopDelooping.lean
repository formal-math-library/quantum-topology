import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.DeloopingMonoidal
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Lemmas.HigherCat.LoopingCell

/-!
# The looping of the delooping

For a functor `B` from Segal's category `Γ` to (n+1)-uple simplicial spaces, sending a point of
the looping of `B⟨m⟩` at the base object to the arrow under it is a map of functors out of `Γ`,
from the looping of `B` to the functor `⟨m⟩ ↦ (B⟨m⟩)_{1, •}` of arrows. For the delooping `B A`
of a functor `A` out of `Γ` the arrows of `(B A)⟨m⟩` are `A(⟨1⟩ ∧ ⟨m⟩)`, which is `A⟨m⟩`. So
the looping of the delooping maps to `A`, as functors out of `Γ`; when `A` is a symmetric
monoidal n-fold Segal space whose levels are Kan complexes this map is a weak homotopy
equivalence in every level of every value, because the levels `(0, •)` of the values of the
delooping are weakly contractible.

## Main definitions and results

* `HigherCat.loopGammaArrow B e`: the arrows under the points of the looping of `B`.
* `HigherCat.deloopingArrowsIso A`: the arrows of the values of the delooping of `A`.
* `HigherCat.loopDeloopingHom A e`: the comparison map from the looping of the delooping of
  `A` to `A`.
* `HigherCat.IsSymmetricMonoidal.isWeakEquivalence_loopDeloopingHom_app_app`: the comparison
  map is a levelwise weak homotopy equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The first projection of levelwise homotopy fibre products is natural in the cospan. -/
theorem hoPullbackFunctor.map_fst {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'} (a : F ⟶ F') (b : G ⟶ G')
    (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.fst f' g' =
      hoPullbackFunctor.fst f g ≫ a := by
  ext j : 2
  exact hoPullback.map_fst (a.app j) (b.app j) (c.app j)
    (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app])

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The projection from a space of arrows of `X` to the n-uple simplicial space `X_{1, •}` of
all arrows of `X`, which forgets the paths of the homotopy fibres, is natural in `X`. -/
theorem NUpleSimplicialSpace.homSpaceMapOfEq_comp_fst {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') :
    homSpaceMapOfEq f hx hy ≫
        (hoPullbackFunctor.fst _ _ : Y.homSpace x' y' ⟶ Y.curry.obj (op ⦋1⦌)) =
      (hoPullbackFunctor.fst _ _ : X.homSpace x y ⟶ X.curry.obj (op ⦋1⦌)) ≫
        (curryMap f).app (op ⦋1⦌) :=
  hoPullbackFunctor.map_fst _ _ _ _ _

/-- The arrows under the points of the looping of a functor `B` from Segal's category `Γ` to
(n+1)-uple simplicial spaces, at an object `e` of `B⟨0⟩`, as a map of functors out of `Γ`: its
component at `⟨m⟩` is the projection from the space of arrows of `B⟨m⟩` from the base object to
itself to the n-uple simplicial space `(B⟨m⟩)_{1, •}` of all arrows of `B⟨m⟩`, which forgets the
paths of the homotopy fibres. -/
noncomputable def loopGammaArrow (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (e : (B.obj (0 : ℕ)).Obj) :
    loopGamma 1 B e ⟶ B ⋙ splitFirst n ⋙ (evaluation _ _).obj (op ⦋1⦌) where
  app m := (hoPullbackFunctor.fst _ _ :
    (B.obj m).homSpace (gammaBase B e m) (gammaBase B e m) ⟶ (B.obj m).curry.obj (op ⦋1⦌))
  naturality _ _ f :=
    homSpaceMapOfEq_comp_fst (B.map f) (objMap_map_gammaBase B e f) (objMap_map_gammaBase B e f)

/-- If the levels of the value `B⟨m⟩` are Kan complexes and its level `(0, K)` is weakly
contractible, then the map sending a point of the level `K` of the looping of `B⟨m⟩` to the
arrow under it is a weak homotopy equivalence. -/
theorem isWeakEquivalence_loopGammaArrow_app_app
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : (B.obj (0 : ℕ)).Obj)
    (m : SegalGamma) (kB : ∀ M, SSet.KanComplex ((B.obj m).obj M))
    (K : Fin n → SimplexCategory)
    (h : IsWeakEquivalence (toUnit ((B.obj m).obj (op ((consFunctor n).obj (⦋0⦌, K)))))) :
    IsWeakEquivalence (((loopGammaArrow B e).app m).app (op K)) :=
  isWeakEquivalence_homSpace_fst kB _ _ K h

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The arrows of the values of the delooping of `A` are the values of `A` on the smash products
with `⟨1⟩` on the left: the n-uple simplicial space `((B A)⟨m⟩)_{1, •}` is `A(⟨1⟩ ∧ ⟨m⟩)`,
naturally in `⟨m⟩`. -/
def deloopingArrowsIso :
    delooping A ⋙ splitFirst n ⋙ (evaluation _ _).obj (op ⦋1⦌) ≅
      SegalGamma.smashRight.flip.obj (1 : ℕ) ⋙ A :=
  NatIso.ofComponents
    (fun m => (joinFirstCurryObjIso
      (SegalGamma.ofSimplex ⋙ SegalGamma.smashRight.obj m ⋙ A) ⦋1⦌).symm)
    (by
      intro m m' g
      ext K : 2
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      rfl)

variable {A}

/-- In each value of the delooping of a symmetric monoidal n-fold Segal space, every level whose
first index is `0` is weakly contractible. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_toUnit_delooping_obj_obj
    (hA : IsSymmetricMonoidal A) (m : SegalGamma) (L : Fin (n + 1) → SimplexCategory)
    (hL : L 0 = ⦋0⦌) :
    IsWeakEquivalence (toUnit (((HigherCat.delooping A).obj m).obj (op L))) := by
  have h : ∀ j : ℕ, j = 0 → IsWeakEquivalence
      (toUnit ((A.obj (j : SegalGamma)).obj (op fun i : Fin n => L i.succ))) := by
    rintro j rfl
    exact hA.isWeakEquivalence_toUnit_obj_zero _
  refine h ((L 0).len * (show ℕ from m)) ?_
  rw [hL]
  exact Nat.zero_mul _

variable (A)

/-- The comparison of the looping of the delooping with `A`, as a map of functors out of `Γ`:
a point of the looping of `(B A)⟨m⟩` at the base object is sent to the arrow under it, a point
of `A(⟨1⟩ ∧ ⟨m⟩)`, and then to `A⟨m⟩` along the identification of `⟨1⟩ ∧ ⟨m⟩` with `⟨m⟩`. -/
noncomputable def loopDeloopingHom (e : ((delooping A).obj (0 : ℕ)).Obj) :
    loopGamma 1 (delooping A) e ⟶ A :=
  loopGammaArrow (delooping A) e ≫ (deloopingArrowsIso A).hom ≫
    Functor.whiskerRight SegalGamma.oneSmashRightIso.hom A ≫ A.leftUnitor.hom

variable {A}

/-- The looping of the delooping is `A`: for a symmetric monoidal n-fold Segal space `A` whose
levels are Kan complexes, the comparison map from the looping of the delooping of `A`, at any
object of its value at `⟨0⟩`, to `A` is a weak homotopy equivalence in every level of every
value. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_loopDeloopingHom_app_app
    (hA : IsSymmetricMonoidal A) (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (e : ((HigherCat.delooping A).obj (0 : ℕ)).Obj) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopDeloopingHom A e).app m).app K) := by
  have h₁ : IsWeakEquivalence (((loopGammaArrow (HigherCat.delooping A) e).app m).app K) :=
    isWeakEquivalence_loopGammaArrow_app_app (HigherCat.delooping A) e m
      (kanComplex_delooping_obj_obj kA m) K.unop
      (hA.isWeakEquivalence_toUnit_delooping_obj_obj m _ rfl)
  have h₂ : IsWeakEquivalence (((deloopingArrowsIso A).hom.app m).app K) :=
    isWeakEquivalence_of_isIso _
  have h₃ : IsWeakEquivalence
      (((Functor.whiskerRight SegalGamma.oneSmashRightIso.hom A).app m).app K) :=
    isWeakEquivalence_of_isIso _
  have h₄ : IsWeakEquivalence ((A.leftUnitor.hom.app m).app K) := isWeakEquivalence_of_isIso _
  exact h₁.comp (h₂.comp (h₃.comp h₄))

end HigherCat
