import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionFalse

/-!
# The functor of conjunction with false

The functor underlying conjunction with false, as an endomorphism of the algebra of truth values
as a module over itself, takes every object to false.

## Main results

* `InfinityCat.Conjunction.app_falseEndo`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.Conjunction

/-- A functor between equal infinity-categories that sends every object to copies of one object
sends it to that one. -/
theorem app_eqToHom_comp {A A' B B' : SSet.QCat.{u}} (h₀ : A = A') (G : A' ⟶ B') (h₁ : B' = B)
    (x : A.obj _⦋0⦌) {z : B.obj _⦋0⦌} (h : ∀ y, HEq (G.hom.app (op ⦋0⦌) y) z) :
    (eqToHom h₀ ≫ G ≫ eqToHom h₁).hom.app (op ⦋0⦌) x = z := by
  subst h₀ h₁
  rw [eqToHom_refl, eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  exact eq_of_heq (h x)

/-- The object of a truth value is the family of that value. -/
theorem object_heq (b : Bool) :
    HEq (object.{w, u} b) (show (piSSet fun _ : Fin 1 => nerve Truth.{u}) _⦋0⦌ from
      fun _ => nerveEquiv.symm (ULift.up b)) := by
  have key : ∀ {X Y : SSet.{u}} (h : X = Y) (v : Y _⦋0⦌),
      HEq ((eqToHom h.symm).app (op ⦋0⦌) v) v := by
    rintro X _ rfl v
    rfl
  exact key category_eq.{w, u} _

/-- Its functor takes every object to false. -/
theorem app_falseEndo
    (x : (PrLTensor.moduleCategory algebra.{w, u}
      (regularModule PrLTensor.proj algebra.{w, u})) _⦋0⦌) :
    (PrLTensor.moduleFunctor falseEndo.{w, u}).app (op ⦋0⦌) x = object.{w, u} false := by
  let a : SemiInertOver pointChain.{u} :=
    ⟨{ left := 0, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩
  let b : SemiInertOver pointChain.{u} :=
    ⟨{ left := 1, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩
  let g : a ⟶ b := ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _), right := 𝟙 _, w := by rfl }
  let e : CatInftyTimes.{u} _⦋1⦌ :=
    PrLTensor.inclusion.app _ ((crossMap.{w, u} pointChain).app _ (nerve.edgeMk g).edge)
  have he : (falseEndo.map (moduleForget PrLTensor.proj algebra.{w, u} ≫
      PrLTensor.underlyingCategory)).edge = CatInftyTimes.product.app (op ⦋1⦌) e := by
    refine congrArg (fun z => CatInftyTimes.product.app (op ⦋1⦌) (PrLTensor.inclusion.app (op ⦋1⦌)
      ((crossMap.{w, u} pointChain).app (op ⦋1⦌) z))) ?_
    exact ComposableArrows.ext₁ rfl rfl rfl
  have hf : ((CoherentNerve.underlying e).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))) =
        (crossHom.{w, u} g).1 :=
    (CoherentNerve.underlying_comp_map _ _ _).trans
      ((congrArg (CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion).map
        (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans rfl)
  unfold PrLTensor.moduleFunctor CatInfty.functor
  refine app_eqToHom_comp _ _ _ x fun y => ?_
  revert y
  rw [he]
  intro y
  refine HEq.trans (heq_of_eq ?_) (object_heq false).symm
  rw [CatInftyTimes.mapOf_product]
  refine (congrArg (fun F => (CatFamily.productHom F).app (op ⦋0⦌) y) hf).trans ?_
  funext j
  exact productHom_crossHom g ⟨show (0 : Fin 2) < 1 by decide, j, rfl⟩ y

end InfinityCat.Conjunction
