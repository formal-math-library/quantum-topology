/-
An ordered monoid as a symmetric monoidal 3-category with one map out of the walking modules.
-/
import Canon.HigherCat.Extension
import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.TensorCat.TC.Presentation
import Mathlib.Algebra.Order.Monoid.TypeTags

/-!
# Two modules in an ordered monoid

The monoid `ℕ`, written multiplicatively and ordered as usual, is a symmetric monoidal category
with one arrow for each inequality, and so a symmetric monoidal 3-category. The walking monad with
two modules maps to it by `0 ↦ 0` and `1, 2 ↦ 1`: the left module is the arrow `0 ≤ 1`, which is no
identity.

## Main definitions

* `HigherFusion.OrderModules.gamma`: the functor from Segal's category.
* `HigherFusion.OrderModules.moduleTrans`: the map out of the walking modules.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.OrderModules

/-- The natural numbers with addition, written multiplicatively. -/
abbrev N : Type := Multiplicative ℕ

/-- The functor from Segal's category of the ordered monoid. -/
def gamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (orderedGamma N ⋙ extensionFunctor 1) ⋙ extensionFunctor 2

/-- The functor is a symmetric monoidal 3-fold Segal space. -/
theorem isSymmetricMonoidal_gamma : IsSymmetricMonoidal gamma :=
  have h₂ : IsSymmetricMonoidal (orderedGamma N ⋙ extensionFunctor 1) :=
    ⟨fun m => isNFoldSegal_extension (fun _ => discrete_kanComplex _)
        ((isSymmetricMonoidal_orderedGamma N).1 m),
      fun m k => (isSymmetricMonoidal_orderedGamma N).2 m (op ((initFunctor 1).obj k.unop))⟩
  ⟨fun m => isNFoldSegal_extension (fun _ => discrete_kanComplex _) (h₂.1 m),
    fun m k => h₂.2 m (op ((initFunctor 2).obj k.unop))⟩

/-- The 3-uple simplicial space. -/
abbrev space : NUpleSimplicialSpace.{0} 3 := gamma.obj (1 : ℕ)

/-- The object at a number. -/
def point (a : N) : space.Obj :=
  (OrderHom.const (Fin 1) (MonoidChain.ofList [a] 1) : Fin 1 →o MonoidChain N 1)

/-- The generator. -/
abbrev one : N := Multiplicative.ofAdd 1

/-- The number of an object. -/
def number (c : space.Obj) : N :=
  ((show Fin 1 →o MonoidChain N 1 from c) 0).1 0 1

theorem number_point (a : N) : number (point a) = a :=
  MonoidChain.ofList_one_entry a

theorem ext_number {c d : space.Obj} (h : number c = number d) : c = d :=
  OrderHom.ext _ _ (funext fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact MonoidChain.ext_one h)

/-- The number of an object of the walking modules. -/
def valueAt (o : Fin 3) : N :=
  if o = 0 then 1 else one

theorem monotone_valueAt : Monotone valueAt := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [valueAt]

/-- A chain of numbers from a string of objects. -/
def stringValue {a b : ℕ} (w : MonadModulesCell a b) : Fin (a + 1) →o MonoidChain N 1 where
  toFun i := MonoidChain.ofList [valueAt (w.obj i)] 1
  monotone' i j h := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact monotone_valueAt (w.obj_monotone h)

/-- The map out of the walking modules. -/
def moduleTrans : moduleShape ⟶ space where
  app K := discrete.map (↾fun (w : (moduleCells Set.univ).obj K) => stringValue w.1)
  naturality K K' f := by
    ext Δ w
    rfl

/-- The objects over `⟨2⟩` at a pair of numbers. -/
def pair (a b : N) : (gamma.obj (2 : ℕ)).Obj :=
  (OrderHom.const (Fin 1) (MonoidChain.ofList [a, b] 2) : Fin 1 →o MonoidChain N 2)

/-- The arrow from `1` to the generator. -/
theorem exists_arrow : ∃ h : (space.homSpace (point 1) (point one)).Obj,
    ∀ i : Fin 2, ((show Fin 2 →o MonoidChain N 1 from
      objMap (TensorCat.TCPresentation.homSpaceArrow space (point 1) (point one)) h) i).1 0 1 =
        valueAt (if i = 0 then 0 else 2) := by
  obtain ⟨h, hh⟩ := hoPullback.exists_fst_app_eq
    ((lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
    ((lift (space.objPoint (point 1)) (space.objPoint (point one))).app (op (zeroIndex 2)))
    (⟨fun i => if i = 0 then MonoidChain.ofList [1] 1 else MonoidChain.ofList [one] 1,
      fun i j h => by
        fin_cases i <;> fin_cases j <;>
          simp_all [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry]⟩ :
      Fin 2 →o MonoidChain N 1)
    (Prod.ext (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl))
      (OrderHom.ext _ _ (funext fun i => by fin_cases i; rfl)))
  refine ⟨h, fun i => ?_⟩
  have e := congrArg (fun c => ((show Fin 2 →o MonoidChain N 1 from c) i).1 0 1) hh
  refine e.trans ?_
  fin_cases i
  · exact MonoidChain.ofList_one_entry 1
  · exact MonoidChain.ofList_one_entry one

/-- The arrow from `1` to the generator. -/
def arrow : (space.homSpace (point 1) (point one)).Obj :=
  exists_arrow.choose

/-- The objects over `⟨0⟩`. -/
def emptyProduct : (gamma.obj (0 : ℕ)).Obj :=
  (OrderHom.const (Fin 1) (MonoidChain.ofList [] 0) : Fin 1 →o MonoidChain N 0)

/-- The object `1` is a unit. -/
theorem isUnitObj_point_one : TensorCat.IsUnitObj gamma (point 1) := by
  refine ⟨isSymmetricMonoidal_gamma, emptyProduct, ?_⟩
  rw [ext_number (c := objMap (gamma.map (SegalGamma.unitHom (1 : ℕ))) emptyProduct)
    (d := point 1) (by
      rw [number_point]
      exact (MonoidChain.push_step _ _ (0 : Fin 1)).trans (by simp))]
  exact isEquivalentObj_self _ _

/-- The first Segal image of a pair. -/
theorem objMap_segalMorphism_zero_pair (a b : N) :
    objMap (gamma.map (SegalGamma.segalMorphism 2 0)) (pair a b) = point a :=
  ext_number ((MonoidChain.push_segalMorphism (0 : Fin 2) _).trans
    (by simp [number_point, pair]; rfl))

/-- The second Segal image of a pair. -/
theorem objMap_segalMorphism_one_pair (a b : N) :
    objMap (gamma.map (SegalGamma.segalMorphism 2 1)) (pair a b) = point b :=
  ext_number ((MonoidChain.push_segalMorphism (1 : Fin 2) _).trans
    (by simp [number_point, pair]; rfl))

/-- The fold of a pair is the product. -/
theorem objMap_fold_pair (a b : N) :
    objMap (gamma.map TensorCat.foldMorphism) (pair a b) = point (a * b) :=
  ext_number ((MonoidChain.push_step _ _ (0 : Fin 1)).trans
    (by simp [number_point, Fin.prod_univ_two, TensorCat.foldMorphism, pair]; rfl))

/-- An arrow goes up. -/
theorem number_le_of_hom {x y : space.Obj} (w : (space.homSpace x y).Obj) :
    number x ≤ number y := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) w)
    (((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)).hoPullback_condition
      ((lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2)))
      ((lift (space.objPoint x) (space.objPoint y)).app (op (zeroIndex 2))))
  let c : Fin 2 →o MonoidChain N 1 :=
    objMap (TensorCat.TCPresentation.homSpaceArrow space x y) w
  calc number x = (c 0).1 0 1 := (congrArg (fun p : _ × _ =>
        ((show Fin 1 →o MonoidChain N 1 from p.1) 0).1 0 1) h).symm
    _ ≤ (c 1).1 0 1 := c.monotone (Fin.zero_le 1) 0 1
    _ = number y := congrArg (fun p : _ × _ =>
        ((show Fin 1 →o MonoidChain N 1 from p.2) 0).1 0 1) h

/-- Equivalent objects have one number. -/
theorem number_eq_of_isEquivalentObj {x y : space.Obj} (h : IsEquivalentObj space x y) :
    number x = number y := by
  obtain ⟨u, v, -⟩ := h
  induction u using Quot.ind with | _ u
  induction v using Quot.ind with | _ v
  exact le_antisymm (number_le_of_hom u) (number_le_of_hom v)

end HigherFusion.OrderModules
