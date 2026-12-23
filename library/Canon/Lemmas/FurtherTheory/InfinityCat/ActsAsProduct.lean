/-
Endomorphisms of a commutative algebra, as a module over itself, are products with objects.
-/
import Canon.Lemmas.FurtherTheory.InfinityCat.ActsAsIndependent

/-!
# Endomorphisms which carry the unit to an object

## Main result

* `FurtherTheory.actsAs_iff_forall_act`: they are the products with the object.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.PrLTensor

namespace FurtherTheory

variable {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- **An endomorphism carries the unit to `y` exactly when it is the product with `y`.**  The
module is identified with the algebra by an equivalence `i`, and objects are taken up to
equivalence. -/
theorem actsAs_iff_forall_act
    {m : (underlying (commutativeModulesOver.proj proj.{w, u} A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge m m) {i : Edge (regularModule proj.{w, u} A) m} (hi : IsInvertibleEdge i)
    {x y : (moduleCategory A (regularModule proj.{w, u} A)) _⦋0⦌} (hx : cls x = unitCls A) :
    ActsAs A e x y ↔ ∀ a : AlgCls A, Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) a) =
      Cls.map (moduleFunctor i) (act (regularModule proj.{w, u} A) a (cls y)) := by
  have h : ActsAs A e x y ↔ Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) (unitCls A)) =
      Cls.map (moduleFunctor i) (cls y) :=
    (actsAs_iff_of_isInvertibleEdge e x y hi).trans (hx ▸ cls_eq_iff.symm)
  refine h.trans ⟨fun h a => ?_, fun h => (h (unitCls A)).trans (congrArg _ (act_unitCls _ _))⟩
  rw [act_moduleFunctor, ← h, ← act_moduleFunctor, ← act_moduleFunctor, act_unitCls_right]

end FurtherTheory
