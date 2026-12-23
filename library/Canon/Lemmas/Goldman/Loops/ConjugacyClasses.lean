/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Loops.FreeClass
import Mathlib.Algebra.Group.Conj

/-!
# Free homotopy classes are conjugacy classes

## Main results

* `Goldman.FreeLoopClass.mk_eq_mk_iff`: closed curves have one class exactly when they are freely
  homotopic.
* `Goldman.exists_freeLoopClass_equiv_conjClasses`: in a path-connected space the free homotopy
  classes of closed curves are the conjugacy classes of the fundamental group.
-/

open scoped Real unitInterval

namespace Goldman

variable {X : Type*} [TopologicalSpace X]

/-- **Two closed curves have one class exactly when they are freely homotopic.** -/
theorem FreeLoopClass.mk_eq_mk_iff (c c' : C(Circle, X)) :
    FreeLoopClass.mk c = FreeLoopClass.mk c' ↔ c.Homotopic c' :=
  Quotient.eq

/-- **Free homotopy classes are conjugacy classes.**  In a path-connected space there is a bijection
between the free homotopy classes of closed curves and the conjugacy classes of the fundamental
group, which sends the class of a closed curve that runs along a loop `L` to the conjugacy class
of `L`. -/
theorem exists_freeLoopClass_equiv_conjClasses [PathConnectedSpace X] (x : X) :
    ∃ e : FreeLoopClass X ≃ ConjClasses (FundamentalGroup X x), ∀ (L : Path x x) (c : C(Circle, X)),
      (∀ t : I, c (Circle.exp (2 * π * t)) = L t) → e (FreeLoopClass.mk c) =
        ConjClasses.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) := by
  let f : FundamentalGroup X x → FreeLoopClass X := fun g => freeClassOf (FundamentalGroup.toPath g)
  have hf : ∀ g g', f g = f g' ↔ IsConj g g' := by
    refine fun g g' => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨e, he⟩ := exists_conj_of_freeClassOf_eq h
      refine isConj_iff.2 ⟨(FundamentalGroup.fromPath e)⁻¹, ?_⟩
      rw [inv_inv, mul_assoc]
      exact he.symm
    · obtain ⟨c, rfl⟩ := isConj_iff.1 h
      have h := freeClassOf_trans_comm (FundamentalGroup.toPath c⁻¹)
        (FundamentalGroup.toPath (c * g))
      refine Eq.symm ((show f (c * g * c⁻¹) = f (c⁻¹ * (c * g)) from h).trans ?_)
      rw [inv_mul_cancel_left]
  let φ : ConjClasses (FundamentalGroup X x) → FreeLoopClass X :=
    Quotient.lift f fun g g' h => (hf g g').2 h
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun z => ?_⟩
    · obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective a
      obtain ⟨g', rfl⟩ := ConjClasses.mk_surjective b
      exact ConjClasses.mk_eq_mk_iff_isConj.2 ((hf g g').1 h)
    · obtain ⟨p, a, rfl⟩ := exists_freeClassOf_eq z
      let c := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x p)
      exact ⟨ConjClasses.mk (FundamentalGroup.fromPath ((c.trans a).trans c.symm)),
        freeClassOf_conj c a⟩
  exact ⟨(Equiv.ofBijective φ hφ).symm, fun L c hc =>
    (Equiv.symm_apply_eq _).2 (mk_eq_freeClassOf L c hc)⟩

end Goldman
