/-
The reflection of `U` on completed categories and classes.
-/
import Canon.Lemmas.Bicategory.GradedReflection
import Canon.Lemmas.KacMoody.Canonical.ReflectionDivided
import Canon.KacMoody.IdempotentCompletion

/-!
# The reflection on `U̇` and its Grothendieck groups

The reflection sends `(f{t}, e)` to `(f{-t}, reflect e)`. On the split Grothendieck groups of the
completed categories of 1-morphisms of `U` it is semilinear for `q ↦ q⁻¹` and fixes the classes of
the divided powers.

* `KacMoody.U.reflectionSymmetry`: the reflection as a symmetry of the graded bicategory.
* `KacMoody.U.k0Reflect`: the map on the classes.
* `KacMoody.U.k0Reflect_divClass`: the divided powers are fixed.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory Opposite

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The reflection keeps the degrees of the grading of `U`. -/
theorem reflectionSymmetry_mem {a b : U k α h Q c} {f g : a ⟶ b} {n : ℤ} {x : f ⟶ g}
    (hx : x ∈ (grading k α h Q c C hα hQ0 hQ).deg f g n) :
    reflect x ∈ (grading k α h Q c C hα hQ0 hQ).deg g f n :=
  reflect_mem_degreeSubmodule C hα hQ0 hQ hx

/-- The reflection as a symmetry of the graded bicategory `U`. -/
def reflectionSymmetry :
    letI := grading k α h Q c C hα hQ0 hQ
    Grading.Symmetry (U k α h Q c) :=
  letI := grading k α h Q c C hα hQ0 hQ
  { dual := reflect
    dual_id := reflect_id
    dual_comp := reflect_comp
    dual_dual := reflect_reflect
    dual_whiskerLeft := fun p _ _ x => reflect_whiskerLeft p x
    dual_whiskerRight := fun x p => reflect_whiskerRight x p
    dual_mem := reflectionSymmetry_mem C hα hQ0 hQ }

/-- The reflection on the classes of the 1-morphisms from `λ` to `μ`. -/
noncomputable def k0Reflect (lam mu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu))) →+
      ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu))) :=
  letI := grading k α h Q c C hα hQ0 hQ
  (reflectionSymmetry C hα hQ0 hQ).k0 _ _

/-- The value of the reflection on the class of a shifted idempotent. -/
theorem k0Reflect_classOfShiftedIdem {lam mu : X}
    (f : obj k α h Q c lam ⟶ obj k α h Q c mu) (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
    (hd : e ∈ (grading k α h Q c C hα hQ0 hQ).deg f f 0) :
    letI := grading k α h Q c C hα hQ0 hQ
    k0Reflect C hα hQ0 hQ lam mu (SplitGrothendieck.classOfShiftedIdem f t e he hd) =
      SplitGrothendieck.classOfShiftedIdem f (-t) (reflect e) (by rw [← reflect_comp, he])
        (reflectionSymmetry_mem C hα hQ0 hQ hd) :=
  letI := grading k α h Q c C hα hQ0 hQ
  (reflectionSymmetry C hα hQ0 hQ).k0_classOfShiftedIdem f t e he hd

/-- The reflection is semilinear for `q ↦ q⁻¹`. -/
theorem k0Reflect_T_smul (lam mu : X) (n : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ x : (SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu)),
      k0Reflect C hα hQ0 hQ lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
        (LaurentPolynomial.T (-n) : LaurentPolynomial ℤ) • k0Reflect C hα hQ0 hQ lam mu x :=
  letI := grading k α h Q c C hα hQ0 hQ
  fun x => (reflectionSymmetry C hα hQ0 hQ).k0_T_smul n x

/-- The reflection fixes the classes of the divided powers. -/
theorem k0Reflect_divClass (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α w = mu) :
    k0Reflect C hα hQ0 hQ lam mu (divClass k α h Q c C hα hQ0 hQ w lam mu hw) =
      divClass k α h Q c C hα hQ0 hQ w lam mu hw := by
  let := grading k α h Q c C hα hQ0 hQ
  obtain ⟨x, hx, y, hy, hxy, hyx⟩ := exists_iso_reflect_divIdem (c := c) C hα hQ0 hQ w lam mu hw
  refine (k0Reflect_classOfShiftedIdem C hα hQ0 hQ _ _ _
    (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw)).trans ?_
  exact classOfShiftedIdem_eq_of_comp_eq (-divShift C w) (divShift C w) _ _ _ _ y x
    (Grading.mem_of_eq (by ring) hy) (Grading.mem_of_eq (by ring) hx) hyx hxy

end KacMoody.U
