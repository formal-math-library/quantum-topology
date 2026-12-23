import Canon.Lemmas.Jacobi.Wheeling.DoublingKernel
import Canon.Lemmas.Jacobi.Wheeling.DoublingDiffOp
import Canon.Lemmas.Jacobi.Wheeling.Locality

/-!
# The pairing of the doubled kernel of the Wheeling theorem

The projection onto the diagrams without legs at a plain colour is a homomorphism of the
stacking algebra, and it fixes the terms of the kernel `Ω(x) · exp X` when the colour is neither
`x` nor the strand. Hence the pairing of the doubled kernel with two open diagrams `a` and `b`,
one at each of the colours `x` and `y`, is the pairing of the kernel itself with the product
`a b`, term by term.

## Main statements

* `Jacobi.TangleSpace.legFree_component_kernel`: the terms of the kernel at `x` have no legs at
  another colour `y`.
* `Jacobi.TangleSpace.legFree_diffOp_diffOp_doublingSeries_kernel`: the pairing of the doubled
  kernel.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

section algebra

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] (y : S)
  (hy : κ y = SiteKind.asterisk ∨ κ y = SiteKind.circledAsterisk)

omit hκ in
/-- The projection onto the diagrams without legs at `y` fixes the class of a diagram without
legs at `y`. -/
theorem legFree_of_of_legs_eq_nil {D : TangleDiagram S} (hD : D.legs y = []) :
    legFree κ y hy (of k κ D) = of k κ D := by
  rw [legFree_of, if_pos]
  change (D.legs y).length = 0
  rw [hD]
  rfl

variable [DecidableEq S]

omit hκ in
/-- The projection onto the diagrams without legs at `y` fixes the class of the struts between
two other sites. -/
theorem legFree_of_struts {z x : S} (hzx : z ≠ x) (hyz : y ≠ z) (hyx : y ≠ x) (n : ℕ) :
    legFree κ y hy (of k κ (struts z x hzx n)) = of k κ (struts z x hzx n) :=
  legFree_of_of_legs_eq_nil κ y hy (struts_legs_of_ne z x hzx n hyz hyx)

variable [Invertible (2 : k)]

/-- The projection onto the diagrams without legs at `y` fixes the open diagrams placed at
another colour `x`. -/
theorem legFree_colourHom {x : S} (hx : κ x = SiteKind.asterisk) (hyx : y ≠ x)
    (c : OpenSpace k) :
    legFree κ y hy (colourHom k κ x hx c) = colourHom k κ x hx c := by
  induction c using induction_on with
  | h0 => rw [map_zero, map_zero]
  | hof C =>
    rw [colourHom_apply, stack_one_def, union_of_of]
    refine legFree_of_of_legs_eq_nil κ y hy ?_
    change (if y = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
      (([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty)) = []
    rw [if_neg hyx]
    rfl
  | hadd c d hc hd => rw [map_add, map_add, hc, hd]
  | hsmul r c hc => rw [map_smul, map_smul, hc]

end algebra

section kernel

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {x y z : S}
  (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- The terms of the kernel `Ω(x) · exp X`, with `X` the strut from `z` to `x`, have no legs at
a colour `y` other than `x` and `z`. -/
theorem legFree_component_kernel (hzx : z ≠ x) (hyz : y ≠ z) (hyx : y ≠ x) (d : ℕ) :
    legFree κ y (Or.inl hy) (component (degreePart k κ) d (kernel k κ z x hzx hx))
      = component (degreePart k κ) d (kernel k κ z x hzx hx) := by
  rw [component_kernel, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [legFree_mul, legFree_colourHom κ y (Or.inl hy) hx hyx, map_smul,
    legFree_of_struts κ y (Or.inl hy) hzx hyz hyx]

/-- The pairing of the doubled kernel: applying `∂_b` at `y` and `∂_a` at `x` to a term of the
doubling of the kernel `Ω(x) · exp X` and keeping the diagrams without legs at `y` gives
`∂_{a b}` at `x` applied to the same term of the kernel. -/
theorem legFree_diffOp_diffOp_doublingSeries_kernel (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (a b : OpenSpace k) (d : ℕ) :
    legFree κ y (Or.inl hy) (diffOp k x (Or.inl hx) a (diffOp k y (Or.inl hy) b
        (component (degreePart k κ) d
          (doublingSeries k κ x y hx hy (kernel k κ z x hzx hx)))))
      = diffOp k x (Or.inl hx) (a * b)
          (component (degreePart k κ) d (kernel k κ z x hzx hx)) := by
  have h := legFree_diffOp_diffOp_doubling κ hx hy hxy a b
    (component (degreePart k κ) d (kernel k κ z x hzx hx))
  rw [legFree_component_kernel k κ hx hy hzx (Ne.symm hzy) (Ne.symm hxy)] at h
  rw [component_doublingSeries]
  exact h

end kernel

end TangleSpace

end Jacobi

end
