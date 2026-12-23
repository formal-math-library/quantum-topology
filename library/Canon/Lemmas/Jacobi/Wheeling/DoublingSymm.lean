import Canon.Lemmas.Jacobi.Wheeling.DoublingPairing
import Canon.Lemmas.Jacobi.Wheeling.DoublingWheel

/-!
# The symmetry of the doubled kernel of the Wheeling theorem

Let `z` be a strand and `x`, `y` two plain colours. The doubling `Ω(x + y) · exp (X + Y)` of the
kernel `Ω(x) · exp X` of the Wheeling theorem does not change when the two colours are exchanged:
it is also the doubling of the kernel `Ω(y) · exp Y` of the colour `y` into `y` and `x`. Hence
applying the operator of an open diagram `b` at `x` to a term of the doubled kernel and keeping
the diagrams without legs at `x` gives the operator of `b` at `y`, applied to the same term of
the kernel at `y`: Taylor's formula, read from the other colour.

## Main statements

* `Jacobi.TangleSpace.doubledWheelSeries_symm`: the series of the doubled wheels is symmetric in
  the two colours.
* `Jacobi.TangleSpace.doublingSeries_kernel_symm`: the doubled kernel is symmetric in the two
  colours.
* `Jacobi.TangleSpace.legFree_diffOp_doublingSeries_kernel`: the operator of an open diagram at
  `x` on the doubled kernel.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram GradedCompletion

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {x y z : S}
  (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- The doubling of the wheel with `n` spokes at the colour `x` into `x` and `y` is the doubling
of the wheel at the colour `y` into `y` and `x`: both are the sum of the wheels whose spokes are
coloured by `x` and `y` in all possible ways. -/
theorem doubling_colourHom_wheel_symm (hxy : x ≠ y) (n : ℕ) :
    doubling κ x y hx hy (colourHom k κ x hx (wheel k n))
      = doubling κ y x hy hx (colourHom k κ y hy (wheel k n)) := by
  have h1 := doubling_colourHom_wheel k κ ![x, y] hx hy hxy n
  have h2 := doubling_colourHom_wheel k κ ![y, x] hy hx (Ne.symm hxy) n
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) (Equiv.swap (0 : Fin 2) 1))
    _ _ fun w => ?_
  refine congrArg (fun c => of k κ (colouredWheel c)) (funext fun i => ?_)
  change ![x, y] (w i) = ![y, x] (Equiv.swap (0 : Fin 2) 1 (w i))
  generalize w i = j
  fin_cases j <;> simp

/-- The series of the doubled wheels is symmetric in the two colours. -/
theorem doubledWheelSeries_symm (hxy : x ≠ y) :
    doubledWheelSeries k κ x y hx hy = doubledWheelSeries k κ y x hy hx := by
  refine GradedCompletion.ext fun m => ?_
  rw [component_doubledWheelSeries, component_doubledWheelSeries,
    doubling_colourHom_wheel_symm k κ hx hy hxy]

/-- The doubling `Ω(x + y) · exp (X + Y)` of the kernel of the Wheeling theorem is symmetric in
the two colours: the doubling of the kernel at `x` into `x` and `y` is the doubling of the
kernel at `y` into `y` and `x`. -/
theorem doublingSeries_kernel_symm (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) :
    doublingSeries k κ x y hx hy (kernel k κ z x hzx hx)
      = doublingSeries k κ y x hy hx (kernel k κ z y hzy hy) := by
  rw [doublingSeries_kernel k κ x y hx hy hzx hzy hxy,
    doublingSeries_kernel k κ y x hy hx hzy hzx (Ne.symm hxy),
    doubledWheelSeries_symm k κ hx hy hxy,
    add_comm (strutSeries k κ z x hzx) (strutSeries k κ z y hzy)]

/-- Taylor's formula for the doubled kernel, read from the colour `x`: applying the operator of
an open diagram `b` at `x` to a term of the doubling of the kernel `Ω(x) · exp X` into `x` and
`y`, and keeping the diagrams without legs at `x`, gives the operator of `b` at `y` applied to
the same term of the kernel `Ω(y) · exp Y`. -/
theorem legFree_diffOp_doublingSeries_kernel (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (b : OpenSpace k) (d : ℕ) :
    legFree κ x (Or.inl hx) (diffOp k x (Or.inl hx) b (component (degreePart k κ) d
        (doublingSeries k κ x y hx hy (kernel k κ z x hzx hx))))
      = diffOp k y (Or.inl hy) b (component (degreePart k κ) d (kernel k κ z y hzy hy)) := by
  have h := legFree_diffOp_doubling κ hy hx b
    (component (degreePart k κ) d (kernel k κ z y hzy hy))
  rw [legFree_component_kernel k κ hy hx hzy (Ne.symm hzx) hxy] at h
  rw [doublingSeries_kernel_symm k κ hx hy hzx hzy hxy, component_doublingSeries]
  exact h

end TangleSpace

end Jacobi
