import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Jacobi.Wheeling
import Canon.Jacobi.Algebra
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The kernel of the Wheeling theorem

Open diagrams are placed in a space of diagrams on strands and plain colours with their legs at
one colour `x`; this is an algebra map from the disjoint union to the stacking product. The image
of the wheels element is the series `Ω(x)`, and the kernel `Ω(x) · exp X`, where `X` is the strut
from the strand `z` to the colour `x`, is the series whose pairing with an open diagram gives
the value of the wheeling map followed by the symmetrization map.

## Main definitions

* `Jacobi.TangleSpace.colourHom κ x hx`: open diagrams with their legs at the colour `x`.
* `Jacobi.TangleSpace.wheelsAt κ x hx`: the series `Ω(x)`.
* `Jacobi.TangleSpace.strutSeries κ z x hzx`: the strut `X`, in degree one of the completion.
* `Jacobi.TangleSpace.kernel κ z x hzx hx`: the series `Ω(x) · exp X`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The legs at a site of an open diagram placed next to two stacked diagrams, in the two ways
of bracketing. -/
theorem legs_unionAt_stack {A B C : Type*} (c : Prop) [Decidable c] (P : List A) (Q : List B)
    (l : List C) :
    (if c then P.map Sum.inl else []) ++ (Q.map Sum.inl ++ l.map Sum.inr).map Sum.inr
      = (((if c then P.map Sum.inl else []) ++ Q.map Sum.inr).map Sum.inl ++ l.map Sum.inr).map
        (Equiv.sumAssoc A B C) := by
  split_ifs <;> simp [Function.comp_def]

/-- Placing an open diagram next to a diagram `E` and stacking a diagram `F` on the result is
placing the open diagram next to `E` stacked on `F`. -/
theorem iso_stack_unionAt (κ : S → SiteKind) (x : S) (D : TangleDiagram Unit)
    (E F : TangleDiagram S) : Iso κ ((unionAt x D E).stack F) (unionAt x D (E.stack F)) :=
  ⟨Equiv.sumAssoc D.V E.V F.V, Equiv.sumAssoc D.L E.L F.L,
    Diagram.sum_assoc D.graph E.graph F.graph, fun t =>
      SiteKind.SameLegs.of_eq _ (legs_unionAt_stack (t = x) (D.legs ()) (E.legs t) (F.legs t))⟩

/-- The diagram of `n` struts has degree `n`. -/
theorem degree_struts (s t : S) (hst : s ≠ t) (n : ℕ) : (struts s t hst n).degree = n := by
  change (Fintype.card Empty + Fintype.card (Fin n ⊕ Fin n)) / 2 = n
  rw [Fintype.card_empty, Fintype.card_sum, Fintype.card_fin]
  omega

end TangleDiagram

namespace TangleSpace

open TangleDiagram GradedCompletion

section colour

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  (x : S) (hx : κ x = SiteKind.asterisk)

/-- The disjoint union with an open diagram at a plain colour commutes with the stacking
product on the right. -/
theorem union_mul (c : OpenSpace k) (f g : TangleSpace k κ) :
    union k κ x (Or.inl hx) c (f * g) = union k κ x (Or.inl hx) c f * g := by
  induction c using induction_on with
  | h0 => simp
  | hof D =>
    induction f using induction_on with
    | h0 => simp
    | hof E =>
      induction g using induction_on with
      | h0 => simp
      | hof F =>
        rw [of_mul_of, union_of_of, union_of_of, of_mul_of]
        exact of_iso (iso_stack_unionAt κ x D E F)
      | hadd g g' hg hg' => rw [mul_add, map_add, hg, hg', mul_add]
      | hsmul r g hg => rw [mul_smul_comm, map_smul, hg, mul_smul_comm]
    | hadd f f' hf hf' => rw [add_mul, map_add, hf, hf', map_add, add_mul]
    | hsmul r f hf => rw [smul_mul_assoc, map_smul, hf, map_smul, smul_mul_assoc]
  | hadd c d hc hd => rw [map_add, LinearMap.add_apply, hc, hd, LinearMap.add_apply, add_mul]
  | hsmul r c hc => rw [map_smul, LinearMap.smul_apply, hc, LinearMap.smul_apply,
      smul_mul_assoc]

/-- The disjoint union with an open diagram at a plain colour is the stacking product with that
diagram, placed next to the empty diagram. -/
theorem union_eq_mul (c : OpenSpace k) (f : TangleSpace k κ) :
    union k κ x (Or.inl hx) c f = union k κ x (Or.inl hx) c 1 * f := by
  rw [← union_mul k κ x hx, one_mul]

/-- Open diagrams as diagrams on the sites `S` with all their legs at the plain colour `x`: an
algebra map from the algebra of open diagrams, with the disjoint union, to the stacking
algebra. -/
def colourHom : OpenSpace k →ₐ[k] TangleSpace k κ :=
  AlgHom.ofLinearMap ((union k κ x (Or.inl hx)).flip 1)
    (by
      rw [LinearMap.flip_apply, OpenSpace.one_def, union_empty_left])
    (fun a b => by
      rw [LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, OpenSpace.mul_def,
        union_union, ← union_eq_mul k κ x hx])

/-- The value of the colour map: the disjoint union with the unit. -/
theorem colourHom_apply (c : OpenSpace k) :
    colourHom k κ x hx c = union k κ x (Or.inl hx) c 1 :=
  rfl

/-- The disjoint union with an open diagram at the colour `x` is the product with its image
under the colour map. -/
theorem union_eq_colourHom_mul (c : OpenSpace k) (f : TangleSpace k κ) :
    union k κ x (Or.inl hx) c f = colourHom k κ x hx c * f :=
  union_eq_mul k κ x hx c f

/-- The colour map keeps the degree. -/
theorem colourHom_mem_degreePart (d : ℕ) (c : OpenSpace k)
    (hc : c ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    colourHom k κ x hx c ∈ degreePart k κ d := by
  have h := union_mem_degreePart k κ x (Or.inl hx) hc (of_empty_mem_degreePart k κ)
  rwa [add_zero] at h

end colour

section kernel

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S]
  (κ : S → SiteKind) [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The wheels element with its legs at the plain colour `x`: the series `Ω(x)` in the degree
completion of the stacking algebra. -/
def wheelsAt (x : S) (hx : κ x = SiteKind.asterisk) : GradedCompletion (degreePart k κ) :=
  GradedCompletion.map (colourHom k κ x hx) (colourHom_mem_degreePart k κ x hx) (wheelsElement k)

omit [CharZero k] hκ in
/-- The class of one strut has degree one. -/
theorem of_struts_one_mem_degreePart (z x : S) (hzx : z ≠ x) :
    of k κ (struts z x hzx 1) ∈ degreePart k κ 1 :=
  Submodule.subset_span ⟨struts z x hzx 1, degree_struts z x hzx 1, rfl⟩

/-- The strut from the site `z` to the site `x`, as the element of the degree completion that is
concentrated in degree one. -/
def strutSeries (z x : S) (hzx : z ≠ x) : GradedCompletion (degreePart k κ) :=
  ofHomogeneous (degreePart k κ) 1
    ⟨of k κ (struts z x hzx 1), of_struts_one_mem_degreePart k κ z x hzx⟩

/-- The kernel `Ω(x) · exp X` of the Wheeling theorem, where `X` is the strut from the strand
`z` to the plain colour `x`. -/
def kernel (z x : S) (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk) :
    GradedCompletion (degreePart k κ) :=
  wheelsAt k κ x hx * exp (strutSeries k κ z x hzx)

/-- The terms of the series `Ω(x)` are the terms of the wheels element, with their legs at the
colour `x`. -/
theorem component_wheelsAt (x : S) (hx : κ x = SiteKind.asterisk) (d : ℕ) :
    component (degreePart k κ) d (wheelsAt k κ x hx) =
      colourHom k κ x hx (component _ d (wheelsElement k)) :=
  component_map _ _ d _

/-- The term of degree `d` of `exp X` is the class of `d` struts, divided by `d!`. -/
theorem component_exp_strutSeries (z x : S) (hzx : z ≠ x) (d : ℕ) :
    component (degreePart k κ) d (exp (strutSeries k κ z x hzx)) =
      ((d.factorial : k))⁻¹ • of k κ (struts z x hzx d) := by
  rw [strutSeries, component_exp_ofHomogeneous_one]
  change algebraMap ℚ k ((d.factorial : ℚ)⁻¹) • of k κ (struts z x hzx 1) ^ d = _
  rw [← of_struts_eq_pow, map_inv₀, map_natCast]

/-- The term of degree `d` of the kernel `Ω(x) · exp X`: the sum, over `i + j = d`, of the term
of degree `i` of the wheels element, with its legs at `x`, times the class of `j` struts divided
by `j!`. -/
theorem component_kernel (z x : S) (hzx : z ≠ x) (hx : κ x = SiteKind.asterisk) (d : ℕ) :
    component (degreePart k κ) d (kernel k κ z x hzx hx) =
      ∑ p ∈ Finset.antidiagonal d,
        colourHom k κ x hx (component _ p.1 (wheelsElement k)) *
          (((p.2.factorial : k))⁻¹ • of k κ (struts z x hzx p.2)) := by
  rw [kernel, component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_wheelsAt, component_exp_strutSeries]

end kernel

end TangleSpace

end Jacobi

end
