/-
The graded Euler characteristic of the cube of resolutions of a planar diagram.
-/
import Canon.Lemmas.Khovanov.PlanarCube
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.EnhancedStateSum
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.Homology.EulerPoincare
import Canon.Lemmas.Diagram.CircleCard
import Canon.LinkPoly.UnnormalizedJones

/-!
# The graded Euler characteristic of the cube of a planar diagram

The homology of the cube of resolutions of a planar diagram code `D`, over a field, is taken
degree by degree: cycles supported on the enhanced states of height `i` and degree `j` modulo
boundaries of chains of height `i - 1` and degree `j`.  Its graded Euler characteristic is
computed here from the chain groups, and then from the states:

`∑ (-1) ^ i * q ^ j * dim H^{i + a, j + b} = ∑ₛ (-1) ^ (r - a) * q ^ (r - b) * (q + q⁻¹) ^ k`,

the state `s` having `r` crossings smoothed by `1` and `k` circles.  With the shifts `a = n₋` and
`b = 2 * n₋ - n₊` of an oriented code this is `q + q⁻¹` times the Jones polynomial at
`t ^ (1 / 2) = -q`, and `1` on the code without components.

The statements do not depend on how the chain module is presented: `E` is any finite type in
bijection with the enhanced states, `d` any endomorphism of `E → F` with the incidence numbers as
matrix entries, and `P i j` any submodules with the stated membership.

* `KhovanovB.PlanarCube.sum_enhancedStates`: the generating function of the enhanced states.
* `KhovanovB.PlanarCube.finsum_negOnePow_finrank_eq_sum`: the Euler characteristic as a state sum.
* `KhovanovB.PlanarCube.finite_setOf_nontrivial`: only finitely many homology groups are nonzero.
* `KhovanovB.PlanarCube.sum_states_eq_jones`, `KhovanovB.PlanarCube.sum_states_eq_one`: the state
  sum in terms of the Jones polynomial, and on the code without components.
* `KhovanovB.PlanarCube.sum_states_eq_unnormalizedJones`: the state sum is the unnormalized Jones
  polynomial of the code, with or without components.
* `KhovanovB.PlanarCube.sum_states_eq_qBracket`: without shifts the state sum is the Kauffman
  bracket in the variable `q`.
-/

open LaurentPolynomial Module Finset

namespace KhovanovB

namespace PlanarCube

open CubeCommutes CubeDegree EulerPoincare

variable {D : Diagram.PD}

/-- The signed generating function of the enhanced states of a diagram code by height and
degree, shifted by `a` and `b`, as a sum over the states. -/
theorem sum_enhancedStates (D : Diagram.PD) (a b : ℤ) :
    ∑ x : Σ s : D.State, D.Circle s → Bool,
        ((height x - a).negOnePow : ℤ) • (T (qDegree x - b) : ℤ[T;T⁻¹]) =
      ∑ s : D.State,
        (((((univ.filter fun c => s c = true).card : ℤ) - a).negOnePow : ℤˣ) : ℤ) •
          (T (((univ.filter fun c => s c = true).card : ℤ) - b) *
            (T 1 + T (-1)) ^ D.numCircles s) := by
  have h := EnhancedStateSum.sum_sigma_labellings (S := D.State) (fun s => D.Circle s)
    (fun s => (((((univ.filter fun c => s c = true).card : ℤ) - a).negOnePow : ℤˣ) : ℤ))
    (fun s => ((univ.filter fun c => s c = true).card : ℤ) - b) (fun b => if b then -1 else 1)
  simp only [Diagram.PD.card_circle, Bool.false_eq_true, if_false, if_true] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  unfold qDegree labelSum height
  ring

section Matrix

variable {F : Type*} [Field F] {E : Type*} [Fintype E]

/-- An endomorphism of `E → F` given by an integer matrix whose square is zero squares to
zero. -/
theorem comp_self_of_matrix (A : E → E → ℤ) (d : (E → F) →ₗ[F] (E → F))
    (hd : ∀ f y, d f y = ∑ x, f x * (A x y : F)) (hA : ∀ x z, ∑ y, A x y * A y z = 0)
    (f : E → F) : d (d f) = 0 := by
  funext z
  rw [hd]
  simp only [hd, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h := congrArg (Int.cast : ℤ → F) (hA x z)
  push_cast at h
  simp_rw [mul_assoc, ← Finset.mul_sum, h, mul_zero]

/-- An endomorphism of `E → F` given by an integer matrix whose nonzero entries lead from
degree `γ` to degree `σ γ` sends functions supported in degree `γ` to functions supported in
degree `σ γ`. -/
theorem support_of_matrix {Γ : Type*} (A : E → E → ℤ) (d : (E → F) →ₗ[F] (E → F))
    (hd : ∀ f y, d f y = ∑ x, f x * (A x y : F)) (deg : E → Γ) (σ : Γ → Γ)
    (hdeg : ∀ x y, A x y ≠ 0 → deg y = σ (deg x)) (γ : Γ) (f : E → F)
    (hf : ∀ x, f x ≠ 0 → deg x = γ) (y : E) (hy : d f y ≠ 0) : deg y = σ γ := by
  rw [hd] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have h1 : f x ≠ 0 := left_ne_zero_of_mul hx
  have h2 : A x y ≠ 0 := by
    intro h
    apply hx
    rw [h, Int.cast_zero, mul_zero]
  rw [hdeg x y h2, hf x h1]

end Matrix

section Euler

variable {F : Type*} [Field F] {E : Type*} [Fintype E]

/-- **The graded Euler characteristic of the cube of a planar code, as a state sum.**  Let the
finite type `E` index the enhanced states of the planar code `D`, let `d` be the endomorphism of
`E → F` whose matrix is the incidence matrix of the cube, and let `P i j` be the functions
supported on the enhanced states of height `i` and degree `j`.  Then the alternating sum over
`(i, j)` of `q ^ j` times the dimension of the homology of `d` at `P (i + a) (j + b)` is the sum
over the states `s` of `(-1) ^ (r - a) * q ^ (r - b) * (q + q⁻¹) ^ k`, where `s` has `r`
crossings smoothed by `1` and `k` circles. -/
theorem finsum_negOnePow_finrank_eq_sum (hD : D.IsPlanar)
    (e : E ≃ Σ s : D.State, D.Circle s → Bool) (d : (E → F) →ₗ[F] (E → F))
    (hd : ∀ f y, d f y = ∑ x, f x * ((incidence D (e x) (e y) : ℤ) : F))
    (P : ℤ → ℤ → Submodule F (E → F))
    (hP : ∀ i j, ∀ f : E → F, f ∈ P i j ↔
      ∀ x, f x ≠ 0 → height (e x) = i ∧ qDegree (e x) = j) (a b : ℤ) :
    ∑ᶠ p : ℤ × ℤ, ((p.1.negOnePow : ℤ) *
        (finrank F (cycles d (P (p.1 + a) (p.2 + b)) ⧸
          boundaries d (P (p.1 + a) (p.2 + b)) (P (p.1 + a - 1) (p.2 + b))) : ℤ)) •
          (T p.2 : ℤ[T;T⁻¹]) =
      ∑ s : D.State,
        (((((univ.filter fun c => s c = true).card : ℤ) - a).negOnePow : ℤˣ) : ℤ) •
          (T (((univ.filter fun c => s c = true).card : ℤ) - b) *
            (T 1 + T (-1)) ^ D.numCircles s) := by
  have hmem : ∀ i j, ∀ f : E → F, f ∈ P i j ↔
      ∀ x, f x ≠ 0 → (height (e x), qDegree (e x)) = (i, j) := by
    intro i j f
    rw [hP]
    simp only [Prod.mk.injEq]
  have hdd : ∀ f, d (d f) = 0 :=
    comp_self_of_matrix (fun x y => incidence D (e x) (e y)) d hd (fun x z => by
      rw [← incidence_comp_self hD (e x) (e z)]
      exact Fintype.sum_equiv e _ _ fun y => rfl)
  have hPP : ∀ i j, ∀ f ∈ P i j, d f ∈ P (i + 1) j := by
    intro i j f hf
    rw [hmem] at hf ⊢
    intro y hy
    exact support_of_matrix (fun x y => incidence D (e x) (e y)) d hd
      (fun x => (height (e x), qDegree (e x))) (fun γ => (γ.1 + 1, γ.2))
      (fun x y hxy => by
        obtain ⟨h1, h2⟩ := incidence_ne_zero hD hxy
        rw [h1, h2]) (i, j) f hf y hy
  rw [finsum_negOnePow_finrank_subquotient_shift d (fun x => (height (e x), qDegree (e x))) P
    hmem hdd hPP a b (fun j => (T j : ℤ[T;T⁻¹])), ← sum_enhancedStates D a b]
  exact Fintype.sum_equiv e _ _ fun x => rfl

/-- Only finitely many of the homology groups of the cube of a code, renumbered by shifts `a`
and `b`, are nonzero. -/
theorem finite_setOf_nontrivial (e : E ≃ Σ s : D.State, D.Circle s → Bool)
    (d : (E → F) →ₗ[F] (E → F)) (P : ℤ → ℤ → Submodule F (E → F))
    (hP : ∀ i j, ∀ f : E → F, f ∈ P i j ↔
      ∀ x, f x ≠ 0 → height (e x) = i ∧ qDegree (e x) = j) (a b : ℤ) :
    {p : ℤ × ℤ | Nontrivial (cycles d (P (p.1 + a) (p.2 + b)) ⧸
      boundaries d (P (p.1 + a) (p.2 + b)) (P (p.1 + a - 1) (p.2 + b)))}.Finite :=
  finite_setOf_nontrivial_subquotient_shift d (fun x => (height (e x), qDegree (e x))) P
    (fun i j f => by
      rw [hP]
      simp only [Prod.mk.injEq]) a b

end Euler

section StateSum

/-- The state sum of `KhovanovB.PlanarCube.finsum_negOnePow_finrank_eq_sum`, with the shifts read
from the signs of the crossings of an oriented code with at least one component, is `q + q⁻¹`
times the Jones polynomial with `-q` substituted for `t ^ (1 / 2)`. -/
theorem sum_states_eq_jones (D : Diagram.PD) (o : D.Orientation) (hc : 0 < D.numComponentsB) :
    ∑ s : D.State,
        (((((univ.filter fun c => s c = true).card : ℤ) -
            ((univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤˣ) : ℤ) •
          (T (((univ.filter fun c => s c = true).card : ℤ) -
              (-((univ.filter fun c => D.sign o c = 1).card : ℤ) +
                2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))) *
            (T 1 + T (-1)) ^ D.numCircles s) =
      (T 1 + T (-1)) * eval₂ C (-(isUnit_T (R := ℤ) 1).unit) (LinkPoly.jones D o) := by
  rw [LinkPoly.mul_eval₂_neg_jones D o (D.one_le_numCircles hc)]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  · rw [← Int.coe_negOnePow_natCast]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-((univ.filter fun c => D.sign o c = -1).card : ℤ), by push_cast; ring⟩
  · congr 2
    ring

/-- The state sum of `KhovanovB.PlanarCube.finsum_negOnePow_finrank_eq_sum`, with the shifts read
from the signs of the crossings of an oriented code, is the unnormalized Jones polynomial of the
code: the bracket in the variable `q` times `(-1) ^ n₋ * q ^ (n₊ - 2 * n₋)`. -/
theorem sum_states_eq_unnormalizedJones (D : Diagram.PD) (o : D.Orientation) :
    ∑ s : D.State,
        (((((univ.filter fun c => s c = true).card : ℤ) -
            ((univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤˣ) : ℤ) •
          (T (((univ.filter fun c => s c = true).card : ℤ) -
              (-((univ.filter fun c => D.sign o c = 1).card : ℤ) +
                2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))) *
            (T 1 + T (-1)) ^ D.numCircles s) =
      LinkPoly.unnormalizedJones D o := by
  unfold LinkPoly.unnormalizedJones LinkPoly.unnormalizedJonesAt LinkPoly.qBracketAt
  set p := (univ.filter fun c => D.sign o c = 1).card with hp
  set m := (univ.filter fun c => D.sign o c = -1).card with hm
  have hq : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hq' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  rw [hq, hq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  set b := (univ.filter fun c => s c = true).card with hb
  have e0 : ((((b : ℤ) - (m : ℤ)).negOnePow : ℤˣ) : ℤ) = (-1) ^ (m + b) := by
    rw [← Int.coe_negOnePow_natCast]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨-(m : ℤ), by push_cast; ring⟩
  have e1 : (T ((b : ℤ) - (-(p : ℤ) + 2 * (m : ℤ))) : ℤ[T;T⁻¹]) =
      T (p : ℤ) * T (-(2 * (m : ℤ))) * T (b : ℤ) := by
    rw [← T_add, ← T_add]
    congr 1
    ring
  have e2 : (T (-1) : ℤ[T;T⁻¹]) ^ (2 * m) = T (-(2 * (m : ℤ))) := by
    rw [T_pow]
    congr 1
    push_cast
    ring
  have e3 : (-T 1 : ℤ[T;T⁻¹]) ^ b = (-1) ^ b * T b := by
    rw [neg_pow, T_pow, mul_one]
  have e4 : (T 1 : ℤ[T;T⁻¹]) ^ p = T p := by
    rw [T_pow, mul_one]
  rw [e0, e1, e2, e3, e4, zsmul_eq_mul, pow_add]
  push_cast
  ring

/-- The state sum of `KhovanovB.PlanarCube.finsum_negOnePow_finrank_eq_sum` without shifts is the
Kauffman bracket of the code in the variable `q`. -/
theorem sum_states_eq_qBracket (D : Diagram.PD) :
    ∑ s : D.State,
        (((((univ.filter fun c => s c = true).card : ℤ) - 0).negOnePow : ℤˣ) : ℤ) •
          (T (((univ.filter fun c => s c = true).card : ℤ) - 0) *
            (T 1 + T (-1)) ^ D.numCircles s) =
      LinkPoly.qBracket D := by
  unfold LinkPoly.qBracket LinkPoly.qBracketAt
  have hq : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hq' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [IsUnit.unit_spec, ← T_add]
    simp
  rw [hq, hq']
  refine Finset.sum_congr rfl fun s _ => ?_
  have e3 : (-T 1 : ℤ[T;T⁻¹]) ^ (univ.filter fun c => s c = true).card =
      (-1) ^ (univ.filter fun c => s c = true).card *
        T ((univ.filter fun c => s c = true).card : ℤ) := by
    rw [neg_pow, T_pow, mul_one]
  rw [sub_zero, Int.coe_negOnePow_natCast, e3, zsmul_eq_mul, mul_assoc]
  push_cast
  rfl

/-- On a code without components, the state sum of
`KhovanovB.PlanarCube.finsum_negOnePow_finrank_eq_sum` with the shifts read from the signs of the
crossings is `1`. -/
theorem sum_states_eq_one (D : Diagram.PD) (o : D.Orientation) (hc : D.numComponentsB = 0) :
    ∑ s : D.State,
        (((((univ.filter fun c => s c = true).card : ℤ) -
            ((univ.filter fun c => D.sign o c = -1).card : ℤ)).negOnePow : ℤˣ) : ℤ) •
          (T (((univ.filter fun c => s c = true).card : ℤ) -
              (-((univ.filter fun c => D.sign o c = 1).card : ℤ) +
                2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ))) *
            (T 1 + T (-1)) ^ D.numCircles s) = (1 : ℤ[T;T⁻¹]) := by
  obtain ⟨h0, hl⟩ := (D.numComponents_eq_zero_iff).1 hc
  have hempty : IsEmpty D.Crossing := by
    unfold Diagram.PD.Crossing
    rw [h0]
    infer_instance
  have hcirc : ∀ s : D.State, D.numCircles s = 0 := by
    intro s
    have hdart : IsEmpty D.Dart := inferInstance
    have h2 : IsEmpty (Quotient (StateCircles.circleSetoid D.edge (D.smooth s))) :=
      ⟨fun q => Quotient.inductionOn q fun d => hdart.false d⟩
    rw [Diagram.PD.numCircles_eq, StateCircles.numCircles, hl]
    simp
  have hfil : ∀ (p : D.Crossing → Prop) [DecidablePred p], (univ.filter p).card = 0 := by
    intro p _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun c => (hempty.false c).elim
  simp only [hcirc, hfil, pow_zero, mul_one, Nat.cast_zero, sub_zero, neg_zero, mul_zero, add_zero,
    Int.negOnePow_zero, Units.val_one, one_smul, T_zero]
  have : Unique D.State := Pi.uniqueOfIsEmpty _
  rw [Fintype.sum_unique]

end StateSum

end PlanarCube

end KhovanovB
