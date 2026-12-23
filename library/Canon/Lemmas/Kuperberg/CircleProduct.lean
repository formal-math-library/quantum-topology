/-
Products along lists of crossings: linearity in one crossing, and the multilinear form of a
family of circles.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.Convolution
import Canon.Lemmas.Hopf.GroupSum

/-!
# Ordered products along circles

A family of circles on a finite set `X` of crossings is given as a list; each circle is a pair
`(d, c)` of a decoration `d` and the list `c` of the crossings on it. When every crossing
carries an element `m x` of an algebra `A`, and every decoration `d` gives a linear form `φ d`
on `A`, the family has the weight

`∏ over the circles (d, c) of φ d (∏ over x in c, in order, of m x)`.

This file shows that the weight is linear in `m x` for each crossing `x` that occurs exactly
once in the family, and packages it as a multilinear map when every crossing occurs exactly
once. Everything is stated for the bare expression
`(circles.map fun c => φ c.1 (c.2.map m).prod).prod`.

The last section evaluates such products in the group algebra of a finite group: convolution
products of coordinate forms at a group element and at the sum of the group, and products of
group elements under the antipode.
-/

open Function

namespace Kuperberg

variable {k : Type*} [CommSemiring k] {X D : Type*}

section slot

variable {A : Type*} [Semiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]

/-- A list in which `x` occurs exactly once splits as `l₁ ++ x :: l₂` with `x` in neither
part. -/
theorem exists_split_of_count_eq_one [DecidableEq X] {l : List X} {x : X} (h : l.count x = 1) :
    ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ x ∉ l₁ ∧ x ∉ l₂ := by
  have hx : x ∈ l := List.count_pos_iff.mp (by omega)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
  refine ⟨l₁, l₂, rfl, ?_, ?_⟩
  · intro h1
    have := List.count_pos_iff.mpr h1
    simp [List.count_append] at h
    omega
  · intro h2
    have := List.count_pos_iff.mpr h2
    simp [List.count_append] at h
    omega

/-- Changing a function at `x` does not change its values along a list avoiding `x`. -/
theorem map_update_of_notMem [DecidableEq X] {B : Type*} {l : List X} {x : X} (hx : x ∉ l)
    (m : X → B) (a : B) : l.map (update m x a) = l.map m := by
  apply List.map_congr_left
  intro y hy
  rw [update_of_ne]
  rintro rfl
  exact hx hy

omit [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] in
/-- Along a list in which `x` occurs exactly once, the ordered product of the values of `m`
with the value at `x` replaced by `a` is `p * a * q` for fixed `p`, `q`. -/
theorem prod_map_update_of_count_eq_one [DecidableEq X] {l : List X} {x : X}
    (h : l.count x = 1) (m : X → A) :
    ∃ p q : A, ∀ a : A, (l.map (update m x a)).prod = p * a * q := by
  obtain ⟨l₁, l₂, rfl, h1, h2⟩ := exists_split_of_count_eq_one h
  refine ⟨(l₁.map m).prod, (l₂.map m).prod, fun a => ?_⟩
  simp [map_update_of_notMem h1, map_update_of_notMem h2, mul_assoc]

omit [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] in
/-- The weight of a family of circles does not depend on the value at a crossing that lies on
none of them. -/
theorem circles_update_of_notMem [DecidableEq X] (φ : D → A → k)
    {circles : List (D × List X)} {x : X} (hx : x ∉ (circles.map Prod.snd).flatten)
    (m : X → A) (a : A) :
    (circles.map fun c => φ c.1 (c.2.map (update m x a)).prod).prod =
      (circles.map fun c => φ c.1 (c.2.map m).prod).prod := by
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [map_update_of_notMem]
  intro hxc
  exact hx (List.mem_flatten.mpr ⟨c.2, List.mem_map.mpr ⟨c, hc, rfl⟩, hxc⟩)

/-- The weight of a family of circles is a linear function of the value at a crossing that
occurs exactly once in the family. -/
theorem circles_update_eq_linear [DecidableEq X] {φ : D → A → k}
    (hφ : ∀ d, IsLinearMap k (φ d)) {circles : List (D × List X)}
    {x : X} (hx : (circles.map Prod.snd).flatten.count x = 1) (m : X → A) :
    ∃ ψ : A →ₗ[k] k, ∀ a : A,
      (circles.map fun c => φ c.1 (c.2.map (update m x a)).prod).prod = ψ a := by
  induction circles with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.map_cons, List.flatten_cons, List.count_append] at hx
    by_cases hc : c.2.count x = 0
    · have hcs : (cs.map Prod.snd).flatten.count x = 1 := by omega
      obtain ⟨ψ, hψ⟩ := ih hcs
      have hxc : x ∉ c.2 := fun h => by
        have := List.count_pos_iff.mpr h
        omega
      refine ⟨φ c.1 (c.2.map m).prod • ψ, fun a => ?_⟩
      rw [List.map_cons, List.prod_cons, hψ, map_update_of_notMem hxc]
      simp
    · have hc1 : c.2.count x = 1 := by omega
      have hcs : x ∉ (cs.map Prod.snd).flatten := fun h => by
        have := List.count_pos_iff.mpr h
        omega
      obtain ⟨p, q, hpq⟩ := prod_map_update_of_count_eq_one hc1 m
      refine ⟨(cs.map fun c => φ c.1 (c.2.map m).prod).prod •
        ((hφ c.1).mk' _ ∘ₗ LinearMap.mulLeft k p ∘ₗ LinearMap.mulRight k q), fun a => ?_⟩
      rw [List.map_cons, List.prod_cons, hpq, circles_update_of_notMem φ hcs]
      simp [mul_comm, mul_assoc]

end slot

/-- Applying a map in every slot to a tuple changed at `x` is the same as changing the tuple
of images at `x`. -/
theorem apply_update_slot [DecidableEq X] {V B : Type*} (g : X → V → B) (h : X → V) (x : X)
    (u : V) : (fun y => g y (update h x u y)) = update (fun y => g y (h y)) x (g x u) := by
  funext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

section form

variable {A : Type*} [Semiring A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  {V : Type*} [AddCommMonoid V] [Module k V] [dX : DecidableEq X]

/-- The multilinear form of a family of decorated circles in which every crossing occurs exactly
once: the crossing `x` carries a vector `h x`, which a linear map `g x` turns into an element of
the algebra `A`; a circle with decoration `d` contributes the linear form `φ d` of the ordered
product of its elements, and the contributions are multiplied. -/
noncomputable def circleForm (φ : D → A → k) (hφ : ∀ d, IsLinearMap k (φ d))
    (circles : List (D × List X)) (hc : ∀ x, (circles.map Prod.snd).flatten.count x = 1)
    (g : X → V →ₗ[k] A) : MultilinearMap k (fun _ : X => V) k where
  toFun h := (circles.map fun c => φ c.1 (c.2.map fun x => g x (h x)).prod).prod
  map_update_add' := by
    intro inst h x v w
    obtain rfl : inst = dX := Subsingleton.elim _ _
    obtain ⟨ψ, hψ⟩ := circles_update_eq_linear hφ (hc x) (fun y => g y (h y))
    simp only [apply_update_slot (fun y => ⇑(g y)), hψ, map_add]
  map_update_smul' := by
    intro inst h x c v
    obtain rfl : inst = dX := Subsingleton.elim _ _
    obtain ⟨ψ, hψ⟩ := circles_update_eq_linear hφ (hc x) (fun y => g y (h y))
    simp only [apply_update_slot (fun y => ⇑(g y)), hψ, map_smul]

@[simp]
theorem circleForm_apply (φ : D → A → k) (hφ : ∀ d, IsLinearMap k (φ d))
    (circles : List (D × List X)) (hc : ∀ x, (circles.map Prod.snd).flatten.count x = 1)
    (g : X → V →ₗ[k] A) (h : X → V) :
    circleForm φ hφ circles hc g h =
      (circles.map fun c => φ c.1 (c.2.map fun x => g x (h x)).prod).prod :=
  rfl

end form

section GroupAlgebra

open WithConv Module

variable {G : Type*}

/-- In a group algebra the convolution product of coordinate forms, evaluated at a group
element, is the product of the coordinates. -/
theorem prod_coord_single [Monoid G] [DecidableEq G] (l : List G) (h : G) :
    ((l.map fun g => toConv ((MonoidAlgebra.basis G k).coord g)).prod)
        (MonoidAlgebra.single h 1) = if ∀ g ∈ l, g = h then 1 else 0 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, LinearMap.convMul_apply, MonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.lsingle_apply]
    rw [ih]
    have hc : (MonoidAlgebra.basis G k).coord g (MonoidAlgebra.single h 1) =
        if g = h then 1 else 0 := by
      rw [Basis.coord_apply]
      change (MonoidAlgebra.single h (1 : k)).coeff g = _
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      simp [eq_comm]
    rw [hc]
    by_cases hg : g = h <;> simp [hg]

/-- A product of indicators over a list is the indicator of the conjunction. -/
theorem prod_map_ite {α : Type*} (P : α → Prop) [DecidablePred P] (l : List α)
    [Decidable (∀ c ∈ l, P c)] :
    (l.map fun c => if P c then (1 : k) else 0).prod = if ∀ c ∈ l, P c then 1 else 0 := by
  by_cases h : ∀ c ∈ l, P c
  · rw [if_pos h]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact if_pos (h c hc)
  · rw [if_neg h]
    push Not at h
    obtain ⟨c, hc, hPc⟩ := h
    exact List.prod_eq_zero (List.mem_map.2 ⟨c, hc, if_neg hPc⟩)

/-- In a group algebra the convolution product of the coordinate forms along a non-empty list,
evaluated at the sum of the group, is `1` if all indices agree and `0` otherwise. -/
theorem prod_coord_groupSum [Group G] [DecidableEq G] [Fintype G] (a : X → G) (c : List X) (hc : c ≠ [])
    [Decidable (∀ x ∈ c, ∀ y ∈ c, a x = a y)] :
    ((c.map fun x => toConv ((MonoidAlgebra.basis G k).coord (a x))).prod)
        (Hopf.groupSum k G) = if ∀ x ∈ c, ∀ y ∈ c, a x = a y then 1 else 0 := by
  have h1 : (c.map fun x => toConv ((MonoidAlgebra.basis G k).coord (a x))) =
      (c.map a).map fun g => toConv ((MonoidAlgebra.basis G k).coord g) := by
    rw [List.map_map]
    rfl
  rw [h1]
  unfold Hopf.groupSum
  rw [map_sum]
  simp_rw [prod_coord_single]
  obtain ⟨x₀, c', rfl⟩ := List.exists_cons_of_ne_nil hc
  by_cases hall : ∀ x ∈ x₀ :: c', ∀ y ∈ x₀ :: c', a x = a y
  · rw [if_pos hall, Finset.sum_eq_single (a x₀)]
    · rw [if_pos]
      intro g hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      exact hall x hx x₀ (List.mem_cons_self ..)
    · intro h _ hne
      rw [if_neg]
      intro hh
      exact hne (hh (a x₀) (List.mem_map.2 ⟨x₀, List.mem_cons_self .., rfl⟩)).symm
    · intro hx
      exact absurd (Finset.mem_univ _) hx
  · rw [if_neg hall]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    intro hh
    refine hall fun x hx y hy => ?_
    rw [hh (a x) (List.mem_map.2 ⟨x, hx, rfl⟩), hh (a y) (List.mem_map.2 ⟨y, hy, rfl⟩)]

/-- In a group algebra a product of group elements, each possibly under the antipode, is the
group element of the signed product. -/
theorem prod_signed_single [Group G] (a : X → G) (ε : X → ℤˣ) (c : List X) :
    (c.map fun x => (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k)
        ((MonoidAlgebra.basis G k) (a x))).prod =
      MonoidAlgebra.single (c.map fun x => a x ^ ((ε x : ℤˣ) : ℤ)).prod (1 : k) := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
    rcases Int.units_eq_one_or (ε x) with hx | hx
    · simp [hx, MonoidAlgebra.single_mul_single]
    · simp [hx, MonoidAlgebra.single_mul_single, MonoidAlgebra.antipode_single]

end GroupAlgebra

end Kuperberg
