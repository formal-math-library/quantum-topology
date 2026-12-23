import Canon.Lemmas.GroupAlgebra.Augmentation
import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The associated graded ring of a group algebra

The powers `I ^ n` of the augmentation ideal of a group algebra `k[G]` form a multiplicative
filtration. The series `∑ x_n T ^ n` with `x_n ∈ I ^ n` form a ring, the completed Rees ring of
the filtration, and those with `x_n ∈ I ^ (n + 1)` form a two-sided ideal of it. The quotient
`GroupAlgebra.Gr k G` is the product over `n` of the quotients `I ^ n / I ^ (n + 1)`, with the
multiplication induced by that of `k[G]`: the completed associated graded ring.

The class `GroupAlgebra.cls k G d x` of an element `x` of `I ^ d` vanishes exactly when `x` lies
in `I ^ (d + 1)`. The classes `GroupAlgebra.gen k G g` of the elements `g - 1` in degree one
are additive in `g`, they generate the associated graded ring in the sense that the class of
any element of `I ^ d` is a combination of products of `d` of them, and the classes of
commuting group elements commute.
-/

open MonoidAlgebra PowerSeries

namespace GroupAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The powers of the augmentation ideal form a multiplicative filtration: `1 ∈ I ^ 0` and
`I ^ a * I ^ b ≤ I ^ (a + b)`. -/
instance augPow.gradedMonoid : SetLike.GradedMonoid (augPow k G) where
  one_mem := Submodule.mem_top
  mul_mem _ _ _ _ hx hy := mul_mem_augPow_add hx hy

/-- The two-sided ideal of the completed Rees ring of the filtration by the powers of the
augmentation ideal formed by the series whose term of degree `n` lies in the `(n + 1)`-st
power. -/
noncomputable def reesIdeal : Ideal ↥(GradedCompletion (augPow k G)) where
  carrier := {x | ∀ n, GradedCompletion.component (augPow k G) n x ∈ augPow k G (n + 1)}
  add_mem' := fun hx hy n => by
    rw [map_add]
    exact add_mem (hx n) (hy n)
  zero_mem' := fun n => by
    rw [map_zero]
    exact zero_mem _
  smul_mem' := fun c x hx n => by
    rw [smul_eq_mul, GradedCompletion.component_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have h := mul_mem_augPow_add (GradedCompletion.component_mem p.1 c) (hx p.2)
    rwa [← add_assoc, Finset.mem_antidiagonal.1 hp] at h

variable {k G}

/-- A series lies in `reesIdeal k G` if and only if its term of degree `n` lies in
`I ^ (n + 1)` for every `n`. -/
theorem mem_reesIdeal {x : ↥(GradedCompletion (augPow k G))} :
    x ∈ reesIdeal k G ↔
      ∀ n, GradedCompletion.component (augPow k G) n x ∈ augPow k G (n + 1) :=
  Iff.rfl

variable (k G)

/-- The ideal `reesIdeal k G` is two-sided. -/
instance reesIdeal.isTwoSided : (reesIdeal k G).IsTwoSided where
  mul_mem_of_left := fun {x} c hx n => by
    rw [GradedCompletion.component_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have h := mul_mem_augPow_add (hx p.1) (GradedCompletion.component_mem p.2 c)
    rwa [add_right_comm, Finset.mem_antidiagonal.1 hp] at h

/-- The completed associated graded ring of the group algebra `k[G]` for the filtration by the
powers of the augmentation ideal. -/
abbrev Gr : Type _ :=
  ↥(GradedCompletion (augPow k G)) ⧸ reesIdeal k G

/-- The class in the associated graded ring of an element of the `d`-th power of the
augmentation ideal, placed in degree `d`. -/
noncomputable def cls (d : ℕ) : ↥(augPow k G d) →ₗ[k] Gr k G :=
  (Ideal.Quotient.mkₐ k (reesIdeal k G)).toLinearMap ∘ₗ
    GradedCompletion.ofHomogeneous (augPow k G) d

variable {k G}

/-- The class of an element of `I ^ d` vanishes if and only if the element lies in
`I ^ (d + 1)`. -/
theorem cls_eq_zero_iff {d : ℕ} (x : ↥(augPow k G d)) :
    cls k G d x = 0 ↔ (x : MonoidAlgebra k G) ∈ augPow k G (d + 1) := by
  change Ideal.Quotient.mk (reesIdeal k G) _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_reesIdeal]
  constructor
  · intro h
    have := h d
    rwa [GradedCompletion.component_ofHomogeneous_self] at this
  · intro h n
    rw [GradedCompletion.component_ofHomogeneous]
    split_ifs with hn
    · exact hn ▸ h
    · exact zero_mem _

/-- Two elements of `I ^ d` have the same class if and only if they differ by an element of
`I ^ (d + 1)`. -/
theorem cls_eq_cls_iff {d : ℕ} (x y : ↥(augPow k G d)) :
    cls k G d x = cls k G d y ↔
      (x : MonoidAlgebra k G) - (y : MonoidAlgebra k G) ∈ augPow k G (d + 1) := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero_iff]
  rfl

/-- The class only depends on the element, not on the proof of membership. -/
theorem cls_congr {d e : ℕ} (h : d = e) (x : ↥(augPow k G d)) :
    cls k G d x = cls k G e ⟨x, h ▸ x.2⟩ := by
  subst h
  rfl

/-- The product of the classes of `x ∈ I ^ a` and `y ∈ I ^ b` is the class of `x * y`. -/
theorem cls_mul_cls {a b : ℕ} (x : ↥(augPow k G a)) (y : ↥(augPow k G b)) :
    cls k G a x * cls k G b y =
      cls k G (a + b) ⟨(x : MonoidAlgebra k G) * y, mul_mem_augPow_add x.2 y.2⟩ := by
  change Ideal.Quotient.mk (reesIdeal k G) _ * Ideal.Quotient.mk (reesIdeal k G) _ =
    Ideal.Quotient.mk (reesIdeal k G) _
  rw [← map_mul]
  congr 1
  exact Subtype.ext (monomial_mul_monomial a b _ _)

/-- The class of `1` in degree zero is `1`. -/
theorem cls_zero_one : cls k G 0 ⟨1, Submodule.mem_top⟩ = 1 := by
  change Ideal.Quotient.mk (reesIdeal k G) _ = 1
  rw [← map_one (Ideal.Quotient.mk (reesIdeal k G))]
  congr 1
  exact Subtype.ext ((monomial_zero_eq_C_apply (1 : MonoidAlgebra k G)).trans (map_one C))

variable (k G)

/-- The class in degree one of `g - 1`, for an element `g` of the group. -/
noncomputable def gen (g : G) : Gr k G :=
  cls k G 1 ⟨single g 1 - 1, (augPow_one k G).symm ▸ single_sub_one_mem g⟩

variable {k G}

/-- The class of `g h - 1` is the sum of the classes of `g - 1` and `h - 1`. -/
theorem gen_mul (g h : G) : gen k G (g * h) = gen k G g + gen k G h := by
  rw [gen, gen, gen, ← map_add, cls_eq_cls_iff]
  have h1 : (single (g * h) (1 : k) - 1) - ((single g (1 : k) - 1) + (single h (1 : k) - 1)) =
      (single g (1 : k) - 1) * (single h (1 : k) - 1) := by
    rw [sub_mul, mul_sub, mul_sub, single_mul_single, mul_one, one_mul, one_mul, mul_one]
    abel
  change (single (g * h) (1 : k) - 1) - ((single g (1 : k) - 1) + (single h (1 : k) - 1)) ∈ _
  rw [h1]
  exact mul_mem_augPow_succ (single_sub_one_mem g)
    ((augPow_one k G).symm ▸ single_sub_one_mem h)

/-- The class of `1 - 1` is zero. -/
@[simp]
theorem gen_one : gen k G 1 = 0 := by
  have h := gen_mul (k := k) (1 : G) 1
  rw [mul_one] at h
  exact left_eq_add.1 h

/-- The class of `g⁻¹ - 1` is the negative of the class of `g - 1`. -/
theorem gen_inv (g : G) : gen k G g⁻¹ = -gen k G g := by
  have h := gen_mul (k := k) g g⁻¹
  rw [mul_inv_cancel, gen_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- The element `1 - g⁻¹` of the group algebra lies in the augmentation ideal. -/
theorem one_sub_single_inv_mem (g : G) : 1 - single g⁻¹ (1 : k) ∈ augPow k G 1 := by
  rw [augPow_one, ← neg_sub]
  exact neg_mem (single_sub_one_mem g⁻¹)

/-- The class of `1 - g⁻¹` in degree one is the class of `g - 1`. -/
theorem cls_one_sub_single_inv (g : G) :
    cls k G 1 ⟨1 - single g⁻¹ 1, one_sub_single_inv_mem g⟩ = gen k G g := by
  have h : (⟨1 - single g⁻¹ 1, one_sub_single_inv_mem g⟩ : ↥(augPow k G 1)) =
      -⟨single g⁻¹ 1 - 1, (augPow_one k G).symm ▸ single_sub_one_mem g⁻¹⟩ :=
    Subtype.ext (neg_sub _ _).symm
  rw [h, map_neg]
  change -gen k G g⁻¹ = _
  rw [gen_inv, neg_neg]

/-- Conjugate elements of the group have the same class in degree one. -/
theorem gen_conj (q g : G) : gen k G (q * g * q⁻¹) = gen k G g := by
  rw [gen_mul, gen_mul, gen_inv]
  abel

/-- The product of the classes of `g - 1` and `h - 1` is the class of `(g - 1) (h - 1)`. -/
theorem gen_mul_gen (g h : G) :
    gen k G g * gen k G h = cls k G 2 ⟨(single g 1 - 1) * (single h 1 - 1),
      mul_mem_augPow_succ (single_sub_one_mem g)
        ((augPow_one k G).symm ▸ single_sub_one_mem h)⟩ := by
  rw [gen, gen, cls_mul_cls]

/-- The classes of commuting elements of the group commute. -/
theorem commute_gen {g h : G} (hc : Commute g h) : Commute (gen k G g) (gen k G h) := by
  have h1 : Commute (single g (1 : k)) (single h (1 : k)) := by
    change single g (1 : k) * single h (1 : k) = single h (1 : k) * single g (1 : k)
    rw [single_mul_single, single_mul_single, hc.eq]
  have h2 : (single g (1 : k) - 1) * (single h (1 : k) - 1) =
      (single h (1 : k) - 1) * (single g (1 : k) - 1) :=
    ((h1.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)).eq
  change gen k G g * gen k G h = gen k G h * gen k G g
  rw [gen_mul_gen, gen_mul_gen]
  congr 1
  exact Subtype.ext h2

/-- The augmentation ideal, as a module, is spanned by the elements `g - 1`. -/
theorem top_eq_span_single_sub_one :
    (⊤ : Submodule k ↥(augPow k G 1)) = Submodule.span k (Set.range fun g : G =>
      (⟨single g 1 - 1, (augPow_one k G).symm ▸ single_sub_one_mem g⟩ : ↥(augPow k G 1))) := by
  apply Submodule.map_injective_of_injective (augPow k G 1).injective_subtype
  rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
  exact (augPow_one k G).trans (augSub_eq_span k G)

/-- The class of an element of the augmentation ideal is a combination of the classes of the
elements `g - 1`. -/
theorem cls_one_mem_span (x : ↥(augPow k G 1)) :
    cls k G 1 x ∈ Submodule.span k (Set.range (gen k G)) := by
  have h : Submodule.map (cls k G 1) ⊤ ≤ Submodule.span k (Set.range (gen k G)) := by
    rw [top_eq_span_single_sub_one, Submodule.map_span, ← Set.range_comp]
    exact le_of_eq rfl
  exact h (Submodule.mem_map_of_mem Submodule.mem_top)

/-- The class in degree zero of a scalar is that scalar. -/
theorem cls_zero_algebraMap (a : k) :
    cls k G 0 ⟨algebraMap k _ a, Submodule.mem_top⟩ = algebraMap k (Gr k G) a := by
  have h : (⟨algebraMap k _ a, Submodule.mem_top⟩ : ↥(augPow k G 0)) =
      a • ⟨1, Submodule.mem_top⟩ := Subtype.ext (Algebra.algebraMap_eq_smul_one a)
  rw [h, map_smul, cls_zero_one, Algebra.algebraMap_eq_smul_one]

/-- The class of a sum. -/
theorem cls_add (d : ℕ) (y z : MonoidAlgebra k G) (hy : y ∈ augPow k G d)
    (hz : z ∈ augPow k G d) (hyz : y + z ∈ augPow k G d) :
    cls k G d ⟨y + z, hyz⟩ = cls k G d ⟨y, hy⟩ + cls k G d ⟨z, hz⟩ :=
  map_add (cls k G d) (⟨y, hy⟩ : ↥(augPow k G d)) (⟨z, hz⟩ : ↥(augPow k G d))

/-- The class of a product of an element of `I` and an element of `I ^ d`. -/
theorem cls_succ (d : ℕ) (a b : MonoidAlgebra k G) (ha : a ∈ augPow k G 1)
    (hb : b ∈ augPow k G d) (hx : a * b ∈ augPow k G (d + 1)) :
    cls k G (d + 1) ⟨a * b, hx⟩ = cls k G 1 ⟨a, ha⟩ * cls k G d ⟨b, hb⟩ := by
  have h1 := cls_mul_cls (⟨a, ha⟩ : ↥(augPow k G 1)) (⟨b, hb⟩ : ↥(augPow k G d))
  have h2 := cls_congr (Nat.add_comm 1 d)
    (⟨a * b, mul_mem_augPow_add ha hb⟩ : ↥(augPow k G (1 + d)))
  exact (h1.trans h2).symm

/-- The class of an element of `I ^ d` is a combination of products of `d` classes of elements
`g - 1`. -/
theorem cls_mem_span_pow (d : ℕ) (x : MonoidAlgebra k G) (hx : x ∈ augPow k G d) :
    cls k G d ⟨x, hx⟩ ∈ Submodule.span k (Set.range (gen k G)) ^ d := by
  induction d generalizing x with
  | zero =>
    have h : cls k G 0 ⟨x, hx⟩ = cls k G 0 ⟨algebraMap k _ (aug k G x), Submodule.mem_top⟩ := by
      rw [cls_eq_cls_iff]
      change x - algebraMap k _ (aug k G x) ∈ augPow k G 1
      rw [augPow_one, mem_augSub, map_sub, AlgHom.commutes]
      exact sub_self _
    rw [h, cls_zero_algebraMap, pow_zero]
    exact Submodule.algebraMap_mem _
  | succ d ih =>
    have key : ∀ y (_ : y ∈ augSub k G * augPow k G d) (hy' : y ∈ augPow k G (d + 1)),
        cls k G (d + 1) ⟨y, hy'⟩ ∈ Submodule.span k (Set.range (gen k G)) ^ (d + 1) := by
      intro y hy
      induction hy using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        intro hy'
        rw [cls_succ d a b ((augPow_one k G).symm ▸ ha) hb hy', pow_succ']
        exact Submodule.mul_mem_mul (cls_one_mem_span _) (ih b hb)
      | add y hy z hz ihy ihz =>
        intro hy'
        have hy1 : y ∈ augPow k G (d + 1) := by rw [augPow_succ]; exact hy
        have hz1 : z ∈ augPow k G (d + 1) := by rw [augPow_succ]; exact hz
        rw [cls_add (d + 1) y z hy1 hz1 hy']
        exact add_mem (ihy hy1) (ihz hz1)
    exact key x (by rw [← augPow_succ]; exact hx) hx

/-- A linear map on the group algebra that vanishes on `I ^ (d + 1)` induces a linear map on
the associated graded ring, which takes the class of `x ∈ I ^ d` to the value at `x` and
vanishes on the classes of the other degrees. -/
noncomputable def descend (d : ℕ) {V : Type*} [AddCommMonoid V] [Module k V]
    (L : MonoidAlgebra k G →ₗ[k] V) (hL : ∀ x ∈ augPow k G (d + 1), L x = 0) : Gr k G →ₗ[k] V :=
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  (Submodule.liftQ ((reesIdeal k G).restrictScalars k)
    (L ∘ₗ GradedCompletion.component (augPow k G) d) fun _ hx => hL _ (hx d)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (reesIdeal k G)).symm.toLinearMap

/-- The induced map on the class of a series is the value at its term of degree `d`. -/
theorem descend_mk (d : ℕ) {V : Type*} [AddCommMonoid V] [Module k V]
    (L : MonoidAlgebra k G →ₗ[k] V) (hL : ∀ x ∈ augPow k G (d + 1), L x = 0)
    (y : ↥(GradedCompletion (augPow k G))) :
    descend d L hL (Ideal.Quotient.mk (reesIdeal k G) y) =
      L (GradedCompletion.component (augPow k G) d y) :=
  rfl

/-- The induced map on the class of an element of `I ^ d` is the value at that element. -/
theorem descend_cls (d : ℕ) {V : Type*} [AddCommMonoid V] [Module k V]
    (L : MonoidAlgebra k G →ₗ[k] V) (hL : ∀ x ∈ augPow k G (d + 1), L x = 0)
    (x : ↥(augPow k G d)) : descend d L hL (cls k G d x) = L x := by
  change descend d L hL (Ideal.Quotient.mk (reesIdeal k G) _) = _
  rw [descend_mk, GradedCompletion.component_ofHomogeneous_self]

end GroupAlgebra
