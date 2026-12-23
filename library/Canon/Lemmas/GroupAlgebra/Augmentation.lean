import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Ideal.Maps
import Canon.Algebra.AugmentationIdeal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Powers of the augmentation ideal of a group algebra

For a commutative ring `k` and a group `G` we study the augmentation `k[G] → k`, its kernel
`augSub k G` (as a `k`-submodule of `k[G]`) and the descending chain of its powers
`augPow k G n`, with `augPow k G 0 = ⊤`.  These are the filtrations behind the dimension
subgroups of `G`; they are used to show that finite type invariants separate pure braids.

The second part links them to the ideal `MonoidAlgebra.augmentationIdealB`: membership, its
generators `g - 1`, the quotient by it, the uniqueness of the augmentation over the integers,
and the comparison of its powers with the submodules `GroupAlgebra.augPow`.
-/

section

open MonoidAlgebra

namespace GroupAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The augmentation `k[G] → k`, the algebra map sending every group element to `1`. -/
noncomputable def aug : MonoidAlgebra k G →ₐ[k] k := MonoidAlgebra.lift k k G 1

/-- The augmentation of `a • g` is `a`. -/
@[simp]
lemma aug_single (g : G) (a : k) : aug k G (single g a) = a := by
  simp [aug]

/-- The augmentation ideal of `k[G]`, as a `k`-submodule. -/
noncomputable def augSub : Submodule k (MonoidAlgebra k G) := LinearMap.ker (aug k G).toLinearMap

variable {k G}

/-- Membership in the augmentation ideal means vanishing augmentation. -/
lemma mem_augSub {x : MonoidAlgebra k G} : x ∈ augSub k G ↔ aug k G x = 0 := Iff.rfl

/-- `g - 1` lies in the augmentation ideal. -/
lemma single_sub_one_mem (g : G) : single g (1 : k) - 1 ∈ augSub k G := by
  rw [mem_augSub, map_sub, aug_single, map_one, sub_self]

/-- `g - h` lies in the augmentation ideal. -/
lemma single_sub_single_mem (g h : G) : single g (1 : k) - single h (1 : k) ∈ augSub k G := by
  rw [mem_augSub, map_sub, aug_single, aug_single, sub_self]

variable (k G)

/-- The augmentation ideal is spanned over `k` by the elements `g - 1`. -/
lemma augSub_eq_span :
    augSub k G = Submodule.span k (Set.range fun g : G => single g (1 : k) - 1) := by
  apply le_antisymm
  · intro x hx
    have key : ∀ y : MonoidAlgebra k G,
        y - algebraMap k _ (aug k G y) ∈
          Submodule.span k (Set.range fun g : G => single g (1 : k) - 1) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz =>
        have : y + z - algebraMap k (MonoidAlgebra k G) (aug k G (y + z)) =
            (y - algebraMap k _ (aug k G y)) + (z - algebraMap k _ (aug k G z)) := by
          rw [map_add, map_add]; abel
        rw [this]
        exact add_mem hy hz
      | single g a =>
        have : single g a - algebraMap k (MonoidAlgebra k G) (aug k G (single g a)) =
            a • (single g (1 : k) - 1) := by
          rw [aug_single, smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
            Algebra.algebraMap_eq_smul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    have h := key x
    rw [mem_augSub.mp hx, map_zero, sub_zero] at h
    exact h
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact single_sub_one_mem g

variable {k G}

/-- The augmentation ideal is a left ideal. -/
lemma mul_mem_augSub_left (x : MonoidAlgebra k G) {y : MonoidAlgebra k G} (hy : y ∈ augSub k G) :
    x * y ∈ augSub k G := by
  rw [mem_augSub] at hy ⊢
  rw [map_mul, hy, mul_zero]

/-- The augmentation ideal is a right ideal. -/
lemma mul_mem_augSub_right {x : MonoidAlgebra k G} (hx : x ∈ augSub k G) (y : MonoidAlgebra k G) :
    x * y ∈ augSub k G := by
  rw [mem_augSub] at hx ⊢
  rw [map_mul, hx, zero_mul]

variable (k G)

/-- The `n`-th power of the augmentation ideal of `k[G]`, as a `k`-submodule, with the
convention that the zeroth power is the whole algebra. -/
noncomputable def augPow : ℕ → Submodule k (MonoidAlgebra k G)
  | 0 => ⊤
  | n + 1 => augSub k G * augPow n

/-- The zeroth power of the augmentation ideal is the whole algebra. -/
@[simp] lemma augPow_zero : augPow k G 0 = ⊤ := rfl

/-- The recursion defining the powers of the augmentation ideal. -/
lemma augPow_succ (n : ℕ) : augPow k G (n + 1) = augSub k G * augPow k G n := rfl

variable {k G}

/-- An element of the augmentation ideal times an element of its `n`-th power lies in the
`(n + 1)`-st power. -/
lemma mul_mem_augPow_succ {n : ℕ} {x y : MonoidAlgebra k G} (hx : x ∈ augSub k G)
    (hy : y ∈ augPow k G n) : x * y ∈ augPow k G (n + 1) :=
  Submodule.mul_mem_mul hx hy

variable (k G)

/-- The first power of the augmentation ideal is the augmentation ideal. -/
lemma augPow_one : augPow k G 1 = augSub k G := by
  apply le_antisymm
  · rw [augPow_succ, Submodule.mul_le]
    intro x hx y _
    exact mul_mem_augSub_right hx y
  · intro x hx
    have h1 : (1 : MonoidAlgebra k G) ∈ augPow k G 0 := Submodule.mem_top
    have := mul_mem_augPow_succ hx h1
    rwa [mul_one] at this

/-- The powers of the augmentation ideal decrease. -/
lemma augPow_succ_le (n : ℕ) : augPow k G (n + 1) ≤ augPow k G n := by
  induction n with
  | zero => exact le_top
  | succ n ih =>
    rw [augPow_succ k G (n + 1), augPow_succ k G n]
    exact Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha (ih hb)

/-- The powers of the augmentation ideal form a decreasing chain. -/
lemma augPow_antitone : Antitone (augPow k G) := antitone_nat_of_succ_le (augPow_succ_le k G)

/-- Every positive power of the augmentation ideal lies in the augmentation ideal. -/
lemma augPow_le_augSub {n : ℕ} (hn : n ≠ 0) : augPow k G n ≤ augSub k G := by
  rw [← augPow_one]
  exact augPow_antitone k G (Nat.one_le_iff_ne_zero.mpr hn)

variable {k G}

/-- Each power of the augmentation ideal is a right ideal. -/
lemma mul_mem_augPow_right {n : ℕ} {x : MonoidAlgebra k G} (hx : x ∈ augPow k G n)
    (y : MonoidAlgebra k G) : x * y ∈ augPow k G n := by
  induction n generalizing x with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    rw [augPow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (ih hb)
    · intro a b ha hb
      rw [add_mul]
      exact add_mem ha hb

/-- Each power of the augmentation ideal is a left ideal. -/
lemma mul_mem_augPow_left {n : ℕ} (x : MonoidAlgebra k G) {y : MonoidAlgebra k G}
    (hy : y ∈ augPow k G n) : x * y ∈ augPow k G n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    rw [augPow_succ] at hy ⊢
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (mul_mem_augSub_left x ha) hb
    · intro a b ha hb
      rw [mul_add]
      exact add_mem ha hb

/-- The powers of the augmentation ideal are multiplicative. -/
lemma mul_mem_augPow_add {m n : ℕ} {x y : MonoidAlgebra k G} (hx : x ∈ augPow k G m)
    (hy : y ∈ augPow k G n) : x * y ∈ augPow k G (m + n) := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add]
    exact mul_mem_augPow_left x hy
  | succ m ih =>
    rw [Nat.succ_add, augPow_succ]
    rw [augPow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (ih hb)
    · intro a b ha hb
      rw [add_mul]
      exact add_mem ha hb

/-- The augmentation is natural in the group. -/
lemma aug_mapDomain {H : Type*} [Group H] (f : G →* H) (x : MonoidAlgebra k G) :
    aug k H (mapDomainAlgHom k k f x) = aug k G x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g a => simp [mapDomainAlgHom_apply]

/-- A group homomorphism maps the `n`-th power of the augmentation ideal into the `n`-th power
of the augmentation ideal. -/
lemma mapDomain_mem_augPow {H : Type*} [Group H] (f : G →* H) {n : ℕ} {x : MonoidAlgebra k G}
    (hx : x ∈ augPow k G n) : mapDomainAlgHom k k f x ∈ augPow k H n := by
  induction n generalizing x with
  | zero => exact Submodule.mem_top
  | succ n ih =>
    rw [augPow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      refine Submodule.mul_mem_mul ?_ (ih hb)
      rw [mem_augSub, aug_mapDomain]
      exact ha
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

end GroupAlgebra


end

section

/-! ## The ideal `MonoidAlgebra.augmentationIdealB` -/

namespace MonoidAlgebra

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- An element lies in the augmentation ideal exactly when its augmentation vanishes. -/
theorem mem_augmentationIdeal {x : MonoidAlgebra k G} :
    x ∈ augmentationIdealB k G ↔ MonoidAlgebra.lift k k G (1 : G →* k) x = 0 :=
  RingHom.mem_ker

instance augmentationIdealB.isTwoSided : (augmentationIdealB k G).IsTwoSided :=
  inferInstanceAs (RingHom.ker (MonoidAlgebra.lift k k G (1 : G →* k))).IsTwoSided

/-- The augmentation of an element is the sum of its coefficients. -/
theorem lift_one_apply_eq_sum (x : MonoidAlgebra k G) :
    MonoidAlgebra.lift k k G (1 : G →* k) x = x.coeff.sum fun _ a => a := by
  rw [MonoidAlgebra.lift_apply]
  simp

/-- An element lies in the augmentation ideal exactly when its coefficients add up to zero. -/
theorem mem_augmentationIdeal_iff_sum {x : MonoidAlgebra k G} :
    x ∈ augmentationIdealB k G ↔ (x.coeff.sum fun _ a => a) = 0 := by
  rw [mem_augmentationIdeal, lift_one_apply_eq_sum]

/-- The element `g - 1` lies in the augmentation ideal. -/
theorem single_sub_one_mem_augmentationIdeal (g : G) :
    single g (1 : k) - 1 ∈ augmentationIdealB k G :=
  GroupAlgebra.single_sub_one_mem g

/-- Over a nontrivial ring of coefficients, no group element lies in the augmentation ideal. -/
theorem single_one_notMem_augmentationIdeal [Nontrivial k] (g : G) :
    single g (1 : k) ∉ augmentationIdealB k G := by
  rw [mem_augmentationIdeal, MonoidAlgebra.lift_single]
  simp

/-- As a submodule over the coefficients, the augmentation ideal is `GroupAlgebra.augSub`. -/
theorem augmentationIdeal_restrictScalars :
    (augmentationIdealB k G).restrictScalars k = GroupAlgebra.augSub k G :=
  rfl

/-- The augmentation ideal is spanned over the coefficients by the elements `g - 1`. -/
theorem augmentationIdeal_restrictScalars_eq_span :
    (augmentationIdealB k G).restrictScalars k =
      Submodule.span k (Set.range fun g : G => single g (1 : k) - 1) :=
  GroupAlgebra.augSub_eq_span k G

/-- The augmentation ideal is generated, as an ideal, by the elements `g - 1`. -/
theorem augmentationIdeal_eq_span :
    augmentationIdealB k G = Ideal.span (Set.range fun g : G => single g (1 : k) - 1) := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span k (Set.range fun g : G => single g (1 : k) - 1) := by
      rw [← augmentationIdeal_restrictScalars_eq_span]
      exact hx
    refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span
      (Set.range fun g : G => single g (1 : k) - 1)) ?_ ?_ ?_ ?_ hx'
    · intro y hy
      exact Ideal.subset_span hy
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      exact Submodule.add_mem _ hy hz
    · intro a y _ hy
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ hy
  · rw [Ideal.span_le]
    rintro _ ⟨g, rfl⟩
    exact single_sub_one_mem_augmentationIdeal g

/-- The quotient of the group algebra by its augmentation ideal is the ring of coefficients. -/
theorem nonempty_quotient_augmentationIdeal_ringEquiv :
    Nonempty (MonoidAlgebra k G ⧸ augmentationIdealB k G ≃+* k) := by
  have hs : Function.Surjective (MonoidAlgebra.lift k k G (1 : G →* k)).toRingHom := by
    intro a
    refine ⟨single 1 a, ?_⟩
    change MonoidAlgebra.lift k k G (1 : G →* k) (single 1 a) = a
    rw [MonoidAlgebra.lift_single]
    simp
  exact ⟨RingHom.quotientKerEquivOfSurjective hs⟩

/-- Over the integers, the augmentation ideal is the kernel of every ring homomorphism from the
group ring to the integers that sends each group element to `1`. -/
theorem ker_eq_augmentationIdeal_of_forall_single (ε : MonoidAlgebra ℤ G →+* ℤ)
    (hε : ∀ g : G, ε (single g 1) = 1) : RingHom.ker ε = augmentationIdealB ℤ G := by
  have h : ε = (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom := by
    apply MonoidAlgebra.ringHom_ext
    · intro b
      have hb : (single 1 b : MonoidAlgebra ℤ G) = b • (1 : MonoidAlgebra ℤ G) := by
        rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hb, map_zsmul, map_zsmul, map_one, map_one]
    · intro g
      rw [hε g]
      simp [MonoidAlgebra.lift_single]
  rw [h]
  rfl

/-- As submodules over the coefficients, the powers of the augmentation ideal are the
submodules `GroupAlgebra.augPow`. -/
theorem augmentationIdeal_pow_restrictScalars (n : ℕ) :
    (augmentationIdealB k G ^ n).restrictScalars k = GroupAlgebra.augPow k G n := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    rfl
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ, GroupAlgebra.augPow_succ, ← ih,
      ← augmentationIdeal_restrictScalars]
    apply le_antisymm
    · intro x hx
      rw [Submodule.restrictScalars_mem] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · exact Submodule.mul_mem_mul ha hb
      · exact add_mem ha hb
    · rw [Submodule.mul_le]
      intro a ha b hb
      exact Ideal.mul_mem_mul ha hb

/-- The augmentation ideal of the group algebra of a group is zero exactly when the group is
trivial, provided that the ring of coefficients is not. -/
theorem augmentationIdeal_eq_bot_iff [Nontrivial k] :
    augmentationIdealB k G = ⊥ ↔ Subsingleton G := by
  constructor
  · intro h
    refine ⟨fun g g' => ?_⟩
    have hg : single (g * g'⁻¹) (1 : k) - 1 ∈ augmentationIdealB k G :=
      single_sub_one_mem_augmentationIdeal _
    rw [h, Ideal.mem_bot, sub_eq_zero, MonoidAlgebra.one_def] at hg
    have := (MonoidAlgebra.single_left_injective (R := k) one_ne_zero) hg
    exact mul_inv_eq_one.mp this
  · intro h
    rw [augmentationIdeal_eq_span, Ideal.span_eq_bot]
    rintro _ ⟨g, rfl⟩
    change single g (1 : k) - 1 = 0
    rw [Subsingleton.elim g 1, MonoidAlgebra.one_def, sub_self]

end MonoidAlgebra


end
