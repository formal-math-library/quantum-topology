/-
Positivity of the Cartan matrix of a split reductive datum, from the weights of its faithful
representation.
-/
import Mathlib.Algebra.BigOperators.Pi
import Canon.Lemmas.Lie.SplitReductive.Base

/-!
# The Gram matrix of the simple coroots

The trace form of the faithful representation takes integral values on the simple coroots and is
positive on their nonzero integral combinations.  As it is proportional to the value of a simple
root, the Cartan matrix is symmetrised by positive integers to a positive definite matrix.

## Main results

* `Lie.SplitReductive.Chevalley.posDef`: positive definiteness of the symmetrised matrix.
* `Lie.SplitReductive.Chevalley.posDef_mul`: the same after scaling the components.
-/

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Finset

namespace Lie.SplitReductive

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual ℂ H} {S : IsDatum H κ ρ}
  {m : Type*} [Fintype m]

namespace Chevalley

/-- The weights of a representation, with their multiplicities, as seen by the coroots: they
separate, are integral, and their trace form is proportional to the simple root. -/
structure IsWeightFamily (C : Chevalley S α) (ε : m → Module.Dual ℂ H) : Prop where
  separating : ∀ x : H, (∀ a, ε a x = 0) → x = 0
  integral : ∀ a i, ∃ k : ℤ, ε a (C.h i) = k
  trace_eq : ∀ i, ∃ t : ℂ, ∀ x : H, ∑ a, ε a (C.h i) * ε a x = t * α i x

variable {C : Chevalley S α} {ε : m → Module.Dual ℂ H} (W : C.IsWeightFamily ε)

/-- The value of a weight on a coroot. -/
def weightValue (a : m) (i : ι) : ℤ :=
  (W.integral a i).choose

/-- The integral Gram matrix of the coroots. -/
def gram (i j : ι) : ℤ :=
  ∑ a, weightValue W a i * weightValue W a j

omit [Module.Finite ℂ V] in
/-- The value of a weight on a coroot, as a complex number. -/
theorem apply_h_eq_weightValue (a : m) (i : ι) : ε a (C.h i) = (weightValue W a i : ℂ) :=
  (W.integral a i).choose_spec

omit [Module.Finite ℂ V] in
/-- The Gram matrix through the weights. -/
theorem cast_gram (i j : ι) : (gram W i j : ℂ) = ∑ a, ε a (C.h i) * ε a (C.h j) := by
  simp [gram, apply_h_eq_weightValue W]

omit [Module.Finite ℂ V] in
/-- The Gram matrix is symmetric. -/
theorem gram_comm (i j : ι) : gram W i j = gram W j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

include W

/-- The diagonal of the Gram matrix is positive. -/
theorem gram_self_pos (i : ι) : 0 < gram W i i := by
  refine (Finset.sum_nonneg fun a _ => mul_self_nonneg _).lt_of_ne fun h => ?_
  refine (C.triple i).h_ne_zero ?_
  rw [W.separating (C.h i) fun a => ?_]
  · rfl
  have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg (weightValue W b i)).1
    h.symm a (Finset.mem_univ a)
  rw [apply_h_eq_weightValue W, mul_self_eq_zero.1 this, Int.cast_zero]

/-- The Gram matrix is proportional to the Cartan matrix. -/
theorem two_mul_gram (i j : ι) : 2 * gram W i j = gram W i i * C.cartan j i := by
  obtain ⟨t, ht⟩ := W.trace_eq i
  have h1 : (gram W i j : ℂ) = t * C.cartan j i := by rw [cast_gram W, ht, C.apply_h]
  have h2 : (gram W i i : ℂ) = t * 2 := by
    rw [cast_gram W, ht, C.apply_h, C.cartan_self, Int.cast_ofNat]
  have : ((2 * gram W i j : ℤ) : ℂ) = ((gram W i i * C.cartan j i : ℤ) : ℂ) := by
    push_cast
    rw [h1, h2]
    ring
  exact_mod_cast this

/-- The square length of a simple root is inverse to the Gram matrix on every link. -/
theorem length_mul_gram {i j : ι} (h : C.cartan i j ≠ 0) :
    H.dualForm κ (α i) (α i) * (gram W i i : ℂ) = H.dualForm κ (α j) (α j) * (gram W j j : ℂ) := by
  have hg : gram W i i * C.cartan j i = gram W j j * C.cartan i j := by
    rw [← two_mul_gram W, ← two_mul_gram W, gram_comm W]
  have hg' : (gram W i i : ℂ) * C.cartan j i = (gram W j j : ℂ) * C.cartan i j := by
    exact_mod_cast hg
  have hl := C.length_mul_cartan i j
  have h0 : (C.cartan i j : ℂ) ≠ 0 := Int.cast_ne_zero.2 h
  refine mul_right_cancel₀ h0 ?_
  linear_combination (gram W i i : ℂ) * hl + H.dualForm κ (α j) (α j) * hg'

omit W [Fintype m] in
/-- The coroots are independent. -/
theorem linearIndependent_h (C : Chevalley S α) : LinearIndependent ℂ C.h := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have hc' : ∑ j, (c j * (2 / H.dualForm κ (α j) (α j))) • α j = 0 := by
    have e := congrArg (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) hc
    rw [map_sum, map_zero] at e
    refine Eq.trans (Finset.sum_congr rfl fun j _ => LinearMap.ext fun x => ?_) e
    simp [Chevalley.h, IsDatum.corootVec, smul_smul, S.apply_dualVec]
  have h := Fintype.linearIndependent_iff.1 C.isBase.2.2.1 _ hc' i
  exact (mul_eq_zero.1 h).resolve_right (div_ne_zero two_ne_zero (C.length_ne_zero i))

/-- A symmetriser of the Cartan matrix: the product of the other diagonal Gram entries. -/
def symmetriser [DecidableEq ι] (i : ι) : ℤ :=
  ∏ j ∈ univ.erase i, gram W j j

variable [DecidableEq ι]

/-- The symmetriser is positive. -/
theorem symmetriser_pos (i : ι) : 0 < symmetriser W i :=
  Finset.prod_pos fun j _ => gram_self_pos W j

omit [Module.Finite ℂ V] in
/-- The symmetriser times the Gram entry is the product of all of them. -/
theorem symmetriser_mul_gram (i : ι) : symmetriser W i * gram W i i = ∏ j, gram W j j :=
  Finset.prod_erase_mul univ (fun j => gram W j j) (mem_univ i)

/-- The symmetrised Cartan matrix is symmetric. -/
theorem symmetriser_mul_cartan (i j : ι) :
    symmetriser W i * C.cartan i j = symmetriser W j * C.cartan j i := by
  have hg : gram W i i * C.cartan j i = gram W j j * C.cartan i j := by
    rw [← two_mul_gram W, ← two_mul_gram W, gram_comm W]
  have hP : (∏ l, gram W l l) ≠ 0 := (Finset.prod_pos fun l _ => gram_self_pos W l).ne'
  refine mul_right_cancel₀ hP ?_
  calc symmetriser W i * C.cartan i j * ∏ l, gram W l l
      = symmetriser W i * symmetriser W j * (gram W j j * C.cartan i j) := by
        rw [← symmetriser_mul_gram W j]; ring
    _ = symmetriser W j * C.cartan j i * (symmetriser W i * gram W i i) := by rw [← hg]; ring
    _ = _ := by rw [symmetriser_mul_gram W i]

/-- **The symmetrised Cartan matrix is positive definite.** -/
theorem posDef {y : ι → ℤ} (hy : y ≠ 0) :
    0 < ∑ i, ∑ j, symmetriser W i * C.cartan i j * (y i * y j) := by
  set x : ι → ℤ := fun i => symmetriser W i * y i
  have hP : 0 < ∏ l, gram W l l := Finset.prod_pos fun l _ => gram_self_pos W l
  have hG : 2 * ∑ i, ∑ j, x i * x j * gram W i j =
      (∏ l, gram W l l) * ∑ i, ∑ j, symmetriser W i * C.cartan i j * (y i * y j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← symmetriser_mul_gram W j, gram_comm W i j]
    linear_combination (symmetriser W i * y i * symmetriser W j * y j) * two_mul_gram W j i
  have hsq : ∑ i, ∑ j, x i * x j * gram W i j = ∑ a, (∑ i, x i * weightValue W a i) ^ 2 := by
    simp only [gram, sq, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  have hpos : 0 < ∑ a, (∑ i, x i * weightValue W a i) ^ 2 := by
    refine (Finset.sum_nonneg fun a _ => sq_nonneg _).lt_of_ne fun h => hy ?_
    have hzero : ∑ i, (x i : ℂ) • C.h i = 0 := W.separating _ fun a => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        sq_nonneg (∑ i, x i * weightValue W b i)).1 h.symm a (Finset.mem_univ a)
      simp only [map_sum, map_smul, smul_eq_mul, apply_h_eq_weightValue W]
      exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 this
    funext i
    have := Fintype.linearIndependent_iff.1 (linearIndependent_h C) _ hzero i
    exact (mul_eq_zero.1 (Int.cast_eq_zero.1 this)).resolve_left (symmetriser_pos W i).ne'
  rw [← hsq] at hpos
  by_contra hle
  have := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.1 hle)
  omega

/-- **Scaling the components keeps positive definiteness.** -/
theorem posDef_mul {μ : ι → ℤ} (hμ : ∀ i, 0 < μ i)
    (hlink : ∀ i j, C.cartan i j ≠ 0 → μ i = μ j) {y : ι → ℤ} (hy : y ≠ 0) :
    0 < ∑ i, ∑ j, μ i * symmetriser W i * C.cartan i j * (y i * y j) := by
  let part : ℤ → ι → ℤ := fun v i => if μ i = v then y i else 0
  have hsum : ∑ i, ∑ j, μ i * symmetriser W i * C.cartan i j * (y i * y j) =
      ∑ v ∈ univ.image μ, v * ∑ i, ∑ j, symmetriser W i * C.cartan i j * (part v i * part v j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := univ.image μ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := univ.image μ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (μ i) (fun v _ hv => by simp [part, Ne.symm hv])
      (fun h => absurd (Finset.mem_image_of_mem μ (mem_univ i)) h)]
    by_cases hij : C.cartan i j = 0
    · simp [hij]
    · simp [part, hlink i j hij]
      ring
  rw [hsum]
  refine Finset.sum_pos' (fun v hv => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    refine mul_nonneg (hμ i).le ?_
    by_cases h : part (μ i) = 0
    · simp [h]
    · exact (posDef W h).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine ⟨μ i, Finset.mem_image_of_mem μ (mem_univ i), mul_pos (hμ i) (posDef W fun h => hi ?_)⟩
    simpa [part] using congrFun h i

/-- A nonzero combination with natural coefficients is positive on the coroot of one of its
simple roots. -/
theorem exists_pos_apply_h {c : ι → ℕ} (hc : c ≠ 0) :
    ∃ i, c i ≠ 0 ∧ 0 < ∑ j, C.cartan i j * c j := by
  by_contra! h
  have h0 : ∑ i, ∑ j, symmetriser W i * C.cartan i j * ((c i : ℤ) * c j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    by_cases hi : c i = 0
    · simp [hi]
    calc ∑ j, symmetriser W i * C.cartan i j * ((c i : ℤ) * c j)
        = symmetriser W i * (c i : ℤ) * ∑ j, C.cartan i j * c j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (symmetriser_pos W i).le (Int.natCast_nonneg _)) (h i hi)
  refine absurd h0 (not_le.2 (posDef W fun e => hc ?_))
  funext i
  exact Int.natCast_eq_zero.1 (congrFun e i)

end Chevalley

end Lie.SplitReductive
