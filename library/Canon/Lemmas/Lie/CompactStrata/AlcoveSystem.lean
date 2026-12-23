/-
The closed alcove of a Weyl group acting on a torus.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The closed alcove as a fundamental domain

A space `ι → ℝ` with a positive definite form carries finitely many roots, each with a coroot in
the lattice `ι → ℤ`, the simple coroots being the unit vectors, and a group `W` of isometries
that preserves the roots and the lattice, contains the reflections of the roots and fixes no
regular point except by the identity.  The closed alcove is the set of the dominant points at
which no root exceeds `1`.

Shortening by lattice vectors gives existence of a representative in the alcove; uniqueness and
the stabilisers come from a descent: a lattice vector that is not zero has a root of value at
least `2` on it.

## Main definitions

* `LieStrata.AlcoveSystem`: the data.
* `LieStrata.AlcoveSystem.alcove`: the closed alcove.
* `LieStrata.AlcoveSystem.stabilizerGroup`: the reflection group of the roots integral at a point.

## Main results

* `LieStrata.AlcoveSystem.exists_mem_alcove`: every point has a representative in the alcove.
* `LieStrata.AlcoveSystem.eq_of_mem_alcove`: it is unique.
* `LieStrata.AlcoveSystem.mem_stabilizerGroup`: the stabiliser of a point of the alcove modulo
  the lattice is the reflection group of the roots that are integral at it.
-/

open Module Set

noncomputable section

namespace LieStrata

variable {ι : Type*} [Fintype ι]

/-- A vector of `ι → ℝ` is integral when its coordinates are integers. -/
def IsIntegral (m : ι → ℝ) : Prop :=
  ∀ j, ∃ k : ℤ, m j = k

omit [Fintype ι] in
/-- The zero vector is integral. -/
theorem IsIntegral.zero : IsIntegral (0 : ι → ℝ) := fun _ => ⟨0, by simp⟩

omit [Fintype ι] in
/-- The sum of integral vectors is integral. -/
theorem IsIntegral.add {m m' : ι → ℝ} (h : IsIntegral m) (h' : IsIntegral m') :
    IsIntegral (m + m') := fun j => by
  obtain ⟨k, hk⟩ := h j
  obtain ⟨l, hl⟩ := h' j
  exact ⟨k + l, by simp [hk, hl]⟩

omit [Fintype ι] in
/-- The negative of an integral vector is integral. -/
theorem IsIntegral.neg {m : ι → ℝ} (h : IsIntegral m) : IsIntegral (-m) := fun j => by
  obtain ⟨k, hk⟩ := h j
  exact ⟨-k, by simp [hk]⟩

omit [Fintype ι] in
/-- The difference of integral vectors is integral. -/
theorem IsIntegral.sub {m m' : ι → ℝ} (h : IsIntegral m) (h' : IsIntegral m') :
    IsIntegral (m - m') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

omit [Fintype ι] in
/-- An integral multiple of an integral vector is integral. -/
theorem IsIntegral.smul {m : ι → ℝ} (h : IsIntegral m) {c : ℝ} (hc : ∃ k : ℤ, c = k) :
    IsIntegral (c • m) := fun j => by
  obtain ⟨k, hk⟩ := h j
  obtain ⟨l, hl⟩ := hc
  exact ⟨l * k, by simp [hk, hl]⟩

/-- The data of a Weyl group acting on a torus `(ι → ℝ) / (ι → ℤ)`: a form, roots with integral
coroots, simple roots, and the group with the properties used for the alcove. -/
structure AlcoveSystem (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The invariant form. -/
  form : LinearMap.BilinForm ℝ (ι → ℝ)
  /-- The form is symmetric. -/
  form_comm : ∀ x y, form x y = form y x
  /-- The form is positive definite. -/
  form_pos : ∀ x, x ≠ 0 → 0 < form x x
  /-- The roots. -/
  roots : Finset (Dual ℝ (ι → ℝ))
  /-- The coroot of a root. -/
  coroot : Dual ℝ (ι → ℝ) → ι → ℝ
  /-- The roots are closed under negation. -/
  neg_mem : ∀ β ∈ roots, -β ∈ roots
  /-- A root has the value `2` on its coroot. -/
  apply_coroot : ∀ β ∈ roots, β (coroot β) = 2
  /-- The coroot is the multiple of the dual vector of the root. -/
  form_coroot : ∀ β ∈ roots, ∀ x, form x (coroot β) = form (coroot β) (coroot β) / 2 * β x
  /-- Coroots are in the lattice. -/
  coroot_integral : ∀ β ∈ roots, IsIntegral (coroot β)
  /-- Roots are integral on the lattice. -/
  root_integral : ∀ β ∈ roots, ∀ m, IsIntegral m → ∃ k : ℤ, β m = k
  /-- The simple roots. -/
  simple : ι → Dual ℝ (ι → ℝ)
  /-- The simple roots are roots. -/
  simple_mem : ∀ i, simple i ∈ roots
  /-- The simple coroots are the unit vectors. -/
  coroot_simple : ∀ i, coroot (simple i) = Pi.single i 1
  /-- A root is a combination of the simple roots with coefficients of one sign. -/
  exists_eq_sum : ∀ β ∈ roots, ∃ c : ι → ℝ, (0 ≤ c ∨ c ≤ 0) ∧ β = ∑ i, c i • simple i
  /-- The group `W`. -/
  weyl : Subgroup ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
  /-- It preserves the roots. -/
  root_comp_mem : ∀ A ∈ weyl, ∀ β ∈ roots, β.comp A.toLinearMap ∈ roots
  /-- It preserves the form. -/
  form_apply : ∀ A ∈ weyl, ∀ x y, form (A x) (A y) = form x y
  /-- It preserves the lattice. -/
  apply_integral : ∀ A ∈ weyl, ∀ m, IsIntegral m → IsIntegral (A m)
  /-- It contains the reflections of the roots. -/
  reflection_mem : ∀ β (h : β ∈ roots), Module.reflection (apply_coroot β h) ∈ weyl
  /-- An element that fixes a regular point is the identity. -/
  eq_one_of_apply_eq : ∀ A ∈ weyl, ∀ x, (∀ β ∈ roots, β x ≠ 0) → A x = x → A = 1

namespace AlcoveSystem

variable [DecidableEq ι] (S : AlcoveSystem ι)

/-- The closed alcove. -/
def alcove : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ S.simple i x) ∧ ∀ β ∈ S.roots, β x ≤ 1}

/-- A point is dominant when the simple roots are not negative at it. -/
def IsDominant (x : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ S.simple i x

/-- The subgroup generated by the reflections of the roots that are integral at `x`. -/
def stabilizerGroup (x : ι → ℝ) : Subgroup ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :=
  Subgroup.closure {A | ∃ β, ∃ h : β ∈ S.roots, (∃ k : ℤ, β x = k) ∧
    A = Module.reflection (S.apply_coroot β h)}

/-- The subgroup generated by the reflections of the roots that vanish at `x`. -/
def linearStabilizerGroup (x : ι → ℝ) : Subgroup ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) :=
  Subgroup.closure {A | ∃ β, ∃ h : β ∈ S.roots, β x = 0 ∧
    A = Module.reflection (S.apply_coroot β h)}

/-- The stabiliser groups lie in `W`. -/
theorem stabilizerGroup_le (x : ι → ℝ) : S.stabilizerGroup x ≤ S.weyl := by
  refine (Subgroup.closure_le _).2 ?_
  rintro A ⟨β, h, -, rfl⟩
  exact S.reflection_mem β h

/-- The reflection groups of the vanishing roots lie in those of the integral roots. -/
theorem linearStabilizerGroup_le (x : ι → ℝ) :
    S.linearStabilizerGroup x ≤ S.stabilizerGroup x := by
  refine Subgroup.closure_mono ?_
  rintro A ⟨β, h, hx, rfl⟩
  exact ⟨β, h, ⟨0, by simpa using hx⟩, rfl⟩

/-- The groups of points congruent modulo the lattice agree. -/
theorem stabilizerGroup_congr {x y : ι → ℝ} (h : IsIntegral (x - y)) :
    S.stabilizerGroup x = S.stabilizerGroup y := by
  have key : ∀ β ∈ S.roots, ∀ a c : ι → ℝ, IsIntegral (a - c) →
      (∃ k : ℤ, β c = k) → ∃ k : ℤ, β a = k := fun β hβ a c hac hk => by
    obtain ⟨k, hk⟩ := hk
    obtain ⟨l, hl⟩ := S.root_integral β hβ _ hac
    exact ⟨l + k, by rw [map_sub] at hl; push_cast; linarith⟩
  unfold stabilizerGroup
  congr 1
  ext A
  constructor
  · rintro ⟨β, hβ, hk, rfl⟩
    exact ⟨β, hβ, key β hβ y x (by simpa using h.neg) hk, rfl⟩
  · rintro ⟨β, hβ, hk, rfl⟩
    exact ⟨β, hβ, key β hβ x y h hk, rfl⟩

/-- A positive number for the square of a coroot. -/
theorem form_coroot_pos {β : Dual ℝ (ι → ℝ)} (hβ : β ∈ S.roots) :
    0 < S.form (S.coroot β) (S.coroot β) := by
  refine S.form_pos _ fun h => ?_
  have := S.apply_coroot β hβ
  simp [h] at this

/-- The simple roots separate the points. -/
theorem eq_zero_of_simple {x : ι → ℝ} (h : ∀ i, S.simple i x = 0) : x = 0 := by
  by_contra hx
  have h0 : ∀ i, S.form x (Pi.single i 1) = 0 := fun i => by
    rw [← S.coroot_simple i, S.form_coroot _ (S.simple_mem i), h i, mul_zero]
  have h1 : S.form x x = ∑ i, x i * S.form x (Pi.single i 1) := by
    conv_lhs => arg 2; rw [pi_eq_sum_univ x (R := ℝ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have := S.form_pos x hx
  rw [h1] at this
  simp [h0] at this

/-- The values of the simple roots can be prescribed. -/
theorem exists_simple_eq (c : ι → ℝ) : ∃ x, ∀ i, S.simple i x = c i := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi S.simple
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx =>
    S.eq_zero_of_simple fun i => congrFun hx i
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hT c
  exact ⟨x, fun i => congrFun hx i⟩

/-- A point at which the simple roots are positive is regular. -/
theorem apply_ne_zero_of_pos {x : ι → ℝ} (hx : ∀ i, 0 < S.simple i x) {β : Dual ℝ (ι → ℝ)}
    (hβ : β ∈ S.roots) : β x ≠ 0 := by
  obtain ⟨c, hc, hβc⟩ := S.exists_eq_sum β hβ
  have hne : ∃ i, c i ≠ 0 := by
    by_contra! h
    have h2 := S.apply_coroot β hβ
    simp [hβc, h] at h2
  obtain ⟨i, hi⟩ := hne
  have hval : β x = ∑ i, c i * S.simple i x := by simp [hβc]
  rw [hval]
  rcases hc with h | h
  · exact (Finset.sum_pos' (fun j _ => mul_nonneg (h j) (hx j).le)
      ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (h i) (Ne.symm hi)) (hx i)⟩).ne'
  · exact (Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hx j).le)
      ⟨i, Finset.mem_univ i, mul_neg_of_neg_of_pos (lt_of_le_of_ne (h i) hi) (hx i)⟩).ne

/-- A root positive at a regular dominant point is not negative at any dominant point. -/
theorem apply_nonneg {u x : ι → ℝ} (hu : ∀ i, 0 < S.simple i u) (hx : S.IsDominant x)
    {β : Dual ℝ (ι → ℝ)} (hβ : β ∈ S.roots) (hβu : 0 < β u) : 0 ≤ β x := by
  obtain ⟨c, hc, hβc⟩ := S.exists_eq_sum β hβ
  have hval : ∀ z, β z = ∑ i, c i * S.simple i z := fun z => by simp [hβc]
  rcases hc with h | h
  · rw [hval]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (h i) (hx i)
  · rw [hval] at hβu
    exact absurd hβu (not_lt.2 (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (h i) (hu i).le))

/-- The group `W` is finite. -/
theorem finite_weyl : (S.weyl : Set ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))).Finite := by
  refine Set.Finite.of_finite_image
    (f := fun A => fun i => (S.simple i).comp A.toLinearMap)
    ((Set.Finite.pi fun _ : ι => S.roots.finite_toSet).subset ?_) ?_
  · rintro _ ⟨A, hA, rfl⟩ i -
    exact S.root_comp_mem A hA _ (S.simple_mem i)
  · intro A hA A' hA' h
    refine LinearEquiv.ext fun z => sub_eq_zero.1 (S.eq_zero_of_simple fun i => ?_)
    have h' := LinearMap.congr_fun (congrFun h i) z
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at h'
    rw [map_sub, h', sub_self]

/-- The inverse of an element of `W` is adjoint to it. -/
theorem form_symm_apply {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ S.weyl) (x y : ι → ℝ) :
    S.form (A x) y = S.form x (A.symm y) := by
  rw [← S.form_apply A hA x (A.symm y), LinearEquiv.apply_symm_apply]

/-- The orbit of a point contains a dominant point. -/
theorem exists_isDominant (z : ι → ℝ) : ∃ A ∈ S.weyl, S.IsDominant (A z) := by
  obtain ⟨u, hu⟩ := S.exists_simple_eq fun _ => 1
  obtain ⟨A, hA, hmax⟩ := S.finite_weyl.exists_maximalFor (fun A => S.form u (A z)) _
    ⟨1, S.weyl.one_mem⟩
  refine ⟨A, hA, fun i => not_lt.1 fun hneg => ?_⟩
  have hmem := S.simple_mem i
  set B := Module.reflection (S.apply_coroot _ hmem) * A with hB
  have hBm : B ∈ S.weyl := S.weyl.mul_mem (S.reflection_mem _ hmem) hA
  have hval : S.form u (B z) =
      S.form u (A z) - S.simple i (A z) * S.form u (S.coroot (S.simple i)) := by
    simp [hB, Module.reflection_apply]
  have hpos : 0 < S.form u (S.coroot (S.simple i)) := by
    rw [S.form_coroot _ hmem, hu, mul_one]
    exact half_pos (S.form_coroot_pos hmem)
  have hlt : S.form u (A z) < S.form u (B z) := by
    rw [hval]
    nlinarith
  exact absurd (hmax hBm hlt.le) (not_le.2 hlt)

/-- **Dominant points of one orbit are equal**, and the element relating them is a product of
reflections that fix the point. -/
theorem eq_and_mem_of_isDominant {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ S.weyl) {x : ι → ℝ}
    (hx : S.IsDominant x) (hy : S.IsDominant (A x)) :
    A x = x ∧ A ∈ S.linearStabilizerGroup x := by
  obtain ⟨u, hu⟩ := S.exists_simple_eq fun _ => 1
  have hu' : ∀ i, 0 < S.simple i u := fun i => by rw [hu]; norm_num
  set R := S.linearStabilizerGroup x with hR
  have hRle : R ≤ S.weyl := (S.linearStabilizerGroup_le x).trans (S.stabilizerGroup_le x)
  have hRfix : ∀ r ∈ R, r x = x := fun r hr => by
    induction hr using Subgroup.closure_induction with
    | mem r hr =>
      obtain ⟨β, h, hβx, rfl⟩ := hr
      simp [Module.reflection_apply, hβx]
    | one => rfl
    | mul r r' _ _ h h' => rw [LinearEquiv.mul_apply, h', h]
    | inv r _ h => exact (LinearEquiv.symm_apply_eq r).2 h.symm
  obtain ⟨r, hr, hmax⟩ := (S.finite_weyl.subset hRle).exists_maximalFor
    (fun r => S.form ((A * r) u) u) _ ⟨1, R.one_mem⟩
  set A' := A * r with hA'
  have hA'm : A' ∈ S.weyl := S.weyl.mul_mem hA (hRle hr)
  have hA'x : A' x = A x := by rw [hA', LinearEquiv.mul_apply, hRfix r hr]
  -- `A'` carries positive roots to positive roots
  have hpos : ∀ β ∈ S.roots, 0 < β u → 0 < β (A'.symm u) := by
    intro β hβ hβu
    have hmem : β.comp A'.symm.toLinearMap ∈ S.roots :=
      S.root_comp_mem _ (S.weyl.inv_mem hA'm) β hβ
    rcases lt_or_gt_of_ne (S.apply_ne_zero_of_pos hu' hmem) with hlt | hgt
    swap
    · exact hgt
    exfalso
    have hlt' : β (A'.symm u) < 0 := hlt
    have hn : 0 < (-(β.comp A'.symm.toLinearMap)) u := by
      show 0 < -(β (A'.symm u))
      linarith
    have h1 := S.apply_nonneg hu' hy (S.neg_mem _ hmem) hn
    have h2 : β x = 0 := le_antisymm (by
      change 0 ≤ -(β (A'.symm (A x))) at h1
      rw [← hA'x, LinearEquiv.symm_apply_apply] at h1
      linarith) (S.apply_nonneg hu' hx hβ hβu)
    set s := Module.reflection (S.apply_coroot β hβ) with hs
    have hrs : r * s ∈ R :=
      R.mul_mem hr (Subgroup.subset_closure ⟨β, hβ, h2, rfl⟩)
    have hval : S.form ((A * (r * s)) u) u =
        S.form (A' u) u - β u * S.form (S.coroot β) (A'.symm u) := by
      rw [← mul_assoc, ← hA', LinearEquiv.mul_apply, S.form_symm_apply hA'm,
        S.form_symm_apply hA'm, hs, Module.reflection_apply]
      simp
    have hneg : S.form (S.coroot β) (A'.symm u) < 0 := by
      rw [S.form_comm, S.form_coroot β hβ]
      exact mul_neg_of_pos_of_neg (half_pos (S.form_coroot_pos hβ)) hlt'
    have hgain : S.form ((A * r) u) u < S.form ((A * (r * s)) u) u := by
      rw [hval, ← hA']
      nlinarith
    exact absurd (hmax hrs hgain.le) (not_le.2 hgain)
  -- the average of the orbit of `u` is regular and fixed
  set B := A'⁻¹ with hB
  have hBm : B ∈ S.weyl := S.weyl.inv_mem hA'm
  have hBapp : ∀ z, B z = A'.symm z := fun _ => rfl
  have hiter : ∀ k : ℕ, ∀ β ∈ S.roots, 0 < β u → 0 < β ((B ^ k) u) := by
    intro k
    induction k with
    | zero => intro β _ h; simpa using h
    | succ k ih =>
      intro β hβ h
      have h1 : 0 < (β.comp B.toLinearMap) u := by
        show 0 < β (B u)
        rw [hBapp]
        exact hpos β hβ h
      have h2 := ih (β.comp B.toLinearMap) (S.root_comp_mem B hBm β hβ) h1
      rw [pow_succ', LinearEquiv.mul_apply]
      exact h2
  have hfin : IsOfFinOrder B := by
    have : Finite S.weyl := S.finite_weyl.to_subtype
    have h1 : IsOfFinOrder (⟨B, hBm⟩ : S.weyl) := isOfFinOrder_of_finite _
    exact S.weyl.subtype.isOfFinOrder h1
  set v := ∑ k ∈ Finset.range (orderOf B), (B ^ k) u with hv
  have hvfix : B v = v := by
    rw [hv, map_sum]
    simp only [← LinearEquiv.mul_apply, ← pow_succ']
    have h1 := Finset.sum_range_succ (fun k => (B ^ k) u) (orderOf B)
    rw [Finset.sum_range_succ', pow_orderOf_eq_one, pow_zero] at h1
    exact add_right_cancel h1
  have hvreg : ∀ i, 0 < S.simple i v := fun i => by
    rw [hv, map_sum]
    exact Finset.sum_pos (fun k _ => hiter k _ (S.simple_mem i) (hu' i))
      ⟨0, Finset.mem_range.2 hfin.orderOf_pos⟩
  have hB1 : B = 1 := S.eq_one_of_apply_eq B hBm v (fun β hβ => S.apply_ne_zero_of_pos hvreg hβ)
    hvfix
  have hAr : A = r⁻¹ := by
    have h1 : A' = 1 := inv_eq_one.1 hB1
    exact eq_inv_of_mul_eq_one_left h1
  subst hAr
  exact ⟨hRfix _ (R.inv_mem hr), R.inv_mem hr⟩

/-- The form is bounded below by the squares of the coordinates. -/
theorem exists_pos_le_form : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ^ 2 ≤ S.form x x := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  have : Nontrivial (ι → ℝ) := inferInstance
  have hcont : Continuous fun x : ι → ℝ => S.form x x := by
    let B := LinearMap.toContinuousBilinearMap S.form
    exact (B.continuous.clm_apply continuous_id)
  obtain ⟨z, hz, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  refine ⟨S.form z z, S.form_pos z fun h0 => by simp [h0] at hz1, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hmin (show ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ι → ℝ) 1 by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  simp only [Set.mem_ofPred_eq, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  calc S.form z z * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * S.form x x) * ‖x‖ ^ 2 := by gcongr
    _ = S.form x x := by field_simp

/-- Finitely many lattice translates of a point have bounded length. -/
theorem finite_integral_form_le (z : ι → ℝ) (r : ℝ) :
    {m | IsIntegral m ∧ S.form (z - m) (z - m) ≤ r}.Finite := by
  obtain ⟨c, hc, hle⟩ := S.exists_pos_le_form
  set N : ℤ := ⌈‖z‖ + (1 + r / c)⌉
  refine ((Set.Finite.pi fun _ : ι => (Set.finite_Icc (-N) N).image fun k : ℤ => (k : ℝ))).subset ?_
  rintro m ⟨hm, hr⟩ j -
  obtain ⟨k, hk⟩ := hm j
  have hb : ‖z - m‖ ≤ 1 + r / c := by
    have h2 : ‖z - m‖ ^ 2 ≤ r / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact (hle _).trans hr
    nlinarith [norm_nonneg (z - m), sq_nonneg (‖z - m‖ - 1)]
  have hj : |(k : ℝ)| ≤ ‖z‖ + (1 + r / c) := by
    rw [← hk]
    calc |m j| ≤ ‖m‖ := norm_le_pi_norm m j
      _ = ‖z - (z - m)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z‖ + ‖z - m‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hN : |k| ≤ N := by exact_mod_cast hj.trans (Int.le_ceil _)
  exact ⟨k, abs_le.1 hN, hk.symm⟩

/-- The square of a translate by a coroot. -/
theorem form_sub_coroot {β : Dual ℝ (ι → ℝ)} (hβ : β ∈ S.roots) (z : ι → ℝ) :
    S.form (z - S.coroot β) (z - S.coroot β) =
      S.form z z + S.form (S.coroot β) (S.coroot β) * (1 - β z) := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [S.form_comm (S.coroot β) z, S.form_coroot β hβ z]
  ring

/-- **Every point has a representative in the alcove.** -/
theorem exists_mem_alcove (z : ι → ℝ) :
    ∃ A ∈ S.weyl, ∃ m, IsIntegral m ∧ A z - m ∈ S.alcove := by
  obtain ⟨m, ⟨hm, hmz⟩, hmin⟩ := (S.finite_integral_form_le z (S.form z z)).exists_minimalFor
    (fun m => S.form (z - m) (z - m)) _ ⟨0, IsIntegral.zero, by simp⟩
  obtain ⟨A, hA, hdom⟩ := S.exists_isDominant (z - m)
  refine ⟨A, hA, A m, S.apply_integral A hA m hm, ?_⟩
  rw [← map_sub]
  refine ⟨hdom, fun β hβ => not_lt.1 fun hlt => ?_⟩
  set α := β.comp A.toLinearMap
  have hα : α ∈ S.roots := S.root_comp_mem A hA β hβ
  have hαlt : 1 < α (z - m) := hlt
  have h1 : S.form (z - (m + S.coroot α)) (z - (m + S.coroot α)) <
      S.form (z - m) (z - m) := by
    rw [← sub_sub, S.form_sub_coroot hα]
    nlinarith [S.form_coroot_pos hα]
  exact absurd (hmin ⟨hm.add (S.coroot_integral α hα), (h1.le.trans hmz)⟩ h1.le) (not_le.2 h1)

/-- A lattice vector that is not zero has a root of value at least `2` on it. -/
theorem exists_two_le {m : ι → ℝ} (hm : IsIntegral m) (hm0 : m ≠ 0) :
    ∃ β ∈ S.roots, 2 ≤ β m := by
  by_contra! hlt
  have hval : ∀ β ∈ S.roots, ∀ m', IsIntegral m' → (∀ γ ∈ S.roots, γ m' < 2) →
      β m' = -1 ∨ β m' = 0 ∨ β m' = 1 := fun β hβ m' hm' hb => by
    obtain ⟨k, hk⟩ := S.root_integral β hβ m' hm'
    have h1 := hb β hβ
    have h2 := hb _ (S.neg_mem β hβ)
    rw [LinearMap.neg_apply, hk] at h2
    rw [hk] at h1
    have h3 : k < 2 := by exact_mod_cast h1
    have h4 : -k < 2 := by exact_mod_cast h2
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl <;> simp [hk]
  suffices key : ∀ (N : ℕ) (m' : ι → ℝ), IsIntegral m' → (∀ γ ∈ S.roots, γ m' < 2) →
      ∑ i, |m' i| < N → m' = 0 by
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ i, |m i|)
    exact hm0 (key N m hm hlt hN)
  intro N
  induction N with
  | zero =>
    intro m' _ _ h
    exact absurd h (not_lt.2 (by simpa using Finset.sum_nonneg fun i _ => abs_nonneg (m' i)))
  | succ N ih =>
    intro m' hm' hb hN
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, 0 < m' i * S.simple i m' := by
      by_contra! h
      refine absurd (S.form_pos m' hne) (not_lt.2 ?_)
      have h1 : S.form m' m' = ∑ i, m' i * S.form m' (S.coroot (S.simple i)) := by
        conv_lhs => arg 2; rw [pi_eq_sum_univ m' (R := ℝ)]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, S.coroot_simple]
        congr 2
        ext j
        simp [Pi.single_apply, eq_comm]
      rw [h1]
      refine Finset.sum_nonpos fun i _ => ?_
      rw [S.form_coroot _ (S.simple_mem i)]
      have := S.form_coroot_pos (S.simple_mem i)
      nlinarith [h i]
    have hmem := S.simple_mem i
    obtain ⟨k, hk⟩ := hm' i
    have hc1 : S.simple i m' = 1 ∧ 1 ≤ m' i ∨ S.simple i m' = -1 ∧ m' i ≤ -1 := by
      rcases hval _ hmem m' hm' hb with h | h | h
      · right
        refine ⟨h, ?_⟩
        rw [h] at hi
        have hk' : (k : ℝ) < 0 := by rw [hk] at hi; linarith
        have : k ≤ -1 := by
          have : k < 0 := by exact_mod_cast hk'
          omega
        rw [hk]
        exact_mod_cast this
      · rw [h, mul_zero] at hi
        exact absurd hi (lt_irrefl 0)
      · left
        refine ⟨h, ?_⟩
        rw [h, mul_one] at hi
        have hk' : (0 : ℝ) < k := by rw [← hk]; exact hi
        have : 1 ≤ k := by exact_mod_cast hk'
        rw [hk]
        exact_mod_cast this
    set m₁ := Module.reflection (S.apply_coroot _ hmem) m' with hm₁
    have hcoord : ∀ j, m₁ j = m' j - if j = i then S.simple i m' else 0 := fun j => by
      rw [hm₁, Module.reflection_apply, S.coroot_simple]
      simp [Pi.single_apply]
    have hsum : ∑ j, |m₁ j| = ∑ j, |m' j| - 1 := by
      rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Finset.sum_congr rfl fun j hj => show |m₁ j| = |m' j| by
          rw [hcoord, if_neg (Finset.ne_of_mem_erase hj), sub_zero]]
      have h0 : |m₁ i| + 1 = |m' i| := by
        rw [hcoord, if_pos rfl]
        rcases hc1 with ⟨h, hle⟩ | ⟨h, hle⟩
        · rw [h, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
        · rw [h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
      linarith
    have h0 : m₁ = 0 := by
      refine ih m₁ (S.apply_integral _ (S.reflection_mem _ hmem) m' hm') (fun γ hγ => ?_) ?_
      · exact hb _ (S.root_comp_mem _ (S.reflection_mem _ hmem) γ hγ)
      · rw [hsum]
        push_cast at hN
        linarith
    exact hne ((map_eq_zero_iff _ (Module.reflection (S.apply_coroot _ hmem)).injective).1 h0)

/-- A lattice translate of a point at which no root exceeds `1` is not shorter, and if it is as
short it is the image of the point under reflections of roots integral at it. -/
theorem form_le_form_sub {p : ι → ℝ} (hp : ∀ β ∈ S.roots, β p ≤ 1) {m : ι → ℝ}
    (hm : IsIntegral m) :
    S.form p p ≤ S.form (p - m) (p - m) ∧
      (S.form (p - m) (p - m) = S.form p p → ∃ R ∈ S.stabilizerGroup p, R p = p - m) := by
  by_contra hbad
  have hfin : {k | IsIntegral k ∧ S.form k k ≤ S.form m m}.Finite := by
    simpa using S.finite_integral_form_le 0 (S.form m m)
  obtain ⟨k, ⟨⟨hk, hkm⟩, hkbad⟩, hmin⟩ := (hfin.subset (Set.sep_subset _ (fun k =>
    ¬(S.form p p ≤ S.form (p - k) (p - k) ∧
      (S.form (p - k) (p - k) = S.form p p →
        ∃ R ∈ S.stabilizerGroup p, R p = p - k))))).exists_minimalFor
    (fun k => S.form k k) _ ⟨m, ⟨hm, le_rfl⟩, hbad⟩
  have hk0 : k ≠ 0 := fun h => hkbad
    ⟨by simp [h], fun _ => ⟨1, Subgroup.one_mem _, by simp [h]⟩⟩
  obtain ⟨β, hβ, h2⟩ := S.exists_two_le hk hk0
  set k' := k - S.coroot β with hk'
  have hk'i : IsIntegral k' := hk.sub (S.coroot_integral β hβ)
  have hγ := S.form_coroot_pos hβ
  have hlt : S.form k' k' < S.form k k := by
    rw [hk', S.form_sub_coroot hβ]
    nlinarith
  have hgood : S.form p p ≤ S.form (p - k') (p - k') ∧
      (S.form (p - k') (p - k') = S.form p p →
        ∃ R ∈ S.stabilizerGroup p, R p = p - k') := by
    by_contra h
    exact absurd (hmin ⟨⟨hk'i, hlt.le.trans hkm⟩, h⟩ hlt.le) (not_le.2 hlt)
  have hdiff : S.form (p - k) (p - k) =
      S.form (p - k') (p - k') + S.form (S.coroot β) (S.coroot β) * (1 - β (p - k')) := by
    rw [← S.form_sub_coroot hβ, hk']
    congr 1 <;> abel_nf
  have hβk' : β k' = β k - 2 := by rw [hk', map_sub, S.apply_coroot β hβ]
  have hnn : 0 ≤ 1 - β (p - k') := by
    rw [map_sub, hβk']
    linarith [hp β hβ]
  refine hkbad ⟨by rw [hdiff]; nlinarith [hgood.1], fun heq => ?_⟩
  rw [hdiff] at heq
  have h0 : β (p - k') = 1 := by
    nlinarith [hgood.1]
  obtain ⟨R, hR, hRp⟩ := hgood.2 (by rw [h0] at heq; linarith)
  refine ⟨Module.reflection (S.apply_coroot β hβ) * R,
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨β, hβ, ?_, rfl⟩) hR, ?_⟩
  · obtain ⟨l, hl⟩ := S.root_integral β hβ k' hk'i
    refine ⟨1 + l, ?_⟩
    rw [map_sub] at h0
    push_cast
    linarith
  · rw [LinearEquiv.mul_apply, hRp, Module.reflection_apply, h0, one_smul, hk']
    abel

/-- Two points of the alcove congruent modulo `W` and the lattice are equal, and the element
relating them lies in the stabiliser group. -/
theorem eq_and_mem_of_mem_alcove {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ S.weyl) {x y : ι → ℝ}
    (hx : x ∈ S.alcove) (hy : y ∈ S.alcove) (h : IsIntegral (A x - y)) :
    x = y ∧ A ∈ S.stabilizerGroup x := by
  set z := A x with hz
  have hzle : ∀ β ∈ S.roots, β z ≤ 1 := fun β hβ => hx.2 _ (S.root_comp_mem A hA β hβ)
  obtain ⟨h1, h2⟩ := S.form_le_form_sub hzle h
  have h3 := (S.form_le_form_sub hy.2 (m := y - z) (by simpa using h.neg)).1
  rw [sub_sub_cancel] at h1 h2 h3
  obtain ⟨R, hR, hRz⟩ := h2 (le_antisymm h3 h1)
  have hRy : (R * A) x = y := hRz
  obtain ⟨heq, hmem⟩ := S.eq_and_mem_of_isDominant
    (S.weyl.mul_mem (S.stabilizerGroup_le _ hR) hA) hx.1 (hRy ▸ hy.1)
  have hxy : x = y := heq ▸ hRy
  refine ⟨hxy, ?_⟩
  have hzx : S.stabilizerGroup z = S.stabilizerGroup x := by
    subst hxy
    exact S.stabilizerGroup_congr h
  rw [hzx] at hR
  simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hR) (S.linearStabilizerGroup_le x hmem)

/-- **The representative in the alcove is unique.** -/
theorem eq_of_mem_alcove {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ S.weyl) {x y : ι → ℝ}
    (hx : x ∈ S.alcove) (hy : y ∈ S.alcove) (h : IsIntegral (A x - y)) : x = y :=
  (S.eq_and_mem_of_mem_alcove hA hx hy h).1

/-- **Stabilisers are generated by reflections.** -/
theorem mem_stabilizerGroup {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ S.weyl) {x : ι → ℝ}
    (hx : x ∈ S.alcove) (h : IsIntegral (A x - x)) : A ∈ S.stabilizerGroup x :=
  (S.eq_and_mem_of_mem_alcove hA hx hx h).2

/-- `W` is generated by the reflections. -/
theorem weyl_eq_stabilizerGroup_zero : S.weyl = S.stabilizerGroup 0 :=
  le_antisymm (fun A hA => S.linearStabilizerGroup_le 0
      (S.eq_and_mem_of_isDominant hA (x := 0) (fun i => by simp) (fun i => by simp)).2)
    (S.stabilizerGroup_le 0)

/-- The alcove is convex. -/
theorem convex_alcove : Convex ℝ S.alcove := by
  rintro x hx y hy a c ha hc hac
  refine ⟨fun i => ?_, fun β hβ => ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hc (hy.1 i))
  · simp only [map_add, map_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hx.2 β hβ) ha,
      mul_le_mul_of_nonneg_left (hy.2 β hβ) hc]

/-- The alcove is compact. -/
theorem isCompact_alcove : IsCompact S.alcove := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi S.simple
  have hTi : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx =>
    S.eq_zero_of_simple fun i => congrFun hx i
  refine IsCompact.of_isClosed_subset ((LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hTi)).isCompact_preimage
      (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1))) ?_ ?_
  · have h1 : S.alcove = (⋂ i, {x | 0 ≤ S.simple i x}) ∩
        ⋂ β ∈ S.roots, {x : ι → ℝ | β x ≤ 1} := by
      ext x
      simp [alcove]
    rw [h1]
    exact (isClosed_iInter fun i =>
      isClosed_le continuous_const (S.simple i).continuous_of_finiteDimensional).inter
      (isClosed_biInter fun β _ => isClosed_le β.continuous_of_finiteDimensional continuous_const)
  · intro x hx i _
    exact ⟨hx.1 i, hx.2 _ (S.simple_mem i)⟩

end AlcoveSystem

end LieStrata
