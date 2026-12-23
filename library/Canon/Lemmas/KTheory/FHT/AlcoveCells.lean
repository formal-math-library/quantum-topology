/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FactorDecomposition
import Canon.Lemmas.Lie.CompactStrata.Faces
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.Verlinde.AlcoveComplex.Signs

/-!
# The faces of the alcove as the cells of a product of simplices

In the frame of a decomposition into simple factors the alcove is the product of one simplex for
each factor, with the walls of the simple roots and of the highest root.  A face is determined by
the set of walls through it, the sets that occur are the cells of the product of simplices, and
the dimension of a face and the number of its walls add up to the rank.

## Main definitions

* `LieStrata.IsFactorFrame`: a frame whose matrix is the orthogonal sum of those of the factors.
* `LieStrata.wallForm`, `LieStrata.wallLevel`: the walls.
* `LieStrata.wallSet`: the walls through a point.

## Main results

* `LieStrata.isCell_wallSet`, `LieStrata.IsFactorFrame.exists_wallSet_eq`: the
  sets of walls that occur.
* `LieStrata.IsFactorFrame.openFace_eq`, `LieStrata.IsFactorFrame.closedFace_eq`: the faces.
* `LieStrata.IsFactorFrame.faceDim_add_card`: the dimension.
* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.exists_isFactorFrame`: the frame of a
  decomposition, with its torus.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex
open scoped Matrix.Norms.L2Operator

namespace LieStrata

variable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] (C : ∀ j, CartanDatum (I j))

/-- The root of a wall on the coordinates of the torus: a simple root or, for `none`, the highest
root of the factor. -/
def wallForm : (Σ j, Option (I j)) → Dual ℝ ((Σ j, I j) → ℝ)
  | ⟨j, some i⟩ => ∑ i', ((C j).cartan i' i : ℝ) • LinearMap.proj ⟨j, i'⟩
  | ⟨j, none⟩ => ∑ i, ((C j).toWeight (C j).highestRoot i : ℝ) • LinearMap.proj ⟨j, i⟩

/-- The value of the root of a wall on the wall. -/
def wallLevel : (Σ j, Option (I j)) → ℝ
  | ⟨_, some _⟩ => 0
  | ⟨_, none⟩ => 1

/-- The root with coefficients `γ` of one factor in terms of the simple roots. -/
theorem sum_mul_toWeight (j : J) (γ : I j → ℤ) (x : (Σ j, I j) → ℝ) :
    ∑ i, x ⟨j, i⟩ * ((C j).toWeight γ i : ℝ) = ∑ i, (γ i : ℝ) * wallForm C ⟨j, some i⟩ x := by
  simp only [CartanDatum.toWeight_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, wallForm,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.coe_proj,
    Function.eval, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring

/-- The highest root in terms of the simple roots. -/
theorem wallForm_none (j : J) (x : (Σ j, I j) → ℝ) :
    wallForm C ⟨j, none⟩ x = ∑ i, ((C j).highestRoot i : ℝ) * wallForm C ⟨j, some i⟩ x := by
  rw [← sum_mul_toWeight]
  simp [wallForm, mul_comm]

variable [Fintype J]

open Classical in
/-- The walls through a point. -/
def wallSet (x : (Σ j, I j) → ℝ) : Finset (Σ j, Option (I j)) :=
  Finset.univ.filter fun w => wallForm C w x = wallLevel w

variable {C}

/-- Membership in the walls through a point. -/
theorem mem_wallSet {x : (Σ j, I j) → ℝ} {w : Σ j, Option (I j)} :
    w ∈ wallSet C x ↔ wallForm C w x = wallLevel w := by
  simp [wallSet]

/-- **The walls through a point of the space form a cell.** -/
theorem isCell_wallSet [DecidableEq J] [∀ j, DecidableEq (I j)] {x : (Σ j, I j) → ℝ} : IsCell (wallSet C x) := by
  refine isCell_iff.2 fun j => ?_
  by_contra hj
  push Not at hj
  have hnone : wallForm C ⟨j, none⟩ x = 1 := mem_wallSet.1 (hj none)
  have hsome : ∀ i, wallForm C ⟨j, some i⟩ x = 0 := fun i => mem_wallSet.1 (hj (some i))
  rw [wallForm_none] at hnone
  simp [hsome] at hnone

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A frame of a compact form whose matrix is the orthogonal sum of the Cartan matrices of
indecomposable data of finite type. -/
structure IsFactorFrame (S : Submonoid (Matrix n n ℂ)) (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (C : ∀ j, CartanDatum (I j)) (B : LieAlgebra.Basis (Σ j, I j) H)
    (τ : L →ₛₗ[starRingEnd ℂ] L) : Prop extends IsCompactFrame S φ B τ where
  /-- Each datum is of finite type. -/
  isFiniteType : ∀ j, (C j).IsFiniteType
  /-- Each datum is indecomposable. -/
  isIndecomposable : ∀ j, (C j).IsIndecomposable
  /-- The matrix on one factor. -/
  cartan_eq : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i
  /-- The matrix between two factors. -/
  cartan_eq_zero : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0

variable {S : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {B : LieAlgebra.Basis (Σ j, I j) H} {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsFactorFrame

variable [IsKilling ℂ L] [FiniteDimensional ℂ L] (h : IsFactorFrame S φ C B τ)

include h

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The coefficients of a highest root are positive. -/
theorem highestRoot_pos (j : J) (i : I j) : 0 < (C j).highestRoot i := by
  classical
  have h1 := ((h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)).2
    ((C j).single_mem_roots i) i
  rw [Pi.single_eq_same] at h1
  exact lt_of_lt_of_le one_pos h1

/-- The root of a wall is a root. -/
theorem wallForm_mem_rootForms (w : Σ j, Option (I j)) : wallForm C w ∈ rootForms B := by
  classical
  rw [KTheory.ConjugationTwisting.mem_rootForms_iff_of_cartan h.toIsCompactFrame h.cartan_eq
    h.cartan_eq_zero]
  obtain ⟨j, (_ | i)⟩ := w
  · exact ⟨j, _, ((h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)).1,
      fun x => by simp [wallForm, mul_comm]⟩
  · refine ⟨j, _, (C j).single_mem_roots i, fun x => ?_⟩
    rw [sum_mul_toWeight]
    simp [Pi.single_apply]

variable [DecidableEq J] [∀ j, DecidableEq (I j)]

/-- **The alcove** is cut out by the walls. -/
theorem mem_alcove_iff {x : (Σ j, I j) → ℝ} :
    x ∈ h.toIsCompactFrame.alcoveSystem.alcove ↔
      (∀ j i, 0 ≤ wallForm C ⟨j, some i⟩ x) ∧ ∀ j, wallForm C ⟨j, none⟩ x ≤ 1 := by
  rw [KTheory.ConjugationTwisting.mem_alcove_iff_of_cartan h.toIsCompactFrame h.isFiniteType
    h.isIndecomposable h.cartan_eq h.cartan_eq_zero]
  simp [wallForm, mul_comm]

/-- The simple roots of the frame are those of the walls. -/
theorem simple_eq (j : J) (i : I j) (x : (Σ j, I j) → ℝ) :
    h.toIsCompactFrame.alcoveSystem.simple ⟨j, i⟩ x = wallForm C ⟨j, some i⟩ x := by
  show rootForm B (Pi.single ⟨j, i⟩ 1) x = _
  simp only [rootForm_apply, wallForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.coe_proj, Function.eval, smul_eq_mul]
  refine (Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective _ _ (fun y hy => ?_)
    fun i' => ?_).symm
  · obtain ⟨j', i'⟩ := y
    have hne : j ≠ j' := fun h' => hy ⟨h'.symm ▸ i', by subst h'; rfl⟩
    simp [Pi.single_apply, h.cartan_eq_zero _ _ _ _ hne]
  · simp [Pi.single_apply, h.cartan_eq, mul_comm]

/-- A root with an integral value at a point of the alcove is determined on the face by the
walls. -/
theorem apply_eq_mul {α : Dual ℝ ((Σ j, I j) → ℝ)} (hα : α ∈ rootForms B) {x : (Σ j, I j) → ℝ}
    (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) {k : ℤ} (hk : α x = k)
    {y : (Σ j, I j) → ℝ} {c : ℝ}
    (hy : ∀ w ∈ wallSet C x, wallForm C w y = c * wallLevel w) : α y = c * k := by
  obtain ⟨j, β, hβ, hαβ⟩ := (KTheory.ConjugationTwisting.mem_rootForms_iff_of_cartan
    h.toIsCompactFrame h.cartan_eq h.cartan_eq_zero).1 hα
  -- it is enough to treat a positive root
  wlog hpos : 0 ≤ β generalizing α β k
  · have hneg : β ≤ 0 :=
      ((h.isFiniteType j).nonneg_or_nonpos_of_mem_roots hβ).resolve_left hpos
    have h1 := this (α := -α) (k := -k) (h.toIsCompactFrame.alcoveSystem.neg_mem α hα)
      (by simp [hk]) (-β) (CartanDatum.neg_mem_roots hβ) (fun z => by
        simp [hαβ z, CartanDatum.toWeight_apply, Finset.sum_neg_distrib, mul_neg]) (neg_nonneg.2 hneg)
    rw [LinearMap.neg_apply, Int.cast_neg, mul_neg, neg_inj] at h1
    exact h1
  obtain ⟨hdom, hle⟩ := h.mem_alcove_iff.1 hx
  set θ := (C j).highestRoot
  have hval : ∀ z, α z = ∑ i, (β i : ℝ) * wallForm C ⟨j, some i⟩ z := fun z => by
    rw [hαβ, sum_mul_toWeight]
  have hβθ : ∀ i, (β i : ℝ) ≤ θ i := fun i =>
    Int.cast_le.2 (((h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)).2 hβ i)
  have h0 : 0 ≤ α x := hval x ▸ Finset.sum_nonneg fun i _ =>
    mul_nonneg (by exact_mod_cast hpos i) (hdom j i)
  have h1 : α x ≤ 1 := hval x ▸ (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hβθ i) (hdom j i)).trans (wallForm_none C j x ▸ hle j)
  rw [hk] at h0 h1
  have hk0 : 0 ≤ k := by exact_mod_cast h0
  have hk1 : k ≤ 1 := by exact_mod_cast h1
  have hsome : ∀ i, wallForm C ⟨j, some i⟩ x = 0 → wallForm C ⟨j, some i⟩ y = 0 := fun i hi => by
    rw [hy _ (mem_wallSet.2 hi), wallLevel, mul_zero]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [Int.cast_zero, hval x] at hk
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast hpos i) (hdom j i)).1 hk
    rw [hval y, Int.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases mul_eq_zero.1 (hz i hi) with h2 | h2
    · rw [h2, zero_mul]
    · rw [hsome i h2, mul_zero]
  · have hdiff : ∀ z, wallForm C ⟨j, none⟩ z - α z =
        ∑ i, ((θ i : ℝ) - β i) * wallForm C ⟨j, some i⟩ z := fun z => by
      simp only [hval z, wallForm_none, sub_mul, Finset.sum_sub_distrib, θ]
    rw [Int.cast_one] at hk ⊢
    have hnn : ∀ i, 0 ≤ ((θ i : ℝ) - β i) * wallForm C ⟨j, some i⟩ x := fun i =>
      mul_nonneg (sub_nonneg.2 (hβθ i)) (hdom j i)
    have hsum : ∑ i, ((θ i : ℝ) - β i) * wallForm C ⟨j, some i⟩ x = 0 :=
      le_antisymm (by rw [← hdiff, hk]; linarith [hle j]) (Finset.sum_nonneg fun i _ => hnn i)
    have hnone : wallForm C ⟨j, none⟩ x = 1 := by linarith [hdiff x]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum
    have hyn : wallForm C ⟨j, none⟩ y = c := by
      rw [hy _ (mem_wallSet.2 hnone), wallLevel, mul_one]
    have hsy : ∑ i, ((θ i : ℝ) - β i) * wallForm C ⟨j, some i⟩ y = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rcases mul_eq_zero.1 (hz i hi) with h2 | h2
        · rw [h2, zero_mul]
        · rw [hsome i h2, mul_zero]
    linarith [hdiff y]

/-- **A closed face is the set of the points on its walls.** -/
theorem closedFace_eq {x : (Σ j, I j) → ℝ} (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) :
    h.toIsCompactFrame.closedFace x =
      {y | y ∈ h.toIsCompactFrame.alcoveSystem.alcove ∧ wallSet C x ⊆ wallSet C y} := by
  ext y
  refine and_congr_right fun _ => ⟨fun hxy w hw => mem_wallSet.2 ?_, fun hsub α hα k hk => ?_⟩
  · obtain ⟨j, (_ | i)⟩ := w
    · simpa [wallLevel] using hxy _ (h.wallForm_mem_rootForms ⟨j, none⟩) 1
        (by simpa [wallLevel] using mem_wallSet.1 hw)
    · simpa [wallLevel] using hxy _ (h.wallForm_mem_rootForms ⟨j, some i⟩) 0
        (by simpa [wallLevel] using mem_wallSet.1 hw)
  · simpa using h.apply_eq_mul hα hx hk (c := 1) fun w hw => by
      rw [one_mul]
      exact mem_wallSet.1 (hsub hw)

/-- **An open face is the set of the points with its walls.** -/
theorem openFace_eq {x : (Σ j, I j) → ℝ} (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) :
    h.toIsCompactFrame.openFace x =
      {y | y ∈ h.toIsCompactFrame.alcoveSystem.alcove ∧ wallSet C y = wallSet C x} := by
  ext y
  constructor
  · intro hy
    have h1 := h.toIsCompactFrame.openFace_subset_closedFace x hy
    rw [h.closedFace_eq hx] at h1
    have h2 : x ∈ h.toIsCompactFrame.closedFace y :=
      ⟨hx, fun α hα k hk => (hy.2 α hα k).1 hk⟩
    rw [h.closedFace_eq hy.1] at h2
    exact ⟨hy.1, subset_antisymm h2.2 h1.2⟩
  · rintro ⟨hy, hxy⟩
    have h1 : y ∈ h.toIsCompactFrame.closedFace x :=
      (h.closedFace_eq hx).symm ▸ ⟨hy, hxy.ge⟩
    have h2 : x ∈ h.toIsCompactFrame.closedFace y :=
      (h.closedFace_eq hy).symm ▸ ⟨hx, hxy.le⟩
    exact ⟨hy, fun α hα k => ⟨h2.2 α hα k, h1.2 α hα k⟩⟩

/-- **Faces are determined by their walls.** -/
theorem openFace_eq_iff {x y : (Σ j, I j) → ℝ}
    (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove)
    (hy : y ∈ h.toIsCompactFrame.alcoveSystem.alcove) :
    h.toIsCompactFrame.openFace x = h.toIsCompactFrame.openFace y ↔
      wallSet C x = wallSet C y := by
  refine ⟨fun heq => ?_, fun heq => by rw [h.openFace_eq hx, h.openFace_eq hy, heq]⟩
  have h1 := h.toIsCompactFrame.mem_openFace_self hx
  rw [heq, h.openFace_eq hy] at h1
  exact h1.2

/-- The direction of a face is the common kernel of its walls. -/
theorem mem_faceDir_iff {x v : (Σ j, I j) → ℝ}
    (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) :
    v ∈ h.toIsCompactFrame.faceDir x ↔ ∀ w ∈ wallSet C x, wallForm C w v = 0 := by
  refine ⟨fun hv w hw => ?_, fun hv α hα ⟨k, hk⟩ => ?_⟩
  · refine hv _ (h.wallForm_mem_rootForms w) ?_
    obtain ⟨j, (_ | i)⟩ := w
    · exact ⟨1, by simpa [wallLevel] using mem_wallSet.1 hw⟩
    · exact ⟨0, by simpa [wallLevel] using mem_wallSet.1 hw⟩
  · simpa using h.apply_eq_mul hα hx hk (c := 0) fun w hw => by rw [zero_mul]; exact hv w hw

/-- Every system of values of the simple roots occurs. -/
theorem exists_wallForm_eq (u : (Σ j, I j) → ℝ) :
    ∃ v, ∀ j i, wallForm C ⟨j, some i⟩ v = u ⟨j, i⟩ := by
  let T : ((Σ j, I j) → ℝ) →ₗ[ℝ] ((Σ j, I j) → ℝ) :=
    LinearMap.pi fun x => wallForm C ⟨x.1, some x.2⟩
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv =>
    h.toIsCompactFrame.alcoveSystem.eq_zero_of_simple fun ⟨j, i⟩ => by
      rw [h.simple_eq]
      exact congrFun hv ⟨j, i⟩
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hT u
  exact ⟨v, fun j i => congrFun hv ⟨j, i⟩⟩

/-- **Every cell is the set of the walls through a point of the alcove.** -/
theorem exists_wallSet_eq {P : Finset (Σ j, Option (I j))} (hP : IsCell P) :
    ∃ x ∈ h.toIsCompactFrame.alcoveSystem.alcove, wallSet C x = P := by
  classical
  -- the walls missed in a factor share the barycentric coordinates equally
  let m : J → ℝ := fun j => (Finset.univ.filter fun o => (⟨j, o⟩ : Σ j, Option (I j)) ∉ P).card
  let t : (Σ j, Option (I j)) → ℝ := fun w => if w ∈ P then 0 else (m w.1)⁻¹
  have hm : ∀ j, 0 < m j := fun j => by
    obtain ⟨o, ho⟩ := isCell_iff.1 hP j
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, by simp [ho]⟩)
  have ht : ∀ j, ∑ o, t ⟨j, o⟩ = 1 := fun j => by
    simp only [t, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (hm j).ne'
  have ht0 : ∀ w, t w = 0 ↔ w ∈ P := fun w => by
    simp only [t]
    split_ifs with hw <;> simp [hw, (hm w.1).ne']
  have htn : ∀ w, 0 ≤ t w := fun w => by
    simp only [t]
    split_ifs <;> simp [(hm w.1).le]
  have hc : ∀ j i, (0 : ℝ) < ((C j).highestRoot i : ℝ) := fun j i =>
    Int.cast_pos.2 (h.highestRoot_pos j i)
  obtain ⟨x, hx⟩ := h.exists_wallForm_eq
    fun y => t ⟨y.1, some y.2⟩ / ((C y.1).highestRoot y.2 : ℝ)
  have hnone : ∀ j, wallForm C ⟨j, none⟩ x = 1 - t ⟨j, none⟩ := fun j => by
    rw [wallForm_none, ← ht j, Fintype.sum_option, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ => by rw [hx, mul_div_cancel₀ _ (hc j i).ne']
  refine ⟨x, h.mem_alcove_iff.2 ⟨fun j i => ?_, fun j => ?_⟩, ?_⟩
  · rw [hx]
    exact div_nonneg (htn _) (hc j i).le
  · rw [hnone]
    linarith [htn ⟨j, none⟩]
  · ext ⟨j, o⟩
    rw [mem_wallSet, ← ht0]
    cases o with
    | none => rw [hnone, wallLevel]; exact sub_eq_self
    | some i => simp [hx, wallLevel, (hc j i).ne']

/-- The roots of the walls of a cell take any values. -/
theorem exists_forall_wallForm_eq {P : Finset (Σ j, Option (I j))} (hP : IsCell P)
    (r : (Σ j, Option (I j)) → ℝ) : ∃ v, ∀ w ∈ P, wallForm C w v = r w := by
  classical
  choose o ho using isCell_iff.1 hP
  let z : (Σ j, I j) → ℝ := fun y =>
    if (⟨y.1, some y.2⟩ : Σ j, Option (I j)) ∈ P then r ⟨y.1, some y.2⟩ else 0
  let u : (Σ j, I j) → ℝ := fun y =>
    if o y.1 = some y.2 then
      (r ⟨y.1, none⟩ - ∑ i, ((C y.1).highestRoot i : ℝ) * z ⟨y.1, i⟩) /
        ((C y.1).highestRoot y.2 : ℝ)
    else z y
  obtain ⟨v, hv⟩ := h.exists_wallForm_eq u
  refine ⟨v, fun w hw => ?_⟩
  obtain ⟨j, (_ | i)⟩ := w
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀, o j = some i₀ :=
      Option.ne_none_iff_exists'.1 fun e => ho j (e ▸ hw)
    have hz : z ⟨j, i₀⟩ = 0 := if_neg (hi₀ ▸ ho j)
    have hu₀ : u ⟨j, i₀⟩ = (r ⟨j, none⟩ - ∑ i, ((C j).highestRoot i : ℝ) * z ⟨j, i⟩) /
        ((C j).highestRoot i₀ : ℝ) := if_pos hi₀
    have hrest : ∀ i ∈ Finset.univ.erase i₀, ((C j).highestRoot i : ℝ) * u ⟨j, i⟩ =
        ((C j).highestRoot i : ℝ) * z ⟨j, i⟩ := fun i hi => by
      rw [show u ⟨j, i⟩ = z ⟨j, i⟩ from if_neg fun e => (Finset.mem_erase.1 hi).1
        (Option.some_injective _ (e.symm.trans hi₀))]
    rw [wallForm_none]
    simp only [hv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hu₀,
      mul_div_cancel₀ _ (Int.cast_ne_zero.2 (h.highestRoot_pos j i₀).ne'),
      Finset.sum_congr rfl hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hz, mul_zero,
      zero_add, sub_add_cancel]
  · have hne : o j ≠ some i := fun e => ho j (e ▸ hw)
    rw [hv, show u ⟨j, i⟩ = z ⟨j, i⟩ from if_neg hne, show z ⟨j, i⟩ = _ from if_pos hw]

/-- **The dimension of a face and the number of its walls add up to the rank.** -/
theorem faceDim_add_card {x : (Σ j, I j) → ℝ}
    (hx : x ∈ h.toIsCompactFrame.alcoveSystem.alcove) :
    h.toIsCompactFrame.faceDim x + (wallSet C x).card = ∑ j, Fintype.card (I j) := by
  classical
  let T : ((Σ j, I j) → ℝ) →ₗ[ℝ] (↥(wallSet C x) → ℝ) := LinearMap.pi fun w => wallForm C w
  have hker : LinearMap.ker T = h.toIsCompactFrame.faceDir x := by
    ext v
    rw [h.mem_faceDir_iff hx, LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  have hsurj : Function.Surjective T := fun r => by
    obtain ⟨v, hv⟩ := h.exists_forall_wallForm_eq (isCell_wallSet (C := C) (x := x))
      fun w => if hw : w ∈ wallSet C x then r ⟨w, hw⟩ else 0
    exact ⟨v, funext fun w => (hv w w.2).trans (dif_pos w.2)⟩
  have h1 := T.finrank_range_add_finrank_ker
  rw [hker, LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_sigma] at h1
  rw [IsCompactFrame.faceDim]
  omega

end IsFactorFrame

end LieStrata

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support}

/-- **The frame of a decomposition**, whose torus is that of the loops that define the level. -/
theorem IsAdaptedDecomposition.exists_isFactorFrame (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    ∃ (B : LieAlgebra.Basis (Σ j, I j) H) (τ : L →ₛₗ[starRingEnd ℂ] L),
      LieStrata.IsFactorFrame (matrixSubmonoid G) φ C B τ ∧
        ∀ y, LieStrata.torusPoint B φ y = NormedSpace.exp (∑ x, y x •
          ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) := by
  obtain ⟨B, τ, hF, hh, hsame, hother⟩ := h.exists_isCompactFrame hG
  refine ⟨B, τ, ⟨hF, h.isFiniteType, h.isIndecomposable, hsame, hother⟩, fun y => ?_⟩
  rw [LieStrata.torusPoint, LieStrata.torusDir]
  congr 1
  simp only [LieStrata.cartanVec, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum,
    Finset.smul_sum, hh]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_comm, Complex.coe_smul]

end KTheory.ConjugationTwisting
