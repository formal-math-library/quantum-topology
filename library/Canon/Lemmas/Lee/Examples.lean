/-
The filtered Lee complexes of a few standard diagrams and the gradings of their homology.
-/
import Canon.Lemmas.Filtration.Gradings
import Canon.Lemmas.Filtration.Cancellation
import Canon.Lemmas.Lee.Corner
import Canon.Lemmas.Homfly.Examples

/-!
# The Lee homology of a few standard diagrams

## The Lee complex of the negative kink

A diagram of the unknot with one crossing has two smoothings: one with a single circle and one
with two circles. Its Lee complex has six generators, `Sum.inl c` for the single circle labelled
`c` and `Sum.inr (a, b)` for the two circles labelled `a` and `b`; the label `true` stands for
`v₋` and `false` for `v₊`.

If the one-circle smoothing comes first, as for the negative kink, the differential is Lee's
comultiplication (`splitMatrix`): `v₊ ↦ v₊ ⊗ v₋ + v₋ ⊗ v₊`, `v₋ ↦ v₋ ⊗ v₋ + v₊ ⊗ v₊`. With the
degree `(number of v₊) - (number of v₋) + (number of the smoothing)`, the gradings of the nonzero
homology classes are `1` and `3` (`gradings_split`), and `c + 1` and `c + 3` after adding `c` to
every degree (`gradings_split_add`). After the shift `n₊ - 2 n₋ = -2` this gives `-1, 1`, the
values for the unknot.

## Gradings of the Lee homology of standard diagrams

For the diagrams of `Canon/Lemmas/Homfly/Examples.lean` the set `KhovanovB.leeGradings D e` of the
gradings of the nonzero classes of Lee homology, for the degree of the enhanced states shifted
by `e`, is computed:

* `leeGradings_loops_one`, `leeGradings_loops_two`: one circle, `{e - 1, e + 1}`; two circles,
  `{e - 2, e, e + 2}`;
* `leeGradings_kinkPos`, `leeGradings_kinkNeg`: the diagrams of the unknot with one crossing,
  `{e - 2, e}` and `{e + 1, e + 3}`;
* `leeGradings_trefoilRight`: the right-handed trefoil, `{e - 2, e}`;
* `leeGradings_knot819`: the knot `8_19`, the torus knot of type `(3, 4)`, `{e - 3, e - 1}`.

With `e = n₊ - 2 n₋` these give `s_min` and `s_max`: `-1, 1` for the two kinks and the circle,
`1, 3` for the trefoil and `5, 7` for `8_19`.
-/

namespace KhovanovB.KinkModel

open FilteredComplex

/-- Generators of the Lee complex of a diagram with one crossing. -/
abbrev Gen : Type := Bool ⊕ (Bool × Bool)

/-- The degree of a label: `-1` for `v₋` (`true`) and `1` for `v₊` (`false`). -/
def labelDegree (a : Bool) : ℤ := if a then -1 else 1

/-- Lee's comultiplication as a matrix from the one-circle generators to the two-circle ones. -/
def splitMatrix : Matrix Gen Gen ℚ := fun i j =>
  match i, j with
  | Sum.inl c, Sum.inr (a, b) => if xor a b = !c then 1 else 0
  | _, _ => 0

/-- Degrees when the one-circle smoothing is the first one. -/
def splitDegree : Gen → ℤ
  | Sum.inl c => labelDegree c
  | Sum.inr (a, b) => labelDegree a + labelDegree b + 1

section Split

/-- The split differential at a two-circle generator. -/
theorem split_apply_inr (f : Gen → ℚ) (a b : Bool) :
    splitMatrix.vecMulLinear f (Sum.inr (a, b)) = f (Sum.inl (!(xor a b))) := by
  cases a <;> cases b <;>
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, splitMatrix]

/-- The split differential vanishes at the one-circle generators. -/
theorem split_apply_inl (f : Gen → ℚ) (c : Bool) :
    splitMatrix.vecMulLinear f (Sum.inl c) = 0 := by
  simp [Matrix.vecMul, dotProduct, splitMatrix]

/-- Every two-circle generator is a cycle of the split differential. -/
theorem single_inr_mem_ker (p : Bool × Bool) :
    (Pi.single (Sum.inr p) 1 : Gen → ℚ) ∈ LinearMap.ker splitMatrix.vecMulLinear := by
  rw [LinearMap.mem_ker]
  funext j
  rcases j with c | ⟨a, b⟩
  · simp [split_apply_inl]
  · simp [split_apply_inr]

/-- Every homology class of the split differential is a combination of the classes of the
generators `v₋ ⊗ v₊` and `v₊ ⊗ v₊`. -/
theorem split_span
    (x : LinearMap.ker splitMatrix.vecMulLinear ⧸
      (LinearMap.range splitMatrix.vecMulLinear).submoduleOf
        (LinearMap.ker splitMatrix.vecMulLinear)) :
    ∃ a b : ℚ, x = a • Submodule.Quotient.mk ⟨_, single_inr_mem_ker (true, false)⟩ +
      b • Submodule.Quotient.mk ⟨_, single_inr_mem_ker (false, false)⟩ := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨(z : Gen → ℚ) (Sum.inr (true, false)) - (z : Gen → ℚ) (Sum.inr (false, true)),
    (z : Gen → ℚ) (Sum.inr (false, false)) - (z : Gen → ℚ) (Sum.inr (true, true)), ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.eq]
  have hz := LinearMap.mem_ker.1 z.2
  have h0 := congrFun hz (Sum.inr (true, false))
  have h1 := congrFun hz (Sum.inr (true, true))
  rw [split_apply_inr] at h0 h1
  simp only [Pi.zero_apply, Bool.xor_false, Bool.not_true, Bool.xor_self, Bool.not_false]
    at h0 h1
  show ((z : Gen → ℚ) -
    (((z : Gen → ℚ) (Sum.inr (true, false)) - (z : Gen → ℚ) (Sum.inr (false, true))) •
        (Pi.single (Sum.inr (true, false)) 1 : Gen → ℚ) +
      ((z : Gen → ℚ) (Sum.inr (false, false)) - (z : Gen → ℚ) (Sum.inr (true, true))) •
        (Pi.single (Sum.inr (false, false)) 1 : Gen → ℚ))) ∈
      LinearMap.range splitMatrix.vecMulLinear
  refine ⟨(z : Gen → ℚ) (Sum.inr (true, true)) • Pi.single (Sum.inl true) 1 +
    (z : Gen → ℚ) (Sum.inr (false, true)) • Pi.single (Sum.inl false) 1, ?_⟩
  funext j
  rcases j with c | ⟨a, b⟩
  · rw [split_apply_inl]
    cases c <;> simp [h0, h1]
  · rw [split_apply_inr]
    cases a <;> cases b <;> simp

/-- The gradings of the nonzero homology classes of the split complex are `1` and `3`. -/
theorem gradings_split :
    {n | ∃ x : LinearMap.ker splitMatrix.vecMulLinear ⧸
        (LinearMap.range splitMatrix.vecMulLinear).submoduleOf
          (LinearMap.ker splitMatrix.vecMulLinear),
      x ≠ 0 ∧ HasGrading (inducedFiltration splitMatrix.vecMulLinear
        (degreeFiltration (Pi.basisFun ℚ Gen) splitDegree)) x n} = {1, 3} := by
  have hmem : ∀ (p : Bool × Bool) (n : ℤ), n ≤ splitDegree (Sum.inr p) →
      (Pi.single (Sum.inr p) 1 : Gen → ℚ) ∈ degreeFiltration (Pi.basisFun ℚ Gen) splitDegree n := by
    intro p n hn
    rw [mem_degreeFiltration_basisFun_iff]
    intro i hi
    have : i = Sum.inr p := by
      by_contra h
      exact hi (by simp [h])
    rw [this]
    exact hn
  have hvanish : ∀ (n : ℤ) (x : Gen → ℚ),
      x ∈ degreeFiltration (Pi.basisFun ℚ Gen) splitDegree n → ∀ i, splitDegree i < n → x i = 0 := by
    intro n x hx i hi
    rw [mem_degreeFiltration_basisFun_iff] at hx
    by_contra h
    have := hx i h
    omega
  -- the class of `v₋ ⊗ v₊` has grading `1`
  have h₁ : HasGrading (inducedFiltration splitMatrix.vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ Gen) splitDegree))
      (Submodule.Quotient.mk ⟨_, single_inr_mem_ker (true, false)⟩ :
        LinearMap.ker splitMatrix.vecMulLinear ⧸
          (LinearMap.range splitMatrix.vecMulLinear).submoduleOf
            (LinearMap.ker splitMatrix.vecMulLinear)) 1 := by
    refine ⟨mk_mem_inducedFiltration _ _ _ (hmem _ _ (by decide)), ?_⟩
    refine mk_notMem_inducedFiltration_of_functional _ _
      ((LinearMap.proj (Sum.inr (true, false)) : (Gen → ℚ) →ₗ[ℚ] ℚ) -
        LinearMap.proj (Sum.inr (false, true))) (fun y => ?_) (fun x hx _ => ?_) _ ?_
    · show splitMatrix.vecMulLinear y (Sum.inr (true, false)) -
        splitMatrix.vecMulLinear y (Sum.inr (false, true)) = 0
      rw [split_apply_inr, split_apply_inr]
      simp
    · simp [hvanish _ x hx (Sum.inr (true, false)) (by decide),
        hvanish _ x hx (Sum.inr (false, true)) (by decide)]
    · simp
  -- the class of `v₊ ⊗ v₊` has grading `3`
  have h₂ : HasGrading (inducedFiltration splitMatrix.vecMulLinear
      (degreeFiltration (Pi.basisFun ℚ Gen) splitDegree))
      (Submodule.Quotient.mk ⟨_, single_inr_mem_ker (false, false)⟩ :
        LinearMap.ker splitMatrix.vecMulLinear ⧸
          (LinearMap.range splitMatrix.vecMulLinear).submoduleOf
            (LinearMap.ker splitMatrix.vecMulLinear)) 3 := by
    refine ⟨mk_mem_inducedFiltration _ _ _ (hmem _ _ (by decide)), ?_⟩
    refine mk_notMem_inducedFiltration_of_functional _ _
      ((LinearMap.proj (Sum.inr (false, false)) : (Gen → ℚ) →ₗ[ℚ] ℚ) -
        LinearMap.proj (Sum.inr (true, true))) (fun y => ?_) (fun x hx _ => ?_) _ ?_
    · show splitMatrix.vecMulLinear y (Sum.inr (false, false)) -
        splitMatrix.vecMulLinear y (Sum.inr (true, true)) = 0
      rw [split_apply_inr, split_apply_inr]
      simp
    · simp [hvanish _ x hx (Sum.inr (false, false)) (by decide),
        hvanish _ x hx (Sum.inr (true, true)) (by decide)]
    · simp
  exact gradings_eq_pair
    (inducedFiltration_antitone _ _ (degreeFiltration_antitone _ splitDegree)) split_span h₁ h₂
    (by norm_num)

/-- The gradings of the split complex after adding `c` to every degree are `c + 1` and
`c + 3`. -/
theorem gradings_split_add (c : ℤ) :
    {n | ∃ x : LinearMap.ker splitMatrix.vecMulLinear ⧸
        (LinearMap.range splitMatrix.vecMulLinear).submoduleOf
          (LinearMap.ker splitMatrix.vecMulLinear),
      x ≠ 0 ∧ HasGrading (inducedFiltration splitMatrix.vecMulLinear
        (degreeFiltration (Pi.basisFun ℚ Gen) fun g => splitDegree g + c)) x n} =
      {c + 1, c + 3} := by
  have h : (degreeFiltration (Pi.basisFun ℚ Gen) fun g => splitDegree g + c) =
      fun n => degreeFiltration (Pi.basisFun ℚ Gen) splitDegree (n - c) :=
    funext fun n => degreeFiltration_add_const _ _ c n
  rw [h, gradings_shift, gradings_split]
  ext n
  simp only [Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor <;> rintro (h | h) <;> first | (left; omega) | (right; omega)

end Split

end KhovanovB.KinkModel

namespace KhovanovB

open Diagram FilteredComplex LinkPoly.HomflyExample

/-! ### Diagrams without crossings -/

/-- The gradings of the Lee homology of the circle without crossings, for the degree shifted by
`e`, are `e - 1` and `e + 1`. -/
theorem leeGradings_loops_one (e : ℤ) : leeGradings (loops 1) e = {e - 1, e + 1} := by
  rw [leeGradings_of_numCrossings_eq_zero rfl]
  have h : ∀ x : EnhancedState (loops 1), x.qDegree = -1 ∨ x.qDegree = 1 := by decide +kernel
  have h1 : ∃ x : EnhancedState (loops 1), x.qDegree = -1 := by decide +kernel
  have h2 : ∃ x : EnhancedState (loops 1), x.qDegree = 1 := by decide +kernel
  ext i
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases h x with h | h <;> rw [h] <;> omega
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := h1
      exact ⟨x, by rw [hx]; ring⟩
    · obtain ⟨x, hx⟩ := h2
      exact ⟨x, by rw [hx]; ring⟩

/-- The gradings of the Lee homology of two circles without crossings, for the degree shifted by
`e`, are `e - 2`, `e` and `e + 2`. -/
theorem leeGradings_loops_two (e : ℤ) : leeGradings (loops 2) e = {e - 2, e, e + 2} := by
  rw [leeGradings_of_numCrossings_eq_zero rfl]
  have h : ∀ x : EnhancedState (loops 2), x.qDegree = -2 ∨ x.qDegree = 0 ∨ x.qDegree = 2 := by
    decide +kernel
  have h1 : ∃ x : EnhancedState (loops 2), x.qDegree = -2 := by decide +kernel
  have h2 : ∃ x : EnhancedState (loops 2), x.qDegree = 0 := by decide +kernel
  have h3 : ∃ x : EnhancedState (loops 2), x.qDegree = 2 := by decide +kernel
  ext i
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rcases h x with h | h | h <;> rw [h] <;> omega
  · rintro (rfl | rfl | rfl)
    · obtain ⟨x, hx⟩ := h1
      exact ⟨x, by rw [hx]; ring⟩
    · obtain ⟨x, hx⟩ := h2
      exact ⟨x, by rw [hx]; ring⟩
    · obtain ⟨x, hx⟩ := h3
      exact ⟨x, by rw [hx]; ring⟩

/-! ### Diagrams whose crossings are all positive -/

/-- The gradings of the Lee homology of the positive kink, for the degree shifted by `e`, are
`e - 2` and `e`. -/
theorem leeGradings_kinkPos (e : ℤ) : leeGradings kinkPos e = {e - 2, e} := by
  have h := leeGradings_of_alternating_corner (D := kinkPos) (by decide) (by decide)
    (fun C => decide (C = kinkPos.dartCircle (fun _ => false) ((0 : Fin 1), 0)))
    (by decide +kernel) e
  have hk : kinkPos.numCircles (fun _ => false) = 2 := by decide
  rw [h, hk, Nat.cast_ofNat, sub_add_cancel]

/-- The gradings of the Lee homology of the right-handed trefoil, for the degree shifted by `e`,
are `e - 2` and `e`. -/
theorem leeGradings_trefoilRight (e : ℤ) : leeGradings trefoilRight e = {e - 2, e} := by
  have h := leeGradings_of_alternating_corner (D := trefoilRight) (by decide) (by decide)
    (fun C => decide (C = trefoilRight.dartCircle (fun _ => false) ((0 : Fin 3), 0)))
    (by decide +kernel) e
  have hk : trefoilRight.numCircles (fun _ => false) = 2 := by decide
  rw [h, hk, Nat.cast_ofNat, sub_add_cancel]

/-- The gradings of the Lee homology of the diagram of the knot `8_19` with eight positive
crossings, for the degree shifted by `e`, are `e - 3` and `e - 1`. -/
theorem leeGradings_knot819 (e : ℤ) : leeGradings knot819 e = {e - 3, e - 1} := by
  have h := leeGradings_of_alternating_corner (D := knot819) (by decide +kernel)
    (by decide +kernel)
    (fun C => decide (C = knot819.dartCircle (fun _ => false) ((0 : Fin 8), 2)))
    (by decide +kernel) e
  have hk : knot819.numCircles (fun _ => false) = 3 := by decide +kernel
  rw [h, hk, Nat.cast_ofNat, show e - 3 + 2 = e - 1 by ring]

/-! ### The negative kink -/

/-- The generator of the one-crossing model that an enhanced state of the negative kink names:
the label of the circle of the `0`-smoothing, or the labels of the two circles of the
`1`-smoothing. -/
def kinkNegGen (x : EnhancedState kinkNeg) : KinkModel.Gen :=
  if x.state (0 : Fin 1) = false then
    Sum.inl (x.label (kinkNeg.dartCircle x.state ((0 : Fin 1), 0)))
  else Sum.inr (x.label (kinkNeg.dartCircle x.state ((0 : Fin 1), 0)),
    x.label (kinkNeg.dartCircle x.state ((0 : Fin 1), 2)))

/-- The enhanced states of the negative kink are the generators of the one-crossing model. -/
theorem kinkNegGen_bijective : Function.Bijective kinkNegGen :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by decide +kernel⟩

/-- Lee's differential of the negative kink is the comultiplication of the one-crossing model. -/
theorem leeIncidence_kinkNeg : ∀ x y : EnhancedState kinkNeg, leeIncidence kinkNeg x y =
    match kinkNegGen x, kinkNegGen y with
    | Sum.inl c, Sum.inr (a, b) => if xor a b = !c then 1 else 0
    | _, _ => 0 := by decide +kernel

/-- The degree of an enhanced state of the negative kink is the degree of its generator. -/
theorem qDegree_kinkNeg :
    ∀ x : EnhancedState kinkNeg, x.qDegree = KinkModel.splitDegree (kinkNegGen x) := by
  decide +kernel

/-- The gradings of the Lee homology of the negative kink, for the degree shifted by `e`, are
`e + 1` and `e + 3`. -/
theorem leeGradings_kinkNeg (e : ℤ) : leeGradings kinkNeg e = {e + 1, e + 3} := by
  have key := filteredEquiv_reindex KinkModel.splitMatrix
    (Matrix.of fun x y : EnhancedState kinkNeg => (leeIncidence kinkNeg x y : ℚ))
    (Equiv.ofBijective kinkNegGen kinkNegGen_bijective) (fun _ => 1)
    (fun x y => by
      simp only [Units.val_one, one_mul, mul_one, Matrix.of_apply, Equiv.ofBijective_apply]
      rw [leeIncidence_kinkNeg]
      unfold KinkModel.splitMatrix
      rcases kinkNegGen x with c | ⟨a, b⟩ <;> rcases kinkNegGen y with c' | ⟨a', b'⟩ <;> simp)
    (fun g => KinkModel.splitDegree g + e)
  have hq : (fun x : EnhancedState kinkNeg =>
      KinkModel.splitDegree (Equiv.ofBijective kinkNegGen kinkNegGen_bijective x) + e) =
      fun x => x.qDegree + e := by
    funext x
    rw [qDegree_kinkNeg, Equiv.ofBijective_apply]
  rw [hq] at key
  exact key.symm.gradings_eq.trans (KinkModel.gradings_split_add e)

end KhovanovB
