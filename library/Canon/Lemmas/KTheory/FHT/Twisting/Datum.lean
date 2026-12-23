/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.FHT.Twisting.BlockFamily
import Canon.Lemmas.KTheory.FHT.Twisting.StepOperator
import Mathlib.Topology.PartitionOfUnity

/-!
# The actions of the centralisers on frames over the alcove

Finitely many points of the alcove have stars that cover it; a partition of unity subordinate to
them divides the interval, over a point `a` of the alcove, into slots, and on the slot of a point
`p` the component of the centraliser of `a`, contained in that of `p`, acts projectively by the
representation at `p`.  As the phases are common, this is an action on the frames of the fields on
the interval.  Near a point `a₀` it extends to the component of `a₀`, continuously in the point
of the alcove, the element and the frame together.

## Main definitions

* `LieStrata.TwistingDatum`: the points, representations and weights.
* `LieStrata.TwistingDatum.move`: the action on frames.

## Main results

* `LieStrata.IsCompactFrame.nonempty_twistingDatum`: existence.
* `LieStrata.TwistingDatum.move_mul`: the action.
* `LieStrata.TwistingDatum.continuous_move`: continuity.
-/

open Module LieAlgebra KTheory Set Topology
open scoped Matrix.Norms.L2Operator Matrix Kronecker ComplexConjugate

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {F : LinearMap.BilinForm ℝ (ι → ℝ)}

/-- Finitely many representations with weights on the alcove: near a point of the alcove the
weight of a representation vanishes unless its point lies in the closed face of that point. -/
structure TwistingDatum (hF : IsCompactFrame G φ b τ) (F : LinearMap.BilinForm ℝ (ι → ℝ)) where
  /-- The number of points. -/
  size : ℕ
  /-- The points. -/
  point : Fin size → ι → ℝ
  /-- The representations. -/
  rep : ∀ j, StarRep b φ τ F (point j)
  /-- The weights. -/
  weight : Fin size → (ι → ℝ) → ℝ
  /-- They are continuous. -/
  continuous_weight : ∀ j, Continuous (weight j)
  /-- They are not negative. -/
  weight_nonneg : ∀ j a, 0 ≤ weight j a
  /-- They add up to one on the alcove. -/
  sum_weight : ∀ a ∈ hF.alcoveSystem.alcove, ∑ j, weight j a = 1
  /-- Their closed supports lie in the stars of the points. -/
  mem_closedFace : ∀ j, ∀ a ∈ hF.alcoveSystem.alcove, a ∈ tsupport (weight j) →
    point j ∈ hF.closedFace a

omit [DecidableEq ι] [IsKilling ℂ L] in
/-- The points whose closed face contains a given point form an open set. -/
theorem isOpen_setOf_roots_keep (b : LieAlgebra.Basis ι H) (p : ι → ℝ) :
    IsOpen {a : ι → ℝ | ∀ α ∈ rootForms b, ∀ k : ℤ, α a = k → α p = k} := by
  have h : {a : ι → ℝ | ∀ α ∈ rootForms b, ∀ k : ℤ, α a = k → α p = k} =
      ⋂ α ∈ rootForms b, (α ⁻¹' (Int.cast '' {k : ℤ | α p ≠ k}))ᶜ := by
    ext a
    simp only [mem_iInter₂, mem_compl_iff, mem_preimage, Set.mem_image, mem_ofPred_eq, not_exists,
      not_and]
    exact forall₂_congr fun α _ => forall_congr' fun k =>
      ⟨fun h hp hk => hp (h hk.symm), fun h hk => by_contra fun hp => h hp hk.symm⟩
  rw [h]
  exact isOpen_biInter_finset fun α _ =>
    ((Int.isClosedEmbedding_coe_real.isClosedMap _ (isClosed_discrete _)).preimage
      α.continuous_of_finiteDimensional).isOpen_compl

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

omit [DecidableEq ι] in
/-- An element of the component of a torus point is conjugate into the torus within it. -/
theorem exists_decomposition {a₀ : ι → ℝ} {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ (torusPoint b φ a₀)) :
    ∃ p : Matrix n n ℂ × (ι → ℝ), p.1 ∈ centralizerComponent φ τ (torusPoint b φ a₀) ∧
      p.1 * torusPoint b φ p.2 * p.1.adjugate = g := by
  obtain ⟨k, hk, z, hz⟩ := hF.exists_conj_torusPoint_centralizerComponent
    (fun z => (hF.commute_torusDir a₀ z).exp_left) hg
  exact ⟨(k, z), hk, hz⟩

/-- **There is a datum.** -/
theorem nonempty_twistingDatum
    (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x) :
    Nonempty (TwistingDatum hF F) := by
  let S := hF.alcoveSystem
  obtain ⟨t, htA, htf, htc⟩ := S.isCompact_alcove.elim_finite_subcover_image
    (b := S.alcove) (c := fun p => {a | ∀ α ∈ rootForms b, ∀ k : ℤ, α a = k → α p = k})
    (fun p _ => isOpen_setOf_roots_keep b p)
    (fun a ha => mem_iUnion₂.2 ⟨a, ha, fun _ _ _ h => h⟩)
  obtain ⟨m, p, hpt⟩ := htf.fin_param
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate
    (ι := Fin m) (S.isCompact_alcove.isClosed)
    (fun j => {a | ∀ α ∈ rootForms b, ∀ k : ℤ, α a = k → α (p j) = k})
    (fun j => isOpen_setOf_roots_keep b _) (fun a ha => by
      obtain ⟨q, hq, haq⟩ := mem_iUnion₂.1 (htc ha)
      rw [← hpt.2] at hq
      obtain ⟨j, rfl⟩ := hq
      exact mem_iUnion.2 ⟨j, haq⟩)
  refine ⟨⟨m, p, fun j => (hF.nonempty_starRep hFr (p j)).some, fun j => f j,
    fun j => (f j).continuous, fun j a => f.nonneg j a, fun a ha => ?_, fun j a ha hsupp => ?_⟩⟩
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one ha
  · exact ⟨htA (hpt.2 ▸ mem_range_self j), hf j hsupp⟩

end IsCompactFrame

namespace TwistingDatum

variable {hF : IsCompactFrame G φ b τ} (D : TwistingDatum hF F)

/-- The index of the common space of the representations. -/
abbrev Index : Type :=
  ∀ j, Fin (D.rep j).dim

/-- The common space is not zero. -/
instance : Nonempty D.Index :=
  ⟨fun j => ⟨0, (D.rep j).dim_pos⟩⟩

/-- A matrix of one representation on the common space. -/
def amplify (j : Fin D.size) (A : Matrix (Fin (D.rep j).dim) (Fin (D.rep j).dim) ℂ) :
    Matrix D.Index D.Index ℂ :=
  (A ⊗ₖ (1 : Matrix (∀ i : {i // i ≠ j}, Fin (D.rep i).dim) _ ℂ)).submatrix
    (Equiv.piSplitAt j fun i => Fin (D.rep i).dim) (Equiv.piSplitAt j fun i => Fin (D.rep i).dim)

/-- Amplification is multiplicative. -/
theorem amplify_mul (j : Fin D.size) (A A' : Matrix (Fin (D.rep j).dim) (Fin (D.rep j).dim) ℂ) :
    D.amplify j (A * A') = D.amplify j A * D.amplify j A' := by
  rw [amplify, amplify, amplify, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one]

/-- Amplification takes one to one. -/
theorem amplify_one (j : Fin D.size) : D.amplify j 1 = 1 := by
  rw [amplify, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Amplification is linear in scalars. -/
theorem amplify_smul (j : Fin D.size) (z : ℂ)
    (A : Matrix (Fin (D.rep j).dim) (Fin (D.rep j).dim) ℂ) :
    D.amplify j (z • A) = z • D.amplify j A := by
  rw [amplify, Matrix.smul_kronecker, Matrix.submatrix_smul]
  rfl

/-- Amplification commutes with the adjoint. -/
theorem star_amplify (j : Fin D.size) (A : Matrix (Fin (D.rep j).dim) (Fin (D.rep j).dim) ℂ) :
    star (D.amplify j A) = D.amplify j (star A) := by
  simp only [amplify, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Amplification preserves unitary matrices. -/
theorem amplify_mem {j : Fin D.size} {A : Matrix (Fin (D.rep j).dim) (Fin (D.rep j).dim) ℂ}
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) : D.amplify j A ∈ Matrix.unitaryGroup D.Index ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, D.star_amplify, ← D.amplify_mul,
    Matrix.mem_unitaryGroup_iff.1 hA, D.amplify_one]

/-- Amplification is continuous. -/
theorem continuous_amplify (j : Fin D.size) : Continuous (D.amplify j) :=
  continuous_matrix fun x y => by
    simp only [amplify, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    exact (Continuous.matrix_elem continuous_id _ _).mul continuous_const

/-- The cut points over a point: the partial sums of the weights. -/
def cutPoint (a : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin D.size => (j : ℕ) < k), D.weight j a

/-- The cut points increase. -/
theorem monotone_cutPoint (a : ι → ℝ) : Monotone (D.cutPoint a) := fun k l hkl =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.trans_le hkl)
    fun j _ _ => D.weight_nonneg j a

/-- The first cut point is zero. -/
theorem cutPoint_zero (a : ι → ℝ) : D.cutPoint a 0 = 0 := by
  simp [cutPoint]

/-- The last cut point is one over the alcove. -/
theorem cutPoint_size {a : ι → ℝ} (ha : a ∈ hF.alcoveSystem.alcove) :
    D.cutPoint a D.size = 1 := by
  rw [cutPoint, Finset.filter_true_of_mem fun j _ => j.2]
  exact D.sum_weight a ha

/-- Consecutive cut points differ by a weight. -/
theorem cutPoint_succ (a : ι → ℝ) (j : Fin D.size) :
    D.cutPoint a (j + 1) = D.cutPoint a j + D.weight j a := by
  have h : Finset.univ.filter (fun i : Fin D.size => (i : ℕ) < j + 1) =
      insert j (Finset.univ.filter fun i : Fin D.size => (i : ℕ) < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [cutPoint, h, Finset.sum_insert (by simp), add_comm]
  rfl

/-- The cut points depend continuously on the point. -/
theorem continuous_cutPoint (k : ℕ) : Continuous fun a => D.cutPoint a k :=
  continuous_finsetSum _ fun j _ => D.continuous_weight j

/-- The matrices, one for each representation, of an element of the component at `a₀`: for the
representations whose points lie in the closed face of `a₀` the conjugate of a lift. -/
def family (a₀ : ι → ℝ) (g : Matrix n n ℂ) (j : Fin D.size) : Matrix D.Index D.Index ℂ :=
  open Classical in
  if h : D.point j ∈ hF.closedFace a₀ ∧ g ∈ centralizerComponent φ τ (torusPoint b φ a₀) then
    D.amplify j ((D.rep j).value
      (hF.exists_decomposition h.2).choose.1 (hF.exists_decomposition h.2).choose.2)
  else 1

/-- The matrices of an element are unitary. -/
theorem family_mem (a₀ : ι → ℝ) (g : Matrix n n ℂ) (j : Fin D.size) :
    D.family a₀ g j ∈ Matrix.unitaryGroup D.Index ℂ := by
  unfold family
  split_ifs with h
  · refine D.amplify_mem ((D.rep j).value_mem
      (hF.centralizerComponent_le_of_mem_closedFace h.1 ?_) _)
    exact (hF.exists_decomposition h.2).choose_spec.1
  · exact one_mem _

/-- A point is adapted to `a₀` when only the representations with points in the closed face of
`a₀` have weight at it. -/
def Adapted (a₀ a : ι → ℝ) : Prop :=
  ∀ j, D.weight j a ≠ 0 → D.point j ∈ hF.closedFace a₀

/-- A point of the alcove is adapted to itself. -/
theorem adapted_self {a : ι → ℝ} (ha : a ∈ hF.alcoveSystem.alcove) : D.Adapted a a :=
  fun j hj => D.mem_closedFace j a ha (subset_tsupport _ hj)

/-- Near a point of the alcove all points are adapted to it. -/
theorem eventually_adapted {a₀ : ι → ℝ} (ha : a₀ ∈ hF.alcoveSystem.alcove) :
    ∀ᶠ a in 𝓝 a₀, D.Adapted a₀ a := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases h : a₀ ∈ tsupport (D.weight j)
  · exact Filter.Eventually.of_forall fun _ _ => D.mem_closedFace j a₀ ha h
  · filter_upwards [(isClosed_tsupport (D.weight j)).isOpen_compl.mem_nhds h] with a hna hne
    exact absurd (subset_tsupport _ hne) hna

/-- The operator on the fields of an element of the component at `a₀` over a point. -/
def operator (a₀ : ι → ℝ) (a : hF.alcoveSystem.alcove) (g : Matrix n n ℂ) :
    unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index) :=
  ⟨stepOperator (D.cutPoint a) (D.family a₀ g), stepOperator_mem_unitary (D.monotone_cutPoint a)
    (D.cutPoint_zero a).le (D.cutPoint_size a.2).ge (D.family_mem a₀ g)⟩

/-- **The action on frames.** -/
def move (a₀ : ι → ℝ) (a : hF.alcoveSystem.alcove) (g : Matrix n n ℂ)
    (ψ : Frame (StepSpace D.Index)) : Frame (StepSpace D.Index) :=
  ψ.conj (D.operator a₀ a g)

/-- The operator is a step operator. -/
theorem coe_operator (a₀ : ι → ℝ) (a : hF.alcoveSystem.alcove) (g : Matrix n n ℂ) :
    (D.operator a₀ a g : StepSpace D.Index →L[ℂ] StepSpace D.Index) =
      stepOperator (D.cutPoint a) (D.family a₀ g) :=
  rfl

/-- The action is conjugation by the operator. -/
theorem move_eq_conj (a₀ : ι → ℝ) (a : hF.alcoveSystem.alcove) (g : Matrix n n ℂ)
    (ψ : Frame (StepSpace D.Index)) : D.move a₀ a g ψ = ψ.conj (D.operator a₀ a g) :=
  rfl

variable {D}

/-- Tuples that agree up to a common phase where there is weight give operators that do. -/
theorem stepOperator_eq_smul {a : ι → ℝ} {V W : Fin D.size → Matrix D.Index D.Index ℂ} {c : ℂ}
    (h : ∀ j, D.weight j a ≠ 0 → V j = c • W j) :
    stepOperator (D.cutPoint a) V = c • stepOperator (D.cutPoint a) W := by
  rw [← stepOperator_smul]
  refine stepOperator_congr fun j hj => h j fun h0 => hj ?_
  rw [D.cutPoint_succ, h0, add_zero]

variable (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x)
include hFr

/-- The family of an element is that of any way to write it, up to one phase. -/
theorem exists_family_eq {a₀ : ι → ℝ} {k : Matrix n n ℂ}
    (hk : k ∈ centralizerComponent φ τ (torusPoint b φ a₀)) (z : ι → ℝ) :
    ∃ c : ℂ, ∀ j, D.point j ∈ hF.closedFace a₀ →
      D.family a₀ (k * torusPoint b φ z * k.adjugate) j =
        c • D.amplify j ((D.rep j).value k z) := by
  have hg : k * torusPoint b φ z * k.adjugate ∈ centralizerComponent φ τ (torusPoint b φ a₀) :=
    mul_mem (mul_mem hk (hF.torusPoint_mem_centralizerComponent a₀ z))
      (hF.adjugate_mem_centralizerComponent hk)
  have hex := hF.exists_decomposition hg
  obtain ⟨c, hc⟩ := hF.exists_phase hFr D.point D.rep hk hex.choose_spec.1
    hex.choose_spec.2.symm
  refine ⟨c, fun j hj => ?_⟩
  rw [family, dif_pos ⟨hj, hg⟩, hc j hj, D.amplify_smul]

/-- **The action is multiplicative.** -/
theorem move_mul {a₀ : ι → ℝ} {a : hF.alcoveSystem.alcove} (ha : D.Adapted a₀ a)
    {g g' : Matrix n n ℂ} (hg : g ∈ centralizerComponent φ τ (torusPoint b φ a₀))
    (hg' : g' ∈ centralizerComponent φ τ (torusPoint b φ a₀)) (ψ : Frame (StepSpace D.Index)) :
    D.move a₀ a (g * g') ψ = D.move a₀ a g (D.move a₀ a g' ψ) := by
  have h₁ := (hF.exists_decomposition hg).choose_spec
  have h₂ := (hF.exists_decomposition hg').choose_spec
  have h₃ := (hF.exists_decomposition (mul_mem hg hg')).choose_spec
  obtain ⟨c, hc⟩ := hF.exists_phase_mul hFr D.point D.rep h₁.1 h₂.1 h₃.1
    (z₁ := (hF.exists_decomposition hg).choose.2) (z₂ := (hF.exists_decomposition hg').choose.2)
    (z₃ := (hF.exists_decomposition (mul_mem hg hg')).choose.2)
    (by rw [h₁.2, h₂.2, h₃.2])
  have h : (D.operator a₀ a (g * g') : StepSpace D.Index →L[ℂ] StepSpace D.Index) =
      c • ((D.operator a₀ a g * D.operator a₀ a g' :
        unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index)) :
          StepSpace D.Index →L[ℂ] StepSpace D.Index) := by
    rw [Submonoid.coe_mul, coe_operator, coe_operator, coe_operator,
      stepOperator_mul (D.monotone_cutPoint a)]
    refine stepOperator_eq_smul fun j hj => ?_
    rw [family, family, family, dif_pos ⟨ha j hj, mul_mem hg hg'⟩, dif_pos ⟨ha j hj, hg⟩,
      dif_pos ⟨ha j hj, hg'⟩, ← D.amplify_mul, ← D.amplify_smul, hc j (ha j hj)]
  refine Subtype.ext (funext fun T => ?_)
  simp only [move, Frame.conj_apply]
  rw [star_mul_mul_eq_of_eq_smul h T, Submonoid.coe_mul, star_mul]
  simp only [mul_assoc]

/-- The action of a conjugate of a torus element. -/
theorem move_conj_eq {a₀ : ι → ℝ} {a : hF.alcoveSystem.alcove} (ha : D.Adapted a₀ a)
    {k : Matrix n n ℂ} (hk : k ∈ centralizerComponent φ τ (torusPoint b φ a₀)) (z : ι → ℝ)
    {u : unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index)}
    (hu : (u : StepSpace D.Index →L[ℂ] StepSpace D.Index) = stepOperator (D.cutPoint a) fun j =>
      open Classical in
      if D.point j ∈ hF.closedFace a₀ then D.amplify j ((D.rep j).value k z) else 1)
    (ψ : Frame (StepSpace D.Index)) :
    D.move a₀ a (k * torusPoint b φ z * k.adjugate) ψ = ψ.conj u := by
  obtain ⟨c, hc⟩ := D.exists_family_eq hFr hk z
  refine Subtype.ext (funext fun T => congrArg ψ.1 (star_mul_mul_eq_of_eq_smul (z := c) ?_ T))
  rw [hu]
  refine stepOperator_eq_smul fun j hj => ?_
  rw [if_pos (ha j hj), hc j (ha j hj)]

/-- The identity acts trivially. -/
theorem move_one {a₀ : ι → ℝ} {a : hF.alcoveSystem.alcove} (ha : D.Adapted a₀ a)
    (ψ : Frame (StepSpace D.Index)) : D.move a₀ a 1 ψ = ψ := by
  have h0 : (1 : Matrix n n ℂ) * torusPoint b φ 0 * (1 : Matrix n n ℂ).adjugate = 1 := by
    simp
  obtain ⟨c, hc⟩ := D.exists_family_eq hFr
    (a₀ := a₀) (one_mem _) (0 : ι → ℝ)
  rw [h0] at hc
  have hval : ∀ j, D.point j ∈ hF.closedFace a₀ → (D.rep j).value 1 0 = 1 := fun j hj => by
    have hu := (D.rep j).rep_mem 1 (one_mem _)
    rw [StarRep.value, (D.rep j).lift_int 0 IsIntegral.zero, mul_one,
      Matrix.mem_unitaryGroup_iff.1 hu]
  have h : (D.operator a₀ a 1 : StepSpace D.Index →L[ℂ] StepSpace D.Index) =
      c • ((1 : unitary (StepSpace D.Index →L[ℂ] StepSpace D.Index)) :
        StepSpace D.Index →L[ℂ] StepSpace D.Index) := by
    rw [OneMemClass.coe_one, coe_operator, ← stepOperator_one (M := D.size)
      (D.cutPoint_zero a).le (D.cutPoint_size a.2).ge]
    refine stepOperator_eq_smul fun j hj => ?_
    rw [hc j (ha j hj), hval j (ha j hj), D.amplify_one]
  refine Subtype.ext (funext fun T => ?_)
  rw [move, Frame.conj_apply, star_mul_mul_eq_of_eq_smul h T, OneMemClass.coe_one, star_one,
    one_mul, mul_one]

/-- The actions of two base points agree on the component of the finer one. -/
theorem move_eq_of_le {a₀ a₁ : ι → ℝ} {a : hF.alcoveSystem.alcove} (ha₀ : D.Adapted a₀ a)
    (ha₁ : D.Adapted a₁ a)
    (hle : centralizerComponent φ τ (torusPoint b φ a₁) ≤
      centralizerComponent φ τ (torusPoint b φ a₀))
    {g : Matrix n n ℂ} (hg : g ∈ centralizerComponent φ τ (torusPoint b φ a₁))
    (ψ : Frame (StepSpace D.Index)) : D.move a₁ a g ψ = D.move a₀ a g ψ := by
  obtain ⟨k, hk, z, rfl⟩ := hF.exists_conj_torusPoint_centralizerComponent
    (fun z => (hF.commute_torusDir a₁ z).exp_left) hg
  obtain ⟨c, hc⟩ := D.exists_family_eq hFr (hle hk) z
  obtain ⟨d, hd⟩ := D.exists_family_eq hFr hk z
  by_cases hd0 : ∃ j, D.weight j a ≠ 0
  swap
  · push Not at hd0
    refine absurd (D.sum_weight a a.2) ?_
    simp [hd0]
  obtain ⟨j₀, hj₀⟩ := hd0
  have hc0 : c ≠ 0 := by
    intro h0
    have hu := D.family_mem a₀ (k * torusPoint b φ z * k.adjugate) j₀
    rw [hc j₀ (ha₀ j₀ hj₀), h0, zero_smul] at hu
    have h1 := Matrix.mem_unitaryGroup_iff.1 hu
    rw [zero_mul] at h1
    exact zero_ne_one (α := Matrix D.Index D.Index ℂ) h1
  have h : (D.operator a₁ a (k * torusPoint b φ z * k.adjugate) :
        StepSpace D.Index →L[ℂ] StepSpace D.Index) =
      (d / c) • (D.operator a₀ a (k * torusPoint b φ z * k.adjugate) :
        StepSpace D.Index →L[ℂ] StepSpace D.Index) := by
    rw [coe_operator, coe_operator]
    refine stepOperator_eq_smul fun j hj => ?_
    rw [hd j (ha₁ j hj), hc j (ha₀ j hj), smul_smul, div_mul_cancel₀ d hc0]
  exact Subtype.ext (funext fun T => congrArg ψ.1 (star_mul_mul_eq_of_eq_smul h T))

/-- **The action is continuous** in the point of the alcove, the element and the frame. -/
theorem continuous_move (a₀ : ι → ℝ) :
    Continuous fun q : {a : hF.alcoveSystem.alcove // D.Adapted a₀ a} ×
        (centralizerComponent φ τ (torusPoint b φ a₀) × Frame (StepSpace D.Index)) =>
      D.move a₀ q.1 (q.2.1 : Matrix n n ℂ) q.2.2 := by
  classical
  let K := centralizerComponent φ τ (torusPoint b φ a₀)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (hF.isCompact_centralizerComponent _)
  let Z := K × (Set.univ.pi fun _ : ι => Icc (0 : ℝ) 1 : Set (ι → ℝ))
  have : CompactSpace (Set.univ.pi fun _ : ι => Icc (0 : ℝ) 1 : Set (ι → ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  let f : Z → K := fun p => ⟨(p.1 : Matrix n n ℂ) * torusPoint b φ p.2 *
    (p.1 : Matrix n n ℂ).adjugate,
      mul_mem (mul_mem p.1.2 (hF.torusPoint_mem_centralizerComponent a₀ _))
        (hF.adjugate_mem_centralizerComponent p.1.2)⟩
  have hfc : Continuous f := (((continuous_subtype_val.comp continuous_fst).mul
    ((IsCompactFrame.continuous_torusPoint (b := b) (φ := φ)).comp
      (continuous_subtype_val.comp continuous_snd))).mul
    (continuous_subtype_val.comp continuous_fst).matrix_adjugate).subtype_mk _
  have hfs : Function.Surjective f := fun g => by
    obtain ⟨k, hk, z, hkz⟩ := hF.exists_conj_torusPoint_centralizerComponent
      (fun z => (hF.commute_torusDir a₀ z).exp_left) g.2
    refine ⟨(⟨k, hk⟩, ⟨fun i => Int.fract (z i), fun i _ =>
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩), Subtype.ext ?_⟩
    show k * torusPoint b φ _ * k.adjugate = _
    rw [hF.torusPoint_fract, hkz]
  let A := {a : hF.alcoveSystem.alcove // D.Adapted a₀ a}
  let E := StepSpace D.Index
  have hq : IsQuotientMap (Prod.map (id : A → A) (Prod.map f (id : Frame E → Frame E))) := by
    refine (isProperMap_id.prodMap ((Continuous.isProperMap hfc).prodMap isProperMap_id))
      |>.isClosedMap.isQuotientMap ?_ ?_
    · exact continuous_id.prodMap (hfc.prodMap continuous_id)
    · exact Function.surjective_id.prodMap (hfs.prodMap Function.surjective_id)
  refine hq.continuous_iff.2 ?_
  let V : A × Z → Fin D.size → Matrix D.Index D.Index ℂ := fun y j =>
    if D.point j ∈ hF.closedFace a₀ then
      D.amplify j ((D.rep j).value (y.2.1 : Matrix n n ℂ) (y.2.2 : ι → ℝ)) else 1
  have hV : ∀ j, Continuous fun y => V y j := fun j => by
    by_cases hj : D.point j ∈ hF.closedFace a₀
    · simp only [V, if_pos hj]
      refine (D.continuous_amplify j).comp ?_
      have hexp : ∀ (g : Matrix n n ℂ) (w : ι → ℝ), (D.rep j).value g w =
          ∑ p, ∑ q, (D.rep j).lift w p q •
            ((D.rep j).rep g * Matrix.single p q 1 * star ((D.rep j).rep g)) := fun g w => by
        rw [StarRep.value]
        conv_lhs => rw [Matrix.matrix_eq_sum_single ((D.rep j).lift w)]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [show Matrix.single p q ((D.rep j).lift w p q) =
          (D.rep j).lift w p q • Matrix.single p q (1 : ℂ) by
            rw [Matrix.smul_single, smul_eq_mul, mul_one], mul_smul_comm, smul_mul_assoc]
      refine Continuous.congr ?_ fun y => (hexp _ _).symm
      refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
        Continuous.smul ((continuous_apply q).comp ((continuous_apply p).comp
          ((D.rep j).lift_continuous.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_snd))))) ?_
      exact ((D.rep j).rep_continuous (Matrix.single p q 1)).comp_continuous
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        fun y => hF.centralizerComponent_le_of_mem_closedFace hj y.2.1.2
    · simp only [V, if_neg hj]
      exact continuous_const
  let U : A × Z → unitary (E →L[ℂ] E) := fun y =>
    ⟨stepOperator (D.cutPoint y.1) (V y), stepOperator_mem_unitary (D.monotone_cutPoint _)
      (D.cutPoint_zero _).le (D.cutPoint_size y.1.1.2).ge fun j => by
        simp only [V]
        split_ifs with hj
        · exact D.amplify_mem ((D.rep j).value_mem
            (hF.centralizerComponent_le_of_mem_closedFace hj y.2.1.2) _)
        · exact one_mem _⟩
  have hU : ∀ v : E, Continuous fun y => star (U y : E →L[ℂ] E) v := fun v => by
    exact (continuous_stepOperator_apply (c := fun y : A × Z => D.cutPoint y.1)
      (fun k => (D.continuous_cutPoint k).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
      (fun j => (hV j).star) v).congr fun y =>
        congrArg (fun T : E →L[ℂ] E => T v) (star_stepOperator _ (V y)).symm
  refine ((Frame.continuous_conj_of_strong hU).comp
    (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))).congr fun q => ?_
  exact (D.move_conj_eq hFr (a := q.1.1) q.1.2 q.2.1.1.2 _ rfl q.2.2).symm

end TwistingDatum

end LieStrata
