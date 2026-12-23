/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Twisting.StepOperator
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Gluing unitary operators with a partition of unity

On the tensor product of a Hilbert space with the square integrable functions on the unit interval
unitary operators can be glued: the weights of a partition of unity cut the interval into pieces,
and the glued operator is one of the given operators on each piece.

## Main definitions

* `KTheory.Slicing`: a Hilbert space cut into slices.
* `KTheory.Slicing.glue`: the glued operator.

## Main results

* `KTheory.exists_slicing`: every Hilbert space has such a multiple.
* `KTheory.Slicing.isStrongOn_glue`: the glued operators are strongly continuous.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace KTheory

variable {K₀ K : Type} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (K₀ K) in
/-- A **slicing** of the Hilbert space `K`: the operators of `K₀` act on it and commute with a
family of projections that grows continuously from zero to the identity. -/
structure Slicing where
  /-- The action of the operators of `K₀`. -/
  left : (K₀ →L[ℂ] K₀) →ₐ[ℂ] (K →L[ℂ] K)
  /-- It respects adjoints. -/
  left_star : ∀ A, left (star A) = star (left A)
  /-- Strongly continuous families of unitary operators act strongly continuously. -/
  continuousOn_left : ∀ {Y : Type} [TopologicalSpace Y] (u : Y → unitary (K₀ →L[ℂ] K₀)) (s : Set Y),
    IsStrongOn u s → ∀ v, ContinuousOn (fun y => left (u y : K₀ →L[ℂ] K₀) v) s
  /-- Operators with total images act with total images. -/
  dense_left : ∀ S : Set (K₀ →L[ℂ] K₀),
    (Submodule.span ℂ {v | ∃ A ∈ S, ∃ w, A w = v}).topologicalClosure = ⊤ →
      (Submodule.span ℂ {v | ∃ A ∈ S, ∃ w, left A w = v}).topologicalClosure = ⊤
  /-- The projections. -/
  proj : ℝ → K →L[ℂ] K
  /-- They start at zero. -/
  proj_zero : proj 0 = 0
  /-- They end at the identity. -/
  proj_one : proj 1 = 1
  /-- They are self-adjoint. -/
  star_proj : ∀ s, star (proj s) = proj s
  /-- They grow. -/
  proj_mul_proj : ∀ s t, proj s * proj t = proj (min s t)
  /-- They are strongly continuous. -/
  continuous_proj : ∀ v, Continuous fun s => proj s v
  /-- They commute with the operators of `K₀`. -/
  commute : ∀ A s, Commute (left A) (proj s)

variable (K₀) in
/-- **Every Hilbert space has a multiple with a slicing.** -/
theorem exists_slicing [Nontrivial K₀] : ∃ (K : Type) (_ : NormedAddCommGroup K)
    (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K) (_ : Nontrivial K),
    Nonempty (Slicing K₀ K) := by
  have : Nontrivial (StepSpace Unit) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact not_finiteDimensional_stepSpace (δ := Unit) inferInstance
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensorSpace K₀ (StepSpace Unit)
  obtain ⟨Λ, R, hΛ, hR⟩ := exists_tensorOperators hT hd
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  have hext : ∀ {A B : K →L[ℂ] K}, (∀ x y, A (T x y) = B (T x y)) → A = B := fun h =>
    ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => h q.1 q.2)
  have hext' : ∀ {A B : K →L[ℂ] K}, (∀ x y x' y', inner ℂ (A (T x y)) (T x' y') =
      inner ℂ (B (T x y)) (T x' y')) → A = B := fun {A B} h => hext fun x y =>
    ext_inner_right ℂ fun z => congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (A (T x y))) (g := innerSL ℂ (B (T x y))) hdense
      (forall_mem_range.2 fun q => h x y q.1 q.2))) z
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, ⟨{
    left := Λ
    left_star := fun A => hext' fun x y x' y' => by
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hΛ,
        hT]
    continuousOn_left := ?_
    dense_left := ?_
    proj := fun s => R (cut s)
    proj_zero := by rw [cut_of_nonpos le_rfl, map_zero]
    proj_one := by rw [cut_of_one_le le_rfl, map_one]
    star_proj := fun s => by
      refine (hext' fun x y x' y' => ?_).trans (congrArg R (star_cut s))
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hR,
        hT]
    proj_mul_proj := fun s t => by rw [← map_mul, cut_mul_cut]
    continuous_proj := ?_
    commute := fun A s => hext fun x y => by
      simp only [mul_apply_eq_comp, hΛ, hR] }⟩⟩
  · obtain ⟨θ, hθ, -, hs'⟩ := exists_tensorUnitary hT hd
    intro Y _ u s hu v
    refine (hs' u (fun _ => 1) s hu (isStrongOn_const 1 s) v).congr fun y _ => ?_
    exact congrArg (fun A : K →L[ℂ] K => A v) (hext (A := Λ (u y))
      (B := (θ (u y, 1) : K →L[ℂ] K)) fun a b => (hΛ _ a b).trans (hθ (u y) 1 a b).symm)
  · intro S hS
    refine top_unique (hd.ge.trans (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)))
    rintro _ ⟨⟨x, y⟩, rfl⟩
    let F : K₀ →L[ℂ] K := (T.flip y).mkContinuous ‖y‖ fun x =>
      (norm_tensor_eq hT x y).le.trans_eq (mul_comm _ _)
    have hsub : Submodule.span ℂ {v | ∃ A ∈ S, ∃ w, A w = v} ≤
        ((Submodule.span ℂ {v | ∃ A ∈ S, ∃ w, Λ A w = v}).topologicalClosure).comap
          F.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨A, hA, w, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨A, hA, T w y, hΛ A w y⟩)
    have hle := Submodule.topologicalClosure_minimal _ hsub
      ((Submodule.isClosed_topologicalClosure _).preimage F.continuous)
    rw [hS] at hle
    exact hle (Submodule.mem_top (x := x))
  · obtain ⟨θ, hθ, -, hs'⟩ := exists_tensorUnitary hT hd
    have hu : ∀ s, cut s + cut s - 1 ∈ unitary (StepSpace Unit →L[ℂ] StepSpace Unit) := fun s => by
      have hP := cut_mul_cut (δ := Unit) s s
      rw [min_self] at hP
      have h : (cut (δ := Unit) s + cut s - 1) * (cut s + cut s - 1) = 1 := by
        simp only [sub_mul, mul_sub, add_mul, mul_add, hP, one_mul, mul_one]
        abel
      have h' : star (cut (δ := Unit) s + cut s - 1) = cut s + cut s - 1 := by
        rw [star_sub, star_add, star_cut, star_one]
      rw [Unitary.mem_iff, h']
      exact ⟨h, h⟩
    intro v
    have h := continuousOn_univ.1 (hs' (X := ℝ) (fun _ => 1) (fun s => ⟨_, hu s⟩) univ
      (isStrongOn_const 1 _) (fun w => (((continuous_cut_apply w).add (continuous_cut_apply w)).sub
        continuous_const).continuousOn) v)
    refine ((h.add (continuous_const (y := v))).const_smul (2⁻¹ : ℂ)).congr fun s => ?_
    have hθR : (θ (1, ⟨_, hu s⟩) : K →L[ℂ] K) = R (cut s + cut s - 1) :=
      hext fun a b => (hθ _ _ a b).trans (hR _ a b).symm
    change (2⁻¹ : ℂ) • ((θ (1, ⟨_, hu s⟩) : K →L[ℂ] K) v + v) = R (cut s) v
    rw [hθR, map_sub, map_add, map_one]
    change (2⁻¹ : ℂ) • ((R (cut s) v + R (cut s) v - v) + v) = R (cut s) v
    rw [sub_add_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

namespace Slicing

variable (S : Slicing K₀ K) {n : ℕ}

/-- The sum of the first `k` weights. -/
def part (w : stdSimplex ℝ (Fin n)) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin n => (j : ℕ) < k, w.1 j

/-- The projection to the slice of the index `i`. -/
def slice (w : stdSimplex ℝ (Fin n)) (i : Fin n) : K →L[ℂ] K :=
  S.proj (part w (i + 1)) - S.proj (part w i)

theorem part_mono (w : stdSimplex ℝ (Fin n)) : Monotone (part w) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hj => hj.trans_le h) fun i _ _ => w.2.1 i

theorem part_zero (w : stdSimplex ℝ (Fin n)) : part w 0 = 0 := by
  simp [part]

theorem part_self (w : stdSimplex ℝ (Fin n)) : part w n = 1 := by
  simp [part, w.2.2]

theorem part_succ (w : stdSimplex ℝ (Fin n)) (i : Fin n) : part w (i + 1) = part w i + w.1 i := by
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) < i + 1) =
      insert i (Finset.univ.filter fun j : Fin n => (j : ℕ) < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [part, h, Finset.sum_insert (by simp), add_comm]
  rfl

/-- The slices are orthogonal projections. -/
theorem slice_mul_slice (w : stdSimplex ℝ (Fin n)) (i j : Fin n) :
    S.slice w i * S.slice w j = if i = j then S.slice w i else 0 := by
  have h : ∀ k l : ℕ, k ≤ l → min (part w k) (part w l) = part w k := fun k l hkl =>
    min_eq_left (part_mono w hkl)
  have h' : ∀ k l : ℕ, k ≤ l → min (part w l) (part w k) = part w k := fun k l hkl =>
    min_eq_right (part_mono w hkl)
  simp only [slice, sub_mul, mul_sub, S.proj_mul_proj]
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij' : (i : ℕ) + 1 ≤ j := hij
    rw [if_neg hij.ne, h _ _ (hij'.trans (Nat.le_succ _)), h _ _ hij',
      h _ _ ((Nat.le_succ _).trans (hij'.trans (Nat.le_succ _))),
      h _ _ ((Nat.le_succ _).trans hij')]
    abel
  · rw [if_pos rfl, min_self, min_self, h' _ _ (Nat.le_succ _), h _ _ (Nat.le_succ _)]
    abel
  · have hij' : (j : ℕ) + 1 ≤ i := hij
    rw [if_neg hij.ne', h' _ _ (hij'.trans (Nat.le_succ _)), h' _ _ hij',
      h' _ _ ((Nat.le_succ _).trans (hij'.trans (Nat.le_succ _))),
      h' _ _ ((Nat.le_succ _).trans hij')]
    abel

/-- They add up to the identity. -/
theorem sum_slice (w : stdSimplex ℝ (Fin n)) : ∑ i, S.slice w i = 1 := by
  have h := Finset.sum_range_sub (fun k => S.proj (part w k)) n
  rw [part_self, part_zero, S.proj_one, S.proj_zero, sub_zero] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range fun k => S.proj (part w (k + 1)) - S.proj (part w k)]
  rfl

theorem star_slice (w : stdSimplex ℝ (Fin n)) (i : Fin n) : star (S.slice w i) = S.slice w i := by
  rw [slice, star_sub, S.star_proj, S.star_proj]

theorem commute_slice (A : K₀ →L[ℂ] K₀) (w : stdSimplex ℝ (Fin n)) (i : Fin n) :
    Commute (S.left A) (S.slice w i) :=
  (S.commute _ _).sub_right (S.commute _ _)

/-- The action of the unitary operators. -/
def leftUnitary (u : unitary (K₀ →L[ℂ] K₀)) : unitary (K →L[ℂ] K) :=
  ⟨S.left u, by
    rw [Unitary.mem_iff, ← S.left_star, ← map_mul, ← map_mul, Unitary.star_mul_self_of_mem u.2,
      Unitary.mul_star_self_of_mem u.2, map_one]
    exact ⟨rfl, rfl⟩⟩

/-- The operator that is `A i` on the slice of the index `i`. -/
def glueOp (w : stdSimplex ℝ (Fin n)) (A : Fin n → K₀ →L[ℂ] K₀) : K →L[ℂ] K :=
  ∑ i, S.left (A i) * S.slice w i

theorem glueOp_mul (w : stdSimplex ℝ (Fin n)) (A B : Fin n → K₀ →L[ℂ] K₀) :
    S.glueOp w A * S.glueOp w B = S.glueOp w fun i => A i * B i := by
  rw [glueOp, glueOp, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [mul_assoc, ← mul_assoc (S.slice w i), ← (S.commute_slice (B i) w i).eq, mul_assoc,
      slice_mul_slice, if_pos rfl, map_mul, mul_assoc]
  · intro j _ hj
    rw [mul_assoc, ← mul_assoc (S.slice w i), ← (S.commute_slice (B j) w i).eq, mul_assoc,
      slice_mul_slice, if_neg hj.symm, mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem glueOp_const (w : stdSimplex ℝ (Fin n)) (A : K₀ →L[ℂ] K₀) :
    S.glueOp w (fun _ => A) = S.left A := by
  rw [glueOp, ← Finset.mul_sum, sum_slice, mul_one]

theorem star_glueOp (w : stdSimplex ℝ (Fin n)) (A : Fin n → K₀ →L[ℂ] K₀) :
    star (S.glueOp w A) = S.glueOp w fun i => star (A i) := by
  rw [glueOp, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_mul, star_slice, ← S.left_star, (S.commute_slice _ w i).eq]

/-- **The glued operator**: on the slice of the index `i` it is the operator `u i`. -/
def glue (w : stdSimplex ℝ (Fin n)) (u : Fin n → unitary (K₀ →L[ℂ] K₀)) : unitary (K →L[ℂ] K) :=
  ⟨S.glueOp w fun i => u i, by
    rw [Unitary.mem_iff, star_glueOp, glueOp_mul, glueOp_mul]
    simp [S.glueOp_const w 1]⟩

/-- The glued operators multiply. -/
theorem glue_mul (w : stdSimplex ℝ (Fin n)) (u v : Fin n → unitary (K₀ →L[ℂ] K₀)) :
    S.glue w u * S.glue w v = S.glue w fun i => u i * v i :=
  Subtype.ext (S.glueOp_mul w _ _)

/-- The action of a unitary operator is the same operator on all slices. -/
theorem leftUnitary_eq_glue (w : stdSimplex ℝ (Fin n)) (u : unitary (K₀ →L[ℂ] K₀)) :
    S.leftUnitary u = S.glue w fun _ => u :=
  Subtype.ext (S.glueOp_const w _).symm

theorem star_leftUnitary (u : unitary (K₀ →L[ℂ] K₀)) :
    star (S.leftUnitary u) = S.leftUnitary (star u) :=
  Subtype.ext (S.left_star _).symm

/-- Only the operators with a weight that is not zero matter. -/
theorem glue_congr {w : stdSimplex ℝ (Fin n)} {u v : Fin n → unitary (K₀ →L[ℂ] K₀)}
    (h : ∀ i, w.1 i ≠ 0 → u i = v i) : S.glue w u = S.glue w v := by
  refine Subtype.ext ?_
  change S.glueOp w _ = S.glueOp w _
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : w.1 i = 0
  · rw [slice, part_succ, hi, add_zero, sub_self, mul_zero, mul_zero]
  · change S.left (u i : K₀ →L[ℂ] K₀) * _ = S.left (v i : K₀ →L[ℂ] K₀) * _
    rw [h i hi]

/-- **The glued operators are strongly continuous** if the weights are continuous and each operator
is strongly continuous where its weight is not zero. -/
theorem isStrongOn_glue {Y : Type} [TopologicalSpace Y] {s : Set Y} {w : Y → stdSimplex ℝ (Fin n)}
    (hw : ContinuousOn w s) {u : Y → Fin n → unitary (K₀ →L[ℂ] K₀)}
    (hu : ∀ i, IsStrongOn (fun y => u y i) (s ∩ {y | (w y).1 i ≠ 0})) :
    IsStrongOn (fun y => S.glue (w y) (u y)) s := by
  intro v y₀ hy₀
  have hwi : ∀ i, ContinuousOn (fun y => (w y).1 i) s := fun i =>
    (continuous_apply i).comp_continuousOn (continuous_subtype_val.comp_continuousOn hw)
  have hpart : ∀ k, ContinuousOn (fun y => part (w y) k) s := fun k =>
    continuousOn_finsetSum _ fun i _ => hwi i
  have hslice : ∀ i v, ContinuousOn (fun y => S.slice (w y) i v) s := fun i v =>
    ((S.continuous_proj v).comp_continuousOn (hpart _)).sub
      ((S.continuous_proj v).comp_continuousOn (hpart _))
  have hsum : ∀ y, (S.glue (w y) (u y) : K →L[ℂ] K) v =
      ∑ i, (S.leftUnitary (u y i) : K →L[ℂ] K) (S.slice (w y) i v) := fun y => by
    change S.glueOp (w y) (fun i => u y i) v = _
    rw [glueOp, sum_apply]
    rfl
  simp only [ContinuousWithinAt, hsum]
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : (w y₀).1 i = 0
  · have h0 : S.slice (w y₀) i = 0 := by rw [slice, part_succ, hi, add_zero, sub_self]
    rw [h0, zero_apply, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [Unitary.norm_map]
    have h : Tendsto (fun y => ‖S.slice (w y) i v‖) (𝓝[s] y₀) (𝓝 ‖S.slice (w y₀) i v‖) :=
      (hslice i v y₀ hy₀).norm
    rwa [h0, zero_apply, norm_zero] at h
  · have h : IsStrongOn (fun y => S.leftUnitary (u y i)) (s ∩ {y | (w y).1 i ≠ 0}) :=
      S.continuousOn_left _ _ (hu i)
    exact (h.continuousOn_apply ((hslice i v).mono inter_subset_left) y₀ ⟨hy₀, hi⟩).mono_left
      (nhdsWithin_inter_of_mem' ((hwi i y₀ hy₀).eventually_ne hi)).ge

end Slicing

end KTheory
