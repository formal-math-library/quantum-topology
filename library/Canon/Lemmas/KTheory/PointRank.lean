/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.ScalarTwisting
import Mathlib.LinearAlgebra.Trace

/-!
# Ranks of extensions by zero, of Thom classes and of push-forwards

For twistings by the Hilbert space `ℂ` the rank at a frame is kept by extension by zero along
open embeddings; the rank of a Thom class is a difference of traces, and so the ranks of Thom
images and of push-forwards along tubular embeddings are products of two ranks.

## Main results

* `KTheory.CompactOperatorBundle.rankAt_pushOpen`: the rank after extension by zero.
* `KTheory.SpinorModule.rankAt_thomClass`: the rank of a Thom class.
* `KTheory.CompactOperatorBundle.exists_rankAt_of_isTubularPushforward`: the rank of a
  push-forward along a tubular embedding.
-/

noncomputable section

open Matrix Topology

namespace KTheory

namespace CompactOperatorBundle

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X ℂ P)

/-- Over a point, the rank of an idempotent of sections whose image at a frame is the image of an
injective map of `ℂ^k` is `k`. -/
theorem rankAt_of_range [Subsingleton X] (e : EquivariantIdempotent τ.action)
    (hfst : ∀ i j, (e.matrix i j).fst = 0) {k : ℕ} (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → ℂ))
    (hT : Function.Injective T) {p : P}
    (hr : Set.range T = Set.range fun (x : Fin e.rank → ℂ) i =>
      ∑ j, ((e.matrix i j).snd.1 p : ℂ →L[ℂ] ℂ) (x j)) (q : P) :
    τ.rankAt q (equivariantK0.of e) = k := by
  let A : Matrix (Fin e.rank) (Fin e.rank) ℂ := fun i j => (e.matrix i j).snd.1 p 1
  have hv : ∀ a : Unitization ℂ τ.sectionAlgebra, τ.valueAt q a = a.fst + a.snd.1 p 1 := fun a => by
    rw [valueAt_apply, τ.apply_eq_of_proj_eq a.snd (Subsingleton.elim (τ.proj q) (τ.proj p))]
  have hA : e.matrix.map (τ.valueAt q) = A := Matrix.ext fun i j => by
    rw [Matrix.map_apply, hv, hfst, zero_add]
  have hAA : A * A = A := by
    rw [← hA, ← Matrix.map_mul, e.isIdempotentElem.eq]
  have hrange : LinearMap.range (Matrix.toLin' A) = LinearMap.range T := by
    refine SetLike.coe_injective ?_
    rw [LinearMap.coe_range, LinearMap.coe_range, hr]
    exact congrArg Set.range (funext fun x => funext fun i => by
      rw [Matrix.toLin'_apply, Matrix.mulVec_eq_sum, Finset.sum_apply]
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun l _ => (clm_apply_eq_mul _ (x l)).symm)
  have hp : LinearMap.IsProj (LinearMap.range (Matrix.toLin' A)) (Matrix.toLin' A) := by
    refine ⟨fun x => LinearMap.mem_range_self _ x, ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hAA]
  have htr := hp.trace
  rw [Matrix.trace_toLin'_eq, hrange, LinearMap.finrank_range_of_inj hT, Module.finrank_fin_fun]
    at htr
  rw [rankAt_of, ← htr, ← hA]
  exact AddMonoidHom.map_trace (τ.valueAt q).toAddMonoidHom e.matrix

variable {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- Extension by zero keeps the rank over the image. -/
theorem rankAt_pushOpen (x : equivariantK0 (τ.pullback a).action) (q : τ.PullbackFrames a) :
    (τ.pullback b).rankAt (τ.frameMap a b j hab q) (τ.pushOpen a b j hab hj x) =
      (τ.pullback a).rankAt q x := by
  rw [rankAt, rankAt, pushOpen, equivariantK0.rankHom_map]
  congr 1
  refine congrArg _ (Unitization.algHom_ext'' fun s => ?_)
  simp [valueAt, extendUnit, extendByZero, Unitization.lift_apply,
    (τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {s : V → ℝ} (S : SpinorModule G V s)

/-- Some frame has as the rank of a Thom image the rank of the class times that of the Thom
class. -/
theorem exists_rankAt_of_isThomImage {x : equivariantK0 (τ.pullback a).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action} (h : τ.IsThomImage a S x z)
    (p : τ.PullbackFrames a) (r : (trivialProjectiveRep G ℂ).Frames V) :
    ∃ w, (τ.pullback (compFst (V := V) a)).rankAt w z =
      (τ.pullback a).rankAt p x * (trivialTwisting G V ℂ).rankAt r S.thomClass :=
  ⟨_, Pairing.IsProduct.rankAt_eq h p r⟩

variable {T Q : Type*} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T]
  [TopologicalSpace Q] [MulAction G Q] (σ : CompactOperatorBundle G T ℂ Q)

/-- Some frame has as the rank of a tubular push-forward the rank of the class times that of the
Thom class. -/
theorem exists_rankAt_of_isTubularPushforward (i : EquivariantMap G (T × V) Z)
    (hi : IsOpenEmbedding i.1) {c : equivariantK0 σ.action}
    {x : equivariantK0 (τ.pullback b).action} (h : ∃ κ, τ.IsTubularPushforward b i hi κ S c x)
    (p : Q) (r : (trivialProjectiveRep G ℂ).Frames V) :
    ∃ w, (τ.pullback b).rankAt w x =
      σ.rankAt p c * (trivialTwisting G V ℂ).rankAt r S.thomClass := by
  obtain ⟨μ, z, hμ, rfl⟩ := h
  exact ⟨_, (rankAt_pushOpen τ _ b i _ hi z (μ.frame p r)).trans
    (Pairing.IsProduct.rankAt_eq hμ p r)⟩

end CompactOperatorBundle

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
  (S : SpinorModule G V q)

/-- The rank of a Thom class: the trace of the graph projection minus that of the odd
projection. -/
theorem rankAt_thomClass (r : (trivialProjectiveRep G ℂ).Frames V) :
    (trivialTwisting G V ℂ).rankAt r S.thomClass =
      Matrix.trace (S.graphProj r.1) - Matrix.trace S.oddProj := by
  have hv : ∀ M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m))
      (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra),
      M.map ((trivialTwisting G V ℂ).valueAt r) =
        (M.map (evalAt r)).map CompactOperatorBundle.scalarOf := fun M => by
    ext i j
    simp [CompactOperatorBundle.valueAt, evalAt, Unitization.lift_apply]
    rfl
  have ht : ∀ M : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m))
      (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra),
      (trivialTwisting G V ℂ).valueAt r (Matrix.trace M) =
        Matrix.trace (M.map ((trivialTwisting G V ℂ).valueAt r)) := fun M =>
    AddMonoidHom.map_trace ((trivialTwisting G V ℂ).valueAt r).toAddMonoidHom M
  rw [CompactOperatorBundle.rankAt, thomClass, map_sub, equivariantK0.rankHom_of,
    equivariantK0.rankHom_of]
  refine congrArg₂ (· - ·) ((ht S.graphMatrix).trans ?_)
    ((ht (S.oddProj.map (algebraMap ℂ _))).trans ?_)
  · rw [hv, S.graphMatrix_map_evalAt]
    congr 1
    ext i j
    simp
  · congr 1
    ext i j
    simp

end SpinorModule

end KTheory

end
