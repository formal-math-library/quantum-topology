/-
Functions on a framed manifold which are bounded with all their derivatives.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Near
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Sizes
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Turn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfForms

/-!
# Bounded functions

The functions which are bounded with all their derivatives along a frame form an algebra.  If two
frames differ by orthogonal matrices and their structure functions are bounded in this sense, then
so are the matrices.

## Main definition

* `FurtherProofs.PropertyP.IsBoundedTo e n r`: the derivatives up to the order `n` are bounded.

## Main results

* `FurtherProofs.PropertyP.isBoundedFunction_frameMatrix`: the matrices.
* `FurtherProofs.PropertyP.HasTranslations.isBoundedFunction`: functions which are invariant under
  the translations of the ends.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {r s : M → ℝ} {n : ℕ}

/-- The function is smooth and bounded with its derivatives along the frame up to the order `n`. -/
def IsBoundedTo (e : ι → (x : M) → TangentSpace I x) : ℕ → (M → ℝ) → Prop
  | 0, r => ContMDiff I 𝓘(ℝ) ∞ r ∧ ∃ C : ℝ, ∀ x, |r x| ≤ C
  | n + 1, r => (ContMDiff I 𝓘(ℝ) ∞ r ∧ ∃ C : ℝ, ∀ x, |r x| ≤ C) ∧
      ∀ i, IsBoundedTo e n (frameDeriv e i r)

namespace IsBoundedTo

theorem zero (h : IsBoundedTo e n r) : IsBoundedTo e 0 r := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem of_succ (h : IsBoundedTo e (n + 1) r) : IsBoundedTo e n r := by
  induction n generalizing r with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun i => ih (h.2 i)⟩

theorem const (c : ℝ) : IsBoundedTo e n fun _ => c := by
  induction n generalizing c with
  | zero => exact ⟨contMDiff_const, |c|, fun _ => le_rfl⟩
  | succ n ih =>
    refine ⟨⟨contMDiff_const, |c|, fun _ => le_rfl⟩, fun i => ?_⟩
    have h1 : frameDeriv e i (fun _ : M => c) = fun _ => 0 := funext (frameDeriv_fun_const e i c)
    rw [h1]
    exact ih 0

theorem add (hr : IsBoundedTo e n r) (hs : IsBoundedTo e n s) :
    IsBoundedTo e n fun x => r x + s x := by
  have h0 : ∀ {r s : M → ℝ}, IsBoundedTo e 0 r → IsBoundedTo e 0 s →
      IsBoundedTo e 0 fun x => r x + s x := fun ⟨h1, C, h2⟩ ⟨h3, D, h4⟩ =>
    ⟨h1.add h3, C + D, fun x => (abs_add_le _ _).trans (add_le_add (h2 x) (h4 x))⟩
  induction n generalizing r s with
  | zero => exact h0 hr hs
  | succ n ih =>
    refine ⟨h0 hr.zero hs.zero, fun i => ?_⟩
    have h1 : frameDeriv e i (fun x => r x + s x) =
        fun x => frameDeriv e i r x + frameDeriv e i s x := funext fun x =>
      frameDeriv_fun_add e i (hr.zero.1.mdifferentiableAt (by simp))
        (hs.zero.1.mdifferentiableAt (by simp))
    rw [h1]
    exact ih (hr.2 i) (hs.2 i)

theorem mul (hr : IsBoundedTo e n r) (hs : IsBoundedTo e n s) :
    IsBoundedTo e n fun x => r x * s x := by
  have h0 : ∀ {r s : M → ℝ}, IsBoundedTo e 0 r → IsBoundedTo e 0 s →
      IsBoundedTo e 0 fun x => r x * s x := fun ⟨h1, C, h2⟩ ⟨h3, D, h4⟩ =>
    ⟨h1.mul h3, C * D, fun x => by
      rw [abs_mul]
      exact mul_le_mul (h2 x) (h4 x) (abs_nonneg _) ((abs_nonneg _).trans (h2 x))⟩
  induction n generalizing r s with
  | zero => exact h0 hr hs
  | succ n ih =>
    refine ⟨h0 hr.zero hs.zero, fun i => ?_⟩
    have h1 : frameDeriv e i (fun x => r x * s x) =
        fun x => r x * frameDeriv e i s x + frameDeriv e i r x * s x := funext fun x =>
      frameDeriv_fun_mul e i (hr.zero.1.mdifferentiableAt (by simp))
        (hs.zero.1.mdifferentiableAt (by simp))
    rw [h1]
    exact (ih hr.of_succ (hs.2 i)).add (ih (hr.2 i) hs.of_succ)

theorem sub (hr : IsBoundedTo e n r) (hs : IsBoundedTo e n s) :
    IsBoundedTo e n fun x => r x - s x := by
  simpa [sub_eq_add_neg] using hr.add ((const (-1)).mul hs)

theorem sum {κ : Type*} {t : Finset κ} {r : κ → M → ℝ} (h : ∀ k ∈ t, IsBoundedTo e n (r k)) :
    IsBoundedTo e n fun x => ∑ k ∈ t, r k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (e := e) (n := n) 0
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k t)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end IsBoundedTo

variable [IsManifold I ∞ M]

theorem isBoundedFunction_iff (he : IsLocalFrameOn I E ∞ e univ) :
    IsBoundedFunction e r ↔ ∀ n, IsBoundedTo e n r := by
  constructor
  · intro h n
    have h0 : ∀ {r : M → ℝ}, IsBoundedFunction e r → IsBoundedTo e 0 r := fun h => by
      obtain ⟨C, hC⟩ := h.exists_le []
      exact ⟨h.contMDiff, C, fun x => hC x⟩
    induction n generalizing r with
    | zero => exact h0 h
    | succ n ih => exact ⟨h0 h, fun i => ih (h.frameDeriv he i)⟩
  · refine fun h => ⟨(h 0).1, fun l => ?_⟩
    induction l using List.reverseRecOn generalizing r with
    | nil =>
      obtain ⟨-, C, hC⟩ := h 0
      exact ⟨C.toNNReal, fun x => (hC x).trans (Real.le_coe_toNNReal C)⟩
    | append_singleton l i ih =>
      obtain ⟨C, hC⟩ := ih fun n => (h (n + 1)).2 i
      exact ⟨C, fun x => by simpa using hC x⟩

/-- Functions which are invariant under the translations of the ends are bounded. -/
theorem HasTranslations.isBoundedFunction {τ : M → ℝ} (h : HasTranslations e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (hc : IsCompact {x | τ x ≤ 1})
    (hr : ContMDiff I 𝓘(ℝ) ∞ r) (hinv : ∀ σ : OpenPartialHomeomorph M M,
      IsFrameIdentification e e σ → ∀ x ∈ σ.source, r (σ x) = r x) :
    IsBoundedFunction e r := by
  refine ⟨hr, fun l => ?_⟩
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hr.continuous.continuousOn
    refine ⟨C.toNNReal, fun x => ?_⟩
    refine le_trans (α := ℝ) ?_ (Real.le_coe_toNNReal C)
    rcases le_or_gt (τ x) 1 with hx | hx
    · exact hC x hx
    obtain ⟨σ, hσ, hσs, hσt⟩ := h (τ x - 1) (by linarith)
    obtain ⟨z, hz, rfl⟩ := hσt x (by linarith)
    refine (congrArg norm (hinv σ hσ z (hσs z hz).1)).trans_le (hC z ?_)
    have h2 := (hσs z hz).2
    exact (by linarith : τ z ≤ 1)
  | append_singleton l i ih =>
    obtain ⟨C, hC⟩ := ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hr)
      fun σ hσ x hx => (frameDeriv_eq_of_identification hσ σ.open_source subset_rfl hr
        (fun z hz => (hinv σ hσ z hz).symm) hx i).symm
    exact ⟨C, fun x => by simpa using hC x⟩

/-- The rotations of self-dual parts by bounded matrices are bounded. -/
theorem isBoundedFunction_valueTurn {R : M → Matrix (Fin 4) (Fin 4) ℝ}
    (he : IsLocalFrameOn I E ∞ e univ) (hR : ∀ i j, IsBoundedFunction e fun x => R x i j)
    (i j : Fin 4) : IsBoundedFunction e fun x => valueTurn (R x) i j := by
  refine (isBoundedFunction_iff he).2 fun n => ?_
  have h1 : ∀ i j, IsBoundedTo e n fun x => R x i j := fun i j =>
    (isBoundedFunction_iff he).1 (hR i j) n
  have h2 : ∀ i k a b, IsBoundedTo e n fun x => minor (R x i) (R x k) a b := fun i k a b =>
    ((h1 i a).mul (h1 k b)).sub ((h1 i b).mul (h1 k a))
  refine Fin.cases (.const _) (fun i => ?_) i
  refine Fin.cases (.const _) (fun k => ?_) j
  exact (h2 _ _ _ _).add (h2 _ _ _ _)

section Koszul

/-- The derivatives of orthogonal matrices are determined by their antisymmetric parts. -/
private theorem eq_of_orthogonal {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ) {d c c' : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h1 : ∀ i j n, ∑ m, c' i j m * R m n =
      ∑ k, ∑ l, R i k * R j l * c k l n + d i j n - d j i n)
    (h2 : ∀ i j l, ∑ n, (R j n * d i l n + d i j n * R l n) = 0) {T : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hT : ∀ i j l, T i j l = c' i j l - ∑ n, (∑ k, ∑ m, R i k * R j m * c k m n) * R l n)
    (i j n : Fin 4) : d i j n = ∑ l, 2⁻¹ * (T i j l + T l i j - T j l i) * R l n := by
  have hr : ∀ m l, ∑ n, R m n * R l n = if m = l then 1 else 0 := fun m l => by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 hR) m) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hc : ∀ m n, ∑ l, R l m * R l n = if m = n then 1 else 0 := fun m n => by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hR) m) n
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  set w : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j l => ∑ n, d i j n * R l n with hw
  have hw1 : ∀ i j l, w i j l = -w i l j := fun i j l => by
    rw [eq_neg_iff_add_eq_zero, ← h2 i j l, add_comm, Finset.sum_add_distrib]
    simp only [hw, mul_comm]
  have hw2 : ∀ i j l, T i j l = w i j l - w j i l := fun i j l => by
    have h3 : ∑ n, (∑ m, c' i j m * R m n) * R l n = c' i j l := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hr]
      simp
    rw [hT, ← h3, ← Finset.sum_sub_distrib, hw, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [h1]
    ring
  have hw3 : ∀ l, 2⁻¹ * (T i j l + T l i j - T j l i) = w i j l := fun l => by
    rw [hw2, hw2, hw2, hw1 i l j, hw1 j l i, hw1 l j i]
    ring
  simp only [hw3, hw, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hc]
  simp

end Koszul

variable {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ}

/-- Functions which are bounded along one frame are bounded along another one. -/
theorem IsBoundedTo.of_frameMatrix (he : IsLocalFrameOn I E ∞ e univ)
    (hR : ∀ i j, IsBoundedTo f n fun x => frameMatrix he f x i j)
    (hr : ∀ n, IsBoundedTo e n r) : IsBoundedTo f (n + 1) r := by
  have h1 : ∀ {r : M → ℝ} i, frameDeriv f i r =
      fun x => ∑ a, frameMatrix he f x i a * frameDeriv e a r x := fun i =>
    funext fun x => frameDeriv_eq_sum_frameMatrix_smul he f i _ x
  induction n generalizing r with
  | zero =>
    refine ⟨hr 0, fun i => ?_⟩
    rw [h1]
    exact .sum fun a _ => (hR i a).mul ((hr 1).2 a)
  | succ n ih =>
    refine ⟨hr 0, fun i => ?_⟩
    rw [h1]
    exact .sum fun a _ => (hR i a).mul (ih (fun i j => (hR i j).of_succ) fun n => (hr (n + 1)).2 a)

variable [CompleteSpace E]

/-- **The matrices of orthonormal frames** with bounded structure functions are bounded. -/
theorem isBoundedFunction_frameMatrix
    (hO : ∀ x, frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (hc : ∀ i j k, IsBoundedFunction e (structureFunction he i j k))
    (hc' : ∀ i j k, IsBoundedFunction f (structureFunction hf i j k)) (i j : Fin 4) :
    IsBoundedFunction e fun x => frameMatrix he f x i j := by
  have h0 : ∀ (g : Fin 4 → (x : M) → TangentSpace I x) i j,
      IsBoundedTo g 0 fun x => frameMatrix he f x i j := fun g i j =>
    ⟨contMDiff_frameMatrix he hf i j, 1, fun x => entry_norm_bound_of_unitary (hO x) i j⟩
  have hd : ∀ i j l x, ∑ n, (frameMatrix he f x j n *
      frameDeriv f i (fun y => frameMatrix he f y l n) x +
        frameDeriv f i (fun y => frameMatrix he f y j n) x * frameMatrix he f x l n) = 0 :=
    fun i j l x => by
      have h1 := fun a b => ((h0 f a b).1 x).mdifferentiableAt (by simp)
      have h2 : (fun y => ∑ n, frameMatrix he f y j n * frameMatrix he f y l n) =
          fun _ => if j = l then 1 else 0 := funext fun y => by
        have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (hO y)) j) l
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        exact h
      have h3 := frameDeriv_fun_const f i (if j = l then (1 : ℝ) else 0) x
      rw [← h2] at h3
      rw [← h3]
      refine ((frameDeriv_finsetSum f i Finset.univ fun n _ => (h1 j n).mul (h1 l n)).trans ?_).symm
      exact Finset.sum_congr rfl fun n _ => frameDeriv_fun_mul f i (h1 j n) (h1 l n)
  have h1 : ∀ n i j, IsBoundedTo f n fun x => frameMatrix he f x i j := fun n => by
    induction n with
    | zero => exact h0 f
    | succ n ih =>
      refine fun j m => ⟨h0 f j m, fun i => ?_⟩
      have h2 := fun i j k => (IsBoundedTo.of_frameMatrix he ih
        ((isBoundedFunction_iff he).1 (hc i j k))).of_succ
      set T : Fin 4 → Fin 4 → Fin 4 → M → ℝ := fun i j l x => structureFunction hf i j l x -
        ∑ n, (∑ k, ∑ m, frameMatrix he f x i k * frameMatrix he f x j m *
          structureFunction he k m n x) * frameMatrix he f x l n
      have hT : ∀ i j l, IsBoundedTo f n (T i j l) := fun i j l =>
        ((isBoundedFunction_iff hf).1 (hc' i j l) n).sub (.sum fun n _ => .mul (.sum fun k _ =>
          .sum fun m _ => ((ih i k).mul (ih j m)).mul (h2 k m n)) (ih l n))
      have h4 : frameDeriv f i (fun x => frameMatrix he f x j m) = fun x =>
          ∑ l, 2⁻¹ * (T i j l x + T l i j x - T j l i x) * frameMatrix he f x l m :=
        funext fun x => eq_of_orthogonal (hO x)
          (fun i j n => sum_structureFunction_mul_frameMatrix he hf i j n x)
          (fun i j l => hd i j l x) (fun _ _ _ => rfl) i j m
      rw [h4]
      exact .sum fun l _ => .mul (.mul (.const 2⁻¹) (((hT i j l).add (hT l i j)).sub (hT j l i)))
        (ih l m)
  have h2 : ∀ x, frameMatrix hf e x = (frameMatrix he f x).transpose := fun x => by
    rw [← mul_one (frameMatrix hf e x), ← (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (hO x),
      ← mul_assoc, frameMatrix_mul_symm hf he, one_mul]
  refine (isBoundedFunction_iff he).2 fun n => ?_
  induction n generalizing i j with
  | zero => exact h0 e i j
  | succ n ih =>
    refine IsBoundedTo.of_frameMatrix hf (fun i j => ?_) fun n => h1 n i j
    simp only [h2]
    exact ih j i

end FurtherProofs.PropertyP
