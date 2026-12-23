/-
Bounds of the derivatives of functions between normed spaces.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounds of derivatives

The derivatives up to a given order of functions that are built from others by linear, bilinear and
smooth operations are bounded by explicit functions of the bounds of the derivatives of the others.

## Main definition

* `FurtherProofs.InstantonKnot.IsDerivBound n f C`.

## Main results

* `FurtherProofs.InstantonKnot.IsDerivBound.bilinear`,
  `FurtherProofs.InstantonKnot.IsDerivBound.succ`,
  `FurtherProofs.InstantonKnot.IsDerivBound.comp`: how to build functions.
* `FurtherProofs.InstantonKnot.IsDerivBound.enorm_sub_le`,
  `FurtherProofs.InstantonKnot.IsDerivBound.enorm_secondDifference_le`: differences.
* `FurtherProofs.InstantonKnot.IsDerivBound.enorm_fderiv_line_le`: derivatives along lines.
-/

open scoped ContDiff ENNReal NNReal
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivatives of finitely many functions. -/
theorem nnnorm_iteratedFDeriv_pi_le {ι : Type*} [Fintype ι] {f : ι → X → Y} {m : ℕ}
    (hf : ∀ i, ContDiff ℝ m (f i)) {x : X} {C : ℝ≥0}
    (h : ∀ i, ‖iteratedFDeriv ℝ m (f i) x‖₊ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun x i => f i x) x‖₊ ≤ C := by
  refine ContinuousMultilinearMap.opNNNorm_le_iff.2 fun v => pi_nnnorm_le_iff.2 fun i => ?_
  have h1 := congrArg (fun L => L v) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Y)
    i).iteratedFDeriv_comp_left (x := x) (i := m) (contDiff_pi.2 hf).contDiffAt le_rfl)
  exact (congrArg nnnorm h1).symm.trans_le
    (((iteratedFDeriv ℝ m (f i) x).le_opNNNorm v).trans (mul_le_mul_left (h i) _))

/-- The derivatives of `f` up to the order `n` exist and are bounded by `C`. -/
structure IsDerivBound (n : ℕ) (f : X → Y) (C : ℝ≥0) : Prop where
  contDiff : ContDiff ℝ n f
  nnnorm_le {m : ℕ} (hm : m ≤ n) (x : X) : ‖iteratedFDeriv ℝ m f x‖₊ ≤ C

namespace IsDerivBound

variable {n : ℕ} {f : X → Y} {C D : ℝ≥0}

theorem mono (hf : IsDerivBound n f C) (h : C ≤ D) : IsDerivBound n f D :=
  ⟨hf.contDiff, fun hm x => (hf.nnnorm_le hm x).trans h⟩

theorem of_le {m : ℕ} (hf : IsDerivBound n f C) (h : m ≤ n) : IsDerivBound m f C :=
  ⟨hf.contDiff.of_le (mod_cast h), fun hk => hf.nnnorm_le (hk.trans h)⟩

theorem const (c : Y) : IsDerivBound n (fun _ : X => c) ‖c‖₊ where
  contDiff := contDiff_const
  nnnorm_le {m} _ x := by
    cases m with
    | zero => exact norm_iteratedFDeriv_zero.le
    | succ m => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]

/-- Bounded bilinear operations. -/
theorem bilinear (B : Y →L[ℝ] Z →L[ℝ] W) {g : X → Z} (hf : IsDerivBound n f C)
    (hg : IsDerivBound n g D) :
    IsDerivBound n (fun x => B (f x) (g x)) (‖B‖₊ * (2 ^ n * (C * D))) where
  contDiff := (B.contDiff.comp hf.contDiff).clm_apply hg.contDiff
  nnnorm_le {m} hm x := by
    refine (B.norm_iteratedFDeriv_le_of_bilinear hf.contDiff hg.contDiff x (mod_cast hm)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
    have h1 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ≥0) * ‖iteratedFDeriv ℝ i f x‖₊ *
        ‖iteratedFDeriv ℝ (m - i) g x‖₊ ≤ 2 ^ n * (C * D) := calc
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ≥0) * (C * D) :=
        Finset.sum_le_sum fun i hi => by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul' (hf.nnnorm_le
            ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hm) x)
              (hg.nnnorm_le ((Nat.sub_le m i).trans hm) x)) _
      _ = 2 ^ m * (C * D) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose m
      _ ≤ _ := mul_le_mul_left (pow_le_pow_right' one_le_two hm) _
    refine (le_of_eq ?_).trans (NNReal.coe_le_coe.2 h1)
    push_cast
    rfl

/-- Bounded linear operations. -/
theorem clm (L : Y →L[ℝ] Z) (hf : IsDerivBound n f C) :
    IsDerivBound n (fun x => L (f x)) (‖L‖₊ * C) where
  contDiff := L.contDiff.comp hf.contDiff
  nnnorm_le hm x := (L.norm_iteratedFDeriv_comp_left hf.contDiff.contDiffAt
    (mod_cast hm)).trans (mul_le_mul_of_nonneg_left (hf.nnnorm_le hm x) (norm_nonneg L))

theorem neg (hf : IsDerivBound n f C) : IsDerivBound n (fun x => -f x) C where
  contDiff := hf.contDiff.neg
  nnnorm_le {m} hm x := by
    have h : iteratedFDeriv ℝ m (fun x => -f x) x = -iteratedFDeriv ℝ m f x :=
      iteratedFDeriv_neg_apply
    rw [h, nnnorm_neg]
    exact hf.nnnorm_le hm x

theorem add {g : X → Y} (hf : IsDerivBound n f C) (hg : IsDerivBound n g D) :
    IsDerivBound n (fun x => f x + g x) (C + D) where
  contDiff := hf.contDiff.add hg.contDiff
  nnnorm_le {m} hm x := by
    have hm' : (m : ℕ∞ω) ≤ n := mod_cast hm
    refine (congrArg nnnorm (iteratedFDeriv_add_apply (hf.contDiff.of_le hm').contDiffAt
      (hg.contDiff.of_le hm').contDiffAt)).trans_le ?_
    exact (nnnorm_add_le _ _).trans (add_le_add (hf.nnnorm_le hm x) (hg.nnnorm_le hm x))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → Y} {C : ι → ℝ≥0}
    (hf : ∀ i ∈ s, IsDerivBound n (f i) (C i)) :
    IsDerivBound n (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (X := X) (n := n) (0 : Y)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Finitely many functions. -/
theorem pi {ι : Type*} [Fintype ι] {f : ι → X → Y} (hf : ∀ i, IsDerivBound n (f i) C) :
    IsDerivBound n (fun x i => f i x) C where
  contDiff := contDiff_pi.2 fun i => (hf i).contDiff
  nnnorm_le hm x := nnnorm_iteratedFDeriv_pi_le (fun i => (hf i).contDiff.of_le (mod_cast hm))
    fun i => (hf i).nnnorm_le hm x

/-- Bounded functions whose derivatives have bounded derivatives. -/
theorem succ {f' : X → X →L[ℝ] Y} (h : ∀ x, HasFDerivAt f (f' x) x) (hC : ∀ x, ‖f x‖₊ ≤ C)
    (hf' : IsDerivBound n f' C) : IsDerivBound (n + 1) f C where
  contDiff := by
    push_cast
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨f', hf'.contDiff, h⟩
  nnnorm_le {m} hm x := by
    cases m with
    | zero => exact norm_iteratedFDeriv_zero.trans_le (hC x)
    | succ m =>
      refine norm_iteratedFDeriv_fderiv.symm.trans_le ?_
      rw [show _root_.fderiv ℝ f = f' from funext fun x => (h x).fderiv]
      exact hf'.nnnorm_le (Nat.succ_le_succ_iff.1 hm) x

theorem fderiv (hf : IsDerivBound (n + 1) f C) : IsDerivBound n (fderiv ℝ f) C where
  contDiff := hf.contDiff.fderiv_right (by norm_cast)
  nnnorm_le hm x := norm_iteratedFDeriv_fderiv.trans_le (hf.nnnorm_le (Nat.succ_le_succ hm) x)

/-- Compositions with smooth functions. -/
theorem comp {g : Y → Z} (hg : ContDiff ℝ n g)
    (hC : ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m g (f x)‖₊ ≤ C) (hf : ContDiff ℝ n f) (hD1 : 1 ≤ D)
    (hD : ∀ m, 1 ≤ m → m ≤ n → ∀ x, ‖iteratedFDeriv ℝ m f x‖₊ ≤ D) :
    IsDerivBound n (fun x => g (f x)) (n.factorial * C * D ^ n) where
  contDiff := hg.comp hf
  nnnorm_le {m} hm x := by
    have h1 : ‖iteratedFDeriv ℝ m (fun x => g (f x)) x‖ ≤ m.factorial * (C : ℝ) * (D : ℝ) ^ m :=
      norm_iteratedFDeriv_comp_le hg hf (mod_cast hm) x (fun i hi => hC i (hi.trans hm) x)
        fun i hi hi' => NNReal.coe_le_coe.2 ((hD i hi (hi'.trans hm) x).trans
          (le_self_pow hD1 (Nat.one_le_iff_ne_zero.1 hi)))
    have h2 : (m.factorial : ℝ≥0) * C * D ^ m ≤ n.factorial * C * D ^ n :=
      mul_le_mul' (mul_le_mul_left (Nat.cast_le.2 (Nat.factorial_le hm)) _)
        (pow_le_pow_right' hD1 hm)
    exact (show ‖iteratedFDeriv ℝ m (fun x => g (f x)) x‖₊ ≤ m.factorial * C * D ^ m from
      mod_cast h1).trans h2

/-- The derivatives of a composition at a point. -/
theorem enorm_iteratedFDeriv_comp_le (hf : IsDerivBound n f C) {u : Z → X} (hu : ContDiff ℝ n u)
    {x : Z} (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i u x‖ₑ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun x => f (u x)) x‖ₑ ≤ (n.factorial * C : ℝ≥0) * D ^ n := by
  have h := norm_iteratedFDeriv_comp_le hf.contDiff hu le_rfl x (fun i hi => hf.nnnorm_le hi _)
    fun i hi hi' => NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1
      ((hD i hi hi').trans_eq (ENNReal.coe_pow D i).symm))
  have h' : ‖iteratedFDeriv ℝ n (fun x => f (u x)) x‖₊ ≤ n.factorial * C * D ^ n := by
    exact_mod_cast h
  exact (ENNReal.coe_le_coe.2 h').trans_eq (by rw [ENNReal.coe_mul, ENNReal.coe_pow])

/-- Compositions with linear maps. -/
theorem comp_clm {g : Y → Z} (hg : IsDerivBound n g C) (L : X →L[ℝ] Y) :
    IsDerivBound n (fun x => g (L x)) (C * max 1 ‖L‖₊ ^ n) where
  contDiff := hg.contDiff.comp L.contDiff
  nnnorm_le {m} hm x := by
    have h := L.iteratedFDeriv_comp_right hg.contDiff x (i := m) (mod_cast hm)
    have h1 : ‖iteratedFDeriv ℝ m g (L x)‖₊ * ‖L‖₊ ^ m ≤ C * max 1 ‖L‖₊ ^ n :=
      mul_le_mul' (hg.nnnorm_le hm _) ((pow_le_pow_left' (le_max_right 1 ‖L‖₊) m).trans
        (pow_le_pow_right' (le_max_left 1 ‖L‖₊) hm))
    refine (congrArg nnnorm h).trans_le
      (((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_).trans h1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl

theorem nnnorm_apply_le (hf : IsDerivBound n f C) (x : X) : ‖f x‖₊ ≤ C :=
  norm_iteratedFDeriv_zero.symm.trans_le (hf.nnnorm_le (Nat.zero_le n) x)

/-- **Differences.** -/
theorem enorm_sub_le (hf : IsDerivBound 1 f C) (x u : X) : ‖f (x + u) - f x‖ₑ ≤ C * ‖u‖ₑ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := C)
    (fun y _ => hf.contDiff.differentiable (by simp) y)
    (fun y _ => (norm_iteratedFDeriv_one (𝕜 := ℝ) f).symm.trans_le (hf.nnnorm_le le_rfl y))
    (mem_univ x) (mem_univ (x + u))
  rw [add_sub_cancel_left] at h
  exact (ENNReal.coe_le_coe.2 h).trans_eq (ENNReal.coe_mul _ _)

/-- **Second differences.** -/
theorem enorm_secondDifference_le (hf : IsDerivBound 2 f C) (x u v : X) :
    ‖f (x + u + v) - f (x + u) - f (x + v) + f x‖ₑ ≤ C * ‖u‖ₑ * ‖v‖ₑ := by
  have hd : Differentiable ℝ f := hf.contDiff.differentiable (by simp)
  have hu : Differentiable ℝ fun y => f (y + u) := hd.comp (differentiable_id.add_const u)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun y =>
    f (y + u) - f y) (C := C * ‖u‖) (fun y _ => (hu y).sub (hd y)) (fun y _ => ?_) (mem_univ x)
      (mem_univ (x + v))
  · rw [add_sub_cancel_left] at h
    have h' : ‖f (x + u + v) - f (x + u) - f (x + v) + f x‖ ≤ C * ‖u‖ * ‖v‖ := by
      refine (congrArg norm ?_).trans_le h
      rw [add_right_comm x v u]
      abel
    exact (ENNReal.coe_le_coe.2 h').trans_eq
      ((ENNReal.coe_mul _ _).trans (congrArg (· * ‖v‖ₑ) (ENNReal.coe_mul _ _)))
  · rw [fderiv_fun_sub (hu y) (hd y), fderiv_comp_add_right]
    exact ENNReal.coe_le_coe.1 ((hf.fderiv.enorm_sub_le y u).trans_eq (ENNReal.coe_mul _ _).symm)

/-- The derivatives along lines. -/
theorem enorm_line_le (hf : IsDerivBound n f C) (x u : X) :
    ‖iteratedFDeriv ℝ n f x fun _ => u‖ₑ ≤ C * ‖u‖ₑ ^ n := by
  have h : ‖iteratedFDeriv ℝ n f x fun _ => u‖₊ ≤ C * ‖u‖₊ ^ n := by
    refine ((iteratedFDeriv ℝ n f x).le_opNNNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (hf.nnnorm_le le_rfl x) _
  exact (ENNReal.coe_le_coe.2 h).trans_eq (by rw [ENNReal.coe_mul, ENNReal.coe_pow]; rfl)

/-- The derivatives along the lines of a family. -/
theorem enorm_fderiv_line_le (hf : IsDerivBound (n + 2) f C) {z u : Z → X} {x : Z}
    (hz : DifferentiableAt ℝ z x) (hu : DifferentiableAt ℝ u x) :
    ‖_root_.fderiv ℝ (fun x => iteratedFDeriv ℝ (n + 1) f (z x) fun _ => u x) x‖ₑ ≤
      (C * (n + 1) : ℝ≥0) * ‖u x‖ₑ ^ n *
        (‖_root_.fderiv ℝ u x‖ₑ + ‖_root_.fderiv ℝ z x‖ₑ * ‖u x‖ₑ) := by
  have h1 : HasFDerivAt (iteratedFDeriv ℝ (n + 1) f)
      (_root_.fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) (z x)) (z x) :=
    ((hf.contDiff.differentiable_iteratedFDeriv (m := n + 1) (by norm_cast; omega)) _).hasFDerivAt
  have h2 := (h1.comp x hz.hasFDerivAt).continuousMultilinearMap_apply
    (g := fun (_ : Fin (n + 1)) x => u x) fun _ => hu.hasFDerivAt
  have h3 : ‖_root_.fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) (z x)‖ ≤ C :=
    norm_fderiv_iteratedFDeriv.trans_le (hf.nnnorm_le le_rfl _)
  have h : ‖_root_.fderiv ℝ (fun x => iteratedFDeriv ℝ (n + 1) f (z x) fun _ => u x) x‖ ≤
      C * (n + 1) * ‖u x‖ ^ n * (‖_root_.fderiv ℝ u x‖ + ‖_root_.fderiv ℝ z x‖ * ‖u x‖) := by
    refine (congrArg norm h2.fderiv).trans_le
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
    have h4 : ‖_root_.fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) (z x) (_root_.fderiv ℝ z x v)
        fun _ => u x‖ ≤ C * (‖_root_.fderiv ℝ z x‖ * ‖v‖) * ‖u x‖ ^ (n + 1) := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_right (((ContinuousLinearMap.le_opNorm _ _).trans ?_))
        (by positivity)
      exact mul_le_mul h3 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) C.2
    have h5 (i : Fin (n + 1)) : ‖(iteratedFDeriv ℝ (n + 1) f (z x)).toContinuousLinearMap
        (fun _ => u x) i (_root_.fderiv ℝ u x v)‖ ≤
          C * (‖_root_.fderiv ℝ u x‖ * ‖v‖ * ‖u x‖ ^ n) := by
      refine ((iteratedFDeriv ℝ (n + 1) f (z x)).le_opNorm_mul_prod_of_le
        (b := Function.update (fun _ => ‖u x‖) i (‖_root_.fderiv ℝ u x‖ * ‖v‖))
          fun j => ?_).trans ?_
      · rcases eq_or_ne j i with rfl | h
        · simpa using ContinuousLinearMap.le_opNorm _ v
        · simp [Function.update_of_ne h]
      · rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simpa using mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2
          (hf.nnnorm_le (Nat.le_succ (n + 1)) (z x))) (by positivity)
    have h6 : ‖(∑ i, (iteratedFDeriv ℝ (n + 1) f (z x)).toContinuousLinearMap (fun _ => u x) i ∘L
        _root_.fderiv ℝ u x) v‖ ≤ (n + 1) * (C * (‖_root_.fderiv ℝ u x‖ * ‖v‖ * ‖u x‖ ^ n)) := by
      rw [sum_apply]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h5 i).trans_eq (by simp))
    refine (norm_add_le _ _).trans ((add_le_add h4 h6).trans ?_)
    have h7 : 0 ≤ n * (C * (‖_root_.fderiv ℝ z x‖ * ‖v‖) * ‖u x‖ ^ (n + 1)) := by positivity
    rw [pow_succ] at h7 ⊢
    linarith
  have h' : ‖_root_.fderiv ℝ (fun x => iteratedFDeriv ℝ (n + 1) f (z x) fun _ => u x) x‖₊ ≤
      C * (n + 1) * ‖u x‖₊ ^ n * (‖_root_.fderiv ℝ u x‖₊ + ‖_root_.fderiv ℝ z x‖₊ * ‖u x‖₊) := h
  exact (ENNReal.coe_le_coe.2 h').trans_eq (by push_cast; rfl)

end IsDerivBound

end FurtherProofs.InstantonKnot
