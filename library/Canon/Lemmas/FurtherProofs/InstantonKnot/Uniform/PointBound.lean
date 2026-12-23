/-
Bounds of the derivatives of families of functions at points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bounds of derivatives at points

For a family of functions and a point for each of them, the derivatives at these points have bounds
in a growth class if the functions are built by linear, bilinear and smooth operations from others
with this property.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPointBound m f z C`: the derivatives of `f` at `z`.
* `FurtherProofs.InstantonKnot.HasPointBounds D m f z`: those of a family of functions.
* `FurtherProofs.InstantonKnot.growthPower B`: the numbers that are bounded by powers of `B`.

## Main results

* `FurtherProofs.InstantonKnot.HasPointBounds.bilinear`,
  `FurtherProofs.InstantonKnot.HasPointBounds.comp`,
  `FurtherProofs.InstantonKnot.HasPointBounds.inverse`,
  `FurtherProofs.InstantonKnot.HasPointBounds.inv_sqrt`: operations.
-/

open scoped ContDiff NNReal Topology
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z V W U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U]
  [NormedSpace ℝ U]

/-- The function `f` is smooth at `z`, and `C` bounds its derivatives there up to the order `m`. -/
structure IsPointBound (m : ℕ) (f : Z → V) (z : Z) (C : ℝ≥0) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ f z
  nnnorm_le {l : ℕ} : l ≤ m → ‖iteratedFDeriv ℝ l f z‖₊ ≤ C

namespace IsPointBound

variable {m : ℕ} {f g : Z → V} {z : Z} {C D : ℝ≥0}

theorem mono (hf : IsPointBound m f z C) (h : C ≤ D) : IsPointBound m f z D :=
  ⟨hf.contDiffAt, fun hl => (hf.nnnorm_le hl).trans h⟩

/-- The value. -/
theorem nnnorm_apply_le (hf : IsPointBound m f z C) : ‖f z‖₊ ≤ C :=
  norm_iteratedFDeriv_zero.symm.trans_le (hf.nnnorm_le (Nat.zero_le m))

theorem const (c : V) : IsPointBound m (fun _ => c) z ‖c‖₊ where
  contDiffAt := contDiffAt_const
  nnnorm_le {l} _ := by
    cases l with
    | zero => exact norm_iteratedFDeriv_zero.le
    | succ l => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l)]

theorem clm (L : V →L[ℝ] W) (hf : IsPointBound m f z C) :
    IsPointBound m (fun y => L (f y)) z (‖L‖₊ * C) where
  contDiffAt := L.contDiff.contDiffAt.comp z hf.contDiffAt
  nnnorm_le hl := (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top)).trans
    (mul_le_mul_of_nonneg_left (hf.nnnorm_le hl) (norm_nonneg L))

theorem add (hf : IsPointBound m f z C) (hg : IsPointBound m g z D) :
    IsPointBound m (fun y => f y + g y) z (C + D) where
  contDiffAt := hf.contDiffAt.add hg.contDiffAt
  nnnorm_le {l} hl := (congrArg nnnorm (iteratedFDeriv_add_apply (i := l)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top)))).trans_le
        ((nnnorm_add_le _ _).trans (add_le_add (hf.nnnorm_le hl) (hg.nnnorm_le hl)))

/-- An open set about a point on which a function is differentiable. -/
private theorem exists_isOpen (hf : ContDiffAt ℝ ∞ f z) (l : ℕ) :
    ∃ s, IsOpen s ∧ z ∈ s ∧ ContDiffOn ℝ l f s := by
  obtain ⟨s, hs, hzs, h⟩ := hf.contDiffWithinAt (s := univ).contDiffOn' (m := l)
    (by exact_mod_cast le_top) (by simp)
  exact ⟨s, hs, hzs, h.mono fun y hy => ⟨.inr trivial, hy⟩⟩

theorem bilinear (L : V →L[ℝ] W →L[ℝ] U) {g : Z → W} (hf : IsPointBound m f z C)
    (hg : IsPointBound m g z D) :
    IsPointBound m (fun y => L (f y) (g y)) z (‖L‖₊ * (2 ^ m * (C * D))) where
  contDiffAt := (L.contDiff.contDiffAt.comp z hf.contDiffAt).clm_apply hg.contDiffAt
  nnnorm_le {l} hl := by
    obtain ⟨s, hs, hzs, hfs⟩ := exists_isOpen hf.contDiffAt l
    obtain ⟨t, ht, hzt, hgt⟩ := exists_isOpen hg.contDiffAt l
    have ho := hs.inter ht
    have h1 := L.norm_iteratedFDerivWithin_le_of_bilinear (hfs.mono inter_subset_left)
      (hgt.mono inter_subset_right) ho.uniqueDiffOn ⟨hzs, hzt⟩ le_rfl
    simp only [iteratedFDerivWithin_of_isOpen _ ho ⟨hzs, hzt⟩] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    have h2 : ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ≥0) * ‖iteratedFDeriv ℝ i f z‖₊ *
        ‖iteratedFDeriv ℝ (l - i) g z‖₊ ≤ 2 ^ m * (C * D) := calc
      _ ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ≥0) * (C * D) :=
        Finset.sum_le_sum fun i hi => by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul'
            (hf.nnnorm_le ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hl))
              (hg.nnnorm_le ((Nat.sub_le l i).trans hl))) _
      _ = 2 ^ l * (C * D) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose l
      _ ≤ _ := mul_le_mul_left (pow_le_pow_right' one_le_two hl) _
    refine (le_of_eq ?_).trans (NNReal.coe_le_coe.2 h2)
    push_cast
    rfl

theorem fderiv (hf : IsPointBound (m + 1) f z C) : IsPointBound m (fderiv ℝ f) z C where
  contDiffAt := hf.contDiffAt.fderiv_right (by simp)
  nnnorm_le hl := norm_iteratedFDeriv_fderiv.trans_le (hf.nnnorm_le (Nat.succ_le_succ hl))

/-- Compositions with smooth functions. -/
theorem comp {g : V → W} (hg : IsPointBound m g (f z) D) (hf : IsPointBound m f z C) :
    IsPointBound m (fun y => g (f y)) z (m.factorial * D * (1 + C) ^ m) where
  contDiffAt := hg.contDiffAt.comp z hf.contDiffAt
  nnnorm_le {l} hl := by
    obtain ⟨s, hs, hzs, hfs⟩ := exists_isOpen hf.contDiffAt l
    obtain ⟨t, ht, hzt, hgt⟩ := exists_isOpen hg.contDiffAt l
    have ho := hfs.continuousOn.isOpen_inter_preimage hs ht
    have h1 := norm_iteratedFDerivWithin_comp_le (n := l) (C := D) (D := 1 + C) hgt
      (hfs.mono inter_subset_left) le_rfl ht.uniqueDiffOn ho.uniqueDiffOn (fun y hy => hy.2)
        ⟨hzs, hzt⟩ (fun i hi => ?_) fun i hi hi' => ?_
    · rw [iteratedFDerivWithin_of_isOpen _ ho ⟨hzs, hzt⟩] at h1
      have h2 : (l.factorial : ℝ≥0) * D * (1 + C) ^ l ≤ m.factorial * D * (1 + C) ^ m :=
        mul_le_mul' (mul_le_mul_left (Nat.cast_le.2 (Nat.factorial_le hl)) _)
          (pow_le_pow_right' le_self_add hl)
      exact (show ‖iteratedFDeriv ℝ l (fun y => g (f y)) z‖₊ ≤ l.factorial * D * (1 + C) ^ l from
        mod_cast h1).trans h2
    · rw [iteratedFDerivWithin_of_isOpen _ ht hzt]
      exact hg.nnnorm_le (hi.trans hl)
    · rw [iteratedFDerivWithin_of_isOpen _ ho ⟨hzs, hzt⟩]
      exact NNReal.coe_le_coe.2 ((hf.nnnorm_le (hi'.trans hl)).trans (le_add_self.trans
        (le_self_pow le_self_add (Nat.one_le_iff_ne_zero.1 hi))))

theorem of_le {k : ℕ} (hf : IsPointBound m f z C) (hk : k ≤ m) : IsPointBound k f z C :=
  ⟨hf.contDiffAt, fun hl => hf.nnnorm_le (hl.trans hk)⟩

theorem congr (hf : IsPointBound m f z C) (h : g =ᶠ[𝓝 z] f) : IsPointBound m g z C where
  contDiffAt := hf.contDiffAt.congr_of_eventuallyEq h
  nnnorm_le {l} hl := by
    rw [(h.iteratedFDeriv ℝ l).eq_of_nhds]
    exact hf.nnnorm_le hl

theorem sum {κ : Type*} {s : Finset κ} {f : κ → Z → V} {C : κ → ℝ≥0}
    (hf : ∀ a ∈ s, IsPointBound m (f a) z (C a)) :
    IsPointBound m (fun y => ∑ a ∈ s, f a y) z (∑ a ∈ s, C a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (m := m) (z := z) (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem smul {g : Z → ℝ} (hg : IsPointBound m g z D) (hf : IsPointBound m f z C) :
    IsPointBound m (fun y => g y • f y) z (2 ^ m * (D * C)) :=
  (hg.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf).mono
    (mul_le_of_le_one_left' ContinuousLinearMap.opNorm_lsmul_le)

/-- Linear maps. -/
theorem of_clm (L : Z →L[ℝ] V) : IsPointBound m L z (‖L z‖₊ + ‖L‖₊) where
  contDiffAt := L.contDiff.contDiffAt
  nnnorm_le {l} hl := by
    cases l with
    | zero => exact norm_iteratedFDeriv_zero.trans_le (show ‖L z‖₊ ≤ _ from le_self_add)
    | succ l =>
      refine norm_iteratedFDeriv_fderiv.symm.trans_le ?_
      rw [show _root_.fderiv ℝ L = fun _ => L from funext fun y => L.fderiv]
      exact ((const (m := m) L).nnnorm_le ((Nat.le_succ l).trans hl)).trans le_add_self

/-- Compositions with linear maps that do not stretch. -/
theorem comp_clm {L : Z →L[ℝ] V} (hL : ‖L‖ ≤ 1) {g : V → W} (hg : IsPointBound m g (L z) C) :
    IsPointBound m (fun y => g (L y)) z C where
  contDiffAt := hg.contDiffAt.comp z L.contDiff.contDiffAt
  nnnorm_le {l} hl := by
    obtain ⟨s, hs, hzs, hgs⟩ := exists_isOpen hg.contDiffAt l
    have ho : IsOpen (L ⁻¹' s) := hs.preimage L.continuous
    have h1 := L.iteratedFDerivWithin_comp_right hgs hs.uniqueDiffOn ho.uniqueDiffOn hzs le_rfl
    rw [iteratedFDerivWithin_of_isOpen _ ho hzs, iteratedFDerivWithin_of_isOpen _ hs hzs] at h1
    exact ((congrArg norm h1).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL)))).trans (hg.nnnorm_le hl)

/-- The derivatives of a smooth function are bounded on compact sets. -/
theorem exists_forall {K : Set Z} (hK : IsCompact K) (hf : ∀ y ∈ K, ContDiffAt ℝ ∞ f y) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ y ∈ K, IsPointBound m f y C := by
  choose C hC using fun l : ℕ => hK.exists_bound_of_continuousOn fun y hy =>
    ((hf y hy).iteratedFDeriv_right (m := 0) (i := l)
      (by rw [zero_add]; exact_mod_cast le_top)).continuousAt.continuousWithinAt
  refine ⟨∑ l ∈ Finset.range (m + 1), (C l).toNNReal, fun y hy => ⟨hf y hy, fun {l} hl => ?_⟩⟩
  refine (NNReal.le_toNNReal_of_coe_le (hC l y hy)).trans ?_
  exact Finset.single_le_sum (f := fun l => (C l).toNNReal) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

end IsPointBound

/-! ### Families of functions -/

variable {Λ : Type*} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {m : ℕ} {f : Λ → Z → V} {z : Λ → Z}

/-- The functions `f i` are smooth at the points `z i`, and their derivatives there up to the
order `m` have bounds in the growth class `D`. -/
def HasPointBounds (D : Subalgebra ℝ≥0 (Λ → ℝ≥0)) (m : ℕ) (f : Λ → Z → V) (z : Λ → Z) : Prop :=
  ∃ C ∈ D, ∀ i, IsPointBound m (f i) (z i) (C i)

/-- Smooth functions have bounds if any bounds are admitted. -/
theorem hasPointBounds_top (h : ∀ i, ContDiffAt ℝ ∞ (f i) (z i)) :
    HasPointBounds (⊤ : Subalgebra ℝ≥0 (Λ → ℝ≥0)) m f z :=
  ⟨fun i => ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l (f i) (z i)‖₊, trivial, fun i =>
    ⟨h i, fun hl => Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l (f i) (z i)‖₊)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))⟩⟩

namespace HasPointBounds

theorem contDiffAt (hf : HasPointBounds D m f z) (i : Λ) : ContDiffAt ℝ ∞ (f i) (z i) :=
  let ⟨_, _, h⟩ := hf
  (h i).contDiffAt

theorem mono {m' : ℕ} (hf : HasPointBounds D m f z) (h : m' ≤ m) : HasPointBounds D m' f z :=
  let ⟨C, hC, hf⟩ := hf
  ⟨C, hC, fun i => ⟨(hf i).contDiffAt, fun hl => (hf i).nnnorm_le (hl.trans h)⟩⟩

theorem congr {g : Λ → Z → V} (hf : HasPointBounds D m f z) (h : ∀ i, g i =ᶠ[𝓝 (z i)] f i) :
    HasPointBounds D m g z :=
  let ⟨C, hC, hf⟩ := hf
  ⟨C, hC, fun i => ⟨(hf i).contDiffAt.congr_of_eventuallyEq (h i), fun {l} hl => by
    rw [((h i).iteratedFDeriv ℝ l).eq_of_nhds]
    exact (hf i).nnnorm_le hl⟩⟩

theorem const {c : Λ → V} (hc : ∃ C ∈ D, ∀ i, ‖c i‖₊ ≤ C i) :
    HasPointBounds D m (fun i _ => c i) z :=
  let ⟨C, hC, hc⟩ := hc
  ⟨C, hC, fun i => (IsPointBound.const (c i)).mono (hc i)⟩

/-- One constant for all functions. -/
theorem const' (c : V) : HasPointBounds D m (fun _ _ => c) z :=
  const ⟨_, D.algebraMap_mem ‖c‖₊, fun _ => le_rfl⟩

theorem clm (L : V →L[ℝ] W) (hf : HasPointBounds D m f z) :
    HasPointBounds D m (fun i y => L (f i y)) z :=
  let ⟨_, hC, hf⟩ := hf
  ⟨_, D.mul_mem (D.algebraMap_mem ‖L‖₊) hC, fun i => (hf i).clm L⟩

theorem fst {f : Λ → Z → V × W} (hf : HasPointBounds D m f z) :
    HasPointBounds D m (fun i y => (f i y).1) z := hf.clm (ContinuousLinearMap.fst ℝ V W)

theorem snd {f : Λ → Z → V × W} (hf : HasPointBounds D m f z) :
    HasPointBounds D m (fun i y => (f i y).2) z := hf.clm (ContinuousLinearMap.snd ℝ V W)

theorem apply {κ : Type*} [Fintype κ] {f : Λ → Z → κ → V} (hf : HasPointBounds D m f z) (a : κ) :
    HasPointBounds D m (fun i y => f i y a) z :=
  hf.clm (ContinuousLinearMap.proj (φ := fun _ => V) a)

theorem add {g : Λ → Z → V} (hf : HasPointBounds D m f z) (hg : HasPointBounds D m g z) :
    HasPointBounds D m (fun i y => f i y + g i y) z :=
  let ⟨_, hC, hf⟩ := hf
  let ⟨_, hC', hg⟩ := hg
  ⟨_, D.add_mem hC hC', fun i => (hf i).add (hg i)⟩

theorem sum {κ : Type*} {s : Finset κ} {f : κ → Λ → Z → V}
    (hf : ∀ a ∈ s, HasPointBounds D m (f a) z) :
    HasPointBounds D m (fun i y => ∑ a ∈ s, f a i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const' (D := D) (m := m) (z := z) (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem bilinear (L : V →L[ℝ] W →L[ℝ] U) {g : Λ → Z → W} (hf : HasPointBounds D m f z)
    (hg : HasPointBounds D m g z) : HasPointBounds D m (fun i y => L (f i y) (g i y)) z :=
  let ⟨_, hC, hf⟩ := hf
  let ⟨_, hC', hg⟩ := hg
  ⟨_, D.mul_mem (D.algebraMap_mem ‖L‖₊) (D.mul_mem (D.algebraMap_mem (2 ^ m)) (D.mul_mem hC hC')),
    fun i => (hf i).bilinear L (hg i)⟩

theorem clm_apply {g : Λ → Z → V →L[ℝ] W} (hg : HasPointBounds D m g z)
    (hf : HasPointBounds D m f z) : HasPointBounds D m (fun i y => g i y (f i y)) z :=
  hg.bilinear (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hf

theorem smul {g : Λ → Z → ℝ} (hg : HasPointBounds D m g z) (hf : HasPointBounds D m f z) :
    HasPointBounds D m (fun i y => g i y • f i y) z :=
  hg.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf

theorem mul {f g : Λ → Z → ℝ} (hf : HasPointBounds D m f z) (hg : HasPointBounds D m g z) :
    HasPointBounds D m (fun i y => f i y * g i y) z := hf.smul hg

theorem neg (hf : HasPointBounds D m f z) : HasPointBounds D m (fun i y => -f i y) z :=
  hf.clm (-ContinuousLinearMap.id ℝ V)

theorem sub {g : Λ → Z → V} (hf : HasPointBounds D m f z) (hg : HasPointBounds D m g z) :
    HasPointBounds D m (fun i y => f i y - g i y) z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem fderiv (hf : HasPointBounds D (m + 1) f z) :
    HasPointBounds D m (fun i => fderiv ℝ (f i)) z :=
  let ⟨C, hC, hf⟩ := hf
  ⟨C, hC, fun i => (hf i).fderiv⟩

/-- One bound for finitely many families. -/
theorem exists_forall {κ : Type*} [Fintype κ] {f : κ → Λ → Z → V}
    (hf : ∀ a, HasPointBounds D m (f a) z) :
    ∃ C ∈ D, ∀ a i, IsPointBound m (f a i) (z i) (C i) := by
  choose C hC h using hf
  refine ⟨∑ a, C a, D.sum_mem fun a _ => hC a, fun a i => (h a i).mono ?_⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun a => C a i) (fun _ _ => zero_le) (Finset.mem_univ a)

/-- The values. -/
theorem exists_nnnorm_le (hf : HasPointBounds D m f z) : ∃ C ∈ D, ∀ i, ‖f i (z i)‖₊ ≤ C i :=
  let ⟨C, hC, hf⟩ := hf
  ⟨C, hC, fun i => (hf i).nnnorm_apply_le⟩

/-- **Compositions** with a function which is smooth at the common value at the points. -/
theorem comp {g : V → W} {v : V} (hg : ContDiffAt ℝ ∞ g v) (hf : HasPointBounds D m f z)
    (hv : ∀ i, f i (z i) = v) : HasPointBounds D m (fun i y => g (f i y)) z := by
  obtain ⟨C, hC, hf⟩ := hf
  set K := ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l g v‖₊
  have h1 : IsPointBound m g v K :=
    ⟨hg, fun {l} hl => Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l g v‖₊)
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))⟩
  refine ⟨_, D.mul_mem (D.algebraMap_mem (m.factorial * K))
    (D.pow_mem (D.add_mem D.one_mem hC) m), fun i => ?_⟩
  exact IsPointBound.comp (g := g) (hv i ▸ h1) (hf i)

/-- **Inverses** of linear maps with bounds from below. -/
theorem inverse [CompleteSpace W] {f : Λ → Z → V →L[ℝ] W} (hf : HasPointBounds D m f z)
    (e : Λ → V ≃L[ℝ] W) (he : ∀ i, f i (z i) = e i) {K : Λ → ℝ≥0} (hK : K ∈ D)
    (h : ∀ i, ‖((e i).symm : W →L[ℝ] V)‖₊ ≤ K i) :
    HasPointBounds D m (fun i y => (f i y).inverse) z := by
  have h1 : HasPointBounds D m (fun i _ => ((e i).symm : W →L[ℝ] V)) z := const ⟨K, hK, h⟩
  have h2 := (hf.bilinear (ContinuousLinearMap.compL ℝ W V W) h1).comp
    (contDiffAt_map_inverse (.refl ℝ W)) fun i => by
      rw [he i]
      exact (e i).coe_comp_coe_symm
  refine (h1.bilinear (ContinuousLinearMap.compL ℝ W W V) h2).congr fun i => .of_forall fun y => ?_
  have h3 : f i y = (f i y ∘L ((e i).symm : W →L[ℝ] V)) ∘L (e i : V →L[ℝ] W) := by
    ext v
    simp
  have h4 : ((e i : V →L[ℝ] W)).inverse = (e i).symm := ContinuousLinearMap.inverse_equiv (e i)
  refine (congrArg _ h3).trans
    ((ContinuousLinearMap.IsInvertible.inverse_comp_of_right ⟨e i, rfl⟩).trans ?_)
  rw [h4]
  rfl

/-- **Inverse square roots** of functions with bounds from below. -/
theorem inv_sqrt {f : Λ → Z → ℝ} (hf : HasPointBounds D m f z) {K : Λ → ℝ≥0} (hK : K ∈ D)
    (h : ∀ i, 1 ≤ K i * f i (z i)) : HasPointBounds D m (fun i y => (√(f i y))⁻¹) z := by
  have h0 (i) : 0 < f i (z i) := pos_of_mul_pos_right (one_pos.trans_le (h i)) (K i).2
  have h1 (i) : (f i (z i))⁻¹ ≤ K i := by
    rw [inv_le_iff_one_le_mul₀ (h0 i)]
    exact h i
  have h2 : HasPointBounds D m (fun i y => (f i (z i))⁻¹ * f i y) z :=
    (const ⟨K, hK, fun i => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.2 (h0 i).le)]
      exact h1 i⟩).mul hf
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ => (√x)⁻¹) 1 :=
    (Real.contDiffAt_sqrt one_ne_zero).inv (by simp)
  have h4 := h2.comp h3 fun i => inv_mul_cancel₀ (h0 i).ne'
  have h5 : HasPointBounds D m (fun i _ => √((f i (z i))⁻¹)) z := by
    refine const ⟨_, D.add_mem D.one_mem hK, fun i => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨(1 + K i).2, (h1 i).trans ?_⟩
    have := (K i).2
    push_cast [Pi.add_apply, Pi.one_apply]
    nlinarith
  refine (h5.mul h4).congr fun i => Filter.Eventually.of_forall fun y => ?_
  have h6 : √((f i (z i))⁻¹) ≠ 0 := (Real.sqrt_pos.2 (inv_pos.2 (h0 i))).ne'
  beta_reduce
  rw [Real.sqrt_mul (inv_nonneg.2 (h0 i).le), mul_inv, mul_inv_cancel_left₀ h6]

end HasPointBounds

/-! ### Powers -/

/-- The families of numbers that are bounded by powers of `B`. -/
def growthPower (B : Λ → ℝ≥0) : Subalgebra ℝ≥0 (Λ → ℝ≥0) where
  carrier := {d | ∃ (C : ℝ≥0) (n : ℕ), ∀ i, d i ≤ C * (1 + B i) ^ n}
  mul_mem' := fun ⟨C, n, h⟩ ⟨C', n', h'⟩ => ⟨C * C', n + n', fun i => by
    rw [pow_add, mul_mul_mul_comm]
    exact mul_le_mul' (h i) (h' i)⟩
  add_mem' := fun ⟨C, n, h⟩ ⟨C', n', h'⟩ => ⟨C + C', n + n', fun i => by
    rw [add_mul]
    exact add_le_add ((h i).trans (mul_le_mul_right (pow_le_pow_right' le_self_add le_self_add) _))
      ((h' i).trans (mul_le_mul_right (pow_le_pow_right' le_self_add le_add_self) _))⟩
  algebraMap_mem' r := ⟨r, 0, fun _ => (mul_one r).ge⟩

theorem self_mem_growthPower (B : Λ → ℝ≥0) : B ∈ growthPower B :=
  ⟨1, 1, fun i => by simp⟩

theorem exists_le_of_mem_growthPower {B d : Λ → ℝ≥0} (hd : d ∈ growthPower B) (hB : ∀ i, 1 ≤ B i) :
    ∃ (C : ℝ≥0) (n : ℕ), ∀ i, d i ≤ C * B i ^ n := by
  obtain ⟨C, n, h⟩ := hd
  refine ⟨C * 2 ^ n, n, fun i => (h i).trans ?_⟩
  rw [mul_assoc, ← mul_pow, two_mul]
  exact mul_le_mul_right (pow_le_pow_left' (add_le_add_left (hB i) _) n) _

end FurtherProofs.InstantonKnot
