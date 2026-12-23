/-
Families of smooth maps with uniformly bounded derivatives up to a given order.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Bounded families of smooth maps

A family of maps is bounded of order `k` on an open set when its members are smooth there and
their derivatives of order at most `k` are bounded independently of the member and the point.
This is the bookkeeping of the compactness arguments for critical connections: such families are
closed under sums, products and compositions on either side with fixed smooth maps, and a bound
of order `k` on the derivative gives one of order `k + 1`.

## Main definitions

* `GaugeAnalysis.IsBoundedFamily`.

## Main results

* `GaugeAnalysis.IsBoundedFamily.bilinear`, `GaugeAnalysis.IsBoundedFamily.comp_left`,
  `GaugeAnalysis.IsBoundedFamily.comp_right`: products and compositions.
* `GaugeAnalysis.IsBoundedFamily.of_fderiv_apply`: the step to the next order.
-/

open Set Filter Module
open scoped ContDiff Topology Nat

namespace GaugeAnalysis

universe u

variable {ι κ : Type*} {E F G H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The members of the family are smooth on the open set `U`, and their derivatives of order at
most `k` are bounded there independently of the member. -/
structure IsBoundedFamily (k : ℕ) (f : ι → E → F) (U : Set E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (f a) U
  exists_bound : ∃ C, 0 ≤ C ∧ ∀ a, ∀ l ≤ k, ∀ x ∈ U, ‖iteratedFDeriv ℝ l (f a) x‖ ≤ C

namespace IsBoundedFamily

variable {k : ℕ} {f g : ι → E → F} {U V : Set E}

/-- The members are smooth at the points of the set. -/
theorem contDiffAt (h : IsBoundedFamily k f U) (a : ι) {x : E} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (f a) x :=
  (h.contDiffOn a).contDiffAt (h.isOpen.mem_nhds hx)

/-- A lower order. -/
theorem of_le (h : IsBoundedFamily k f U) {l : ℕ} (hl : l ≤ k) : IsBoundedFamily l f U :=
  ⟨h.isOpen, h.contDiffOn,
    h.exists_bound.imp fun _ hC => ⟨hC.1, fun a m hm => hC.2 a m (hm.trans hl)⟩⟩

/-- A smaller open set. -/
theorem mono (h : IsBoundedFamily k f U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsBoundedFamily k f V :=
  ⟨hV, fun a => (h.contDiffOn a).mono hVU,
    h.exists_bound.imp fun _ hC => ⟨hC.1, fun a l hl x hx => hC.2 a l hl x (hVU hx)⟩⟩

/-- A subfamily, or a family with repetitions. -/
theorem comp_index (h : IsBoundedFamily k f U) (σ : κ → ι) :
    IsBoundedFamily k (fun a => f (σ a)) U :=
  ⟨h.isOpen, fun a => h.contDiffOn (σ a),
    h.exists_bound.imp fun _ hC => ⟨hC.1, fun a => hC.2 (σ a)⟩⟩

/-- A bound of order zero is a bound of the values. -/
theorem of_norm_le (hU : IsOpen U) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U) {C : ℝ}
    (hC : ∀ a, ∀ x ∈ U, ‖f a x‖ ≤ C) : IsBoundedFamily 0 f U := by
  refine ⟨hU, hf, max C 0, le_max_right _ _, fun a l hl x hx => ?_⟩
  obtain rfl := Nat.le_zero.1 hl
  rw [norm_iteratedFDeriv_zero]
  exact (hC a x hx).trans (le_max_left _ _)

/-- The values are bounded. -/
theorem exists_norm_le (h : IsBoundedFamily k f U) :
    ∃ C, 0 ≤ C ∧ ∀ a, ∀ x ∈ U, ‖f a x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound
  exact ⟨C, hC0, fun a x hx => by simpa using hC a 0 (Nat.zero_le k) x hx⟩

/-- A family that agrees on the set with a bounded one. -/
theorem congr (h : IsBoundedFamily k f U) (hgf : ∀ a, EqOn (g a) (f a) U) :
    IsBoundedFamily k g U := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound
  refine ⟨h.isOpen, fun a => (h.contDiffOn a).congr (hgf a), C, hC0, fun a l hl x hx => ?_⟩
  rw [(((hgf a).eventuallyEq_of_mem (h.isOpen.mem_nhds hx)).iteratedFDeriv ℝ l).eq_of_nhds]
  exact hC a l hl x hx

/-- A single smooth map, on an open set with compact closure in its domain. -/
theorem of_smooth {ψ : E → F} {O K : Set E} (hU : IsOpen U) (hO : IsOpen O)
    (hψ : ContDiffOn ℝ ∞ ψ O) (hK : IsCompact K) (hUK : U ⊆ K) (hKO : K ⊆ O) :
    IsBoundedFamily k (fun _ : ι => ψ) U := by
  choose C hC using fun l : ℕ => hK.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ l ψ) fun x hx =>
      (((hψ.contDiffAt (hO.mem_nhds (hKO hx))).iteratedFDeriv_right (m := 0)
        (by exact_mod_cast le_top)).continuousAt).continuousWithinAt
  refine ⟨hU, fun _ => hψ.mono (hUK.trans hKO), ∑ l ∈ Finset.range (k + 1), |C l|, by positivity,
    fun _ l hl x hx => (hC l x (hUK hx)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_iff.2 hl))

/-- A constant. -/
theorem const (hU : IsOpen U) (c : F) : IsBoundedFamily k (fun (_ : ι) (_ : E) => c) U := by
  refine ⟨hU, fun _ => contDiffOn_const, ‖c‖, norm_nonneg _, fun _ l _ x _ => ?_⟩
  rcases eq_or_ne l 0 with rfl | hl
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hl]
    simp

/-- A sum. -/
theorem add (hf : IsBoundedFamily k f U) (hg : IsBoundedFamily k g U) :
    IsBoundedFamily k (fun a x => f a x + g a x) U := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  obtain ⟨D, hD0, hD⟩ := hg.exists_bound
  refine ⟨hf.isOpen, fun a => (hf.contDiffOn a).add (hg.contDiffOn a), C + D, add_nonneg hC0 hD0,
    fun a l hl x hx => ?_⟩
  rw [show (fun y => f a y + g a y) = f a + g a from rfl,
    iteratedFDeriv_add_apply ((hf.contDiffAt a hx).of_le (mod_cast le_top))
      ((hg.contDiffAt a hx).of_le (mod_cast le_top))]
  exact (norm_add_le _ _).trans (add_le_add (hC a l hl x hx) (hD a l hl x hx))

/-- A continuous linear image. -/
theorem clm (hf : IsBoundedFamily k f U) (L : F →L[ℝ] G) :
    IsBoundedFamily k (fun a x => L (f a x)) U := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  refine ⟨hf.isOpen, fun a => L.contDiff.comp_contDiffOn (hf.contDiffOn a), ‖L‖ * C,
    mul_nonneg (norm_nonneg _) hC0, fun a l hl x hx => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left (hf.contDiffAt a hx) (mod_cast le_top)).trans
    (mul_le_mul_of_nonneg_left (hC a l hl x hx) (norm_nonneg _))

/-- A difference. -/
theorem sub (hf : IsBoundedFamily k f U) (hg : IsBoundedFamily k g U) :
    IsBoundedFamily k (fun a x => f a x - g a x) U :=
  (hf.add (hg.clm (-ContinuousLinearMap.id ℝ F))).congr fun a x _ => by simp [sub_eq_add_neg]

/-- A finite sum. -/
theorem sum {σ : Type*} (s : Finset σ) {f : σ → ι → E → F} (hU : IsOpen U)
    (h : ∀ j ∈ s, IsBoundedFamily k (f j) U) :
    IsBoundedFamily k (fun a x => ∑ j ∈ s, f j a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) (k := k) hU (0 : F)
  | insert c s hc ih =>
    exact ((h c (Finset.mem_insert_self c s)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))).congr fun a x _ => Finset.sum_insert hc

/-- A bilinear product. -/
theorem bilinear {g : ι → E → G} (hf : IsBoundedFamily k f U) (hg : IsBoundedFamily k g U)
    (B : F →L[ℝ] G →L[ℝ] H) : IsBoundedFamily k (fun a x => B (f a x) (g a x)) U := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  obtain ⟨D, hD0, hD⟩ := hg.exists_bound
  refine ⟨hf.isOpen, fun a => B.isBoundedBilinearMap.contDiff.comp_contDiffOn
    ((hf.contDiffOn a).prodMk (hg.contDiffOn a)), ‖B‖ * ((2 : ℝ) ^ k * (C * D)), by positivity,
    fun a l hl x hx => ?_⟩
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear (hf.contDiffOn a) (hg.contDiffOn a)
    hf.isOpen.uniqueDiffOn hx (show (l : ℕ∞ω) ≤ ∞ from mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen l hf.isOpen hx] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
  calc ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (f a) U x‖ *
        ‖iteratedFDerivWithin ℝ (l - i) (g a) U x‖
      ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (C * D) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hil : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [iteratedFDerivWithin_of_isOpen i hf.isOpen hx,
          iteratedFDerivWithin_of_isOpen (l - i) hf.isOpen hx, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hC a i (hil.trans hl) x hx)
          (hD a _ ((Nat.sub_le l i).trans hl) x hx) (norm_nonneg _) hC0) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ l * (C * D) := by
        rw [← Finset.sum_mul]
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * (C * D)) (Nat.sum_range_choose l)
    _ ≤ (2 : ℝ) ^ k * (C * D) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl) (mul_nonneg hC0 hD0)

/-- A product in a normed algebra. -/
theorem mul {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : ι → E → 𝔸}
    (hf : IsBoundedFamily k f U) (hg : IsBoundedFamily k g U) :
    IsBoundedFamily k (fun a x => f a x * g a x) U :=
  hf.bilinear hg (ContinuousLinearMap.mul ℝ 𝔸)

/-- A bounded family of maps followed by a fixed smooth map whose domain contains a compact set
with all values. -/
theorem comp_left (hf : IsBoundedFamily k f U) {W K : Set F} {Φ : F → G} (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hfK : ∀ a, MapsTo (f a) U K) : IsBoundedFamily k (fun a x => Φ (f a x)) U := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  have hΦb : ∀ l : ℕ, ∃ c, ∀ y ∈ K, ‖iteratedFDeriv ℝ l Φ y‖ ≤ c := fun l =>
    hK.exists_bound_of_continuousOn fun y hy =>
      (((hΦ.contDiffAt (hW.mem_nhds (hKW hy))).iteratedFDeriv_right (m := 0)
        (by exact_mod_cast le_top)).continuousAt).continuousWithinAt
  choose c hc using hΦb
  set D := ∑ i ∈ Finset.range (k + 1), |c i| with hD
  refine ⟨hf.isOpen, fun a => hΦ.comp (hf.contDiffOn a) fun x hx => hKW (hfK a hx),
    (k ! : ℝ) * D * (C + 1) ^ k, by positivity, fun a l hl x hx => ?_⟩
  have hb := norm_iteratedFDerivWithin_comp_le (n := l) hΦ (hf.contDiffOn a) (mod_cast le_top)
    hW.uniqueDiffOn hf.isOpen.uniqueDiffOn (fun y hy => hKW (hfK a hy)) hx (C := D) (D := C + 1)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hW (hKW (hfK a hx))]
      exact ((hc i _ (hfK a hx)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_iff.2 (hi.trans hl)))))
    (fun i hi hil => by
      rw [iteratedFDerivWithin_of_isOpen i hf.isOpen hx]
      exact ((hC a i (hil.trans hl) x hx).trans (le_add_of_nonneg_right zero_le_one)).trans
        (le_self_pow₀ (by linarith) (by omega)))
  rw [iteratedFDerivWithin_of_isOpen l hf.isOpen hx] at hb
  refine hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (pow_le_pow_right₀ (by linarith) hl) (by positivity) (by positivity))
  exact_mod_cast Nat.factorial_le hl

/-- A bounded family of values in a bounded set followed by a map smooth on the whole space. -/
theorem comp_contDiff [FiniteDimensional ℝ F] (hf : IsBoundedFamily k f U) {Φ : F → G}
    (hΦ : ContDiff ℝ ∞ Φ) : IsBoundedFamily k (fun a x => Φ (f a x)) U := by
  obtain ⟨C, -, hC⟩ := hf.exists_norm_le
  have : ProperSpace F := FiniteDimensional.proper_real F
  exact hf.comp_left isOpen_univ hΦ.contDiffOn (isCompact_closedBall (0 : F) C) (subset_univ _)
    fun a x hx => mem_closedBall_zero_iff.2 (hC a x hx)

/-- A fixed smooth map followed by a bounded family. -/
theorem comp_right {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hf : IsBoundedFamily k f U) {W O K : Set E'} {χ : E' → E} (hW : IsOpen W) (hO : IsOpen O)
    (hχ : ContDiffOn ℝ ∞ χ O) (hK : IsCompact K) (hWK : W ⊆ K) (hKO : K ⊆ O)
    (hχU : MapsTo χ W U) : IsBoundedFamily k (fun a x => f a (χ x)) W := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound
  obtain ⟨D, hD0, hD⟩ :=
    (of_smooth (ι := Unit) (k := k) hW hO hχ hK hWK hKO).exists_bound
  refine ⟨hW, fun a => (hf.contDiffOn a).comp (hχ.mono (hWK.trans hKO)) hχU,
    (k ! : ℝ) * C * (D + 1) ^ k, by positivity, fun a l hl x hx => ?_⟩
  have hb := norm_iteratedFDerivWithin_comp_le (n := l) (hf.contDiffOn a)
    (hχ.mono (hWK.trans hKO)) (mod_cast le_top) hf.isOpen.uniqueDiffOn hW.uniqueDiffOn hχU hx
    (C := C) (D := D + 1) (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hf.isOpen (hχU hx)]
      exact hC a i (hi.trans hl) _ (hχU hx))
    (fun i hi hil => by
      rw [iteratedFDerivWithin_of_isOpen i hW hx]
      exact ((hD () i (hil.trans hl) x hx).trans (le_add_of_nonneg_right zero_le_one)).trans
        (le_self_pow₀ (by linarith) (by omega)))
  rw [iteratedFDerivWithin_of_isOpen l hW hx] at hb
  refine hb.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ hC0)
    (pow_le_pow_right₀ (by linarith) hl) (by positivity) (by positivity))
  exact_mod_cast Nat.factorial_le hl

/-- The derivative of a family bounded of the next order. -/
theorem fderiv (h : IsBoundedFamily (k + 1) f U) :
    IsBoundedFamily k (fun a => fderiv ℝ (f a)) U := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound
  refine ⟨h.isOpen, fun a => (h.contDiffOn a).fderiv_of_isOpen h.isOpen (by simp), C, hC0,
    fun a l hl x hx => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact hC a (l + 1) (by omega) x hx

/-- The derivative along a vector of a family bounded of the next order. -/
theorem fderiv_apply (h : IsBoundedFamily (k + 1) f U) (v : E) :
    IsBoundedFamily k (fun a x => _root_.fderiv ℝ (f a) x v) U :=
  h.fderiv.clm (ContinuousLinearMap.apply ℝ F v)

/-- Bounds of order `k` for the derivative give bounds of order `k + 1`. -/
theorem of_fderiv {C : ℝ} (hU : IsOpen U) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U)
    (h0 : ∀ a, ∀ x ∈ U, ‖f a x‖ ≤ C) (h : IsBoundedFamily k (fun a => _root_.fderiv ℝ (f a)) U) :
    IsBoundedFamily (k + 1) f U := by
  obtain ⟨D, hD0, hD⟩ := h.exists_bound
  refine ⟨hU, hf, max C D, le_max_of_le_right hD0, fun a l hl x hx => ?_⟩
  rcases l with _ | l
  · rw [norm_iteratedFDeriv_zero]
    exact (h0 a x hx).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_fderiv]
    exact (hD a l (by omega) x hx).trans (le_max_right _ _)

/-- Bounds of order `k` for the derivatives along a basis give bounds of order `k + 1`. -/
theorem of_fderiv_apply {σ : Type*} [Fintype σ] [FiniteDimensional ℝ E] (b : Basis σ ℝ E) {C : ℝ}
    (hU : IsOpen U) (hf : ∀ a, ContDiffOn ℝ ∞ (f a) U) (h0 : ∀ a, ∀ x ∈ U, ‖f a x‖ ≤ C)
    (h : ∀ e, IsBoundedFamily k (fun a x => _root_.fderiv ℝ (f a) x (b e)) U) :
    IsBoundedFamily (k + 1) f U := by
  refine of_fderiv hU hf h0 ((sum Finset.univ hU fun e _ => (h e).clm
    (ContinuousLinearMap.smulRightL ℝ E F (LinearMap.toContinuousLinearMap (b.coord e)))).congr
      fun a x _ => ?_)
  ext v
  conv_lhs => rw [← b.sum_repr v, map_sum]
  simp

/-- **Changes of gauge.**  A family of values in a normed algebra with `∂ₑ g = g a' - a g` is
bounded of the order following that of the two forms. -/
theorem of_gaugeChange {σ : Type*} [Fintype σ] [FiniteDimensional ℝ E] (b : Basis σ ℝ E)
    {𝔸 : Type u} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {g : ι → E → 𝔸} {a a' : σ → ι → E → 𝔸}
    (hg : IsBoundedFamily 0 g U) (ha : ∀ e, IsBoundedFamily k (a e) U)
    (ha' : ∀ e, IsBoundedFamily k (a' e) U)
    (heq : ∀ t e, ∀ x ∈ U, _root_.fderiv ℝ (g t) x (b e) = g t x * a' e t x - a e t x * g t x) :
    IsBoundedFamily (k + 1) g U := by
  obtain ⟨C, -, hC⟩ := hg.exists_norm_le
  have key : ∀ j ≤ k, IsBoundedFamily j g U → IsBoundedFamily (j + 1) g U := fun j hj hgj =>
    of_fderiv_apply b hg.isOpen hg.contDiffOn hC fun e =>
      ((hgj.mul ((ha' e).of_le hj)).sub (((ha e).of_le hj).mul hgj)).congr fun t x hx => heq t e x hx
  have hall : ∀ j, j ≤ k + 1 → IsBoundedFamily j g U := fun j => by
    induction j with
    | zero => exact fun _ => hg
    | succ j ih => exact fun hj => key j (by omega) (ih (by omega))
  exact hall (k + 1) le_rfl

end IsBoundedFamily

end GaugeAnalysis
