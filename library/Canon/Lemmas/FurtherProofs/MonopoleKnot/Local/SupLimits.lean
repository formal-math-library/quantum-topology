/-
Limits of functions on framed manifolds in the uniform norms with derivatives.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupSize
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Limits with all derivatives

Two families of functions approach each other if the uniform norms of their differences tend to
zero, for example a sequence and its limit, or two members of a Cauchy sequence.  Sums and products
preserve this relation, and on an open set Cauchy sequences for all orders have smooth limits.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsSupClose e K k l f f'`: the functions `f a` and `f' a` approach
  each other along `l` over `K`, with their derivatives up to the order `k`.
* `FurtherProofs.MonopoleKnot.IsSupCauchy e K k f`: the functions `f n` are a Cauchy sequence.

## Main results

* `FurtherProofs.MonopoleKnot.IsSupClose.bilin`, `FurtherProofs.MonopoleKnot.IsSupCauchy.bilin`:
  products.
* `FurtherProofs.MonopoleKnot.isSupCauchy_of_frameDeriv_eq`: solutions of linear equations.
* `FurtherProofs.MonopoleKnot.exists_subseq_isSupCauchy`: functions with bounded derivatives.
* `FurtherProofs.MonopoleKnot.exists_limit_of_isSupCauchy`: limits.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology BoundedContinuousFunction
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- If numbers tend to zero, so do smaller ones, up to a factor. -/
theorem tendsto_zero_of_le_mul {α : Type*} {l : Filter α} {u v : α → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : Tendsto v l (𝓝 0)) (huv : ∀ᶠ a in l, u a ≤ C * v a) : Tendsto u l (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (a := C) h (Or.inr hC)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) huv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The functions `f a` and `f' a` approach each other along `l` in the uniform norm of order `k`
over `K`. -/
def IsSupClose (e : ι → (x : M) → TangentSpace I x) (K : Set M) (k : ℕ) {α : Type*} (l : Filter α)
    (f f' : α → M → V) : Prop :=
  Tendsto (fun a ↦ supSize e K k (f a - f' a)) l (𝓝 0)

/-- The functions `f n` are a Cauchy sequence in the uniform norm of order `k` over `K`. -/
def IsSupCauchy (e : ι → (x : M) → TangentSpace I x) (K : Set M) (k : ℕ) (f : ℕ → M → V) : Prop :=
  IsSupClose e K k atTop (fun p : ℕ × ℕ ↦ f p.1) fun p ↦ f p.2

variable {e : ι → (x : M) → TangentSpace I x} {K L : Set M} {k : ℕ}
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Functions approach each other over smaller sets. -/
theorem IsSupClose.mono {α : Type*} {l : Filter α} {f f' : α → M → V} (h : IsSupClose e L k l f f')
    (hKL : K ⊆ L) : IsSupClose e K k l f f' :=
  tendsto_zero_of_le_mul ENNReal.one_ne_top h <| Eventually.of_forall fun p ↦ by
    rw [one_mul]
    exact supSize_mono hKL

/-- Functions with a limit tend to it at each point. -/
theorem IsSupClose.tendsto_apply {α : Type*} {l : Filter α} {f : α → M → V} {g : M → V}
    (h : IsSupClose e K k l f fun _ ↦ g) {x : M} (hx : x ∈ K) :
    Tendsto (fun a ↦ f a x) l (𝓝 (g x)) :=
  tendsto_iff_edist_tendsto_0.2 <| tendsto_zero_of_le_mul ENNReal.one_ne_top h <|
    Eventually.of_forall fun a ↦ by
      rw [one_mul, edist_eq_enorm_sub]
      exact enorm_le_supSize hx

/-- Subsequences of Cauchy sequences. -/
theorem IsSupCauchy.comp {f : ℕ → M → V} (h : IsSupCauchy e K k f) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsSupCauchy e K k fun n ↦ f (φ n) := by
  rw [IsSupCauchy, IsSupClose, ← prod_atTop_atTop_eq] at h ⊢
  exact h.comp (f := Prod.map φ φ) (hφ.prodMap hφ)

/-- A function approaches itself. -/
theorem isSupClose_refl {α : Type*} (l : Filter α) (f : α → M → V) : IsSupClose e K k l f f := by
  simpa [IsSupClose, supSize_zero] using tendsto_const_nhds

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)

section Close

variable {α : Type*} {l : Filter α} {f f' : α → M → V} (hf : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (f a))
  (hf' : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (f' a))
include he hf hf'

/-- Derivatives of functions which approach each other. -/
theorem IsSupClose.frameDeriv (h : IsSupClose e K (k + 1) l f f') (i : ι) :
    IsSupClose e K k l (fun a ↦ frameDeriv e i (f a)) fun a ↦ frameDeriv e i (f' a) :=
  tendsto_zero_of_le_mul ENNReal.one_ne_top h <| Eventually.of_forall fun a ↦ by
    have h1 := foldr_frameDeriv_sub he (hf a) (hf' a) [i]
    simp only [List.foldr_cons, List.foldr_nil] at h1
    rw [← h1, one_mul]
    exact supSize_frameDeriv_le i

/-- Images of functions which approach each other. -/
theorem IsSupClose.clm (B : V →L[ℝ] W) (h : IsSupClose e K k l f f') :
    IsSupClose e K k l (fun a x ↦ B (f a x)) fun a x ↦ B (f' a x) := by
  refine tendsto_zero_of_le_mul (enorm_ne_top (x := B)) h <| Eventually.of_forall fun a ↦ ?_
  have h1 : ((fun x ↦ B (f a x)) - fun x ↦ B (f' a x)) = fun x ↦ B ((f a - f' a) x) :=
    funext fun x ↦ (map_sub B _ _).symm
  rw [h1]
  exact supSize_clm_le he B ((hf a).sub (hf' a))

/-- Functions which approach bounded ones are bounded. -/
theorem IsSupClose.eventually_le (h : IsSupClose e K k l f f') {C : ℝ≥0}
    (hC : ∀ᶠ a in l, supSize e K k (f' a) ≤ C) :
    ∀ᶠ a in l, supSize e K k (f a) ≤ (1 + C : ℝ≥0) := by
  filter_upwards [h.eventually_lt_const one_pos, hC] with a ha ha'
  have h1 : f a = fun x ↦ (f a - f' a) x + f' a x := by funext x; simp
  rw [h1, ENNReal.coe_add, ENNReal.coe_one]
  exact (supSize_add_le he ((hf a).sub (hf' a)) (hf' a)).trans (add_le_add ha.le ha')

/-- Sums of functions which approach each other. -/
theorem IsSupClose.add {g g' : α → M → V} (hg : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (g a))
    (hg' : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (g' a)) (h : IsSupClose e K k l f f')
    (h' : IsSupClose e K k l g g') :
    IsSupClose e K k l (fun a x ↦ f a x + g a x) fun a x ↦ f' a x + g' a x := by
  have h1 := Tendsto.add h h'
  rw [add_zero] at h1
  refine tendsto_zero_of_le_mul ENNReal.one_ne_top h1 <| Eventually.of_forall fun a ↦ ?_
  have h2 : ((fun x ↦ f a x + g a x) - fun x ↦ f' a x + g' a x) =
      fun x ↦ (f a - f' a) x + (g a - g' a) x := funext fun x ↦ add_sub_add_comm _ _ _ _
  rw [h2, one_mul]
  exact supSize_add_le he ((hf a).sub (hf' a)) ((hg a).sub (hg' a))

/-- **Products of functions which approach each other**, if they are bounded. -/
theorem IsSupClose.bilin (B : V →L[ℝ] V' →L[ℝ] W) {g g' : α → M → V'}
    (hg : ∀ a, ContMDiff I 𝓘(ℝ, V') ∞ (g a)) (hg' : ∀ a, ContMDiff I 𝓘(ℝ, V') ∞ (g' a))
    (h : IsSupClose e K k l f f') (h' : IsSupClose e K k l g g') {C C' : ℝ≥0}
    (hC : ∀ᶠ a in l, supSize e K k (f' a) ≤ C) (hC' : ∀ᶠ a in l, supSize e K k (g a) ≤ C') :
    IsSupClose e K k l (fun a x ↦ B (f a x) (g a x)) fun a x ↦ B (f' a x) (g' a x) := by
  have h1 := (ENNReal.Tendsto.const_mul (a := (C' : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)).add
    (ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h' (Or.inr ENNReal.coe_ne_top))
  rw [mul_zero, mul_zero, add_zero] at h1
  refine tendsto_zero_of_le_mul (enorm_ne_top (x := B)) h1 ?_
  filter_upwards [hC, hC'] with a ha ha'
  have h2 : ((fun x ↦ B (f a x) (g a x)) - fun x ↦ B (f' a x) (g' a x)) =
      fun x ↦ B ((f a - f' a) x) (g a x) + B (f' a x) ((g a - g' a) x) :=
    funext fun x ↦ by simp
  have h3 : ContMDiff I 𝓘(ℝ, V) ∞ (f a - f' a) := (hf a).sub (hf' a)
  have h4 : ContMDiff I 𝓘(ℝ, V') ∞ (g a - g' a) := (hg a).sub (hg' a)
  rw [h2, mul_add, mul_comm (C' : ℝ≥0∞)]
  refine (supSize_add_le he (contMDiff_bilin B h3 (hg a)) (contMDiff_bilin B (hf' a) h4)).trans
    (add_le_add ((supSize_bilin_le he B h3 (hg a)).trans ?_)
      ((supSize_bilin_le he B (hf' a) h4).trans ?_)) <;> gcongr

/-- Pairs of functions which approach each other. -/
theorem IsSupClose.prodMk {g g' : α → M → V'} (hg : ∀ a, ContMDiff I 𝓘(ℝ, V') ∞ (g a))
    (hg' : ∀ a, ContMDiff I 𝓘(ℝ, V') ∞ (g' a)) (h : IsSupClose e K k l f f')
    (h' : IsSupClose e K k l g g') :
    IsSupClose e K k l (fun a x ↦ (f a x, g a x)) fun a x ↦ (f' a x, g' a x) := by
  have hl {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
      ContMDiff I 𝓘(ℝ, V × V') ∞ fun x ↦ ContinuousLinearMap.inl ℝ V V' (u x) :=
    (ContinuousLinearMap.inl ℝ V V').contMDiff.comp hu
  have hr {u : M → V'} (hu : ContMDiff I 𝓘(ℝ, V') ∞ u) :
      ContMDiff I 𝓘(ℝ, V × V') ∞ fun x ↦ ContinuousLinearMap.inr ℝ V V' (u x) :=
    (ContinuousLinearMap.inr ℝ V V').contMDiff.comp hu
  have h1 := (h.clm he hf hf' (.inl ℝ V V')).add he (fun a ↦ hl (hf a)) (fun a ↦ hl (hf' a))
    (fun a ↦ hr (hg a)) (fun a ↦ hr (hg' a)) (h'.clm he hg hg' (.inr ℝ V V'))
  simpa using h1

end Close

include he in
/-- Functions with several components approach each other if the components do. -/
theorem isSupClose_pi {α κ : Type*} [Fintype κ] {l : Filter α} {f f' : α → M → κ → V}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, κ → V) ∞ (f a)) (hf' : ∀ a, ContMDiff I 𝓘(ℝ, κ → V) ∞ (f' a))
    (h : ∀ j, IsSupClose e K k l (fun a x ↦ f a x j) fun a x ↦ f' a x j) :
    IsSupClose e K k l f f' := by
  have h1 := tendsto_finsetSum Finset.univ fun j _ ↦ h j
  rw [Finset.sum_const_zero] at h1
  refine tendsto_zero_of_le_mul ENNReal.one_ne_top h1 <| Eventually.of_forall fun a ↦ ?_
  rw [one_mul]
  exact supSize_pi_le he ((hf a).sub (hf' a))

include he in
/-- Functions with a limit are bounded. -/
theorem IsSupClose.eventually_le_limit {α : Type*} {l : Filter α} {f : α → M → V} {g : M → V}
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (f a)) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (hK : IsCompact K)
    (h : IsSupClose e K k l f fun _ ↦ g) : ∃ C : ℝ≥0, ∀ᶠ a in l, supSize e K k (f a) ≤ C :=
  ⟨_, h.eventually_le he hf (fun _ ↦ hg) (C := (supSize e K k g).toNNReal)
    (Eventually.of_forall fun _ ↦ (ENNReal.coe_toNNReal (supSize_lt_top he hK hg).ne).ge)⟩

section Cauchy

variable {f : ℕ → M → V} (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n))
include he hf

/-- Sequences that converge are Cauchy sequences. -/
theorem IsSupClose.isSupCauchy {g : M → V} (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    (h : IsSupClose e K k atTop f fun _ ↦ g) : IsSupCauchy e K k f := by
  have h1 := (h.comp tendsto_fst).add (h.comp tendsto_snd)
  rw [prod_atTop_atTop_eq, add_zero] at h1
  refine tendsto_zero_of_le_mul ENNReal.one_ne_top h1 <| Eventually.of_forall fun p ↦ ?_
  have h2 : f p.1 - f p.2 = fun x ↦ (f p.1 - g) x + (g - f p.2) x := by funext x; simp
  have h3 : supSize e K k (g - f p.2) ≤ supSize e K k (f p.2 - g) := by
    have h4 := supSize_clm_le (K := K) (k := k) he (-ContinuousLinearMap.id ℝ V) ((hf p.2).sub hg)
    have h5 : ‖-ContinuousLinearMap.id ℝ V‖ₑ ≤ 1 := by
      rw [enorm_neg, ← enorm_one (G := ℝ)]
      exact enorm_le_iff_norm_le.2 (by simpa using ContinuousLinearMap.norm_id_le)
    have h6 : (fun x ↦ (-ContinuousLinearMap.id ℝ V) (f p.2 x - g x)) = g - f p.2 :=
      funext fun x ↦ by simp
    rw [h6] at h4
    exact h4.trans ((mul_le_mul' h5 le_rfl).trans_eq (one_mul _))
  rw [h2, one_mul]
  exact (supSize_add_le he ((hf p.1).sub hg) (hg.sub (hf p.2))).trans (add_le_add le_rfl h3)

/-- Cauchy sequences are bounded. -/
theorem IsSupCauchy.exists_le (hK : IsCompact K) (h : IsSupCauchy e K k f) :
    ∃ C : ℝ≥0, ∀ n, supSize e K k (f n) ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1 (h.eventually_lt_const one_pos)
  refine ⟨1 + ∑ n ∈ Finset.range (N + 1), (supSize e K k (f n)).toNNReal, fun n ↦ ?_⟩
  have h1 (m : ℕ) (hm : m ≤ N) : supSize e K k (f m) ≤
      ∑ n ∈ Finset.range (N + 1), ((supSize e K k (f n)).toNNReal : ℝ≥0∞) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun n ↦ ((supSize e K k (f n)).toNNReal : ℝ≥0∞))
      (fun _ _ ↦ zero_le) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hm)))
    rw [ENNReal.coe_toNNReal (supSize_lt_top he hK (hf m)).ne]
  push_cast
  rcases le_total n N with hn | hn
  · exact (h1 n hn).trans le_add_self
  · have h2 : f n = fun x ↦ (f n - f N) x + f N x := by funext x; simp
    rw [h2]
    exact (supSize_add_le he ((hf n).sub (hf N)) (hf N)).trans
      (add_le_add (hN n N hn le_rfl).le (h1 N le_rfl))

/-- Derivatives of Cauchy sequences. -/
theorem IsSupCauchy.frameDeriv (h : IsSupCauchy e K (k + 1) f) (i : ι) :
    IsSupCauchy e K k fun n ↦ frameDeriv e i (f n) :=
  IsSupClose.frameDeriv (α := ℕ × ℕ) (f := fun p ↦ f p.1) (f' := fun p ↦ f p.2) he (fun p ↦ hf p.1)
    (fun p ↦ hf p.2) h i

/-- Images of Cauchy sequences. -/
theorem IsSupCauchy.clm (B : V →L[ℝ] W) (h : IsSupCauchy e K k f) :
    IsSupCauchy e K k fun n x ↦ B (f n x) :=
  IsSupClose.clm (α := ℕ × ℕ) (f := fun p ↦ f p.1) (f' := fun p ↦ f p.2) he (fun p ↦ hf p.1)
    (fun p ↦ hf p.2) B h

omit hf in
/-- Sequences of functions whose components are Cauchy sequences. -/
theorem isSupCauchy_pi {κ : Type*} [Fintype κ] {f : ℕ → M → κ → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, κ → V) ∞ (f n))
    (h : ∀ j, IsSupCauchy e K k fun n x ↦ f n x j) : IsSupCauchy e K k f :=
  isSupClose_pi (α := ℕ × ℕ) (f := fun p ↦ f p.1) (f' := fun p ↦ f p.2) he (fun p ↦ hf p.1)
    (fun p ↦ hf p.2) h

/-- Sums of Cauchy sequences. -/
theorem IsSupCauchy.add {g : ℕ → M → V} (hg : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (g n))
    (h : IsSupCauchy e K k f) (h' : IsSupCauchy e K k g) :
    IsSupCauchy e K k fun n x ↦ f n x + g n x :=
  IsSupClose.add (α := ℕ × ℕ) (f := fun p ↦ f p.1) (f' := fun p ↦ f p.2) (g := fun p ↦ g p.1)
    (g' := fun p ↦ g p.2) he (fun p ↦ hf p.1) (fun p ↦ hf p.2) (fun p ↦ hg p.1) (fun p ↦ hg p.2)
    h h'

/-- **Products of Cauchy sequences.** -/
theorem IsSupCauchy.bilin (hK : IsCompact K) (B : V →L[ℝ] V' →L[ℝ] W) {g : ℕ → M → V'}
    (hg : ∀ n, ContMDiff I 𝓘(ℝ, V') ∞ (g n)) (h : IsSupCauchy e K k f)
    (h' : IsSupCauchy e K k g) : IsSupCauchy e K k fun n x ↦ B (f n x) (g n x) := by
  obtain ⟨C, hC⟩ := h.exists_le he hf hK
  obtain ⟨C', hC'⟩ := h'.exists_le he hg hK
  exact IsSupClose.bilin (α := ℕ × ℕ) (f := fun p ↦ f p.1) (f' := fun p ↦ f p.2)
    (g := fun p ↦ g p.1) (g' := fun p ↦ g p.2) he (fun p ↦ hf p.1) (fun p ↦ hf p.2) B
    (fun p ↦ hg p.1) (fun p ↦ hg p.2) h h' (Eventually.of_forall fun p ↦ hC p.2)
    (Eventually.of_forall fun p ↦ hC' p.1)

/-- **Solutions of linear equations.** -/
theorem isSupCauchy_of_frameDeriv_eq (hK : IsCompact K) (B : V' →L[ℝ] V →L[ℝ] V)
    {a : ℕ → ι → M → V'} (ha : ∀ n i, ContMDiff I 𝓘(ℝ, V') ∞ (a n i))
    (hfa : ∀ n i x, Manifold.frameDeriv e i (f n) x = B (a n i x) (f n x))
    (h0 : IsSupCauchy e K 0 f) (h : ∀ k i, IsSupCauchy e K k fun n ↦ a n i) (k : ℕ) :
    IsSupCauchy e K k f := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    have h1 := Tendsto.add ih (tendsto_finsetSum Finset.univ fun i _ ↦
      (h k i).bilin he (fun n ↦ ha n i) hK B hf ih)
    simp only [Finset.sum_const_zero, add_zero] at h1
    refine h1.congr fun p ↦ ?_
    rw [supSize_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_)
    have h2 := foldr_frameDeriv_sub he (hf p.1) (hf p.2) [i]
    simp only [List.foldr_cons, List.foldr_nil] at h2
    rw [h2, funext (hfa p.1 i), funext (hfa p.2 i)]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- Cauchy sequences in square mean are Cauchy sequences in the uniform norms. -/
theorem isSupCauchy_of_sobolevSize [T2Space M] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ V] (hK : IsCompact K)
    (hL : K ⊆ interior L) (h : Tendsto (fun p : ℕ × ℕ ↦
      sobolevSize e L (k + finrank ℝ E) (f p.1 - f p.2)) atTop (𝓝 0)) : IsSupCauchy e K k f := by
  obtain ⟨C, hC⟩ := exists_supSize_le he hK hL k V
  exact tendsto_zero_of_le_mul ENNReal.coe_ne_top h
    (Eventually.of_forall fun p ↦ hC _ ((hf p.1).sub (hf p.2)))

set_option maxSynthPendingDepth 3 in
/-- **Functions with bounded derivatives** on a closed manifold have a subsequence that is a Cauchy
sequence in the uniform norm. -/
theorem exists_subseq_isSupCauchy [CompactSpace M] [FiniteDimensional ℝ V] {C : ℝ≥0}
    (h : ∀ n, supSize e univ 1 (f n) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsSupCauchy e univ 0 fun n ↦ f (φ n) := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hb (n : ℕ) (x : M) : ‖f n x‖ ≤ C :=
    enorm_le_coe.1 ((enorm_le_supSize (k := 1) (mem_univ x)).trans (h n))
  have hd (n : ℕ) (i : ι) (x : M) : ‖Manifold.frameDeriv e i (f n) x‖ ≤ C :=
    enorm_le_coe.1 ((enorm_le_supSize (k := 0) (mem_univ x)).trans
      ((supSize_frameDeriv_le i).trans (h n)))
  set G : ℕ → M →ᵇ V := fun n ↦ .mkOfCompact ⟨f n, (hf n).continuous⟩
  have heq : Equicontinuous ((↑) : range G → M → V) := by
    intro x₀
    refine Metric.equicontinuousAt_iff_right.2 fun ε hε ↦ ?_
    set φ := extChartAt I x₀
    have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless x₀
    obtain ⟨A, hA, hAL⟩ := exists_ofFrameValues (V := V) he x₀
    obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hT.mem_nhds (mem_extChartAt_target (I := I) x₀))
    obtain ⟨R, hR⟩ := (isCompact_closedBall (φ x₀) r).exists_bound_of_continuousOn
      (hA.continuousOn.mono hrT)
    have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source ∧ φ x ∈ Metric.closedBall (φ x₀) r ∧
        R * C * ‖φ x - φ x₀‖ < ε := by
      refine Eventually.and (extChartAt_source_mem_nhds (I := I) x₀)
        (((continuousAt_extChartAt x₀).eventually (Metric.closedBall_mem_nhds _ hr)).and ?_)
      have ht : Tendsto (fun x ↦ R * C * ‖φ x - φ x₀‖) (𝓝 x₀) (𝓝 0) := by
        have h' := (((continuousAt_extChartAt (I := I) x₀).tendsto.sub
          (tendsto_const_nhds (x := φ x₀))).norm).const_mul (R * C)
        rwa [sub_self, norm_zero, mul_zero] at h'
      exact ht.eventually (gt_mem_nhds hε)
    filter_upwards [hnear] with x hx
    rintro ⟨_, n, rfl⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt ?_ hx.2.2
    have hs : ContDiffOn ℝ ∞ (f n ∘ φ.symm) φ.target :=
      contMDiffOn_iff_contDiffOn.1 ((hf n).comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
    have h1 := (convex_closedBall (φ x₀) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := f n ∘ φ.symm) (C := R * C)
      (fun y hy ↦ (hs.contDiffAt (hT.mem_nhds (hrT hy))).differentiableAt (by simp))
      (fun y hy ↦ by
        rw [← hAL y (hrT hy) (fderiv ℝ (f n ∘ φ.symm) y)]
        refine (A y).le_of_opNorm_le_of_le (hR y hy) ((pi_norm_le_iff_of_nonneg C.2).2 fun i ↦ ?_)
        rw [fderiv_comp_extChartAt_symm_chartVectorField (e i) x₀ (hrT hy)
          ((hf n).mdifferentiableAt (by simp))]
        exact hd n i _) (Metric.mem_closedBall_self hr.le) hx.2.1
    rw [Function.comp_apply, Function.comp_apply, φ.left_inv hx.1,
      φ.left_inv (mem_extChartAt_source x₀)] at h1
    exact h1
  obtain ⟨g, -, φ, hφ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : V) C) (isCompact_closedBall _ _) (range G)
    (by rintro _ x ⟨n, rfl⟩; simpa [G] using hb n x) heq).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  refine ⟨φ, hφ, ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  rcases eq_or_ne ε ⊤ with rfl | hε'
  · exact Eventually.of_forall fun n ↦ le_top
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε.toReal
    (ENNReal.toReal_pos hε.ne' hε')
  refine eventually_atTop_prod_self.2 ⟨N, fun m n hm hn ↦ iSup₂_le fun x _ ↦ ?_⟩
  rw [← ofReal_norm, Pi.sub_apply, ← dist_eq_norm]
  exact ENNReal.ofReal_le_of_le_toReal
    ((BoundedContinuousFunction.dist_coe_le_dist x).trans (hN m hm n hn).le)

/-- **Limits.**  Over a closed subset of an open set, a Cauchy sequence for all orders on the
compact subsets of the open set converges to a smooth function. -/
theorem exists_limit_of_isSupCauchy [T2Space M] [SigmaCompactSpace M] [CompleteSpace V] {U : Set M}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (h : ∀ k, ∀ K ⊆ U, IsCompact K → IsSupCauchy e K k f) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧
      ∀ k, ∀ K' ⊆ K, IsCompact K' → IsSupClose e K' k atTop f fun _ ↦ g := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨O', hO', hKO', hO'U⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK
    (hKO'.trans (hO'.subset_interior_iff.2 subset_closure))
  have hχs : tsupport χ ⊆ closure O' :=
    closure_minimal (Function.support_subset_iff'.2 hχ0) isClosed_closure
  obtain ⟨O, hO, hKO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  set B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)
  have hs (n : ℕ) : ContMDiff I 𝓘(ℝ, V) ∞ fun x ↦ χ x • f n x := χ.contMDiff.smul (hf n)
  have h1 (k : ℕ) (K' : Set M) (p : ℕ × ℕ) :
      supSize e K' k ((fun x ↦ χ x • f p.1 x) - fun x ↦ χ x • f p.2 x) ≤
        ‖B‖ₑ * supSize e (K' ∩ closure O') k χ * supSize e (K' ∩ closure O') k (f p.1 - f p.2) := by
    have h2 : ((fun x ↦ χ x • f p.1 x) - fun x ↦ χ x • f p.2 x) =
        fun x ↦ B (χ x) ((f p.1 - f p.2) x) := funext fun x ↦ (smul_sub _ _ _).symm
    rw [h2, ← supSize_inter_tsupport, mul_assoc]
    refine (supSize_mono (inter_subset_inter_right _ ((closure_mono ?_).trans hχs))).trans
      (supSize_bilin_le he B χ.contMDiff ((hf p.1).sub (hf p.2)))
    exact Function.support_smul_subset_left χ (f p.1 - f p.2)
  obtain ⟨g, hg, hlim⟩ := exists_limit_of_uniformCauchySeqOn he hs fun K' hK' l ↦ by
    have hK'' := hK'.inter_right isClosed_closure (t := closure O')
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    have h3 := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ * supSize e (K' ∩ closure O') l.length χ)
      (h l.length _ (inter_subset_right.trans hO'U) hK'') (Or.inr (ENNReal.mul_ne_top enorm_ne_top
        (supSize_lt_top he hK'' χ.contMDiff).ne))
    rw [mul_zero] at h3
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self.1
      (h3.eventually_lt_const (ENNReal.ofReal_pos.2 hε))
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    rw [← edist_lt_ofReal, edist_eq_enorm_sub, ← Pi.sub_apply,
      ← foldr_frameDeriv_sub he (hs m) (hs n)]
    refine lt_of_le_of_lt ?_ (hN m n hm hn)
    refine (enorm_le_supSize (k := 0) hx).trans ((supSize_foldr_le 0 l _).trans ?_)
    rw [zero_add]
    exact h1 l.length K' (m, n)
  refine ⟨g, hg, fun k K' hK'K hK' ↦ (tendsto_supSize he hs hg (hlim K' hK') k).congr fun n ↦ ?_⟩
  exact supSize_congr hO (hK'K.trans hKO) fun x hx ↦ by simp [hO1 x hx]

end Cauchy

end FurtherProofs.MonopoleKnot
