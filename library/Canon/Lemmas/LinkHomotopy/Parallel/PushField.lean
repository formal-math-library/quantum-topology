/-
Pushing a strand of a smooth string link off the link.
-/
import Canon.Knot.DiscStringLink.Milnor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Pushing a strand off the link

A smooth strand has a continuous field that is nowhere parallel to its velocity and is horizontal
near both ends: the directions of the velocity fill only a set of dimension two.  Moving the
strand a little along such a field takes it off the link and keeps it in the cylinder.

## Main results

* `LinkHomotopy.exists_pushField`, `LinkHomotopy.exists_push`.
-/

open Set Metric Filter Module
open scoped Topology unitInterval ContDiff
open DiscStringLink (cylinder complement IsSmoothStringLink)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ}

/-- Two vectors are independent when the first is not a multiple of the nonzero second. -/
theorem linearIndependent_pair_of_forall_ne {E : Type*} [AddCommGroup E] [Module ℝ E] {w T : E}
    (hT : T ≠ 0) (h : ∀ c : ℝ, w ≠ c • T) : LinearIndependent ℝ ![w, T] := by
  rw [LinearIndependent.pair_iff]
  intro a c e
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_add, smul_eq_zero] at e
    exact ⟨rfl, e.resolve_right hT⟩
  · refine absurd ?_ (h (-(a⁻¹ * c)))
    rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left e, smul_smul,
      inv_mul_cancel₀ ha, one_smul]

/-- Independence of two vectors is open. -/
theorem isOpen_setOf_linearIndependent_pair :
    IsOpen {x : (ℂ × ℝ) × (ℂ × ℝ) | LinearIndependent ℝ ![x.1, x.2]} :=
  isOpen_setOfPred_linearIndependent.preimage (f := fun x : (ℂ × ℝ) × (ℂ × ℝ) => ![x.1, x.2])
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)

/-- A horizontal vector outside the line of a given vector. -/
theorem exists_horizontal {T : ℂ × ℝ} (hT : T ≠ 0) :
    ∃ w : ℂ × ℝ, w.2 = 0 ∧ LinearIndependent ℝ ![w, T] := by
  by_cases h : T.1 = 0
  · refine ⟨(1, 0), rfl, linearIndependent_pair_of_forall_ne hT fun c e => ?_⟩
    simpa [h] using congrArg Prod.fst e
  · refine ⟨(Complex.I * T.1, 0), rfl, linearIndependent_pair_of_forall_ne hT fun c e => ?_⟩
    have e1 : Complex.I * T.1 = (c : ℂ) * T.1 := by simpa using congrArg Prod.fst e
    simpa using congrArg Complex.im (mul_right_cancel₀ h e1)

/-- **A field nowhere parallel to the velocity of a strand, horizontal near both ends.** -/
theorem exists_pushField (hL : IsSmoothStringLink p L) (j : Fin n) :
    ∃ N : ℝ → ℂ × ℝ, Continuous N ∧
      (∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![N s, derivWithin (L j) (Icc 0 1) s]) ∧
      ∃ δ > 0, ∀ s, s ≤ δ ∨ 1 - δ ≤ s → (N s).2 = 0 := by
  set T : ℝ → ℂ × ℝ := derivWithin (L j) (Icc 0 1)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hT : ContDiffOn ℝ 1 T (Icc (0 : ℝ) 1) :=
    (hL.1 j).derivWithin (uniqueDiffOn_Icc zero_lt_one)
      (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))
  have hTc := hT.continuousOn
  have hT0 : ∀ s ∈ Icc (0 : ℝ) 1, T s ≠ 0 := hL.2.1 j
  obtain ⟨w₀, hw₀, hi₀⟩ := exists_horizontal (hT0 0 h0)
  obtain ⟨w₁, hw₁, hi₁⟩ := exists_horizontal (hT0 1 h1)
  -- a vector off all lines of the velocity and off the two planes at the ends
  have hlines : Dense ((fun x : ℝ × ℝ => x.1 • T x.2) '' (univ ×ˢ Icc (0 : ℝ) 1))ᶜ := by
    refine ContDiffOn.dense_compl_image_of_dimH_lt_finrank (s := univ ×ˢ Icc (0 : ℝ) 1)
      (contDiff_fst.contDiffOn.smul (hT.comp contDiff_snd.contDiffOn fun x hx => hx.2))
      (convex_univ.prod (convex_Icc _ _)) subset_rfl ?_
    refine (dimH_mono (subset_univ _)).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank]
    norm_num [Complex.finrank_real_complex]
  have hplane : ∀ w t : ℂ × ℝ, IsOpen ((Submodule.span ℝ {w, t} : Set (ℂ × ℝ)))ᶜ ∧
      Dense ((Submodule.span ℝ {w, t} : Set (ℂ × ℝ)))ᶜ := fun w t => by
    refine ⟨(Submodule.closed_of_finiteDimensional _).isOpen_compl,
      dense_compl_of_dimH_lt_finrank ?_⟩
    have hsub : ((Submodule.span ℝ {w, t} : Submodule ℝ (ℂ × ℝ)) : Set (ℂ × ℝ)) ⊆
        range fun x : ℝ × ℝ => x.1 • w + x.2 • t := fun v hv => by
      obtain ⟨a, c, e⟩ := Submodule.mem_span_pair.1 hv
      exact ⟨(a, c), e⟩
    refine (dimH_mono hsub).trans_lt ?_
    refine ((ContDiff.dimH_range_le (by fun_prop)).trans_lt ?_)
    norm_num [Complex.finrank_real_complex]
  obtain ⟨v, ⟨hv₀, hv₁⟩, hv⟩ := hlines.inter_open_nonempty _
    ((hplane w₀ (T 0)).1.inter (hplane w₁ (T 1)).1)
    (((hplane w₀ (T 0)).2.inter_of_isOpen_left (hplane w₁ (T 1)).2 (hplane w₀ (T 0)).1).nonempty)
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![v, T s] := fun s hs =>
    linearIndependent_pair_of_forall_ne (hT0 s hs) fun c e =>
      hv ⟨(c, s), ⟨mem_univ _, hs⟩, e.symm⟩
  -- near an end the interpolated vectors stay independent
  have hend : ∀ (s₀ : ℝ) (w : ℂ × ℝ), s₀ ∈ Icc (0 : ℝ) 1 → LinearIndependent ℝ ![w, T s₀] →
      v ∉ Submodule.span ℝ {w, T s₀} → ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - s₀| < δ →
        ∀ a ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![a • w + (1 - a) • v, T s] := by
    intro s₀ w hs₀ hw hvw
    have key : ∀ᶠ s in 𝓝 s₀, ∀ a ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![a • w + (1 - a) • v, T (projIcc 0 1 zero_le_one s)] := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
      have hbase : LinearIndependent ℝ ![a • w + (1 - a) • v, T s₀] := by
        refine linearIndependent_pair_of_forall_ne (hT0 s₀ hs₀) fun c e => ?_
        rcases eq_or_ne a 1 with rfl | ha1
        · have e' : w = c • T s₀ := by simpa using e
          exact absurd (LinearIndependent.pair_iff.1 hw 1 (-c) (by simp [e'])).1 one_ne_zero
        · refine hvw (Submodule.mem_span_pair.2 ⟨-(a / (1 - a)), c / (1 - a), ?_⟩)
          have hne : 1 - a ≠ 0 := sub_ne_zero.2 ha1.symm
          refine smul_right_injective _ hne ?_
          simp only [smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ hne, ← e]
          module
      have hcont : Continuous fun x : ℝ × ℝ =>
          ((x.2 • w + (1 - x.2) • v, T (projIcc 0 1 zero_le_one x.1)) : (ℂ × ℝ) × (ℂ × ℝ)) :=
        (by fun_prop : Continuous fun x : ℝ × ℝ => x.2 • w + (1 - x.2) • v).prodMk
          (hTc.comp_continuous
            (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
            fun x => Subtype.coe_prop _)
      refine hcont.continuousAt.eventually (isOpen_setOf_linearIndependent_pair.mem_nhds ?_)
      simpa [projIcc_of_mem _ hs₀] using hbase
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 key
    refine ⟨δ, hδ, fun s hs hd => ?_⟩
    have := hsub (y := s) (by rwa [Real.dist_eq])
    simpa [projIcc_of_mem _ hs] using this
  obtain ⟨δ₀, hδ₀, hd₀⟩ := hend 0 w₀ h0 hi₀ hv₀
  obtain ⟨δ₁, hδ₁, hd₁⟩ := hend 1 w₁ h1 hi₁ hv₁
  set δ := min (1 / 5) (min (δ₀ / 3) (δ₁ / 3))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ5 : δ ≤ 1 / 5 := min_le_left _ _
  have hδ0 : δ ≤ δ₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ δ₁ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  let lam₀ : ℝ → ℝ := fun s => max 0 (min 1 (2 - s / δ))
  let lam₁ : ℝ → ℝ := fun s => max 0 (min 1 (2 - (1 - s) / δ))
  refine ⟨fun s => lam₀ s • w₀ + lam₁ s • w₁ + (1 - lam₀ s - lam₁ s) • v, by fun_prop,
    fun s hs => ?_, δ, hδ, fun s hs => ?_⟩
  · have mem : ∀ x : ℝ, max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    by_cases hs0 : s < 2 * δ
    · have e : lam₁ s = 0 := max_eq_left ((min_le_right _ _).trans (by
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith))
      simpa [e] using hd₀ s hs (by rw [abs_lt]; constructor <;> linarith [hs.1]) _ (mem (2 - s / δ))
    · have e : lam₀ s = 0 := max_eq_left ((min_le_right _ _).trans (by
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith))
      by_cases hs1 : 1 - 2 * δ < s
      · simpa [e] using hd₁ s hs (by rw [abs_lt]; constructor <;> linarith [hs.2]) _
          (mem (2 - (1 - s) / δ))
      · have e' : lam₁ s = 0 := max_eq_left ((min_le_right _ _).trans (by
          rw [sub_nonpos, le_div_iff₀ hδ]; linarith))
        simpa [e, e'] using hline s hs
  · rcases hs with hs | hs
    · have e : lam₀ s = 1 := by
        have : (1 : ℝ) ≤ 2 - s / δ := by linarith [(div_le_one hδ).2 hs]
        simp [lam₀, min_eq_left this]
      have e' : lam₁ s = 0 := max_eq_left ((min_le_right _ _).trans (by
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith))
      simp [e, e', hw₀]
    · have e : lam₁ s = 1 := by
        have : (1 : ℝ) ≤ 2 - (1 - s) / δ := by
          linarith [(div_le_one hδ).2 (show 1 - s ≤ δ by linarith)]
        simp [lam₁, min_eq_left this]
      have e' : lam₀ s = 0 := max_eq_left ((min_le_right _ _).trans (by
        rw [sub_nonpos, le_div_iff₀ hδ]; linarith))
      simp [e, e', hw₁]

/-- **A strand moved a little along a field nowhere parallel to it misses the link.** -/
theorem exists_push (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) (j : Fin n) :
    ∃ N : ℝ → ℂ × ℝ, Continuous N ∧ ((N 0).2 = 0 ∧ (N 0).1 ≠ 0) ∧ ((N 1).2 = 0 ∧ (N 1).1 ≠ 0) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (0 : ℝ) 1, L j s + r • N s ∈ complement L := by
  obtain ⟨N, hN, hind, δ, hδ, hhor⟩ := exists_pushField hL j
  set T : ℝ → ℂ × ℝ := derivWithin (L j) (Icc 0 1)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, N s ≠ 0 := fun s hs => (hind s hs).ne_zero 0
  have hz : ∀ {s}, (N s).2 = 0 → s ∈ Icc (0 : ℝ) 1 → (N s).1 ≠ 0 := fun hs hmem e =>
    hne _ hmem (Prod.ext e hs)
  refine ⟨N, hN, ⟨hhor 0 (Or.inl hδ.le), hz (hhor 0 (Or.inl hδ.le)) (left_mem_Icc.2 zero_le_one)⟩,
    ⟨hhor 1 (Or.inr (by linarith)), hz (hhor 1 (Or.inr (by linarith)))
      (right_mem_Icc.2 zero_le_one)⟩, ?_⟩
  have hcont : ∀ i, ContinuousOn (L i) (Icc 0 1) := fun i => (hL.1 i).continuousOn
  have hT : ContinuousOn T (Icc 0 1) :=
    ((hL.1 j).derivWithin (m := 1) (uniqueDiffOn_Icc zero_lt_one)
      (WithTop.coe_le_coe.mpr (le_top : (1 + 1 : ℕ∞) ≤ ⊤))).continuousOn
  -- nearby points of the strand itself
  obtain ⟨η, hη, hthick⟩ := (isCompact_Icc.image_of_continuousOn
    (hN.continuousOn.prodMk hT)).exists_thickening_subset_open isOpen_setOf_linearIndependent_pair
      (image_subset_iff.2 fun s hs => hind s hs)
  obtain ⟨ν, hν, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hT) (η / 2) (by positivity)
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < ν → ∀ r : ℝ, r ≠ 0 →
      L j s + r • N s ≠ L j s' := by
    intro s hs s' hs' hd r hr e
    rcases eq_or_ne s' s with rfl | hss
    · exact hne _ hs' ((smul_eq_zero.1 (add_eq_left.1 e)).resolve_left hr)
    set J := Icc (0 : ℝ) 1 ∩ Ioo (s - ν) (s + ν)
    have hder : ∀ u ∈ J, HasDerivWithinAt (fun u => L j u - u • T s) (T u - T s) J u :=
      fun u hu => by
      have h1 : HasDerivWithinAt (L j) (T u) (Icc 0 1) u :=
        ((hL.1 j).differentiableOn (by norm_num) u hu.1).hasDerivWithinAt
      simpa using (h1.mono inter_subset_left).fun_sub
        ((hasDerivWithinAt_id u J).smul_const (T s))
    have hbound : ∀ u ∈ J, ‖T u - T s‖ ≤ η / 2 := fun u hu => by
      rw [← dist_eq_norm]
      refine (huc u hu.1 s hs ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.2.1, hu.2.2]
    rw [abs_lt] at hd
    have hmvt := ((convex_Icc (0 : ℝ) 1).inter (convex_Ioo (s - ν) (s + ν)))
      |>.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
        ⟨hs, by linarith, by linarith⟩ ⟨hs', by linarith, by linarith⟩
    have hd0 : (s' - s : ℝ) ≠ 0 := sub_ne_zero.2 hss
    have hslope : dist ((r / (s' - s)) • N s) (T s) < η := by
      have e2 : L j s' - s' • T s - (L j s - s • T s) =
          (s' - s) • ((r / (s' - s)) • N s - T s) := by
        rw [← e, smul_sub, smul_smul, mul_div_cancel₀ _ hd0, sub_smul]
        abel
      rw [e2, norm_smul] at hmvt
      rw [dist_eq_norm]
      have : 0 < ‖s' - s‖ := norm_pos_iff.2 hd0
      nlinarith
    have := hthick (mem_thickening_iff.2 ⟨(N s, T s), mem_image_of_mem _ hs,
      show dist (N s, (r / (s' - s)) • N s) (N s, T s) < η by
        simpa [Prod.dist_eq, hη] using hslope⟩)
    simpa using (LinearIndependent.pair_iff.1 this (r / (s' - s)) (-1) (by simp)).2
  -- the other points of the link
  let L' : Fin n → ℝ → ℂ × ℝ := fun i u => L i (projIcc 0 1 zero_le_one u)
  have hL'c : ∀ i, Continuous (L' i) := fun i => (hcont i).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u => Subtype.coe_prop _
  have hL' : ∀ i {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → L' i u = L i u := fun i u hu => by
    simp [L', projIcc_of_mem _ hu]
  have hfar : ∀ i, ∀ᶠ r : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (i = j → ν ≤ |s' - s|) → L j s + r • N s ≠ L i s' := by
    intro i
    set S : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      {x | i = j → ν ≤ |x.2 - x.1|}
    have hS : IsCompact S := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases h : i = j
      · simpa [h] using isClosed_le continuous_const
          (by fun_prop : Continuous fun x : ℝ × ℝ => |x.2 - x.1|)
      · simp [h]
    have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ S, L' j x.1 + r • N x.1 ≠ L' i x.2 := by
      refine hS.eventually_forall_of_forall_eventually fun x hx => ?_
      have hc : Continuous fun y : ℝ × ℝ × ℝ => L' j y.2.1 + y.1 • N y.2.1 - L' i y.2.2 :=
        (((hL'c j).comp (continuous_fst.comp continuous_snd)).add
          (continuous_fst.smul (hN.comp (continuous_fst.comp continuous_snd)))).sub
            ((hL'c i).comp (continuous_snd.comp continuous_snd))
      refine (hc.continuousAt.eventually_ne ?_).mono fun y hy => sub_ne_zero.1 hy
      rw [zero_smul, add_zero, sub_ne_zero, hL' j hx.1.1, hL' i hx.1.2]
      intro e
      obtain ⟨rfl, e'⟩ := hL.2.2.2.2 j i _ hx.1.1 _ hx.1.2 e
      have := hx.2 rfl
      simp [e'] at this
      linarith
    exact key.mono fun r hr s hs s' hs' h => by
      simpa [hL' j hs, hL' i hs'] using hr (s, s') ⟨⟨hs, hs'⟩, h⟩
  -- the moved strand stays in the cylinder
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ‖(L j s).1‖ < 1 ∧
      (s ∈ Ioo (0 : ℝ) 1 → (L j s).2 ∈ Ioo (0 : ℝ) 1) :=
    fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact ⟨by rw [(hL.2.2.1 j).1]; exact hp j, fun h => absurd h.1 (lt_irrefl _)⟩
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exact ⟨by rw [(hL.2.2.1 j).2]; exact hp j, fun h => absurd h.2 (lt_irrefl _)⟩
      have := hL.2.2.2.1 j s ⟨h0, h1⟩
      exact ⟨mem_ball_zero_iff.1 this.1, fun _ => this.2⟩
  have hcyl : ∀ᶠ r : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1, L' j s + r • N s ∈ cylinder := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun y : ℝ × ℝ => L' j y.2 + y.1 • N y.2 :=
      ((hL'c j).comp continuous_snd).add (continuous_fst.smul (hN.comp continuous_snd))
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 ((0 : ℝ), s), ‖(L' j y.2 + y.1 • N y.2).1‖ < 1 :=
      (continuous_norm.comp (continuous_fst.comp hc)).continuousAt.eventually_lt_const
        (by simpa [hL' j hs] using (hin s hs).1)
    have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 ((0 : ℝ), s),
        (L' j y.2 + y.1 • N y.2).2 ∈ Icc (0 : ℝ) 1 := by
      by_cases hs' : s < δ ∨ 1 - δ < s
      · have : ∀ᶠ y : ℝ × ℝ in 𝓝 ((0 : ℝ), s), y.2 < δ ∨ 1 - δ < y.2 :=
          (continuous_snd.tendsto ((0 : ℝ), s)).eventually
            ((((isOpen_gt' δ).union (isOpen_lt' (1 - δ))).mem_nhds (x := s) hs'))
        refine this.mono fun y hy => ?_
        rw [Prod.snd_add, Prod.smul_snd, hhor y.2 (hy.imp le_of_lt le_of_lt), smul_zero, add_zero]
        obtain ⟨u, hu⟩ : ∃ u : I, L' j y.2 = L j u := ⟨_, rfl⟩
        rw [hu]
        rcases eq_or_ne u 0 with rfl | h0
        · simp [(hL.2.2.1 j).1]
        rcases eq_or_ne u 1 with rfl | h1'
        · simp [(hL.2.2.1 j).2]
        exact Ioo_subset_Icc_self ((hin u u.2).2 ⟨unitInterval.pos_iff_ne_zero.2 h0,
          unitInterval.lt_one_iff_ne_one.2 h1'⟩)
      · rw [not_or, not_lt, not_lt] at hs'
        refine ((continuous_snd.comp hc).continuousAt.eventually_mem
          (Icc_mem_nhds ?_ ?_) : _) <;>
          simp [hL' j hs] <;> linarith [((hin s hs).2 ⟨by linarith, by linarith⟩).1,
            ((hin s hs).2 ⟨by linarith, by linarith⟩).2]
    exact (h1.and h2).mono fun y hy => ⟨mem_closedBall_zero_iff.2 hy.1.le, hy.2⟩
  filter_upwards [(eventually_all.2 hfar).filter_mono nhdsWithin_le_nhds,
    hcyl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr h1 hr0 s hs
  refine ⟨hL' j hs ▸ h1 s hs, fun hmem => ?_⟩
  obtain ⟨i, s', hs', e⟩ := mem_iUnion.1 hmem
  by_cases h : i = j ∧ |s' - s| < ν
  · exact hnear s hs s' hs' h.2 r (ne_of_gt hr0) (h.1 ▸ e.symm)
  · exact hr i s hs s' hs' (fun hij => not_lt.1 fun hd => h ⟨hij, hd⟩) e.symm

end LinkHomotopy

end
