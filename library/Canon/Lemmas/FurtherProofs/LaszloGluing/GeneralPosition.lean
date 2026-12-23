/-
Vectors in general position for countably many holomorphic families of matrices.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# General position

A holomorphic bundle of rank `N` over a curve with finitely many sections that span it has `N - 1`
sections that are linearly independent at every point: combinations in general position.

## Main results

* `LaszloRoute.exists_linearIndependent_columns`: combinations in general position.
-/

noncomputable section

open Set Filter Topology Module
open scoped ContDiff

namespace LaszloRoute

section Kernel

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {L : ℂ → V →L[ℂ] W} {U : Set ℂ}
  {z₀ : ℂ}

/-- The vectors that are congruent modulo `S` to a vector in a kernel of `L z`, for `z` near a
point where `L z` is onto, form a set of small dimension. -/
theorem exists_dimH_ker_le (hU : IsOpen U) (hL : ContDiffOn ℂ 1 L U) (hz₀ : z₀ ∈ U)
    (hs : Function.Surjective (L z₀)) (S : Submodule ℂ V) :
    ∃ O ∈ 𝓝 z₀, dimH {x | ∃ z ∈ O, ∃ s ∈ S, L z (x - s) = 0} ≤
      (2 * (1 + (finrank ℂ (LinearMap.ker (L z₀).toLinearMap) + finrank ℂ S)) : ℕ) := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨R, hR⟩ := (L z₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  set K := LinearMap.ker (L z₀).toLinearMap with hK
  have hRz : ∀ w, L z₀ (R w) = w := fun w => congrArg (fun f : W →L[ℂ] W => f w) hR
  let H : ℂ → W →L[ℂ] W := fun z => L z ∘L R
  have hH : ContinuousAt H z₀ :=
    (hL.contDiffAt (hU.mem_nhds hz₀)).continuousAt.clm_comp continuousAt_const
  have hunit : ∀ᶠ z in 𝓝 z₀, IsUnit (H z) := by
    refine hH.eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (L z₀ ∘L R)
    rw [hR]
    exact isUnit_one
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hunit (hU.mem_nhds hz₀))
  let f : ℂ × K × S → V := fun p =>
    p.2.1 - R (Ring.inverse (H p.1) (L p.1 p.2.1)) + p.2.2
  have hf : ContDiffOn ℝ 1 f (Metric.ball z₀ ε ×ˢ univ) := fun p hp => by
    have h1 : ContDiffAt ℂ 1 L p.1 :=
      hL.contDiffAt (hU.mem_nhds (hball hp.1).2)
    have h2 : ContDiffAt ℂ 1 (fun p : ℂ × K × S => L p.1) p := h1.comp p contDiffAt_fst
    have h3 : ContDiffAt ℂ 1 (fun p : ℂ × K × S => H p.1) p := h2.clm_comp contDiffAt_const
    obtain ⟨u, hu⟩ := (hball hp.1).1
    have h4 : ContDiffAt ℂ 1 (fun p : ℂ × K × S => Ring.inverse (H p.1)) p := by
      refine ContDiffAt.comp p (g := Ring.inverse) ?_ h3
      rw [← hu]
      exact contDiffAt_ringInverse ℂ u
    have h5 : ContDiffAt ℂ 1 (fun p : ℂ × K × S => (p.2.1 : V)) p :=
      K.subtypeL.contDiff.contDiffAt.comp p contDiffAt_snd.fst
    have h6 : ContDiffAt ℂ 1 (fun p : ℂ × K × S => (p.2.2 : V)) p :=
      S.subtypeL.contDiff.contDiffAt.comp p contDiffAt_snd.snd
    exact (((h5.sub (contDiffAt_const.clm_apply (h4.clm_apply (h2.clm_apply h5)))).add
      h6).restrict_scalars ℝ).contDiffWithinAt
  refine ⟨Metric.ball z₀ ε, Metric.ball_mem_nhds z₀ hε, ?_⟩
  have hsub : {x | ∃ z ∈ Metric.ball z₀ ε, ∃ s ∈ S, L z (x - s) = 0} ⊆
      f '' (Metric.ball z₀ ε ×ˢ univ) := by
    rintro x ⟨z, hz, s, hs, hx⟩
    obtain ⟨u, hu⟩ := (hball hz).1
    have hmem : x - s - R (L z₀ (x - s)) ∈ K := by
      simp only [hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hRz, sub_self]
    refine ⟨(z, ⟨_, hmem⟩, ⟨s, hs⟩), ⟨hz, mem_univ _⟩, ?_⟩
    have h1 : L z (x - s - R (L z₀ (x - s))) = -H z (L z₀ (x - s)) := by
      rw [map_sub, hx, zero_sub]
      rfl
    have h2 : Ring.inverse (H z) (H z (L z₀ (x - s))) = L z₀ (x - s) := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hball hz).1]
      rfl
    simp only [f, h1, map_neg, h2]
    abel
  have := FiniteDimensional.trans ℝ ℂ (ℂ × K × S)
  refine (dimH_mono hsub).trans ((hf.dimH_image_le ((convex_ball z₀ ε).prod convex_univ)
    Subset.rfl).trans ((dimH_mono (subset_univ _)).trans ?_))
  rw [Real.dimH_univ_eq_finrank, finrank_real_of_complex, finrank_prod, finrank_prod, finrank_self]

end Kernel

/-- **General position.**  For countably many holomorphic families of matrices of full rank `N`
there are `N - 1` vectors whose images are linearly independent everywhere. -/
theorem exists_linearIndependent_columns {κ : Type*} [Countable κ] {M N : ℕ} (U : κ → Set ℂ)
    (hU : ∀ k, IsOpen (U k)) (G : κ → ℂ → Matrix (Fin N) (Fin M) ℂ)
    (hG : ∀ k i j, DifferentiableOn ℂ (fun z => G k z i j) (U k))
    (hs : ∀ k, ∀ z ∈ U k, Function.Surjective (G k z).mulVec) :
    ∃ t : Fin (N - 1) → Fin M → ℂ, ∀ k, ∀ z ∈ U k,
      LinearIndependent ℂ fun i => (G k z).mulVec (t i) := by
  suffices h : ∀ j ≤ N - 1, ∃ t : Fin j → Fin M → ℂ, ∀ k, ∀ z ∈ U k,
      LinearIndependent ℂ fun i => (G k z).mulVec (t i) from h _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨Fin.elim0, fun k z _ => linearIndependent_empty_type⟩
  | succ j ih =>
    intro hj
    by_cases hne : ∃ k, (U k).Nonempty
    swap
    · exact ⟨0, fun k z hz => (hne ⟨k, z, hz⟩).elim⟩
    have hM : 0 < M := by
      obtain ⟨k, z, hz⟩ := hne
      have h1 := LinearMap.finrank_le_finrank_of_surjective (f := (G k z).mulVecLin) (hs k z hz)
      rw [finrank_fin_fun, finrank_fin_fun] at h1
      omega
    obtain ⟨t, ht⟩ := ih (Nat.le_of_succ_le hj)
    set S := Submodule.span ℂ (range t) with hS
    let L : κ → ℂ → (Fin M → ℂ) →L[ℂ] Fin N → ℂ := fun k z =>
      LinearMap.toContinuousLinearMap (G k z).mulVecLin
    have hL : ∀ k, ContDiffOn ℂ 1 (L k) (U k) := fun k => contDiffOn_clm_apply.2 fun x =>
      contDiffOn_pi.2 fun i => by
        change ContDiffOn ℂ 1 (fun z => ∑ l, G k z i l * x l) (U k)
        exact ContDiffOn.sum fun l _ => ((hG k i l).contDiffOn (hU k)).mul contDiffOn_const
    have hsurj : ∀ k, ∀ z ∈ U k, Function.Surjective (L k z) := hs
    choose! O hO hdim using fun k z (hz : z ∈ U k) =>
      exists_dimH_ker_le (hU k) (hL k) hz (hsurj k z hz) S
    choose T hTU hT hcov using fun k => TopologicalSpace.countable_cover_nhdsWithin
      (s := U k) (f := O k) fun z hz => mem_nhdsWithin_of_mem_nhds (hO k z hz)
    have hSj : finrank ℂ S ≤ j := (finrank_range_le_card t).trans_eq (Fintype.card_fin j)
    have hbad : dimH (⋃ k, ⋃ y ∈ T k, {x | ∃ z ∈ O k y, ∃ s ∈ S, L k z (x - s) = 0}) <
        finrank ℝ (Fin M → ℂ) := by
      refine lt_of_le_of_lt (b := ((2 * (M - 1) : ℕ) : ENNReal)) ?_ ?_
      · rw [dimH_iUnion]
        refine iSup_le fun k => ?_
        rw [dimH_bUnion (hT k)]
        refine iSup₂_le fun y hy => (hdim k y (hTU k hy)).trans (Nat.cast_le.2 ?_)
        have h1 := LinearMap.finrank_range_add_finrank_ker (L k y).toLinearMap
        rw [LinearMap.range_eq_top.2 (hsurj k y (hTU k hy)), finrank_top, finrank_fin_fun,
          finrank_fin_fun] at h1
        omega
      · rw [finrank_real_of_complex, finrank_fin_fun]
        exact Nat.cast_lt.2 (mul_lt_mul_of_pos_left (Nat.sub_lt hM zero_lt_one) zero_lt_two)
    obtain ⟨x, hx⟩ := (dense_compl_of_dimH_lt_finrank hbad).nonempty
    refine ⟨Fin.cons x t, fun k z hz => ?_⟩
    have h1 : (fun i => (G k z).mulVec ((Fin.cons x t : Fin (j + 1) → Fin M → ℂ) i)) =
        Fin.cons ((G k z).mulVec x) fun i => (G k z).mulVec (t i) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [h1, linearIndependent_finCons]
    refine ⟨ht k z hz, fun hmem => hx ?_⟩
    have h2 : range (fun i => (G k z).mulVec (t i)) = (G k z).mulVecLin '' range t := by
      rw [← range_comp]
      rfl
    rw [h2, Submodule.span_image] at hmem
    obtain ⟨s, hs, hsx⟩ := hmem
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov k hz)
    refine mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨y, hy, z, hzy, s, hs, ?_⟩⟩
    change (G k z).mulVecLin (x - s) = 0
    rw [map_sub, hsx, Matrix.mulVecLin_apply, sub_self]

end LaszloRoute

end
