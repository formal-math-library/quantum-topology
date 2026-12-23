/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.FamilyRep
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Topology.Separation.Lemmas

/-!
# Monodromy of twistings along loops fixed by a torus

The monodromy along a closed loop is unique.  A group that fixes a space pointwise and acts on a
Hilbert space by a family of unitary representations, one over each point, gives a twisting of
the space; when the representations of a torus lift along a loop to representations of `ℝ^ι`
that are trivial on `ℤ^ι` and change by a character in going round, that character is the
monodromy, whatever the frames and splittings along the loop.

## Main results

* `KTheory.CompactOperatorBundle.HasLoopMonodromy.unique`: the monodromy is unique.
* `KTheory.eq_of_continuous_characters`: a continuous family of torus characters is constant.
* `KTheory.hasLoopMonodromy_trivialTwisting`: the trivial twisting has monodromy zero.
* `KTheory.FamilyRep.hasLoopMonodromy_twisting`: the monodromy of the twisting of a family.
-/

noncomputable section

open Topology

namespace KTheory

/-- A slope whose character of `ℝ` is trivial is zero. -/
theorem eq_zero_of_forall_circleExp_eq_one (d : ℝ)
    (h : ∀ t : ℝ, Circle.exp (2 * Real.pi * (d * t)) = 1) : d = 0 := by
  by_contra hd
  have h1 := congrArg (Subtype.val : Circle → ℂ) (h (1 / (2 * d)))
  rw [Circle.coe_exp] at h1
  rw [show 2 * Real.pi * (d * (1 / (2 * d))) = Real.pi by field_simp, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- A unitary operator of a space that is not zero is not zero. -/
theorem coe_unitary_ne_zero {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] (u : unitary (K →L[ℂ] K)) : (u : K →L[ℂ] K) ≠ 0 := fun h => by
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  have h1 := Unitary.norm_map u v
  rw [h, zero_apply, norm_zero] at h1
  exact hv (norm_eq_zero.1 h1.symm)

/-- The monodromy along a closed loop is unique. -/
theorem CompactOperatorBundle.HasLoopMonodromy.unique {G X K P ι : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] [Fintype ι] {τ : CompactOperatorBundle G X K P}
    {a : (ι → ℝ) → G} {γ : ℝ → X} {ℓ ℓ' : ι → ℝ} (h : τ.HasLoopMonodromy a γ ℓ)
    (h' : τ.HasLoopMonodromy a γ ℓ') : ℓ = ℓ' := by
  classical
  obtain ⟨hγ, ⟨S⟩, hS⟩ := h
  obtain ⟨w, hw⟩ := τ.exists_act_eq (S.frame 0) (S.frame 1)
    (by rw [S.proj_frame 0 (by simp), S.proj_frame 1 (by simp), hγ])
  funext i
  refine sub_eq_zero.1 (eq_zero_of_forall_circleExp_eq_one _ fun t => ?_)
  have he := (hS S w hw.symm (Pi.single i t)).symm.trans (h'.2.2 S w hw.symm (Pi.single i t))
  have hne : (S.rep 0 (Pi.single i t) : K →L[ℂ] K) * (w : K →L[ℂ] K) ≠ 0 :=
    coe_unitary_ne_zero (S.rep 0 (Pi.single i t) * w)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, or_iff_left hne, sub_eq_zero] at he
  simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at he
  have he' : Circle.exp (2 * Real.pi * (ℓ i * t)) = Circle.exp (2 * Real.pi * (ℓ' i * t)) :=
    Subtype.ext he
  rw [sub_mul, mul_sub, Circle.exp_sub, he', div_self']

/-- A continuous family of characters of a torus over an interval is constant. -/
theorem eq_of_continuous_characters {ι : Type*} [Fintype ι] (c : ℝ → (ι → ℝ) → ℂ)
    (hadd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y y', c s (y + y') = c s y * c s y')
    (hint : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m : ι → ℤ, c s (fun i => (m i : ℝ)) = 1)
    (hcont : ContinuousOn (fun q : ℝ × (ι → ℝ) => c q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ)) :
    c 1 = c 0 := by
  classical
  have hzero : ∀ s ∈ Set.Icc (0 : ℝ) 1, c s 0 = 1 := fun s hs => by
    simpa [Pi.zero_def] using hint s hs 0
  have hpow : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (m : ℕ) y, c s (m • y) = c s y ^ m := by
    intro s hs m y
    induction m with
    | zero => rw [zero_smul, pow_zero, hzero s hs]
    | succ m ih => rw [succ_nsmul, hadd s hs, ih, pow_succ]
  have hrat : ∀ i (q : ℚ), c 1 (Pi.single i (q : ℝ)) = c 0 (Pi.single i (q : ℝ)) := by
    intro i q
    have hroot : ∀ s ∈ Set.Icc (0 : ℝ) 1, c s (Pi.single i (q : ℝ)) ^ q.den = 1 := by
      intro s hs
      rw [← hpow s hs, ← hint s hs (Pi.single i q.num)]
      congr 1
      funext l
      rcases eq_or_ne l i with rfl | hl
      · simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
        rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast q.den_nz)]
      · simp [Pi.single_eq_of_ne hl]
    have hpre : IsPreconnected
        ((fun s => c s (Pi.single i (q : ℝ))) '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _
        (hcont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, Set.mem_univ _⟩)
    have hfin : ((fun s => c s (Pi.single i (q : ℝ))) '' Set.Icc (0 : ℝ) 1).Finite := by
      refine (Polynomial.nthRootsFinset q.den (1 : ℂ)).finite_toSet.subset ?_
      rintro _ ⟨s, hs, rfl⟩
      exact (Polynomial.mem_nthRootsFinset q.den_pos _).2 (hroot s hs)
    exact hfin.countable.isTotallyDisconnected _ subset_rfl hpre ⟨1, by simp, rfl⟩
      ⟨0, by simp, rfl⟩
  have hline : ∀ i (t : ℝ), c 1 (Pi.single i t) = c 0 (Pi.single i t) := by
    intro i
    have hl : ∀ s ∈ Set.Icc (0 : ℝ) 1, Continuous fun t : ℝ => c s (Pi.single i t) := fun s hs =>
      hcont.comp_continuous (continuous_const.prodMk (continuous_single i))
        fun _ => ⟨hs, Set.mem_univ _⟩
    exact congrFun (Continuous.ext_on Rat.denseRange_cast (hl 1 (by simp)) (hl 0 (by simp))
      (by rintro _ ⟨q, rfl⟩; exact hrat i q))
  funext y
  rw [← Finset.univ_sum_single y]
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => rw [Finset.sum_empty, hzero 1 (by simp), hzero 0 (by simp)]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hadd 1 (by simp), hadd 0 (by simp), hline, ih]

namespace FamilyRep

variable {G X H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] (s : FamilyRep G X H)

variable {ι : Type*} [Fintype ι]

/-- **The monodromy of the twisting of a family.**  If along a closed loop the representations of
the torus lift, up to scalars, to representations of `ℝ^ι` trivial on `ℤ^ι` that change by the
character of `ℓ` in going round, then `ℓ` is the monodromy. -/
theorem hasLoopMonodromy_twisting (a : (ι → ℝ) → G) (γ : ℝ → X) (hγ : Continuous γ)
    (hloop : γ 1 = γ 0)
    (R : ℝ → (ι → ℝ) → unitary (H →L[ℂ] H))
    (hR : ∀ v : H, ContinuousOn (fun q : ℝ × (ι → ℝ) => (R q.1 q.2 : H →L[ℂ] H) v)
      (Set.Icc 0 1 ×ˢ Set.univ))
    (hadd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y y', R t (y + y') = R t y * R t y')
    (hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m : ι → ℤ, R t (fun i => (m i : ℝ)) = 1)
    (hop : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∃ z : ℂ,
      (s.op (γ t) (a y) : H →L[ℂ] H) = z • (R t y : H →L[ℂ] H))
    (ℓ : ι → ℝ) (hturn : ∀ y, (R 1 y : H →L[ℂ] H) =
      (Circle.exp (2 * Real.pi * ∑ i, ℓ i * y i) : ℂ) • (R 0 y : H →L[ℂ] H)) :
    s.twisting.HasLoopMonodromy a γ ℓ := by
  classical
  refine ⟨hloop, ⟨{
    frame := fun t => (γ t, Frame.one)
    continuous_frame := (hγ.prodMk continuous_const).continuousOn
    proj_frame := fun _ _ => rfl
    rep := R
    continuous_rep := hR
    rep_add := hadd
    rep_int := hint
    smul_frame := fun t ht y => by
      obtain ⟨z, hz⟩ := hop t ht y
      exact congrArg (Prod.mk (γ t)) (Subtype.ext (funext fun T =>
        star_mul_mul_eq_of_eq_smul hz T)) }⟩, fun S w hw y₀ => ?_⟩
  let Y := Set.Icc (0 : ℝ) 1 × (ι → ℝ)
  let ψ : ℝ → Frame H := fun t => (S.frame t).2
  have hu : ∀ t, ∃ u : unitary (H →L[ℂ] H), Frame.one.act u = ψ t := fun t =>
    Frame.exists_act_eq _ _
  choose u hu using hu
  have hψ : ∀ t T, (ψ t).1 T = star (u t : H →L[ℂ] H) * T * (u t : H →L[ℂ] H) := fun t T => by
    rw [← hu t, Frame.act_apply, Frame.one_apply]
  have hlam : ∀ q : Y, ∃ z : ℂ, (u q.1.1 : H →L[ℂ] H) * (S.rep q.1.1 q.2 : H →L[ℂ] H) =
      z • ((R q.1.1 q.2 : H →L[ℂ] H) * (u q.1.1 : H →L[ℂ] H)) := by
    intro q
    have h1 : (ψ q.1.1).conj (s.op (γ q.1.1) (a q.2)) = (ψ q.1.1).act (S.rep q.1.1 q.2) := by
      rw [← S.proj_frame q.1.1 q.1.2]
      exact congrArg Prod.snd (S.smul_frame q.1.1 q.1.2 q.2)
    have h2 : Frame.one.act (s.op (γ q.1.1) (a q.2) * u q.1.1) =
        Frame.one.act (u q.1.1 * S.rep q.1.1 q.2) := by
      rw [← hu] at h1
      refine Subtype.ext (funext fun T => ?_)
      have h3 := congrArg (fun φ : Frame H => φ.1 T) h1
      simp only [Frame.conj_apply, Frame.act_apply, Frame.one_apply, Submonoid.coe_mul, star_mul,
        mul_assoc] at h3 ⊢
      exact h3
    obtain ⟨c, hc⟩ := (Frame.act_eq_self_iff Frame.one
      (u q.1.1 * S.rep q.1.1 q.2 * star (s.op (γ q.1.1) (a q.2) * u q.1.1))).1 (by
        rw [← Frame.act_mul, ← h2, Frame.act_mul, Unitary.mul_star_self, Frame.act_one])
    obtain ⟨z, hz⟩ := hop q.1.1 q.1.2 q.2
    refine ⟨c * z, ?_⟩
    have h4 := congrArg (fun A : H →L[ℂ] H =>
      A * ((s.op (γ q.1.1) (a q.2) * u q.1.1 : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) hc
    simp only [Submonoid.coe_mul, Unitary.coe_star, mul_assoc] at h4
    rw [← mul_assoc] at h4
    have h5 := Unitary.star_mul_self_of_mem (s.op (γ q.1.1) (a q.2) * u q.1.1).2
    simp only [Submonoid.coe_mul] at h5
    rw [h5, mul_one, smul_mul_assoc, one_mul, hz, smul_mul_assoc, smul_smul] at h4
    exact h4
  choose lam hlam using hlam
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let P : H →L[ℂ] H := (innerSL ℂ v).smulRight v
  have hP : IsCompactOperator P :=
    (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
      ((1 : ℂ →L[ℂ] ℂ).smulRight v)
  have hP0 : P ≠ 0 := fun h => by
    have h1 : P v = 0 := by rw [h, zero_apply]
    exact hv ((smul_eq_zero.1 h1).elim (fun h' => inner_self_eq_zero.1 h') id)
  have hψc : Continuous fun q : Y => ψ q.1.1 :=
    (S.continuous_frame.domRestrict.comp continuous_fst).snd
  have hRs : ∀ x : H, Continuous fun q : Y => (R q.1.1 q.2 : H →L[ℂ] H) x := fun x =>
    (hR x).comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨q.1.2, Set.mem_univ _⟩
  have hSs : ∀ x : H, Continuous fun q : Y => (S.rep q.1.1 q.2 : H →L[ℂ] H) x := fun x =>
    (S.continuous_rep x).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun q => ⟨q.1.2, Set.mem_univ _⟩
  have hF : Continuous fun q : Y => (ψ q.1.1).1 ((R q.1.1 q.2 : H →L[ℂ] H) * P) :=
    (Frame.continuous_apply_uncurry (continuous_mul_of_isCompactOperator
      (fun _ => norm_coe_unitary_le_one _) hRs hP) fun q => hP.clm_comp _).comp
      (continuous_id.prodMk hψc)
  have hE : Continuous fun q : Y => (S.rep q.1.1 q.2 : H →L[ℂ] H) * (ψ q.1.1).1 P := by
    refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1
      (((Frame.continuous_apply hP).comp hψc).tendsto q₀)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.1
      ((continuous_mul_of_isCompactOperator (fun q : Y => norm_coe_unitary_le_one (S.rep q.1.1 q.2))
        hSs ((ψ q₀.1.1).isCompactOperator hP)).tendsto q₀)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_)
      (((h1.add h2).congr fun _ => rfl).trans (by rw [add_zero]))
    calc ‖(S.rep q.1.1 q.2 : H →L[ℂ] H) * (ψ q.1.1).1 P -
          (S.rep q₀.1.1 q₀.2 : H →L[ℂ] H) * (ψ q₀.1.1).1 P‖
        = ‖(S.rep q.1.1 q.2 : H →L[ℂ] H) * ((ψ q.1.1).1 P - (ψ q₀.1.1).1 P) +
            ((S.rep q.1.1 q.2 : H →L[ℂ] H) * (ψ q₀.1.1).1 P -
              (S.rep q₀.1.1 q₀.2 : H →L[ℂ] H) * (ψ q₀.1.1).1 P)‖ := by
          congr 1
          rw [mul_sub]
          abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_unitary_le_one _))) le_rfl)
  have hlamP : ∀ q : Y, star ((ψ q.1.1).1 ((R q.1.1 q.2 : H →L[ℂ] H) * P)) *
      ((S.rep q.1.1 q.2 : H →L[ℂ] H) * (ψ q.1.1).1 P) =
      lam q • (star ((ψ q.1.1).1 P) * (ψ q.1.1).1 P) := by
    intro q
    have huu : (u q.1.1 : H →L[ℂ] H) * star (u q.1.1 : H →L[ℂ] H) = 1 :=
      Unitary.mul_star_self_of_mem (u q.1.1).2
    have hRR : star (R q.1.1 q.2 : H →L[ℂ] H) * (R q.1.1 q.2 : H →L[ℂ] H) = 1 :=
      Unitary.star_mul_self_of_mem (R q.1.1 q.2).2
    simp only [hψ, star_mul, star_star]
    calc star (u q.1.1 : H →L[ℂ] H) * (star P * star (R q.1.1 q.2 : H →L[ℂ] H) * u q.1.1) *
          ((S.rep q.1.1 q.2 : H →L[ℂ] H) * (star (u q.1.1 : H →L[ℂ] H) * P * u q.1.1))
        = star (u q.1.1 : H →L[ℂ] H) * star P * star (R q.1.1 q.2 : H →L[ℂ] H) *
            ((u q.1.1 : H →L[ℂ] H) * (S.rep q.1.1 q.2 : H →L[ℂ] H)) *
            (star (u q.1.1 : H →L[ℂ] H) * P * u q.1.1) := by simp only [mul_assoc]
      _ = lam q • (star (u q.1.1 : H →L[ℂ] H) * star P *
            (star (R q.1.1 q.2 : H →L[ℂ] H) * (R q.1.1 q.2 : H →L[ℂ] H)) *
            ((u q.1.1 : H →L[ℂ] H) * star (u q.1.1 : H →L[ℂ] H)) * P * u q.1.1) := by
          rw [hlam q]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = _ := by
          rw [hRR, huu, mul_one, mul_one]
          simp only [mul_assoc]
          rw [← mul_assoc (u q.1.1 : H →L[ℂ] H) (star (u q.1.1 : H →L[ℂ] H)), huu, one_mul]
  have hcont : Continuous lam := by
    refine continuous_iff_continuousAt.2 fun q₀ => ?_
    have hne : (ψ q₀.1.1).1 P ≠ 0 := fun h => hP0 (norm_eq_zero.1 (by
      rw [← Frame.norm_apply (ψ q₀.1.1) P, h, norm_zero]))
    obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hne
    let d : Y → ℂ := fun q => inner ℂ x ((star ((ψ q.1.1).1 P) * (ψ q.1.1).1 P) x)
    have hd : ∀ q, d q = inner ℂ ((ψ q.1.1).1 P x) ((ψ q.1.1).1 P x) := fun q => by
      simp only [d, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have hPc : Continuous fun q : Y => (ψ q.1.1).1 P := (Frame.continuous_apply hP).comp hψc
    have hdc : Continuous d :=
      continuous_const.inner ((hPc.star.mul hPc).clm_apply continuous_const)
    have hnc : Continuous fun q : Y => inner ℂ x ((star ((ψ q.1.1).1 ((R q.1.1 q.2 : H →L[ℂ] H) *
        P)) * ((S.rep q.1.1 q.2 : H →L[ℂ] H) * (ψ q.1.1).1 P)) x) :=
      continuous_const.inner ((hF.star.mul hE).clm_apply continuous_const)
    have hd0 : d q₀ ≠ 0 := by
      rw [hd]
      exact inner_self_ne_zero.2 hx
    refine ((hnc.continuousAt.div hdc.continuousAt hd0)).congr ?_
    filter_upwards [hdc.continuousAt.eventually_ne hd0] with q hq
    rw [Pi.div_apply, hlamP q, smul_apply, inner_smul_right]
    exact mul_div_cancel_right₀ _ hq
  have hcancel : ∀ (q : Y) (b c : ℂ),
      b • ((R q.1.1 q.2 : H →L[ℂ] H) * (u q.1.1 : H →L[ℂ] H)) =
        c • ((R q.1.1 q.2 : H →L[ℂ] H) * (u q.1.1 : H →L[ℂ] H)) → b = c := fun q b c h =>
    smul_left_injective ℂ (coe_unitary_ne_zero (R q.1.1 q.2 * u q.1.1)) h
  let c : ℝ → (ι → ℝ) → ℂ := fun t y =>
    if h : t ∈ Set.Icc (0 : ℝ) 1 then lam (⟨t, h⟩, y) else 1
  have hc : ∀ t (h : t ∈ Set.Icc (0 : ℝ) 1) y, c t y = lam (⟨t, h⟩, y) := fun t h y => dif_pos h
  have key : c 1 = c 0 := by
    refine eq_of_continuous_characters c ?_ ?_ ?_
    · intro t ht y y'
      rw [hc t ht, hc t ht, hc t ht]
      refine hcancel (⟨t, ht⟩, y + y') _ _ ?_
      rw [← hlam, S.rep_add t ht, Submonoid.coe_mul, ← mul_assoc, hlam (⟨t, ht⟩, y),
        smul_mul_assoc, mul_assoc, hlam (⟨t, ht⟩, y'), mul_smul_comm, smul_smul, ← mul_assoc,
        ← Submonoid.coe_mul, ← hadd t ht]
    · intro t ht m
      rw [hc t ht]
      refine hcancel (⟨t, ht⟩, fun i => (m i : ℝ)) _ _ ?_
      rw [← hlam, S.rep_int t ht, hint t ht]
      simp
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (hcont.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
        fun q => q.2.1).prodMk (continuous_snd.comp continuous_subtype_val))).congr fun q => ?_
      exact (hc _ q.2.1 _).symm
  have hl1 := hlam (⟨1, by simp⟩, y₀)
  have hl0 := hlam (⟨0, by simp⟩, y₀)
  have hk : lam (⟨1, by simp⟩, y₀) = lam (⟨0, by simp⟩, y₀) := by
    rw [← hc 1 (by simp), ← hc 0 (by simp), key]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (u 1 : H →L[ℂ] H) = z • ((u 0 * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
    have h1 : Frame.one.act (u 1) = Frame.one.act (u 0 * w) := by
      rw [hu, ← Frame.act_mul, hu]
      exact congrArg Prod.snd hw
    obtain ⟨z, hz⟩ := (Frame.act_eq_self_iff Frame.one (u 1 * star (u 0 * w))).1 (by
      rw [← Frame.act_mul, h1, Frame.act_mul, Unitary.mul_star_self, Frame.act_one])
    refine ⟨z, ?_⟩
    have h2 := congrArg (fun A : H →L[ℂ] H =>
      A * ((u 0 * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) hz
    have h3 := Unitary.star_mul_self_of_mem (u 0 * w).2
    simp only [Submonoid.coe_mul, Unitary.coe_star, smul_mul_assoc, one_mul] at h2 h3 ⊢
    rwa [mul_assoc, h3, mul_one] at h2
  have hz0 : z ≠ 0 := fun h => coe_unitary_ne_zero (u 1) (by rw [hz, h, zero_smul])
  simp only at hl1 hl0
  rw [hz, hk, hturn, Submonoid.coe_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul] at hl1
  have h6 : (u 0 : H →L[ℂ] H) * ((w : H →L[ℂ] H) * (S.rep 1 y₀ : H →L[ℂ] H)) =
      (u 0 : H →L[ℂ] H) * ((Circle.exp (2 * Real.pi * ∑ i, ℓ i * y₀ i) : ℂ) •
        ((S.rep 0 y₀ : H →L[ℂ] H) * w)) := by
    refine smul_right_injective (H →L[ℂ] H) hz0 ?_
    show z • _ = z • _
    rw [← mul_assoc, hl1, mul_smul_comm, ← mul_assoc (u 0 : H →L[ℂ] H) (S.rep 0 y₀ : H →L[ℂ] H),
      hl0, smul_mul_assoc, smul_smul, smul_smul]
    congr 1
    ring
  have h7 := congrArg (fun A : H →L[ℂ] H => star (u 0 : H →L[ℂ] H) * A) h6
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem (u 0).2, one_mul] at h7
  exact h7

end FamilyRep

/-- In the trivial twisting a torus that fixes a loop has monodromy zero along it. -/
theorem hasLoopMonodromy_trivialTwisting {G X K ι : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [Fintype ι] (a : (ι → ℝ) → G)
    (γ : ℝ → X) (hγ : Continuous γ) (hloop : γ 1 = γ 0) (ha : ∀ y s, a y • γ s = γ s) :
    (trivialTwisting G X K).HasLoopMonodromy a γ 0 := by
  classical
  have hfix : ∀ y (p : (trivialProjectiveRep G K).Frames X), a y • p.1 = p.1 → a y • p = p := by
    intro y p hp
    rw [ProjectiveRep.smul_def]
    refine Prod.ext hp (Subtype.ext (funext fun T => ?_))
    change p.2.1 (star ((1 : unitary (K →L[ℂ] K)) : K →L[ℂ] K) * T *
      ((1 : unitary (K →L[ℂ] K)) : K →L[ℂ] K)) = p.2.1 T
    simp
  refine ⟨hloop, ⟨{
    frame := fun s => (γ s, Frame.one)
    continuous_frame := (hγ.prodMk continuous_const).continuousOn
    proj_frame := fun s _ => rfl
    rep := fun _ _ => 1
    continuous_rep := fun v => continuousOn_const
    rep_add := fun _ _ _ _ => (one_mul 1).symm
    rep_int := fun _ _ _ => rfl
    smul_frame := fun s _ y =>
      (hfix y (γ s, Frame.one) (ha y s)).trans ((trivialTwisting G X K).act_one _).symm }⟩,
    fun S w _ y => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : K)
  have hvv : inner ℂ v v ≠ 0 := inner_self_ne_zero.2 hv
  let c : ℝ → (ι → ℝ) → ℂ := fun s y => inner ℂ v ((S.rep s y : K →L[ℂ] K) v) / inner ℂ v v
  have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y,
      (S.rep s y : K →L[ℂ] K) = c s y • (1 : K →L[ℂ] K) := by
    intro s hs y
    have hp : a y • S.frame s = S.frame s := hfix y (S.frame s) <| by
      rw [show (S.frame s).1 = γ s from S.proj_frame s hs, ha]
    obtain ⟨z, hz⟩ := ((trivialTwisting G X K).act_eq_self_iff (S.frame s) (S.rep s y)).1
      ((S.smul_frame s hs y).symm.trans hp)
    have hcz : c s y = z := by
      simp only [c, hz, smul_apply, one_apply_eq_self, inner_smul_right]
      field_simp
    rw [hcz, hz]
  have hone : ∀ a b : ℂ, a • (1 : K →L[ℂ] K) = b • 1 → a = b := fun a b h => by
    have h' := congrArg (fun A : K →L[ℂ] K => A v) h
    simp only [smul_apply, one_apply_eq_self] at h'
    exact smul_left_injective ℂ hv h'
  have key : c 1 y = c 0 y := by
    refine congrFun (eq_of_continuous_characters c ?_ ?_ ?_) y
    · intro s hs y y'
      refine hone _ _ ?_
      rw [← hc s hs, S.rep_add s hs, Submonoid.coe_mul, hc s hs, hc s hs, smul_mul_smul_comm,
        one_mul]
    · intro s hs m
      refine hone _ _ ?_
      rw [← hc s hs, S.rep_int s hs, one_smul]
      rfl
    · exact ((innerSL ℂ v).continuous.comp_continuousOn (S.continuous_rep v)).div_const _
  rw [hc 1 (by simp), hc 0 (by simp), key]
  simp

end KTheory

end
