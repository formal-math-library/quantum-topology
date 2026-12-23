/-
The connection form of a pair of vacua of consecutive levels.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameForm
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio

/-!
# The connection form of a pair of vacua

The difference of the forms of two vacua of consecutive levels is a smooth one-form, whose
differential is a residue.

## Main result

* `FurtherProofs.LaszloSection.exists_contDiffAt_vacuumForm_sub`: the difference of the forms.
-/

open FlatConnection LaszloLoops LaszloRoute QuantumRep.SUn
open Filter Set Topology
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

/-- **The difference of the forms of two vacua of consecutive levels** is a smooth one-form on every
smooth family of representations over the curves of a smooth family; its differential is the residue
of two matrices with the periods of the tangent cocycles. -/
theorem exists_contDiffAt_vacuumForm_sub {g N : ℕ} {T S : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ T]
    [FiniteDimensional ℝ S] (hg : 2 ≤ g) (hN : 2 ≤ N) {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
    {U : Set T} (hU : IsOpen U) (hh : ∀ t ∈ U, IsTeichmullerPoint (h t))
    (hs : ∀ t ∈ U, ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t)
    {m : ℕ} {Ψ : T → Module.Dual ℂ (vacuumModule hN m)}
    {Ψ' : T → Module.Dual ℂ (vacuumModule hN (m + 1))} (hΨ : IsVacuaFamily hN m h U Ψ)
    (hΨ' : IsVacuaFamily hN (m + 1) h U Ψ') {t₀ : T} (ht₀ : t₀ ∈ U) {ρ : S → Rep g N} {s₀ : S}
    (hρ : ∀ᶠ s in 𝓝 s₀, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) s)
    (h0 : ∀ w, Glues (h t₀) (ρ s₀) w →
      Ψ t₀ (loopOrbitVector hN m w) ≠ 0 ∧ Ψ' t₀ (loopOrbitVector hN (m + 1) w) ≠ 0) (n : ℕ) :
    ∃ a : T × S → S →L[ℝ] ℂ, ContDiffAt ℝ n a (t₀, s₀) ∧
      (∀ᶠ q : T × S in 𝓝 (t₀, s₀), ∀ (e : S) (c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ),
        (∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j)
          ((c x * (ρ q.2).value x) i j) q.2 e) →
          a q e = vacuumForm hN (h q.1) (Ψ q.1) (ρ q.2).value c -
            vacuumForm hN (h q.1) (Ψ' q.1) (ρ q.2).value c) ∧
      (n ≠ 0 → ∀ (u v : S) (c c' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ),
        (∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j) ((c x * (ρ s₀).value x) i j) s₀ u) →
        (∀ x i j, HasLineDerivAt ℝ (fun s => (ρ s).value x i j)
          ((c' x * (ρ s₀).value x) i j) s₀ v) →
          ∃ X X', IsPeriodExpansion (h t₀) (ρ s₀).value c X ∧
            IsPeriodExpansion (h t₀) (ρ s₀).value c' X' ∧
              fderiv ℝ (fun s => a (t₀, s)) s₀ u v - fderiv ℝ (fun s => a (t₀, s)) s₀ v u =
                residueForm X X') := by
  have : NeZero N := ⟨(zero_lt_two.trans_le hN).ne'⟩
  -- what is smooth near the point
  have H : ∀ᶠ q : T × S in 𝓝 (t₀, s₀), q.1 ∈ U ∧ (∀ᶠ q : T × S in 𝓝 q, IsTeichmullerPoint (h q.1)) ∧
      (∀ x i j, ContDiffAt ℝ ∞ (fun q : T × S => (markedGenerator (h q.1) x).1 i j) q) ∧
      ∀ x i j, ContDiffAt ℝ ∞ (fun q : T × S => (ρ q.2).value x i j) q := by
    filter_upwards [continuousAt_fst.eventually (hU.mem_nhds ht₀), continuousAt_snd.eventually hρ]
      with q hq hq'
    exact ⟨hq, (continuousAt_fst.eventually (hU.mem_nhds hq)).mono fun q hq => hh _ hq,
      fun x i j => (hs q.1 hq x i j).comp q contDiffAt_fst, fun x i j =>
        (hq' x i j).comp q contDiffAt_snd⟩
  obtain ⟨-, h1, h2, h3⟩ := H.self_of_nhds
  obtain ⟨J, L, P, hJ, hP, hPc⟩ := exists_isFrameSeries hg hN (h := fun q : T × S => h q.1)
    (ρ := fun q => ρ q.2) h1 h2 h3 n
  let J' := J ∩ Prod.fst ⁻¹' U
  have hP' : IsFrameSeries (fun q : T × S => h q.1) (fun q => ρ q.2) (n + 1) J' L P :=
    ⟨hP.isOpen.inter (hU.preimage continuous_fst), fun f hf => (hP.contDiffOn f hf).mono
      inter_subset_left, hP.isMatrixFamily.mono le_rfl inter_subset_left,
      fun q hq => hP.isFrameExpansion q hq.1⟩
  have ht : (t₀, s₀) ∈ J' := ⟨hJ, ht₀⟩
  have hsm {K : ℕ} {Φ : T → Module.Dual ℂ (vacuumModule hN K)} (hΦ : IsVacuaFamily hN K h U Φ) (v) :
      ContDiffOn ℝ (n + 1) (fun q : T × S => Φ q.1 v) J' :=
    ((hΦ.contDiffOn v).of_le (by exact_mod_cast le_top)).comp contDiffOn_fst fun q hq => hq.2
  have hG0 := h0 _ (by
    obtain ⟨r, A, B, hr, hAB, -⟩ := hP.isFrameExpansion _ hJ
    exact hAB.isGluingOf hr)
  have hη := (hP'.contDiffAt_frameForm (hsm hΨ) ht hG0.1).sub
    (hP'.contDiffAt_frameForm (hsm hΨ') ht hG0.2)
  refine ⟨fun q => (frameForm hN (fun q : T × S => Ψ q.1) L P q -
    frameForm hN (fun q : T × S => Ψ' q.1) L P q).comp (ContinuousLinearMap.inr ℝ T S),
      hη.clm_comp contDiffAt_const, ?_, fun hn u v c c' hc hc' => ?_⟩
  · filter_upwards [H, hP'.isOpen.mem_nhds ht,
      (hP'.contDiffAt_apply (hsm hΨ) ht).continuousAt.eventually_ne hG0.1,
      (hP'.contDiffAt_apply (hsm hΨ') ht).continuousAt.eventually_ne hG0.2]
      with q hq hqJ hqG hqG' e c hc
    exact congrArg₂ (· - ·)
      (hP'.frameForm_apply (hsm hΨ) hqJ hqG hg hq.2.1 hq.2.2.1 hq.2.2.2
        (.of_forall fun τ => by simp) (e := (0, e)) hc (hΨ.mem _ hq.1))
      (hP'.frameForm_apply (hsm hΨ') hqJ hqG' hg hq.2.1 hq.2.2.1 hq.2.2.2
        (.of_forall fun τ => by simp) (e := (0, e)) hc (hΨ'.mem _ hq.1))
  · have hq (e : S) : ∀ᶠ τ : ℝ in 𝓝 0, h ((t₀, s₀) + τ • ((0 : T), e)).1 = h t₀ :=
      .of_forall fun τ => by simp
    have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hPe (e : S) :=
      hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen (by simp) hJ ((0 : T), e)
    obtain ⟨Pu, hPu⟩ := hPe u
    obtain ⟨Pv, hPv⟩ := hPe v
    refine ⟨_, _, hPc _ Pu hPu (hq u) c hc, hPc _ Pv hPv (hq v) c' hc', ?_⟩
    have k1 := hP'.fderiv_frameForm_sub (hsm hΨ) ht hG0.1 hn1 hPu hPv
    have k2 := hP'.fderiv_frameForm_sub (hsm hΨ') ht hG0.2 hn1 hPu hPv
    have k3 (x y : S) := congrArg (fun A : S →L[ℝ] S →L[ℝ] ℂ => A x y)
      (((ContinuousLinearMap.compL ℝ S (T × S) ℂ).flip
        (ContinuousLinearMap.inr ℝ T S)).hasFDerivAt.comp s₀ (((hP'.contDiffAt_frameForm (hsm hΨ) ht
          hG0.1).differentiableAt (by simpa using hn)).hasFDerivAt.sub ((hP'.contDiffAt_frameForm
            (hsm hΨ') ht hG0.2).differentiableAt (by simpa using hn)).hasFDerivAt |>.comp s₀
              (hasFDerivAt_prodMk_right t₀ s₀))).fderiv
    have k4 (x y : S) : fderiv ℝ (fun s => (frameForm hN (fun q : T × S => Ψ q.1) L P (t₀, s) -
        frameForm hN (fun q : T × S => Ψ' q.1) L P (t₀, s)).comp (ContinuousLinearMap.inr ℝ T S))
          s₀ x y = fderiv ℝ (frameForm hN (fun q : T × S => Ψ q.1) L P) (t₀, s₀) (0, x) (0, y) -
            fderiv ℝ (frameForm hN (fun q : T × S => Ψ' q.1) L P) (t₀, s₀) (0, x) (0, y) := k3 x y
    rw [k4, k4]
    push_cast at k2
    linear_combination k1 - k2

end FurtherProofs.LaszloSection
