/-
Changing a coefficient on an open set without moving the points outside it.
-/
import Canon.Lemmas.Kleinian.Schwarzian.Section
import Canon.Lemmas.Kleinian.Teichmueller.Conjugation
import Canon.Lemmas.MeasurableRiemannMapping.CoefficientLimit
import Canon.Lemmas.MeasurableRiemannMapping.Gluing
import Canon.Lemmas.MeasurableRiemannMapping.Locality
import Canon.Lemmas.MeasurableRiemannMapping.Locality.Basic

/-!
# Changing a coefficient on an open set

Let `P`, `P'` be the solutions of two coefficients carried by an open set `U` that agree outside
`U`.  Two coefficients which are those ones on `U` and are equal outside then have solutions `F`,
`F'` that agree outside `U`: with `A = F ∘ P⁻¹`, the map `A ∘ P'` has the coefficient of `F'` on
`U`, since `A` is conformal on `P U`, and equals `F` outside.

## Main results

* `Kleinian.Teichmueller.eqOn_compl_of_eqOn_indicator`: the change on one open set.
* `Kleinian.Teichmueller.eqOn_compl_of_eqOn_pullback`: a Möbius change of the coordinate.
* `Kleinian.Teichmueller.eqOn_compl_iUnion`: the change on countably many open sets at once.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation
open scoped ComplexConjugate MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Teichmueller

variable {k : ℝ} {μ μ' p p' r r' : ℂ → ℂ} {U : Set ℂ} {F F' P P' : ℂ ≃ₜ ℂ}

/-- **The change on one open set.**  If the solutions of two coefficients cut off outside `U`
agree outside `U` and the coefficients agree outside `U`, so do their solutions. -/
theorem eqOn_compl_of_eqOn_indicator (h₀ : 0 ≤ k) (h₁ : k < 1) (hU : IsOpen U)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hμm' : AEStronglyMeasurable μ' volume) (hμb' : ∀ᵐ z, ‖μ' z‖ ≤ k)
    (hoff : ∀ᵐ z, z ∉ U → μ z = μ' z)
    (P0 : P 0 = 0) (P1 : P 1 = 1) (hP : HasWeakWirtinger P r fun z => U.indicator μ z * r z)
    (P0' : P' 0 = 0) (P1' : P' 1 = 1)
    (hP' : HasWeakWirtinger P' r' fun z => U.indicator μ' z * r' z)
    (heq : EqOn P P' Uᶜ)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (F0' : F' 0 = 0) (F1' : F' 1 = 1) (hF' : HasWeakWirtinger F' p' fun z => μ' z * p' z) :
    EqOn F F' Uᶜ := by
  have hb : ∀ {τ : ℂ → ℂ}, (∀ᵐ z, ‖τ z‖ ≤ k) → ∀ᵐ z, ‖U.indicator τ z‖ ≤ k := fun hτ =>
    hτ.mono fun z hz => by by_cases h : z ∈ U <;> simp [h, hz, h₀]
  have him := hμm.indicator hU.measurableSet
  have him' := hμm'.indicator hU.measurableSet
  have hPqc : IsNormalisedQC k P := ⟨P0, P1, _, r, him, hb hμb, hP⟩
  have hPqc' : IsNormalisedQC k P' := ⟨P0', P1', _, r', him', hb hμb', hP'⟩
  have hFqc : IsNormalisedQC k F := ⟨F0, F1, μ, p, hμm, hμb, hF⟩
  obtain ⟨hK0, hK1⟩ := composedBound_nonneg_lt_one h₀ h₁ h₀ h₁
  have hA := (hPqc.symm h₀ h₁).trans hFqc h₀ h₁ h₀ h₁
  obtain ⟨hM0, hM1⟩ := composedBound_nonneg_lt_one h₀ h₁ hK0 hK1
  have hG := hPqc'.trans hA h₀ h₁ hK0 hK1
  set M := (k + (k + k) / (1 + k * k)) / (1 + k * ((k + k) / (1 + k * k)))
  set G := P'.trans (P.symm.trans F) with hGdef
  have hkM : k ≤ M := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hK0 (show (0 : ℝ) ≤ 1 - k * k by nlinarith)]
  obtain ⟨π, a, hπm, hπb, hGw⟩ := hG.exists_coefficient
  have hGF : ∀ z ∉ U, G z = F z := fun z hz => by
    have e : P' z = P z := (heq hz).symm
    simp [hGdef, e]
  -- on `U`
  have hPU : P '' U = P' '' U := by
    rw [← compl_compl U, Set.image_compl_eq P.bijective, Set.image_compl_eq P'.bijective,
      heq.image_eq]
  have hAd : DifferentiableOn ℂ (fun w => F (P.symm w)) (P '' U) :=
    differentiableOn_symm_trans h₀ h₁ him (hb hμb) hμm hμb P0 P1 hP F0 F1 hF hU
      (ae_of_all _ fun z hz => indicator_of_mem hz μ)
  have hin : ∀ᵐ z, z ∈ U → U.indicator μ' z = π z :=
    coefficient_ae_eq_of_differentiableOn hM0 hM1 him' ((hb hμb').mono fun z hz => hz.trans hkM)
      hπm hπb P0' P1' hP' hG.map_zero hG.map_one hGw hU <| by
      rw [← hPU]
      simpa [hGdef] using hAd
  -- outside `U` the two maps agree, hence their derivatives
  obtain ⟨s, hs⟩ := hG.exists_isSmoothApproximation hM0 hM1 hGw
  obtain ⟨t, ht⟩ := hFqc.exists_isSmoothApproximation h₀ h₁ hF
  have hout : ∀ᵐ z, z ∉ U → π z = μ' z := by
    filter_upwards [(hs.sub ht).ae_eq_zero_of_eq_zero,
      IsNormalisedQC.ae_ne_zero h₀ h₁ hμm hμb F0 F1 hF, hoff] with z hz hne ho hzU
    obtain ⟨e1, e2⟩ := hz (by rw [hGF z hzU, sub_self])
    rw [sub_eq_zero] at e1 e2
    rw [← ho hzU]
    rw [e1] at e2
    exact mul_right_cancel₀ hne e2
  have hGF' : G = F' := eq_of_coefficient hM0 hM1 hπm hπb hG.map_zero hG.map_one hGw
    (ae_of_all _ fun _ => rfl) F0' F1' hF' <| by
    filter_upwards [hin, hout] with z h1 h2
    by_cases hz : z ∈ U
    · rw [← h1 hz, indicator_of_mem hz]
    · rw [h2 hz]
  intro z hz
  rw [← hGF', hGF z hz]

/-- **A Möbius change of the coordinate.**  If `m` carries `V` into `U`, which misses `0` and `1`,
and the solutions of the pulled-back coefficients agree outside `V`, then those of the
coefficients agree outside `U`. -/
theorem eqOn_compl_of_eqOn_pullback (h₀ : 0 ≤ k) (h₁ : k < 1) {m : SL(2, ℂ)} {V : Set ℂ}
    (hm : ∀ w ∈ V, moebiusAtInfinity m w ∈ ((↑) : ℂ → OnePoint ℂ) '' U)
    (hU0 : (0 : ℂ) ∉ U) (hU1 : (1 : ℂ) ∉ U)
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hμm' : AEStronglyMeasurable μ' volume) (hμb' : ∀ᵐ z, ‖μ' z‖ ≤ k)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (F0' : F' 0 = 0) (F1' : F' 1 = 1) (hF' : HasWeakWirtinger F' p' fun z => μ' z * p' z)
    (P0 : P 0 = 0) (P1 : P 1 = 1)
    (hP : HasWeakWirtinger P r fun z => beltramiPullback m μ z * r z)
    (P0' : P' 0 = 0) (P1' : P' 1 = 1)
    (hP' : HasWeakWirtinger P' r' fun z => beltramiPullback m μ' z * r' z)
    (heq : EqOn P P' Vᶜ) :
    EqOn F F' Uᶜ := by
  obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions h₀ h₁ hμm hμb m (ae_eq_refl _)
    (aestronglyMeasurable_beltramiPullback m hμm) F0 F1 hF (ae_of_all _ fun _ => rfl) P0 P1 hP
    (ae_of_all _ fun _ => rfl)
  obtain ⟨M', hM'⟩ := exists_moebius_of_weakSolutions h₀ h₁ hμm' hμb' m (ae_eq_refl _)
    (aestronglyMeasurable_beltramiPullback m hμm') F0' F1' hF' (ae_of_all _ fun _ => rfl) P0' P1'
    hP' (ae_of_all _ fun _ => rfl)
  have key : ∀ x : OnePoint ℂ, x ∉ ((↑) : ℂ → OnePoint ℂ) '' U →
      moebiusAtInfinity M (F.onePointCongr x) = moebiusAtInfinity M' (F'.onePointCongr x) := by
    intro x hx
    have hmx : moebiusAtInfinity m (moebiusAtInfinity m⁻¹ x) = x := by
      simpa using moebiusAtInfinity_inv_apply m⁻¹ x
    rw [← hmx, ← hM, ← hM']
    generalize hu : moebiusAtInfinity m⁻¹ x = u at hmx ⊢
    induction u using OnePoint.rec with
    | infty => rfl
    | coe w =>
      rw [onePointCongr_coe, onePointCongr_coe, heq fun hw => hx (hmx ▸ hm w hw)]
  have hMM : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M' := by
    refine eq_of_three ?_ ?_ ?_ <;> simp only [sphereMoebius_mk]
    · simpa [onePointCongr_coe, F0, F0'] using key ((0 : ℂ) : OnePoint ℂ) (by simpa using hU0)
    · simpa [onePointCongr_coe, F1, F1'] using key ((1 : ℂ) : OnePoint ℂ) (by simpa using hU1)
    · exact key ∞ (by simp)
  intro z hz
  have h := key z (by simpa using hz)
  rw [← sphereMoebius_mk, ← sphereMoebius_mk, hMM] at h
  simpa [onePointCongr_coe] using (sphereMoebius (M' : Matrix.ProjectiveSpecialLinearGroup
    (Fin 2) ℂ)).injective h

/-- **The change on countably many open sets.**  If two coefficients agree outside disjoint open
sets and the cut-off solutions agree outside each of them, the solutions agree outside all. -/
theorem eqOn_compl_iUnion {ι : Type*} [Countable ι] {U : ι → Set ℂ} (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hμm : AEStronglyMeasurable μ volume) (hμb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (hμm' : AEStronglyMeasurable μ' volume) (hμb' : ∀ᵐ z, ‖μ' z‖ ≤ k)
    (hoff : ∀ᵐ z, z ∉ ⋃ i, U i → μ z = μ' z)
    (hone : ∀ i, ∀ (P P' : ℂ ≃ₜ ℂ) (r r' : ℂ → ℂ), P 0 = 0 → P 1 = 1 →
      HasWeakWirtinger P r (fun z => (U i).indicator μ z * r z) → P' 0 = 0 → P' 1 = 1 →
      HasWeakWirtinger P' r' (fun z => (U i).indicator μ' z * r' z) → EqOn P P' (U i)ᶜ)
    (F0 : F 0 = 0) (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z)
    (F0' : F' 0 = 0) (F1' : F' 1 = 1) (hF' : HasWeakWirtinger F' p' fun z => μ' z * p' z) :
    EqOn F F' (⋃ i, U i)ᶜ := by
  classical
  let V : Finset ι → Set ℂ := fun S => ⋃ i ∈ S, U i
  let ν : Finset ι → ℂ → ℂ := fun S z => if z ∈ V S then μ' z else μ z
  have hV : ∀ S, MeasurableSet (V S) := fun S =>
    (isOpen_biUnion fun i _ => hU i).measurableSet
  have hνm : ∀ S, AEStronglyMeasurable (ν S) volume := fun S =>
    hμm'.restrict.piecewise (hV S) hμm.restrict
  have hνb : ∀ S, ∀ᵐ z, ‖ν S z‖ ≤ k := fun S => by
    filter_upwards [hμb, hμb'] with z h h'
    simp only [ν]
    split_ifs <;> assumption
  choose G r hG0 hG1 hGw using fun S => exists_solution h₀ h₁ (hνm S) (hνb S)
  have hsol : ∀ (i : ι) (τ : ℂ → ℂ), AEStronglyMeasurable τ volume → (∀ᵐ z, ‖τ z‖ ≤ k) →
      ∃ (P : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), P 0 = 0 ∧ P 1 = 1 ∧
        HasWeakWirtinger P r fun z => (U i).indicator τ z * r z := fun i τ hm hb =>
    exists_solution h₀ h₁ (hm.indicator (hU i).measurableSet)
      (hb.mono fun z hz => by by_cases h : z ∈ U i <;> simp [h, hz, h₀])
  have step : ∀ S, EqOn F (G S) (⋃ i, U i)ᶜ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [eq_of_coefficient h₀ h₁ hμm hμb F0 F1 hF (ae_of_all _ fun _ => rfl)
        (hG0 ∅) (hG1 ∅) (hGw ∅) (ae_of_all _ fun z => by simp [ν, V])]
      exact eqOn_refl _ _
    | insert i S hi ih =>
      refine ih.trans (EqOn.mono (compl_subset_compl.2 (subset_iUnion U i)) ?_)
      have hiS : ∀ z ∈ U i, z ∉ V S := fun z hz hzS => by
        obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzS
        exact Set.disjoint_left.1 (hd (fun e : i = j => hi (e ▸ hj))) hz hzj
      obtain ⟨P, a, P0, P1, hP⟩ := hsol i μ hμm hμb
      obtain ⟨P', a', P0', P1', hP'⟩ := hsol i μ' hμm' hμb'
      have e : (U i).indicator (ν S) = (U i).indicator μ := funext fun z => by
        by_cases hz : z ∈ U i <;> simp [hz, ν, hiS]
      have e' : (U i).indicator (ν (insert i S)) = (U i).indicator μ' := funext fun z => by
        by_cases hz : z ∈ U i <;> simp [hz, ν, V]
      refine eqOn_compl_of_eqOn_indicator (P := P) (P' := P') (r := a) (r' := a') h₀ h₁ (hU i)
        (hνm _) (hνb _) (hνm _) (hνb _) (ae_of_all _ fun z hz => by simp [ν, V, hz])
        P0 P1 (by rw [e]; exact hP) P0' P1' (by rw [e']; exact hP')
        (hone i P P' a a' P0 P1 hP P0' P1' hP') (hG0 _) (hG1 _) (hGw _) (hG0 _) (hG1 _) (hGw _)
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let S : ℕ → Finset ι := fun n =>
    ((finite_Iio n).preimage he.injOn).toFinset
  have hlim : ∀ᵐ z, Tendsto (fun n => ν (S n) z) atTop (𝓝 (μ' z)) := by
    filter_upwards [hoff] with z hz
    refine Tendsto.congr' ?_ tendsto_const_nhds
    by_cases hmem : z ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      filter_upwards [eventually_gt_atTop (e i)] with n hn
      rw [eq_comm]
      exact if_pos (mem_iUnion₂.2 ⟨i, by simpa [S] using hn, hi⟩)
    · refine Eventually.of_forall fun n => ?_
      have : z ∉ V (S n) := fun h => hmem (iUnion₂_subset (fun i _ => subset_iUnion U i) h)
      simp [ν, this, hz hmem]
  intro z hz
  refine tendsto_nhds_unique ?_ (tendsto_of_coefficients_ae h₀ h₁ (fun n => hνm (S n))
    (fun n => hνb (S n)) hlim (fun n => hG0 (S n)) (fun n => hG1 (S n)) (fun n => hGw (S n))
    F0' F1' hF' z).1
  exact tendsto_const_nhds.congr fun n => step (S n) hz

end Kleinian.Teichmueller
