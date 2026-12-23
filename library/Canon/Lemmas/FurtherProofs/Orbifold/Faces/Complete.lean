/-
Families over orbifolds become complete by a change over a compact set of parameters.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ContinuationClass

/-!
# Making families complete over orbifolds

A family of equations with unique continuation is cylindrical after some time.  It becomes regular
by small perturbations which live on the ends soon after this time, and it does not change for the
parameters near which it is regular.  So a family which looks complete for the parameters near
infinity becomes complete by a change over a compact set of parameters.

## Main definition

* `FurtherProofs.Orbifold.Family.IsCompleteAlong P W ℱ`: the family looks complete near the
  filter `ℱ` of parameters.

## Main results

* `FurtherProofs.Orbifold.Family.IsIn.exists_isRegularTo_near`: the regular families.
* `FurtherProofs.Orbifold.Family.IsIn.exists_isComplete`: the complete families.
* `FurtherProofs.Orbifold.Family.IsIn.exists_isComplete_near`: complete data without parameters.
-/

open Filter Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {R c : ℝ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

section Regular

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {U V : Set Λ} {k : ℤ} [SigmaCompactSpace M] [T2Space M]

/-- **Regular families** in a class of equations with unique continuation, as near to a given family
as we like.  They differ from it soon after the time from which on it is cylindrical. -/
theorem Family.IsIn.exists_isRegularTo_near (hP : P.IsIn W Q 𝒟) (hc : P.IsCylindricalAfter W c)
    (h0 : 0 ≤ c) (hRc : R ≤ c) (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V) (hUV : frontier U ⊆ V)
    (hk : k ≤ 1) (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P' : Family F Λ, P'.IsIn W Q 𝒟 ∧ P'.IsCylindricalAfter W (c + 2) ∧
      P'.metric = P.metric ∧
      (∀ l A, F.IsConnection A → ∀ x, ‖P'.term l A x - P.term l A x‖ ≤ δ) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, P'.AgreesAt l P l) ∧ ∀ x,
        (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k := by
  choose 𝓣 h𝓣 hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 c
  obtain ⟨b, hb, w, K, hK, hKU, hbK, h⟩ := Family.exists_isRegularTo_withTerms hP.isAdapted hM hN hU
    hUc hV hUV (Family.isUniversallyRegular_of_mem_continuationData (fun l _ =>
      QuaternionBundle.Ends.continuationData_mono hRc (h𝒟.subset (hP.mem l))) hP.isAdapted
        (fun _ _ => Family.hasSliceTerms h0 (fun _ => hc.time_le) hc.isSliceTermAfter) hM hN hD hd)
          hk hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ l A, F.IsConnection A → ∀ x,
      ‖b () l • (D.perturbation ((n + 1 : ℝ)⁻¹ • w ())).toFun A x‖ ≤ δ := by
    obtain ⟨C, hC⟩ := (hb ()).continuous.bounded_above_of_compact_support
      (HasCompactSupport.intro hK fun l hl => hbK l hl)
    obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (C * (D.perturbation (w ())).bound)).eventually_le_const (u := δ) (by simpa using hδ) |>.exists
    refine ⟨n, fun l A hA x => le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hC l) ((enorm_le_coe).1 ((D.perturbation (w ())).enorm_le x hA)) (norm_nonneg _)
        ((norm_nonneg _).trans (hC l))) (by positivity)) hn)⟩
    rw [D.perturbation_smul, Pi.smul_apply, norm_smul, norm_smul, one_div,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹)]
    exact mul_left_comm _ _ _
  have hterm (l : Λ) (A : M → FormSpace) : (P.withTerms D ((n + 1 : ℝ)⁻¹ • w) hb).term l A =
      P.term l A + (b () l • D.perturbation (((n + 1 : ℝ)⁻¹ • w) ())).toFun A :=
    (P.addTerms_term _ _ _ _ l A).trans (congrArg (P.term l A + ·) (Fintype.sum_unique _))
  have hmax (x y : M) (h : max c (W.time y) = max c (W.time x)) :
      max (c + 2) (W.time y) = max (c + 2) (W.time x) := by
    rw [← max_eq_left (show c ≤ c + 2 by linarith), max_assoc, h, max_assoc]
  refine ⟨P.withTerms D _ hb, ⟨⟨hP.toIsCylindrical.withTerms _ _ hD.isLocalOver, hP.fixedTerm_eq,
    hP.eventually_eq_one⟩, fun l => ?_⟩, ⟨hc.isStraight, ?_, fun k A hA t y ht =>
      hc.isSliceTermAfter k A hA t y (by linarith), hc.isLocalOver.mono hmax, Sum.rec
        (fun m => (hc.isLocalOver_localTerm m).mono hmax) fun i => ?_⟩, rfl, fun l A hA x => ?_,
          ⟨K, hKU, hK, fun l hl => ⟨rfl, funext fun A => ?_⟩⟩, h n⟩
  · rw [funext (hterm l)]
    exact h𝒟.add_mem (hP.mem l) (fun x hx => hRc.trans (hD.lt_time hx).le)
      (((QuaternionBundle.Ends.isLate_of_isDetecting hD _).const_smul _).mono fun x hx =>
        hx.trans_le hRc)
  · rintro x (hx | hx)
    · exact (hc.time_le hx).trans (by linarith)
    · exact (hD.time_le hx).trans_eq (by rw [max_eq_left h0])
  · rw [hterm, Pi.add_apply, add_sub_cancel_left]
    exact hn l A hA x
  · rw [hterm, hbK l hl]
    exact (congrArg _ (zero_smul ℝ _)).trans (add_zero _)
  · exact (PerturbationSpace.isLocalOver_perturbation hD.isLocalOver _).mono fun x y h => by
      rw [h]

/-- **Regular families** in a class of equations with unique continuation, near a given family.
They differ from it soon after the time from which on it is cylindrical. -/
theorem Family.IsIn.exists_isRegularTo_after (hP : P.IsIn W Q 𝒟) (hc : P.IsCylindricalAfter W c)
    (h0 : 0 ≤ c) (hRc : R ≤ c) (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hU : IsOpen U) (hUc : IsCompact (closure U)) (hV : IsOpen V) (hUV : frontier U ⊆ V)
    (hk : k ≤ 1) (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) :
    ∃ P' : Family F Λ, P'.IsIn W Q 𝒟 ∧ P'.IsCylindricalAfter W (c + 2) ∧
      (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, P'.AgreesAt l P l) ∧ ∀ x,
        (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k := by
  obtain ⟨P', h1, h2, -, -, h3⟩ :=
    hP.exists_isRegularTo_near hc h0 hRc h𝒟 hM hN h𝓣 hU hUc hV hUV hk hr one_pos
  exact ⟨P', h1, h2, h3⟩

end Regular

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Near `ℱ` the family looks like a complete one: it is regular up to the dimension one, and the
dimensions of its solutions, together with the parameters, are at least one. -/
structure Family.IsCompleteAlong (P : Family F Λ) (W : F.Ends N ε) (ℱ : Filter Λ) : Prop where
  eventually_isRegularTo : ∀ᶠ l in ℱ, ∀ x : ∀ k, (N k).CriticalClass,
    (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 = l} 1
  hasDimensionsAlong : P.HasDimensionsAlong W ℱ 1

/-- **Families can be made complete** by a change over a compact set of parameters. -/
theorem Family.IsIn.exists_isComplete [FiniteDimensional ℝ Λ] [SigmaCompactSpace M] [T2Space M]
    {P₀ : Family F Λ} (hP₀ : P₀.IsIn W Q 𝒟) (hc : P₀.IsCylindricalAfter W c)
    (h0 : 0 ≤ c) (hRc : R ≤ c) (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h : P₀.IsCompleteAlong W (cocompact Λ)) : ∃ P : Family F Λ, P.IsIn W Q 𝒟 ∧
      P.IsCylindricalAfter W (c + 2) ∧ P.IsComplete W ∧ ∀ᶠ l in cocompact Λ, P.AgreesAt l P₀ l := by
  obtain ⟨K, hK, h2⟩ := hasBasis_cocompact.eventually_iff.1 h.eventually_isRegularTo
  obtain ⟨b, hb⟩ := hK.isBounded.subset_ball 0
  have hU : IsOpen (Metric.ball (0 : Λ) b) := Metric.isOpen_ball
  obtain ⟨P, hP, hPc, ⟨K', hK'U, hK', hPP⟩, hPr⟩ := hP₀.exists_isRegularTo_after hc h0 hRc h𝒟 hM hN
    h𝓣 hU ((isCompact_closedBall 0 b).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall) hK.isClosed.isOpen_compl
    (fun l hl hl' => (hU.frontier_eq ▸ hl).2 (hb hl')) le_rfl fun x z hz =>
      h2 hz.2.2 x z ⟨hz.1, hz.2.1, rfl⟩
  have h3 : ∀ᶠ l in cocompact Λ, P.AgreesAt l P₀ l := hasBasis_cocompact.eventually_iff.2
    ⟨K', hK', fun l hl => hPP l hl⟩
  refine ⟨P, hP, hPc, ⟨fun x z hz => ?_, h.hasDimensionsAlong.congr (hP.fixedTerm_eq.trans
    hP₀.fixedTerm_eq.symm) h3⟩, h3⟩
  by_cases hzU : z.1 ∈ Metric.ball 0 b
  · exact hPr x z ⟨hz.1, hz.2, subset_closure hzU⟩
  · have h4 : (P.problem fun _ _ => ()).AgreesNear (P₀.problem fun _ _ => ()) z.1 := by
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds fun hz' => hzU (hK'U hz')] with l hl
      exact ⟨(hPP l hl).1, (hPP l hl).2, rfl⟩
    exact fun L hL hF hd => h2 (fun hz' => hzU (hb hz')) x z ⟨h4.isSolution hz.1, hz.2, rfl⟩ L
      (h4.isLinearization hL) hF hd

/-- **Single data can be made complete** by a small change of the term. -/
theorem Family.IsIn.exists_isComplete_near [SigmaCompactSpace M] [T2Space M] {P₀ : Family F Unit}
    (hP₀ : P₀.IsIn W Q 𝒟) (hc : P₀.IsCylindricalAfter W c) (h0 : 0 ≤ c) (hRc : R ≤ c)
    (h𝒟 : W.IsContinuationClass 𝒟 R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) {δ : ℝ}
    (hδ : 0 < δ) : ∃ P : Family F Unit, P.IsIn W Q 𝒟 ∧ P.IsCylindricalAfter W (c + 2) ∧
      P.IsComplete W ∧ P.metric = P₀.metric ∧
      ∀ A, F.IsConnection A → ∀ x, ‖P.term () A x - P₀.term () A x‖ ≤ δ := by
  obtain ⟨P, h1, h2, h3, h4, -, h5⟩ := hP₀.exists_isRegularTo_near hc h0 hRc h𝒟 hM hN h𝓣
    (U := univ) (V := ∅) (k := 1) isOpen_univ (isCompact_univ.of_isClosed_subset isClosed_closure
      (subset_univ _)) isOpen_empty (by simp) le_rfl (fun x z hz => hz.2.2.elim) hδ
  refine ⟨P, h1, h2, ⟨fun x z hz => h5 x z ⟨hz.1, hz.2, subset_closure (mem_univ _)⟩,
    fun ι l z hz => ?_⟩, h3, h4 ()⟩
  rw [cocompact_eq_bot] at hz
  exact (l.neBot.ne (map_eq_bot_iff.1 (le_bot_iff.1 hz))).elim

end FurtherProofs.Orbifold
