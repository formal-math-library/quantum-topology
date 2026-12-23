import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Transport

/-!
# Turns along paths

Along a path of maps without zeros of a circle a lift to spinors of the first map is carried to
one of the last; the turns of its factor against a given lift of the last map add up when paths
are composed, change sign when a path is reversed, and are zero when the maps and the lifts extend
over the disc.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.IsTurn n s s' k`: along `n` from `s` the turns against `s'` are
  `k`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.concatPath`: one path after the
  other.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.IsTurn.trans`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.IsTurn.symm`.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_isTurn`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.isTurn_disc`. -/

open Set Function Metric FloerAnalysis FloerAnalysis.SpinClass EulerVect PoleDegree

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

/-- Along the path `n` of maps of a circle the lift `s` is carried to a lift whose factor against
`s'` turns `k` times. -/
def IsTurn (n : ℝ → Circle → ℝ × ℂ) (s s' : Circle → ℂ × ℂ) (k : ℤ) : Prop :=
  ∃ T : ℝ × Circle → ℂ × ℂ, ContinuousOn T (Icc 0 1 ×ˢ univ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, IsSpinor (n τ z) (T (τ, z)) ∧ T (τ, z) ≠ 0) ∧
    (∀ z, T (0, z) = s z) ∧
    Winds (fun θ => spinorFactor (s' (Circle.exp θ)) (T (1, Circle.exp θ))) k

/-- The second path after the first. -/
def concatPath {Z V : Type*} (p q : ℝ → Z → V) (τ : ℝ) : Z → V :=
  if τ ≤ 1 / 2 then p (2 * τ) else q (2 * τ - 1)

/-- One path after another is continuous. -/
theorem continuousOn_concatPath {Z V : Type*} [TopologicalSpace Z] [TopologicalSpace V]
    {p q : ℝ → Z → V} {U : Set (ℝ × Z)}
    {Up Uq : Set (ℝ × Z)}
    (hUp : ∀ x ∈ U, x.1 ≤ 1 / 2 → (2 * x.1, x.2) ∈ Up)
    (hUq : ∀ x ∈ U, 1 / 2 ≤ x.1 → (2 * x.1 - 1, x.2) ∈ Uq)
    (hp : ContinuousOn (uncurry p) Up) (hq : ContinuousOn (uncurry q) Uq)
    (he : ∀ x ∈ U, x.1 = 1 / 2 → p 1 x.2 = q 0 x.2) :
    ContinuousOn (uncurry (concatPath p q)) U := by
  have : uncurry (concatPath p q) = fun x : ℝ × Z =>
      if x.1 ≤ 1 / 2 then p (2 * x.1) x.2 else q (2 * x.1 - 1) x.2 := by
    funext x
    simp only [uncurry, concatPath]
    split <;> rfl
  rw [this]
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro x ⟨hx, hf⟩
    have h : x.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hf
    rw [h]
    norm_num [he x hx h]
  · refine hp.comp (f := fun x : ℝ × Z => (2 * x.1, x.2)) (by fun_prop) fun x hx => hUp x hx.1 ?_
    exact closure_minimal (s := {x : ℝ × Z | x.1 ≤ 1 / 2}) (t := {x | x.1 ≤ 1 / 2})
      (fun _ h => h) (isClosed_le continuous_fst continuous_const) hx.2
  · refine hq.comp (f := fun x : ℝ × Z => (2 * x.1 - 1, x.2)) (by fun_prop)
      fun x hx => hUq x hx.1 ?_
    exact closure_minimal (s := {x : ℝ × Z | ¬x.1 ≤ 1 / 2}) (t := {x | 1 / 2 ≤ x.1})
      (fun _ h => (not_le.1 h).le) (isClosed_le continuous_const continuous_fst) hx.2

/-- The factor to a multiple of a spinor is the multiple of the factor. -/
theorem spinorFactor_smul (s s' : ℂ × ℂ) (c : ℂ) :
    spinorFactor s (c * s'.1, c * s'.2) = c * spinorFactor s s' := by
  simp only [spinorFactor]
  ring

/-- The inverse reverses the turns. -/
theorem winds_inv {g : ℝ → ℂ} {k : ℤ} (h : Winds g k) : Winds (fun θ => (g θ)⁻¹) (-k) := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  refine ⟨fun θ => -ℓ θ, hℓ.neg, fun θ => by rw [Complex.exp_neg, he], ?_⟩
  push_cast
  linear_combination -hn

/-- A multiple of a lift of a map by a number other than zero is a lift. -/
theorem isSpinor_mul {v : ℝ × ℂ} {s : ℂ × ℂ} (h : IsSpinor v s ∧ s ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    IsSpinor v (c * s.1, c * s.2) ∧ (c * s.1, c * s.2) ≠ 0 :=
  ⟨h.1.mul c, fun e => h.2 (Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst e)).resolve_left hc)
    ((mul_eq_zero.1 (congrArg Prod.snd e)).resolve_left hc))⟩

variable {n n' : ℝ → Circle → ℝ × ℂ} {s s' s'' : Circle → ℂ × ℂ} {k k' : ℤ}

/-- Only the maps over the unit interval count. -/
theorem IsTurn.congr (h : IsTurn n s s' k) (he : ∀ τ ∈ Icc (0 : ℝ) 1, n τ = n' τ) :
    IsTurn n' s s' k := by
  obtain ⟨T, hT, hTn, hT0, hk⟩ := h
  exact ⟨T, hT, fun τ hτ z => he τ hτ ▸ hTn τ hτ z, hT0, hk⟩

/-- **One path after another: the turns add up.** -/
theorem IsTurn.trans (h : IsTurn n s s' k) (h' : IsTurn n' s' s'' k')
    (hmeet : ∀ z, n 1 z = n' 0 z) (h0 : ∀ z, n 1 z ≠ 0) :
    IsTurn (concatPath n n') s s'' (k + k') := by
  obtain ⟨A, hA, hAn, hA0, hk⟩ := h
  obtain ⟨B, hB, hBn, hB0, hk'⟩ := h'
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hs' : ∀ z, IsSpinor (n 1 z) (s' z) ∧ s' z ≠ 0 := fun z => by
    rw [hmeet, ← hB0]
    exact hBn 0 h0m z
  set c : Circle → ℂ := fun z => spinorFactor (s' z) (A (1, z))
  have hA1 : Continuous fun z => A (1, z) := hA.comp_continuous
    (f := fun z : Circle => ((1 : ℝ), z)) (by fun_prop) fun z => ⟨h1m, mem_univ _⟩
  have hs'c : Continuous s' := by
    rw [show s' = fun z => B (0, z) from funext fun z => (hB0 z).symm]
    exact hB.comp_continuous (f := fun z : Circle => ((0 : ℝ), z)) (by fun_prop)
      fun z => ⟨h0m, mem_univ _⟩
  have hc : Continuous c := continuousOn_univ.1
    (continuousOn_spinorFactor hs'c.continuousOn hA1.continuousOn fun z _ => (hs' z).2)
  have hc0 : ∀ z, c z ≠ 0 := fun z => spinorFactor_ne_zero (h0 z) (hs' z).1 (hs' z).2
    (hAn 1 h1m z).1 (hAn 1 h1m z).2
  let B' : ℝ → Circle → ℂ × ℂ := fun τ z => (c z * (B (τ, z)).1, c z * (B (τ, z)).2)
  have hB' : ContinuousOn (uncurry B') (Icc 0 1 ×ˢ univ) :=
    ((hc.comp continuous_snd).continuousOn.mul hB.fst).prodMk
      ((hc.comp continuous_snd).continuousOn.mul hB.snd)
  refine ⟨fun x => concatPath (fun τ z => A (τ, z)) B' x.1 x.2, ?_, fun τ hτ z => ?_, fun z => ?_,
    ?_⟩
  · refine continuousOn_concatPath (Up := Icc 0 1 ×ˢ univ) (Uq := Icc 0 1 ×ˢ univ)
      (fun x hx h => ⟨⟨by linarith [hx.1.1], by linarith⟩, mem_univ _⟩)
      (fun x hx h => ⟨⟨by linarith, by linarith [hx.1.2]⟩, mem_univ _⟩) hA hB' fun x _ _ => ?_
    show A (1, x.2) = (c x.2 * (B (0, x.2)).1, c x.2 * (B (0, x.2)).2)
    rw [hB0]
    exact eq_spinorFactor (h0 _) (hs' _).1 (hs' _).2 (hAn 1 h1m _).1
  · show IsSpinor (concatPath n n' τ z) (concatPath (fun τ z => A (τ, z)) B' τ z) ∧
      concatPath (fun τ z => A (τ, z)) B' τ z ≠ 0
    by_cases h : τ ≤ 1 / 2
    · simp only [concatPath, if_pos h]
      exact hAn _ ⟨by linarith [hτ.1], by linarith⟩ z
    · simp only [concatPath, if_neg h]
      exact isSpinor_mul (hBn _ ⟨by linarith, by linarith [hτ.2]⟩ z) (hc0 z)
  · show concatPath _ _ 0 z = s z
    norm_num [concatPath, hA0]
  · convert hk.mul hk' using 2 with θ
    show spinorFactor _ (concatPath _ _ 1 _) = _
    norm_num [concatPath, B', c, spinorFactor_smul]

/-- **The reversed path: the turns change sign.** -/
theorem IsTurn.symm (h : IsTurn n s s' k) (hs' : Continuous s')
    (hs'n : ∀ z, IsSpinor (n 1 z) (s' z) ∧ s' z ≠ 0) (h0 : ∀ z, n 1 z ≠ 0) :
    IsTurn (fun τ => n (1 - τ)) s' s (-k) := by
  obtain ⟨A, hA, hAn, hA0, hk⟩ := h
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set c : Circle → ℂ := fun z => (spinorFactor (s' z) (A (1, z)))⁻¹
  have hA1 : Continuous fun z => A (1, z) := hA.comp_continuous
    (f := fun z : Circle => ((1 : ℝ), z)) (by fun_prop) fun z => ⟨h1m, mem_univ _⟩
  have hf0 : ∀ z, spinorFactor (s' z) (A (1, z)) ≠ 0 := fun z =>
    spinorFactor_ne_zero (h0 z) (hs'n z).1 (hs'n z).2 (hAn 1 h1m z).1 (hAn 1 h1m z).2
  have hc : Continuous c := (continuousOn_univ.1
    (continuousOn_spinorFactor hs'.continuousOn hA1.continuousOn fun z _ => (hs'n z).2)).inv₀ hf0
  have hc0 : ∀ z, c z ≠ 0 := fun z => inv_ne_zero (hf0 z)
  refine ⟨fun x => (c x.2 * (A (1 - x.1, x.2)).1, c x.2 * (A (1 - x.1, x.2)).2), ?_,
    fun τ hτ z => isSpinor_mul (hAn _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ z) (hc0 z),
    fun z => ?_, ?_⟩
  · have h' := hA.comp (f := fun x : ℝ × Circle => (1 - x.1, x.2))
      (s := Icc 0 1 ×ˢ univ) (by fun_prop)
      fun x hx => ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, mem_univ _⟩
    exact ((hc.comp continuous_snd).continuousOn.mul h'.fst).prodMk
      ((hc.comp continuous_snd).continuousOn.mul h'.snd)
  · have e := eq_spinorFactor (h0 z) (hs'n z).1 (hs'n z).2 (hAn 1 h1m z).1
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    show (c z * (A (1 - 0, z)).1, c z * (A (1 - 0, z)).2) = s' z
    rw [sub_zero, e1, e2, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hf0 z), one_mul, one_mul]
  · convert winds_inv hk using 2 with θ
    have hsz := hAn 0 (left_mem_Icc.2 zero_le_one) (Circle.exp θ)
    rw [hA0] at hsz
    show spinorFactor _ (c _ * (A (1 - 1, _)).1, c _ * (A (1 - 1, _)).2) = _
    rw [sub_self, hA0, spinorFactor_mul hsz.2]

/-- Along every path there are turns. -/
theorem exists_isTurn (hn : ContinuousOn (uncurry n) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, n τ z ≠ 0) (hs : Continuous s)
    (hsn : ∀ z, IsSpinor (n 0 z) (s z) ∧ s z ≠ 0) (hs' : Continuous s')
    (hs'n : ∀ z, IsSpinor (n 1 z) (s' z) ∧ s' z ≠ 0) : ∃ k, IsTurn n s s' k := by
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨T, hT, hTn, hT0⟩ :=
    exists_lift_family_circle hn h0 (left_mem_Icc.2 zero_le_one) hs hsn
  have hT1 : Continuous fun z => T (1, z) := hT.comp_continuous
    (f := fun z : Circle => ((1 : ℝ), z)) (by fun_prop) fun z => ⟨h1m, mem_univ _⟩
  have hc : Continuous fun z => spinorFactor (s' z) (T (1, z)) := continuousOn_univ.1
    (continuousOn_spinorFactor hs'.continuousOn hT1.continuousOn fun z _ => (hs'n z).2)
  obtain ⟨k, hk⟩ := exists_winds (g := fun θ => spinorFactor (s' (Circle.exp θ))
      (T (1, Circle.exp θ))) (hc.comp Circle.exp.continuous)
    (fun θ => spinorFactor_ne_zero (h0 1 h1m _) (hs'n _).1 (hs'n _).2 (hTn 1 h1m _).1
      (hTn 1 h1m _).2)
    fun θ => by simp only [Circle.periodic_exp θ]
  exact ⟨k, T, hT, hTn, hT0, hk⟩

/-- **A path that extends over the disc does not turn.** -/
theorem isTurn_disc {Φ : ℝ → ℂ → ℝ × ℂ}
    (hΦ : ContinuousOn (uncurry Φ) (Icc 0 1 ×ˢ closedBall 0 1))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, Φ τ w ≠ 0) {d₀ d₁ : ℂ → ℂ × ℂ}
    (hd₀ : ContinuousOn d₀ (closedBall 0 1))
    (hd₀n : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (Φ 0 w) (d₀ w) ∧ d₀ w ≠ 0)
    (hd₁ : ContinuousOn d₁ (closedBall 0 1))
    (hd₁n : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (Φ 1 w) (d₁ w) ∧ d₁ w ≠ 0) :
    IsTurn (fun τ z => Φ τ (z : ℂ)) (fun z => d₀ z) (fun z => d₁ z) 0 := by
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - u) * τ ∈ Icc (0 : ℝ) 1 :=
    fun u hu τ hτ => ⟨mul_nonneg (sub_nonneg.2 hu.2) hτ.1,
      mul_le_one₀ (sub_le_self _ hu.1) hτ.1 hτ.2⟩
  obtain ⟨T, hT, hTn, hrel⟩ := exists_lift_rel
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : ℂ) 1))
    (f := fun p : ℝ × (ℝ × ℂ) => Φ ((1 - p.1) * p.2.1) p.2.2)
    (hΦ.comp (f := fun p : ℝ × (ℝ × ℂ) => ((1 - p.1) * p.2.1, p.2.2))
      (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨hmem _ hp.1 _ hp.2.1, hp.2.2⟩)
    (fun p hp => h0 _ (hmem _ hp.1 _ hp.2.1) _ hp.2.2)
    (hd₀.comp continuous_snd.continuousOn fun p hp => hp.2)
    (fun p hp => by simpa using hd₀n p.2 hp.2)
  have hball : ∀ z : Circle, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by simp [Circle.norm_coe]
  have hTn' : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      IsSpinor (Φ τ w) (T (τ, w)) ∧ T (τ, w) ≠ 0 := fun τ hτ w hw => by
    simpa using hTn (τ, w) ⟨hτ, hw⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun x => T (x.1, (x.2 : ℂ)), hT.comp (f := fun x : ℝ × Circle => (x.1, (x.2 : ℂ)))
    (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨hx.1, hball _⟩,
    fun τ hτ z => hTn' τ hτ _ (hball z),
    fun z => hrel (0, (z : ℂ)) ⟨left_mem_Icc.2 zero_le_one, hball z⟩ fun u _ =>
      congrArg (fun v => Φ v (z : ℂ)) (by simp), ?_⟩
  have h := winds_of_ne_zero (g := fun w => spinorFactor (d₁ w) (T (1, w)))
    (continuousOn_spinorFactor hd₁ (hT.comp (f := fun w : ℂ => ((1 : ℝ), w)) (by fun_prop)
      fun w hw => ⟨h1m, hw⟩) fun w hw => (hd₁n w hw).2)
    fun w hw => spinorFactor_ne_zero (h0 1 h1m w hw) (hd₁n w hw).1 (hd₁n w hw).2
      (hTn' 1 h1m w hw).1 (hTn' 1 h1m w hw).2
  simpa only [Circle.coe_exp, rim] using h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
