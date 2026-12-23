import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.PlaneFamily.Straightening

/-!
# Families of compactly supported diffeomorphisms of the plane

Smale's theorem with parameters: a smooth family of diffeomorphisms of the plane, all with support
in one compact set and trivial outside a compact set of parameters, is joined to the constant
family at the identity; a member equal to the identity stays so all along.  In particular loops
of compactly supported diffeomorphisms of the plane contract.

## Main results

* `HandleCalculus.exists_endShearFamily`: what a straightening does far to the right is undone by
  two shears.
* `HandleCalculus.exists_isotopy_to_compactlySupportedFamily`: the theorem.
-/

noncomputable section

open Complex Set Filter Function
open scoped ContDiff Topology Manifold

namespace HandleCalculus

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A family of displacements `D` and increasing heights `h`, trivial outside a compact range, is
realised by a smooth family of diffeomorphisms equal to the identity on the left: two shears. -/
theorem exists_endShearFamily {D h : P → ℝ → ℝ} (hD : ContDiff ℝ ∞ fun q : P × ℝ => D q.1 q.2)
    (hh : ContDiff ℝ ∞ fun q : P × ℝ => h q.1 q.2) {Q B : ℝ} (hB : ∀ p y, |D p y| ≤ B)
    (hh' : ∀ p y, 0 < deriv (h p) y) (hout : ∀ p y, Q ≤ |y| → D p y = 0 ∧ h p y = y) (N : ℝ) :
    ∃ (C Ci : P → ℂ → ℂ) (M : ℝ), N ≤ M ∧ ContDiff ℝ ∞ (fun q : P × ℂ => C q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : P × ℂ => Ci q.1 q.2) ∧
      (∀ p z, Ci p (C p z) = z) ∧ (∀ p z, C p (Ci p z) = z) ∧
      (∀ p (z : ℂ), z.re ≤ N → C p z = z) ∧
      (∀ p (z : ℂ), M ≤ z.re → C p z = (z.re + D p z.im : ℝ) + (h p z.im : ℝ) * I) ∧
      ∀ p (z : ℂ), D p z.im = 0 → h p z.im = z.im → C p z = z := by
  have hsh : ∀ p, ContDiff ℝ ∞ (h p) := fun p => hh.comp (contDiff_const.prodMk contDiff_id)
  have hhd : ∀ p y, HasDerivAt (h p) (deriv (h p) y) y := fun p y =>
    ((hsh p).differentiable (by simp) y).hasDerivAt
  -- the inverse of the height
  have hend : ∀ {u : ℝ → ℝ}, Continuous u → (∀ y, Q ≤ |y| → u y = y) → Surjective u :=
    fun {u} hu he => Canon.surjective_of_eq_add (a := -|Q|) (b := |Q|) (c := 0) (d := 0) hu
      (fun y hy => by
        rw [he y (le_abs.2 (.inr (by linarith [le_abs_self Q]))), add_zero])
      fun y hy => by
        rw [he y (le_abs.2 (.inl (by linarith [le_abs_self Q]))), add_zero]
  obtain ⟨hi, hhism, hih, hhi⟩ := exists_inverse_increasingFamily hh hh' fun p =>
    hend (hsh p).continuous fun y hy => (hout p y hy).2
  -- the two profiles
  obtain ⟨c₁, hc₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff.continuous_deriv (n := ∞) (by simp)).continuousOn)
  have hc : ∀ x, |deriv Real.smoothTransition x| ≤ max c₁ 0 := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hc₁ x hx).trans (le_max_left _ _)
    · refine le_of_eq_of_le ?_ (le_max_right _ _)
      rcases not_and_or.1 hx with hx | hx
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 hx)] with u hu using
            Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
        simp [this.deriv_eq]
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 hx)] with u hu using
            Real.smoothTransition.one_of_one_le (le_of_lt hu)
        simp [this.deriv_eq]
  set B₀ := max B 0
  set Λ := max c₁ 0 * B₀ + 1
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hΛ : 0 < Λ := by positivity
  let α : ℝ → ℝ := fun x => Real.smoothTransition ((x - (N + 2)) / Λ)
  let β : ℝ → ℝ := fun x => Real.smoothTransition (x - N)
  have hα : ContDiff ℝ ∞ α :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hα0 : ∀ x ≤ N + 2, α x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hΛ.le)
  have hα1 : ∀ x, N + 2 + Λ ≤ x → α x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div hΛ).2 (by linarith))
  have hβ0 : ∀ x ≤ N, β x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ x, N + 1 ≤ x → β x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- the vertical shear
  let Y : P × ℝ → ℝ → ℝ := fun r y => y + β r.2 * (h r.1 y - y)
  have hYsm : ContDiff ℝ ∞ fun r : (P × ℝ) × ℝ => Y r.1 r.2 :=
    contDiff_snd.add ((hβ.comp (contDiff_snd.comp contDiff_fst)).mul
      ((hh.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub contDiff_snd))
  have hYd : ∀ r y, 0 < deriv (Y r) y := fun r y => by
    have hd : HasDerivAt (Y r) (1 + β r.2 * (deriv (h r.1) y - 1)) y :=
      (hasDerivAt_id' y).fun_add (((hhd r.1 y).fun_sub (hasDerivAt_id' y)).const_mul (β r.2))
    rw [hd.deriv]
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one (r.2 - N)) with h1 | h1
    · rw [show β r.2 = 1 from h1]
      linarith [hh' r.1 y]
    · linarith [mul_nonneg (Real.smoothTransition.nonneg (r.2 - N)) (hh' r.1 y).le,
        show β r.2 * (deriv (h r.1) y - 1) = β r.2 * deriv (h r.1) y - β r.2 by ring,
        show β r.2 < 1 from h1]
  obtain ⟨Yi, hYism, hYiY, hYYi⟩ := exists_inverse_increasingFamily hYsm hYd fun r =>
    hend (hYsm.comp (contDiff_const.prodMk contDiff_id)).continuous fun y hy => by
      simp [Y, (hout r.1 y hy).2]
  -- the horizontal shear
  let X : P × ℝ → ℝ → ℝ := fun r x => x + α x * D r.1 (hi r.1 r.2)
  have hXsm : ContDiff ℝ ∞ fun r : (P × ℝ) × ℝ => X r.1 r.2 :=
    contDiff_snd.add ((hα.comp contDiff_snd).mul
      (hD.comp ((contDiff_fst.comp contDiff_fst).prodMk (hhism.comp contDiff_fst))))
  have hXd : ∀ r x, 0 < deriv (X r) x := fun r x => by
    set d := D r.1 (hi r.1 r.2)
    have hda : deriv α x = deriv Real.smoothTransition ((x - (N + 2)) / Λ) / Λ := by
      have := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp
        x (((hasDerivAt_id' x).sub_const (N + 2)).div_const Λ)
      exact this.deriv.trans (by ring)
    have hd : HasDerivAt (X r) (1 + deriv α x * d) x :=
      (hasDerivAt_id' x).fun_add ((hα.differentiable (by simp) x).hasDerivAt.mul_const d)
    rw [hd.deriv, hda, div_mul_eq_mul_div]
    have hbd : |deriv Real.smoothTransition ((x - (N + 2)) / Λ) * d| < Λ := by
      rw [abs_mul]
      calc |deriv Real.smoothTransition ((x - (N + 2)) / Λ)| * |d|
          ≤ max c₁ 0 * B₀ := mul_le_mul (hc _) ((hB _ _).trans (le_max_left _ _))
            (abs_nonneg _) (le_max_right _ _)
        _ < Λ := lt_add_one _
    rw [show 1 + deriv Real.smoothTransition ((x - (N + 2)) / Λ) * d / Λ =
      (Λ + deriv Real.smoothTransition ((x - (N + 2)) / Λ) * d) / Λ by field_simp]
    exact div_pos (by linarith [(abs_lt.1 hbd).1]) hΛ
  obtain ⟨Xi, hXism, hXiX, hXXi⟩ := exists_inverse_increasingFamily hXsm hXd fun r =>
    Canon.surjective_of_eq_add (a := N + 2) (b := N + 2 + Λ) (c := 0) (d := D r.1 (hi r.1 r.2))
      (hXsm.comp (contDiff_const.prodMk contDiff_id)).continuous
      (fun x hx => by simp [X, hα0 x hx]) fun x hx => by simp [X, hα1 x hx]
  let mk : ℝ → ℝ → ℂ := fun x y => (x : ℂ) + (y : ℂ) * I
  have hmk : ContDiff ℝ ∞ fun v : ℝ × ℝ => mk v.1 v.2 :=
    (ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hmkre : ∀ x y, (mk x y).re = x := fun x y => by simp [mk]
  have hmkim : ∀ x y, (mk x y).im = y := fun x y => by simp [mk]
  have hmkeq : ∀ z : ℂ, mk z.re z.im = z := fun z => re_add_im z
  let C : P → ℂ → ℂ := fun p z =>
    mk (X (p, Y (p, z.re) z.im) z.re) (Y (p, z.re) z.im)
  let Ci : P → ℂ → ℂ := fun p z =>
    mk (Xi (p, z.im) z.re) (Yi (p, Xi (p, z.im) z.re) z.im)
  have hre : ContDiff ℝ ∞ fun q : P × ℂ => q.2.re := reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun q : P × ℂ => q.2.im := imCLM.contDiff.comp contDiff_snd
  refine ⟨C, Ci, N + 2 + Λ, by linarith, ?_, ?_, fun p z => ?_, fun p z => ?_, fun p z hz => ?_,
    fun p z hz => ?_, fun p z hD0 hh0 => ?_⟩
  · have hy : ContDiff ℝ ∞ fun q : P × ℂ => Y (q.1, q.2.re) q.2.im :=
      hYsm.comp ((contDiff_fst.prodMk hre).prodMk him)
    exact hmk.comp ((hXsm.comp ((contDiff_fst.prodMk hy).prodMk hre)).prodMk hy)
  · have hx : ContDiff ℝ ∞ fun q : P × ℂ => Xi (q.1, q.2.im) q.2.re :=
      hXism.comp ((contDiff_fst.prodMk him).prodMk hre)
    exact hmk.comp (hx.prodMk (hYism.comp ((contDiff_fst.prodMk hx).prodMk him)))
  · simp only [C, Ci, hmkre, hmkim, hXiX, hYiY, hmkeq]
  · simp only [C, Ci, hmkre, hmkim, hXXi, hYYi, hmkeq]
  · have hY0 : Y (p, z.re) z.im = z.im := by simp [Y, hβ0 _ hz]
    simp only [C, hY0, X, hα0 z.re (by linarith), zero_mul, add_zero, hmkeq]
  · have hY1 : Y (p, z.re) z.im = h p z.im := by simp [Y, hβ1 z.re (by linarith)]
    simp only [C, hY1, X, hα1 _ hz, one_mul, hih]
    rfl
  · have hY2 : Y (p, z.re) z.im = z.im := by simp [Y, hh0]
    have hhi2 : hi p z.im = z.im := by
      have := hih p z.im
      rwa [hh0] at this
    simp only [C, hY2, X, hhi2, hD0, mul_zero, add_zero, hmkeq]

/-- **Smale's theorem with parameters.** A smooth family of diffeomorphisms of the plane, equal
to the identity outside one compact set and outside a compact set of parameters, is joined to the
constant family at the identity; members equal to the identity stay so. -/
theorem exists_isotopy_to_compactlySupportedFamily {f fi : P → ℂ → ℂ}
    (hf : ContDiff ℝ ∞ fun q : P × ℂ => f q.1 q.2)
    (hfi : ContDiff ℝ ∞ fun q : P × ℂ => fi q.1 q.2) (hl : ∀ p, LeftInverse (fi p) (f p))
    {K : Set ℂ} (hK : IsCompact K) (hfK : ∀ p, ∀ z ∉ K, f p z = z)
    {S : Set P} (hS : IsCompact S) (hfS : ∀ p ∉ S, ∀ z, f p z = z) :
    ∃ G Gi : ℝ → P → ℂ → ℂ,
      ContDiff ℝ ∞ (fun q : (ℝ × P) × ℂ => G q.1.1 q.1.2 q.2) ∧
      ContDiff ℝ ∞ (fun q : (ℝ × P) × ℂ => Gi q.1.1 q.1.2 q.2) ∧
      (∀ t p z, Gi t p (G t p z) = z) ∧ (∀ t p z, G t p (Gi t p z) = z) ∧
      (∀ p z, G 0 p z = z) ∧ (∀ p, G 1 p = f p) ∧
      (∀ p, (∀ z, f p z = z) → ∀ t z, G t p z = z) ∧
      ∃ L, IsCompact L ∧ ∀ t p, ∀ z ∉ L, G t p z = z := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 0 + 1
  have hR : 1 ≤ R := by linarith [le_max_right R₀ 0]
  have hfar : ∀ p (z : ℂ), max R₀ 0 < ‖z‖ → f p z = z ∧ fi p z = z := fun p z hz => by
    have hn : z ∉ K := fun h => by
      have := hR₀ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R₀ 0]
    exact ⟨hfK p z hn, by conv_lhs => rw [← hfK p z hn]; exact hl p z⟩
  have hbox : ∀ z : ℂ, R ≤ |z.re| ∨ R ≤ |z.im| → max R₀ 0 < ‖z‖ := fun z hz => by
    rcases hz with hz | hz
    · linarith [abs_re_le_norm z]
    · linarith [abs_im_le_norm z]
  have hfsl : ∀ p, ContDiff ℝ ∞ (f p) := fun p => hf.comp (contDiff_const.prodMk contDiff_id)
  have hfisl : ∀ p, ContDiff ℝ ∞ (fi p) := fun p => hfi.comp (contDiff_const.prodMk contDiff_id)
  have hfd : ∀ p z, HasFDerivAt (f p) (fderiv ℝ (f p) z) z := fun p z =>
    ((hfsl p).differentiable (by simp) z).hasFDerivAt
  -- the velocity of the images of horizontal lines
  let v : P × ℂ → ℂ := fun q => fderiv ℝ (f q.1) (fi q.1 q.2) 1
  have hvsm : ContDiff ℝ ∞ v :=
    (ContDiff.fderiv (f := fun q : P × ℂ => f q.1) (n := ∞) (m := ∞)
      (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) hfi (by simp)).clm_apply
      contDiff_const
  have hv0 : ∀ q, v q ≠ 0 := fun q e => by
    obtain ⟨p, z⟩ := q
    have := (((hfisl p).differentiable (by simp) (f p (fi p z))).hasFDerivAt.comp (fi p z)
      (hfd p (fi p z))).unique ((hl p).comp_eq_id ▸ hasFDerivAt_id (fi p z))
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) this
    simp [v] at this e
    simp [e] at this
  have hv1 : ∀ p (z : ℂ), max R₀ 0 < ‖z‖ → v (p, z) = 1 := fun p z hz => by
    have : f p =ᶠ[𝓝 z] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw using
        (hfar p w hw).1
    show fderiv ℝ (f p) (fi p z) 1 = 1
    rw [(hfar p z hz).2, this.fderiv_eq, fderiv_id]
    rfl
  obtain ⟨θ₀, hθ₀, hexp₀⟩ := Canon.exists_continuous_log hvsm.continuous hv0
  let θ : P → ℂ → ℂ := fun p z => θ₀ (p, z) - θ₀ (p, R)
  have hRn : max R₀ 0 < ‖(R : ℂ)‖ := hbox _ (.inl (by simp [le_abs_self]))
  have hexp : ∀ p z, exp (θ p z) = v (p, z) := fun p z => by
    rw [exp_sub, hexp₀, hexp₀, hv1 p _ hRn, div_one]
  have hθc : Continuous fun q : P × ℂ => θ q.1 q.2 :=
    hθ₀.sub (hθ₀.comp (continuous_fst.prodMk continuous_const))
  have hθsm : ContDiff ℝ ∞ fun q : P × ℂ => θ q.1 q.2 :=
    Canon.contDiff_of_exp_eq hθc hvsm fun q => hexp q.1 q.2
  -- a logarithm of one is constant on connected sets
  have hconst : ∀ p {s : Set ℂ}, IsPreconnected s → (∀ z ∈ s, v (p, z) = 1) →
      ∀ {a b}, a ∈ s → b ∈ s → θ p a = θ p b := fun p {s} hs hs1 {a b} ha hb => by
    by_contra hne
    have hd : ∀ z ∈ s, ∃ n : ℤ, θ p z = n * (2 * Real.pi * I) := fun z hz =>
      exp_eq_one_iff.1 ((hexp p z).trans (hs1 z hz))
    obtain ⟨m, hm⟩ := hd a ha
    obtain ⟨n, hn⟩ := hd b hb
    have hmn : m ≠ n := fun e => hne (by rw [hm, hn, e])
    have hcont : ContinuousOn (fun w => (θ p w).im / (2 * Real.pi)) s :=
      ((continuous_im.comp (hθc.comp (continuous_const.prodMk continuous_id))).div_const
        _).continuousOn
    have hval : ∀ z (k : ℤ), θ p z = k * (2 * Real.pi * I) →
        (θ p z).im / (2 * Real.pi) = k := fun z k e => by
      rw [e]
      simp
    have key : ∀ {c d : ℂ} {i j : ℤ}, c ∈ s → d ∈ s → θ p c = i * (2 * Real.pi * I) →
        θ p d = j * (2 * Real.pi * I) → i < j → False := fun {c d i j} hc hd' hci hdj hij => by
      have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      obtain ⟨w, hw, e⟩ := hs.intermediate_value hc hd' hcont
        (show (i : ℝ) + 1 / 2 ∈ Icc ((θ p c).im / (2 * Real.pi)) ((θ p d).im / (2 * Real.pi)) by
          rw [hval c i hci, hval d j hdj]
          constructor <;> linarith)
      obtain ⟨k, hk⟩ := hd w hw
      simp only [hval w k hk] at e
      rcases le_or_gt k i with hki | hki
      · have : (k : ℝ) ≤ i := by exact_mod_cast hki
        linarith
      · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hki
        linarith
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact key ha hb hm hn hlt
    · exact key hb ha hn hm hlt
  have hθ0 : ∀ p (z : ℂ), R ≤ |z.re| ∨ R ≤ |z.im| → θ p z = 0 := fun p z hz => by
    have hS : IsPreconnected ((fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) ''
        Ioi (max R₀ 0) ×ˢ univ) :=
      (isPreconnected_Ioi.prod isPreconnected_univ).image _ (by fun_prop)
    have hmem : ∀ w : ℂ, max R₀ 0 < ‖w‖ → w ∈ (fun q : ℝ × ℝ => (q.1 : ℂ) * exp (q.2 * I)) ''
        Ioi (max R₀ 0) ×ˢ univ := fun w hw =>
      ⟨(‖w‖, arg w), ⟨hw, mem_univ _⟩, norm_mul_exp_arg_mul_I w⟩
    rw [hconst p hS (fun w hw => ?_) (hmem z (hbox z hz)) (hmem _ hRn)]
    · simp [θ]
    · obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hw
      exact hv1 p _ (by simpa [norm_exp_ofReal_mul_I] using lt_of_lt_of_le hq (le_abs_self q.1))
  have hθid : ∀ p, (∀ z, f p z = z) → ∀ z, θ p z = 0 := fun p hp z => by
    have hvp : ∀ w, v (p, w) = 1 := fun w => by
      show fderiv ℝ (f p) (fi p w) 1 = 1
      rw [show f p = id from funext hp, fderiv_id]
      rfl
    rw [hconst p isPreconnected_univ (fun w _ => hvp w) (mem_univ z) (mem_univ (R : ℂ))]
    exact hθ0 p R (.inl (by simp [le_abs_self]))
  let θ' : ℝ × P → ℂ → ℂ := fun q z => (Canon.parameterCutoff q.1 : ℂ) * θ q.2 z
  have hθ'sm : ContDiff ℝ ∞ fun q : (ℝ × P) × ℂ => θ' q.1 q.2 :=
    (ofRealCLM.contDiff.comp (Canon.contDiff_parameterCutoff.comp
      (contDiff_fst.comp contDiff_fst))).mul
      (hθsm.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  obtain ⟨g, k, Q₀, N₀, hg, hk, hkg, hgk, hgtriv, hgfix, hgright, hgd⟩ :=
    exists_planeFieldFamily_straightening hθ'sm (R := R)
      (fun q z hz => by simp [θ', hθ0 q.2 z hz])
      ((isCompact_Icc (a := (-2 : ℝ)) (b := 3)).prod hS) (fun q hq z => by
        rw [mem_prod, not_and_or] at hq
        rcases hq with hq | hq
        · simp [θ', Canon.parameterCutoff_of_notMem hq]
        · simp [θ', hθid q.2 (hfS q.2 hq) z])
  have hgid : ∀ t p, (∀ z, f p z = z) → ∀ z, g (t, p) z = z := fun t p hp =>
    hgtriv (t, p) fun z => by simp [θ', hθid p hp z]
  set Q := max Q₀ R
  set N := max N₀ (Q + 1)
  have hQ : R ≤ Q := le_max_right _ _
  have hfix : ∀ s (z : ℂ), z.re ≤ -Q ∨ Q ≤ |z.im| → g s z = z := fun s z hz =>
    hgfix s z (hz.imp (fun h => by linarith [le_max_left Q₀ R])
      (fun h => by linarith [le_max_left Q₀ R]))
  -- the straightening ends at the given family
  have hg1 : ∀ p z, g (1, p) z = f p z := fun p z => by
    have hb : ∀ u : ℝ, HasDerivAt (fun x : ℝ => f p (z + x)) (exp (θ p (f p (z + u)))) u :=
      fun u => by
        rw [hexp]
        have := (hfd p (z + u)).comp_hasDerivAt u
          ((ofRealCLM.hasDerivAt (x := u)).const_add z)
        simpa [v, hl p (z + u), Function.comp_def] using this
    obtain ⟨κ, hκ⟩ : ∃ κ, LipschitzWith κ fun w => exp (θ p w) := by
      obtain ⟨κ, hκ⟩ := ((contDiff_exp.comp (hθsm.comp ((contDiff_const (c := p)).prodMk
          contDiff_id))).sub
        (contDiff_const (c := (1 : ℂ)))).lipschitzWith_of_hasCompactSupport
          (HasCompactSupport.intro
            ((isCompact_Icc (a := -R) (b := R)).reProdIm (isCompact_Icc (a := -R) (b := R)))
            fun w hw => by
              rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_le,
                not_le] at hw
              simp [hθ0 p w (hw.imp le_of_lt le_of_lt)]) (by simp)
      exact ⟨κ, LipschitzWith.of_dist_le_mul fun a b => by
        simpa [dist_eq_norm] using hκ.dist_le_mul a b⟩
    have hgd' : ∀ u : ℝ, HasDerivAt (fun x : ℝ => g (1, p) (z + x))
        (exp (θ p (g (1, p) (z + u)))) u := fun u => by
      simpa [θ'] using hgd (1, p) z u
    have := congrFun (Canon.integralCurve_unique hκ hgd' hb (t₀ := -|z.re| - Q) (by
      have hre : (z + ((-|z.re| - Q : ℝ) : ℂ)).re ≤ -Q := by
        simp
        linarith [le_abs_self z.re]
      rw [hfix _ _ (.inl hre),
        (hfar p _ (hbox _ (.inl (by rw [le_abs]; right; linarith)))).1])) 0
    simpa using this
  -- the right end
  let pt : ℝ → ℂ := fun y => (N : ℝ) + (y : ℂ) * I
  let D : ℝ × P → ℝ → ℝ := fun s y => (g s (pt y)).re - N
  let h : ℝ × P → ℝ → ℝ := fun s y => (g s (pt y)).im
  have hpt : ContDiff ℝ ∞ fun q : (ℝ × P) × ℝ => g q.1 (pt q.2) :=
    hg.comp (contDiff_fst.prodMk (contDiff_const.add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  have hD : ContDiff ℝ ∞ fun q : (ℝ × P) × ℝ => D q.1 q.2 :=
    (reCLM.contDiff.comp hpt).sub contDiff_const
  have hh : ContDiff ℝ ∞ fun q : (ℝ × P) × ℝ => h q.1 q.2 := imCLM.contDiff.comp hpt
  have hout : ∀ s y, Q ≤ |y| → D s y = 0 ∧ h s y = y := fun s y hy => by
    simp [D, h, hfix s (pt y) (.inr (by simpa [pt] using hy)), pt]
  have hright : ∀ s (z : ℂ), N ≤ z.re →
      g s z = ((z.re + D s z.im : ℝ) : ℂ) + (h s z.im : ℝ) * I := fun s z hz => by
    have e := hgright s (pt z.im) (by simp [pt, N]) (z.re - N) (by linarith)
    rw [show pt z.im + ((z.re - N : ℝ) : ℂ) = z by apply Complex.ext <;> simp [pt]] at e
    rw [e]
    apply Complex.ext <;> simp [D, h]
    ring
  have hendpt : ∀ s, (∀ z : ℂ, Q ≤ z.re → g s z = z) → ∀ y, D s y = 0 ∧ h s y = y :=
    fun s hs y => by
      simp [D, h, hs (pt y) (by simp [pt]; linarith [le_max_right N₀ (Q + 1)]), pt]
  obtain ⟨B, hB⟩ : ∃ B, ∀ s y, |D s y| ≤ B := by
    obtain ⟨B, hB⟩ := (((isCompact_Icc (a := (-2 : ℝ)) (b := 3)).prod hS).prod
      (isCompact_Icc (a := -Q) (b := Q))).exists_bound_of_continuousOn hD.continuous.continuousOn
    refine ⟨max B 0, fun s y => ?_⟩
    by_cases hp : (s, y) ∈ (Icc (-2 : ℝ) 3 ×ˢ S) ×ˢ Icc (-Q) Q
    · exact (hB _ hp).trans (le_max_left _ _)
    · refine le_of_eq_of_le ?_ (le_max_right _ _)
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · rw [mem_prod, not_and_or] at hp
        have : ∀ z, g s z = z := by
          rcases hp with hp | hp
          · exact hgtriv s fun z => by simp [θ', Canon.parameterCutoff_of_notMem hp]
          · exact hgid s.1 s.2 (hfS s.2 hp)
        simp [(hendpt s (fun z _ => this z) y).1]
      · rw [mem_Icc, ← abs_le, not_le] at hp
        simp [(hout s y hp.le).1]
  have hh0 : ∀ s y, deriv (h s) y ≠ 0 := by
    intro s y₀ e
    set u := |D s y₀| + 1
    let r : ℝ → ℝ := fun η => (k s (((N + u : ℝ) : ℂ) + (η : ℂ) * I)).im
    have hrsm : ContDiff ℝ ∞ r :=
      imCLM.contDiff.comp (hk.comp (contDiff_const.prodMk (contDiff_const.add
        (ofRealCLM.contDiff.mul contDiff_const))))
    have hev : (fun y => r (h s y)) =ᶠ[𝓝 y₀] id := by
      filter_upwards [((hD.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousAt)
        |>.preimage_mem_nhds (Iio_mem_nhds (show D s y₀ < u by linarith [le_abs_self (D s y₀)]))]
        with y hy
      show r (h s y) = y
      set w : ℂ := ((N + u - D s y : ℝ) : ℂ) + (y : ℂ) * I
      have hw : g s w = ((N + u : ℝ) : ℂ) + (h s y : ℂ) * I := by
        rw [hright s w (by simp [w]; linarith [show D s y < u from hy])]
        simp [w]
      show (k s _).im = y
      rw [← hw, hkg]
      simp [w]
    have := ((hrsm.differentiable (by simp) (h s y₀)).hasDerivAt.comp y₀
      ((show ContDiff ℝ ∞ (h s) from hh.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) y₀).hasDerivAt).unique ((hasDerivAt_id y₀).congr_of_eventuallyEq hev)
    simp [e] at this
  have hh' : ∀ s y, 0 < deriv (h s) y := fun s y => by
    have hc : Continuous (deriv (h s)) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).continuous_deriv (by simp)
    set y₁ := |y| + |Q| + 1
    have h1 : deriv (h s) y₁ = 1 := by
      have : h s =ᶠ[𝓝 y₁] id := by
        filter_upwards [Ioi_mem_nhds (show Q < y₁ by
          linarith [abs_nonneg y, le_abs_self Q])] with w hw using
            (hout s w (le_abs.2 (.inl (le_of_lt hw)))).2
      rw [this.deriv_eq, deriv_id]
    rcases lt_or_gt_of_ne (hh0 s y) with hlt | hlt
    · obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ y) (mem_univ y₁)
        hc.continuousOn (show (0 : ℝ) ∈ Icc (deriv (h s) y) (deriv (h s) y₁) by
          rw [h1]; exact ⟨hlt.le, zero_le_one⟩)
      exact absurd hw (hh0 s w)
    · exact hlt
  obtain ⟨C, Ci, M, hNM, hC, hCi, hCiC, hCCi, hCleft, hCright, hCid⟩ :=
    exists_endShearFamily hD hh hB hh' hout N
  have hCfix : ∀ s z, C s z = z → Ci s z = z := fun s z e => by
    conv_lhs => rw [← e]
    exact hCiC s z
  have hq : ContDiff ℝ ∞ fun q : (ℝ × P) × ℂ => q.1 := contDiff_fst
  refine ⟨fun t p z => Ci (t, p) (g (t, p) z), fun t p z => k (t, p) (C (t, p) z),
    hCi.comp (hq.prodMk hg), hk.comp (hq.prodMk hC),
    fun t p z => (congrArg (k (t, p)) (hCCi _ _)).trans (hkg _ z),
    fun t p z => (congrArg (Ci (t, p)) (hgk _ _)).trans (hCiC _ z), fun p z => ?_,
    fun p => funext fun z => ?_, fun p hp t z => ?_,
    Icc (-Q) M ×ℂ Icc (-Q) Q, isCompact_Icc.reProdIm isCompact_Icc, fun t p z hz => ?_⟩
  · have h0 : ∀ w, g ((0 : ℝ), p) w = w := hgtriv _ fun w => by simp [θ']
    show Ci (0, p) (g (0, p) z) = z
    rw [h0]
    have := hendpt _ (fun w _ => h0 w) z.im
    exact hCfix _ z (hCid _ z this.1 this.2)
  · show Ci (1, p) (g (1, p) z) = f p z
    rw [hg1]
    have hfR : ∀ w : ℂ, Q ≤ w.re → g ((1 : ℝ), p) w = w := fun w hw => by
      rw [hg1, (hfar p w (hbox w (.inl (by rw [le_abs]; left; linarith)))).1]
    have := hendpt _ hfR (f p z).im
    exact hCfix _ _ (hCid _ _ this.1 this.2)
  · show Ci (t, p) (g (t, p) z) = z
    rw [hgid t p hp]
    have := hendpt _ (fun w _ => hgid t p hp w) z.im
    exact hCfix _ z (hCid _ z this.1 this.2)
  · rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hz
    show Ci (t, p) (g (t, p) z) = z
    rcases hz with (hz | hz) | hz
    · rw [hfix _ z (.inl hz.le)]
      exact hCfix _ z (hCleft _ z (by linarith [le_max_right N₀ (Q + 1)]))
    · rw [hright _ z (by linarith), ← hCright _ z hz.le, hCiC]
    · rw [hfix _ z (.inr hz.le)]
      exact hCfix _ z (hCid _ z (hout _ _ hz.le).1 (hout _ _ hz.le).2)

end HandleCalculus
