import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.PlaneFamily.Shear

/-!
# Straightening a family of plane fields

Fields `exp (θ p)` on the plane, depending smoothly on a parameter and equal to `1` outside a
square and outside a compact set of parameters, are straightened by a smooth family of
diffeomorphisms of the plane: starting on a vertical line left of the square, follow the flow.
Where the field is constant `1` for a parameter, that member of the family is the identity.
-/

noncomputable section

open Complex Set Filter Function
open scoped ContDiff Topology Manifold

namespace HandleCalculus

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The flow of a family of fields `exp (θ p)` which are `1` outside a square and outside a
compact set of parameters, with its group law and the lines along which it is a translation. -/
theorem exists_fieldFamilyFlow {θ : P → ℂ → ℂ} (hθ : ContDiff ℝ ∞ fun q : P × ℂ => θ q.1 q.2)
    {R : ℝ} (hθR : ∀ p (z : ℂ), R ≤ |z.re| ∨ R ≤ |z.im| → θ p z = 0)
    {K : Set P} (hK : IsCompact K) (hθK : ∀ p ∉ K, ∀ z, θ p z = 0) :
    ∃ φ : P → ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun q : P × ℝ × ℂ => φ q.1 q.2.1 q.2.2) ∧
      (∀ p z, φ p 0 z = z) ∧ (∀ p a b z, φ p (a + b) z = φ p a (φ p b z)) ∧
      (∀ p z u, HasDerivAt (fun x => φ p x z) (exp (θ p (φ p u z))) u) ∧
      ∀ p (q : ℂ) (a b : ℝ), a < 0 → 0 < b → (∀ u ∈ Ioo a b, θ p (q + u) = 0) →
        ∀ u ∈ Ioo a b, φ p u q = q + u := by
  let W : P × ℂ → P × ℂ := fun q => (0, exp (θ q.1 q.2))
  have hWsm : ContDiff ℝ ∞ W := contDiff_const.prodMk (contDiff_exp.comp hθ)
  have hWc : HasCompactSupport fun q => W q - (0, 1) := by
    refine HasCompactSupport.intro
      (hK.prod ((isCompact_Icc (a := -R) (b := R)).reProdIm (isCompact_Icc (a := -R) (b := R))))
      fun q hq => ?_
    rw [mem_prod, not_and_or] at hq
    rcases hq with hq | hq
    · simp [W, hθK q.1 hq]
    · rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, ← abs_le, ← abs_le, not_le, not_le] at hq
      simp [W, hθR q.1 q.2 (hq.imp le_of_lt le_of_lt)]
  have hW' : ContDiff ℝ ∞ fun q => W q - ((0 : P), (1 : ℂ)) := hWsm.sub contDiff_const
  obtain ⟨κ, hκ⟩ : ∃ κ, LipschitzWith κ W := by
    obtain ⟨κ, hκ⟩ := hW'.lipschitzWith_of_hasCompactSupport hWc (by simp)
    exact ⟨κ, LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_eq_norm] using hκ.dist_le_mul a b⟩
  obtain ⟨C, hC⟩ := hWc.exists_bound_of_continuous hW'.continuous
  obtain ⟨Φ, hΦ, hΦ0, hΦadd, hΦd⟩ := Canon.exists_smoothFlow hκ
    (L := Real.toNNReal C + ‖((0 : P), (1 : ℂ))‖₊) (fun q => by
      rw [NNReal.coe_add, coe_nnnorm]
      refine (sub_le_iff_le_add.1 ((norm_sub_norm_le _ _).trans (hC q))).trans ?_
      gcongr
      exact Real.le_coe_toNNReal C) hWsm
  have hfst : ∀ u q, (Φ u q).1 = q.1 := fun u q => by
    have hd : ∀ x, HasDerivAt (fun x => (Φ x q).1) 0 x := fun x =>
      (ContinuousLinearMap.fst ℝ P ℂ).hasFDerivAt.comp_hasDerivAt x (hΦd q x)
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
      u 0
    simpa [hΦ0] using this
  let φ : P → ℝ → ℂ → ℂ := fun p u z => (Φ u (p, z)).2
  have hpair : ∀ p u z, Φ u (p, z) = (p, φ p u z) := fun p u z => Prod.ext (hfst u (p, z)) rfl
  have hφd : ∀ p z u, HasDerivAt (fun x => φ p x z) (exp (θ p (φ p u z))) u := fun p z u => by
    have := (ContinuousLinearMap.snd ℝ P ℂ).hasFDerivAt.comp_hasDerivAt u (hΦd (p, z) u)
    rwa [hpair] at this
  refine ⟨φ, contDiff_snd.comp (hΦ.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))), fun p z => by simp [φ, hΦ0],
    fun p a b z => ?_, hφd, fun p q a b ha hb h => ?_⟩
  · show (Φ (a + b) (p, z)).2 = _
    rw [hΦadd, hpair p b z]
  · have hvL : LipschitzWith κ fun w => exp (θ p w) := LipschitzWith.of_dist_le_mul fun x y => by
      simpa [W, Prod.dist_eq] using hκ.dist_le_mul (p, x) (p, y)
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ w => exp (θ p w)) (s := fun _ => univ)
      (fun _ _ => hvL.lipschitzOnWith) (t₀ := 0) ⟨ha, hb⟩
      (fun u _ => ⟨hφd p q u, mem_univ _⟩) (fun u hu => ⟨?_, mem_univ _⟩) (by simp [φ, hΦ0])
    rw [h u hu, exp_zero]
    simpa using (ofRealCLM.hasDerivAt (x := u)).const_add q

/-- A family of fields `exp (θ p)` which are `1` outside a square and outside a compact set of
parameters is straightened by a smooth family of diffeomorphisms of the plane, which fix what is
left of, above or below the square and commute with translations far to the right. -/
theorem exists_planeFieldFamily_straightening {θ : P → ℂ → ℂ}
    (hθ : ContDiff ℝ ∞ fun q : P × ℂ => θ q.1 q.2) {R : ℝ}
    (hθR : ∀ p (z : ℂ), R ≤ |z.re| ∨ R ≤ |z.im| → θ p z = 0)
    {K : Set P} (hK : IsCompact K) (hθK : ∀ p ∉ K, ∀ z, θ p z = 0) :
    ∃ (g k : P → ℂ → ℂ) (Q N : ℝ), ContDiff ℝ ∞ (fun q : P × ℂ => g q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : P × ℂ => k q.1 q.2) ∧ (∀ p z, k p (g p z) = z) ∧
      (∀ p z, g p (k p z) = z) ∧ (∀ p, (∀ z, θ p z = 0) → ∀ z, g p z = z) ∧
      (∀ p (z : ℂ), z.re ≤ -Q ∨ Q ≤ |z.im| → g p z = z) ∧
      (∀ p (z : ℂ), N ≤ z.re → ∀ u : ℝ, 0 ≤ u → g p (z + u) = g p z + u) ∧
      ∀ p (z : ℂ) (u : ℝ),
        HasDerivAt (fun x : ℝ => g p (z + x)) (exp (θ p (g p (z + u)))) u := by
  obtain ⟨φ, hφsm, hφ0, hφadd, hφd, hline⟩ := exists_fieldFamilyFlow hθ hθR hK hθK
  set Q := max R 0 + 1
  have hRQ : R < Q := by linarith [le_max_left R 0]
  have hQ : 0 < Q := by linarith [le_max_right R 0]
  have hleft : ∀ p (q : ℂ) (u : ℝ), q.re ≤ -Q → u ≤ 0 → φ p u q = q + u := fun p q u hq hu =>
    hline p q (u - 1) (Q - R) (by linarith) (by linarith)
      (fun x hx => hθR _ _ (.inl (le_abs.2 (.inr (by simp; linarith [hx.2]))))) u
      ⟨by linarith, by linarith⟩
  have hright : ∀ p (q : ℂ) (u : ℝ), Q ≤ q.re → 0 ≤ u → φ p u q = q + u := fun p q u hq hu =>
    hline p q (R - Q) (u + 1) (by linarith) (by linarith)
      (fun x hx => hθR _ _ (.inl (le_abs.2 (.inl (by simp; linarith [hx.1]))))) u
      ⟨by linarith, by linarith⟩
  have houter : ∀ p (q : ℂ) (u : ℝ), Q ≤ |q.im| → φ p u q = q + u := fun p q u hq =>
    hline p q (-|u| - 1) (|u| + 1) (by linarith [abs_nonneg u]) (by linarith [abs_nonneg u])
      (fun x _ => hθR _ _ (.inr (by simp; linarith))) u
      ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  let start : ℂ → ℂ := fun z => (-Q : ℝ) + (z.im : ℂ) * I
  let g : P → ℂ → ℂ := fun p z => φ p (z.re + Q) (start z)
  have hstart : ∀ z : ℂ, start z + ((z.re + Q : ℝ) : ℂ) = z := fun z => by
    apply Complex.ext <;> simp [start]
  have hg : ContDiff ℝ ∞ fun q : P × ℂ => g q.1 q.2 :=
    hφsm.comp (contDiff_fst.prodMk (((reCLM.contDiff.comp contDiff_snd).add contDiff_const).prodMk
      (contDiff_const.add ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_snd)).mul
        contDiff_const))))
  have hgadd : ∀ p z (u : ℝ), g p (z + u) = φ p u (g p z) := fun p z u => by
    show φ p _ _ = φ p u (φ p _ _)
    rw [← hφadd, show start (z + u) = start z by simp [start],
      show (z + u).re + Q = u + (z.re + Q) by simp; ring]
  have hfix : ∀ p (z : ℂ), z.re ≤ -Q ∨ Q ≤ |z.im| → g p z = z := by
    rintro p z (hz | hz)
    · rw [show g p z = _ from hleft p (start z) (z.re + Q) (by simp [start]) (by linarith), hstart]
    · rw [show g p z = _ from houter p (start z) (z.re + Q) (by simpa [start] using hz), hstart]
  have htrivial : ∀ p, (∀ z, θ p z = 0) → ∀ z, g p z = z := fun p hp z => by
    rw [show g p z = _ from hline p (start z) (-|z.re + Q| - 1) (|z.re + Q| + 1)
      (by linarith [abs_nonneg (z.re + Q)]) (by linarith [abs_nonneg (z.re + Q)])
      (fun x _ => hp _) _
      ⟨by linarith [neg_abs_le (z.re + Q)], by linarith [le_abs_self (z.re + Q)]⟩, hstart]
  have key : ∀ p (z : ℂ) (c : ℝ), z.re + Q ≤ c → φ p (-c) (g p z) = z - c := fun p z c hc => by
    rw [← hgadd, hfix p _ (.inl (by simp; linarith))]
    simp [sub_eq_add_neg]
  have hginj : ∀ p, Injective (g p) := fun p a b h => by
    have hc := key p a (max (a.re + Q) (b.re + Q)) (le_max_left _ _)
    rw [h, key p b _ (le_max_right _ _)] at hc
    exact (sub_left_inj.1 hc).symm
  have hslice : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℂ => φ p x.1 x.2 := fun p =>
    hφsm.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hθc : ∀ p, Continuous (θ p) := fun p =>
    hθ.continuous.comp (continuous_const.prodMk continuous_id)
  -- backwards orbits leave every compact set, so the family is onto
  have hgsurj : ∀ p, Surjective (g p) := by
    intro p w
    set M := max Q w.re
    obtain ⟨u, hu, hout⟩ := Canon.exists_orbit_notMem (V := fun z => -exp (θ p z))
      (Φ := fun u z => φ p (-u) z)
      ((hslice p).comp (contDiff_fst.neg.prodMk contDiff_snd)) (fun z => by simp [hφ0])
      (fun a b z => by rw [neg_add, hφadd])
      (fun z u => by
        have := (hφd p z (-u)).scomp u (hasDerivAt_neg u)
        rw [neg_smul, one_smul] at this
        exact this)
      (θ := fun z => θ p z + (Real.pi : ℂ) * I) ((hθc p).add continuous_const)
      (fun z => by simp [exp_add, exp_pi_mul_I])
      ((isCompact_Icc (a := -Q) (b := M)).reProdIm (isCompact_Icc (a := -Q) (b := Q))) w
    set q := φ p (-u) w
    have hback : φ p u q = w := by rw [← hφadd, add_neg_cancel, hφ0]
    rw [mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hout
    rcases hout with (h | h) | h
    · exact ⟨q + u, by rw [hgadd, hfix p q (.inl h.le), hback]⟩
    · have := congrArg Complex.re ((hright p q u ((le_max_left _ _).trans h.le) hu).symm.trans
        hback)
      simp at this
      linarith [le_max_right Q w.re]
    · exact ⟨q + u, by rw [hgadd, hfix p q (.inr h.le), hback]⟩
  let k : P → ℂ → ℂ := fun p => invFun (g p)
  have hkg : ∀ p z, k p (g p z) = z := fun p => leftInverse_invFun (hginj p)
  have hgk : ∀ p z, g p (k p z) = z := fun p => rightInverse_invFun (hgsurj p)
  have hk : ContDiff ℝ ∞ fun q : P × ℂ => k q.1 q.2 := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    set c := (k q.1 q.2).re + Q + 1
    let T : P × ℂ → ℂ := fun q => φ q.1 (-c) q.2
    have hT : ContDiff ℝ ∞ T :=
      hφsm.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    have hq : T q = k q.1 q.2 - c := by
      show φ q.1 (-c) q.2 = _
      conv_lhs => rw [← hgk q.1 q.2]
      exact key _ _ _ (by simp [c])
    refine ((hT.add (contDiff_const (c := (c : ℂ)))).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_lt continuous_re continuous_const).mem_nhds
        (show (T q).re < -Q by rw [hq]; simp [c]; linarith))] with r (hr : (T r).re < -Q)
    show k r.1 r.2 = T r + c
    apply hginj r.1
    rw [hgk, hgadd, hfix r.1 (T r) (.inl hr.le)]
    show r.2 = φ r.1 c (φ r.1 (-c) r.2)
    rw [← hφadd, add_neg_cancel, hφ0]
  -- every line ends to the right of the square
  have hexit : ∀ p (y : ℝ), ∃ z : ℂ, z.im = y ∧ (Q < (g p z).re ∨ Q ≤ |y|) := by
    intro p y
    obtain ⟨u, hu, hout⟩ := Canon.exists_orbit_notMem (V := fun z => exp (θ p z)) (Φ := φ p)
      (hslice p) (hφ0 p) (hφadd p) (hφd p) (hθc p) (fun z => rfl)
      ((isCompact_Icc (a := -Q - 1) (b := Q)).reProdIm (isCompact_Icc (a := -Q) (b := Q)))
      (((-Q : ℝ) : ℂ) + (y : ℂ) * I)
    set z : ℂ := ((-Q + u : ℝ) : ℂ) + (y : ℂ) * I
    have hz : g p z = φ p u (((-Q : ℝ) : ℂ) + (y : ℂ) * I) := by
      rw [show z = (((-Q : ℝ) : ℂ) + (y : ℂ) * I) + (u : ℂ) by
        apply Complex.ext <;> simp [z], hgadd, hfix p _ (.inl (by simp))]
    rw [← hz, mem_reProdIm, not_and_or, mem_Icc, mem_Icc, not_and_or, ← abs_le, not_le, not_le,
      not_le] at hout
    have hsame : (g p z).re ≤ -Q ∨ Q ≤ |(g p z).im| → g p z = z := fun h =>
      hginj p (hfix p _ h)
    refine ⟨z, by simp [z], ?_⟩
    rcases hout with (h | h) | h
    · rw [hsame (.inl (by linarith))] at h
      simp [z] at h
      linarith
    · exact .inl h
    · rw [hsame (.inr h.le)] at h
      exact .inr (by simpa [z] using h.le)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ q ∈ K ×ˢ Icc (-Q) Q,
      Q < (g q.1 ((N₀ : ℝ) + (q.2 : ℂ) * I)).re := by
    let O : ℕ → Set (P × ℝ) := fun n =>
      {q | Q < (g q.1 ((n : ℝ) + (q.2 : ℂ) * I)).re}
    have hmove : ∀ p (w : ℂ) (t : ℝ), 0 ≤ t → Q < (g p w).re → Q < (g p (w + t)).re :=
      fun p w t ht hw => by
        rw [hgadd, hright p _ t hw.le ht]
        simp only [add_re, ofReal_re]
        linarith
    have hmono : Monotone O := fun m n hmn q (hq : Q < _) => by
      show Q < (g q.1 ((n : ℝ) + (q.2 : ℂ) * I)).re
      rw [show ((n : ℝ) : ℂ) + (q.2 : ℂ) * I =
        ((m : ℝ) + (q.2 : ℂ) * I) + ((n - m : ℝ) : ℂ) by push_cast; ring]
      exact hmove _ _ _ (sub_nonneg.2 (Nat.cast_le.2 hmn)) hq
    have hcov : ∀ q ∈ K ×ˢ Icc (-Q) Q, q ∈ ⋃ n, O n := fun q hq => by
      obtain ⟨z, hzy, hz⟩ := hexit q.1 q.2
      rw [mem_iUnion]
      rcases hz with hz | hz
      · refine ⟨⌈z.re⌉₊, ?_⟩
        show Q < (g q.1 _).re
        rw [show ((⌈z.re⌉₊ : ℝ) : ℂ) + (q.2 : ℂ) * I = z + ((⌈z.re⌉₊ - z.re : ℝ) : ℂ) by
          apply Complex.ext <;> simp [hzy]]
        exact hmove _ _ _ (by linarith [Nat.le_ceil z.re]) hz
      · refine ⟨⌈Q⌉₊ + 1, ?_⟩
        show Q < (g q.1 _).re
        rw [hfix _ _ (.inr (by simpa using hz))]
        simp
        linarith [Nat.le_ceil Q]
    obtain ⟨n, hn⟩ := (hK.prod isCompact_Icc).elim_directed_cover O
      (fun n => isOpen_lt continuous_const (continuous_re.comp (hg.continuous.comp
        (continuous_fst.prodMk (continuous_const.add
          ((continuous_ofReal.comp continuous_snd).mul continuous_const))))))
      hcov hmono.directed_le
    exact ⟨n, fun q hq => hn hq⟩
  set N := max (N₀ : ℝ) (Q + 1)
  refine ⟨g, k, Q, N, hg, hk, hkg, hgk, htrivial, hfix, fun p z hz u hu => ?_, fun p z u => ?_⟩
  · rw [hgadd]
    refine hright p _ u ?_ hu
    have hzQ : Q ≤ z.re := by linarith [le_max_right (N₀ : ℝ) (Q + 1)]
    by_cases hp : p ∈ K
    · rcases le_or_gt Q |z.im| with hi | hi
      · rwa [hfix p z (.inr hi)]
      · have h : Q < (g p ((N₀ : ℝ) + (z.im : ℂ) * I)).re :=
          hN₀ (p, z.im) ⟨hp, abs_le.1 hi.le⟩
        have h0 : (0 : ℝ) ≤ z.re - N₀ := by linarith [le_max_left (N₀ : ℝ) (Q + 1)]
        rw [show z = ((N₀ : ℝ) + (z.im : ℂ) * I) + ((z.re - N₀ : ℝ) : ℂ) by
          apply Complex.ext <;> simp, hgadd, hright p _ _ h.le h0]
        simp only [add_re, ofReal_re]
        linarith
    · rwa [htrivial p (hθK p hp)]
  · rw [show (fun x : ℝ => g p (z + x)) = fun x => φ p x (g p z) from
      funext fun x => hgadd p z x, hgadd]
    exact hφd p (g p z) u

end HandleCalculus
