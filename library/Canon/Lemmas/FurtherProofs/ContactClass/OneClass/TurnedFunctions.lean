/-
Functions with support near a compact part of a strip of a page.
-/
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TurnedStrip
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm

/-!
# Functions near a strip of a page

A complex function with compact support on an embedded strip of a page extends to the manifold: the
extension is carried along by the turning pages and fades out.  Where the function depends on the
second coordinate only, the turning form of the extension is closed on the pages.

## Main results

* `ContactClass.exists_turnedFunction`: the extension.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **Functions near a strip.**  A function with compact support on a strip of the page of angle
`π` is the restriction of a smooth function, which vanishes off the turns of the support by at most
one.  On all pages the turning form of the extension is closed where the function is constant along
the first coordinate. -/
theorem exists_turnedFunction
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn L π fun t => (H t).toHomeomorph)
    {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F U)
    (himm : ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p)) (hinj : InjOn F U)
    (hpage : ∀ p ∈ U, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i)) {h : ℝ × ℝ → ℂ}
    (hh : ContDiff ℝ ∞ h) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (h0 : ∀ p ∉ K, h p = 0) :
    ∃ V : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ V ∧ (∀ p ∈ U, V (F p) = h p) ∧
      (∀ x, (∀ t ∈ Icc (-1 : ℝ) 1, ∀ p ∈ K, H t (F p) ≠ x) → V =ᶠ[𝓝 x] 0) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ p ∈ U, fderiv ℝ h p (1, 0) = 0 → ∀ a b,
        dC π (H t (F p)) a = 0 → dC π (H t (F p)) b = 0 →
          Manifold.extDeriv (𝓡 3) (turningForm V) (H t (F p)) ![a, b] = 0 := by
  have hang := hturn.2.2.2
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let Φ : ℝ × ℂ → M := fun q => H q.1 (F (e q.2))
  let Ω : Set (ℝ × ℂ) := Ioo (-Real.pi) Real.pi ×ˢ (e ⁻¹' U)
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (hU.preimage e.continuous)
  have hloc : ∀ q ∈ Ω, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ q := fun q hq =>
    FurtherProofs.ContactClass.HalfTwist.isLocalDiffeomorphAt_turnedStrip hsm hH hturn hU hF himm
      hpage hq.2
  have hπΦ : ∀ q ∈ Ω, π (Φ q) = -Complex.exp ((q.1 : ℂ) * Complex.I) := fun q hq => by
    obtain ⟨h1, h2⟩ := hpage _ hq.2
    show π ((H q.1).toHomeomorph (F (e q.2))) = _
    rw [hang _ _ h2, h1, Circle.coe_exp]
    ring
  have hinjΩ : InjOn Φ Ω := fun q hq q' hq' he => by
    have h1 := hπΦ q hq
    rw [he, hπΦ q' hq', neg_inj, ← Circle.coe_exp, ← Circle.coe_exp] at h1
    have h2 : q'.1 = q.1 := Circle.exp_injOn_Ioc (by linarith) (Ioo_subset_Ioc_self hq'.1)
      (Ioo_subset_Ioc_self hq.1) (Subtype.ext h1)
    refine Prod.ext h2.symm (e.injective (hinj hq.2 hq'.2 ((H q.1).injective (he.trans ?_))))
    exact congrArg (fun t => H t (F (e q'.2))) h2
  -- the function in the coordinates of the turned strip
  let c : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, one_half_pos, one_half_lt_one⟩
  let k : ℝ × ℂ → ℂ := fun q => c q.1 • h (e q.2)
  have hk : ContDiff ℝ ∞ k :=
    (c.contDiff.comp contDiff_fst).smul (hh.comp (e.contDiff.comp contDiff_snd))
  let K' : Set (ℝ × ℂ) := Icc (-1) 1 ×ˢ (e ⁻¹' K)
  have hK' : IsCompact K' := isCompact_Icc.prod (e.toHomeomorph.isCompact_preimage.2 hK)
  have hπ1 : Icc (-1) 1 ⊆ Ioo (-Real.pi) Real.pi :=
    Icc_subset_Ioo (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
  have hK'Ω : K' ⊆ Ω := prod_mono hπ1 (preimage_mono hKU)
  have hk0 : ∀ q ∉ K', k q = 0 := fun q hq => by
    by_cases h1 : e q.2 ∈ K
    · have h2 : c q.1 = 0 := c.zero_of_le_dist <| by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (not_le.1 fun h2 => hq ⟨abs_le.1 h2, h1⟩).le
      simp only [k, h2, zero_smul]
    · simp only [k, h0 _ h1, smul_zero]
  -- the function on the manifold
  let V : M → ℂ := extend (fun q : Ω => Φ q) (fun q => k q) 0
  have hval : ∀ q ∈ Ω, V (Φ q) = k q := fun q hq =>
    hinjΩ.injective.extend_apply (fun q : Ω => k q) 0 ⟨q, hq⟩
  have hzero : ∀ x ∉ Φ '' K', V x = 0 := fun x hx => by
    by_cases h : ∃ q : Ω, Φ q = x
    · obtain ⟨q, rfl⟩ := h
      exact (hval q q.2).trans (hk0 q fun hq => hx (mem_image_of_mem Φ hq))
    · exact extend_apply' _ _ _ h
  have hclosed : IsClosed (Φ '' K') := (hK'.image_of_continuousOn fun q hq =>
    (hloc q (hK'Ω hq)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ V := fun x => by
    by_cases hx : x ∈ Φ '' K'
    · obtain ⟨q, hq, rfl⟩ := hx
      have hl := hloc q (hK'Ω hq)
      refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hl.contMDiffAt
        (hl.mfderivToContinuousLinearEquiv (by simp)).bijective hk.contMDiff.contMDiffAt ?_
      filter_upwards [hΩ.mem_nhds (hK'Ω hq)] with q hq
      exact hval q hq
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy
      exact hzero y hy
  refine ⟨V, hV, fun p hp => ?_, fun x hx => ?_, fun t ht p hp hd a b ha hb => ?_⟩
  · have h1 := hval (0, e.symm p) ⟨⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩, by simpa using hp⟩
    have h2 : c (0 : ℝ) = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
    simp only [Φ, k, h2, one_smul, e.apply_symm_apply] at h1
    exact (congrArg V (hturn.2.1 (F p))).symm.trans h1
  · filter_upwards [hclosed.isOpen_compl.mem_nhds fun ⟨q, hq, hqx⟩ => hx q.1 hq.1 _ hq.2 hqx]
      with y hy
    exact hzero y hy
  · -- a vector tangent to a page
    have key : ∀ q ∈ Ω, ∀ v : ℝ × ℂ, dC π (Φ q) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ q v) = 0 →
        fderiv ℝ h (e q.2) (1, 0) = 0 → ∃ r : ℝ,
          dC V (Φ q) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ q v) = r • fderiv ℝ h (e q.2) (0, 1) := by
      intro q hq v hv hd
      have hm := (hloc q hq).contMDiffAt.mdifferentiableAt (by simp)
      have hoff : Φ q ∉ ⋃ i, range (L i) := fun h => (hpage _ hq.2).2 <| by
        rwa [(H q.1).injective ((hturn.2.2.1 q.1 _ h).trans rfl)] at h
      have h1 := mfderiv_comp_apply q ((hsm _ hoff).mdifferentiableAt (by simp)) hm v
      have h2 := mfderiv_comp_apply q (hV.mdifferentiableAt (by simp)) hm v
      have e1 : π ∘ Φ =ᶠ[𝓝 q] fun q => -Complex.exp ((q.1 : ℂ) * Complex.I) := by
        filter_upwards [hΩ.mem_nhds hq] with q hq using hπΦ q hq
      have e2 : V ∘ Φ =ᶠ[𝓝 q] k := by
        filter_upwards [hΩ.mem_nhds hq] with q hq using hval q hq
      have d1 : HasFDerivAt (fun q : ℝ × ℂ => -Complex.exp ((q.1 : ℂ) * Complex.I)) _ q :=
        ((Complex.ofRealCLM.hasFDerivAt.comp q hasFDerivAt_fst).mul_const Complex.I).cexp.neg
      have d2 : HasFDerivAt k _ q := (((c.contDiff (n := 1)).differentiable one_ne_zero
        q.1).hasFDerivAt.comp q hasFDerivAt_fst).smul ((hh.differentiable (by simp)
          (e q.2)).hasFDerivAt.comp q (e.hasFDerivAt.comp q hasFDerivAt_snd))
      rw [e1.mfderiv_eq, mfderiv_eq_fderiv, d1.fderiv] at h1
      rw [e2.mfderiv_eq, mfderiv_eq_fderiv, d2.fderiv] at h2
      have h3 : -(Complex.exp ((q.1 : ℂ) * Complex.I) • (Complex.I • (v.1 : ℂ))) = 0 := h1.trans hv
      have h4 : v.1 = 0 := by simpa using h3
      have h5 : dC V (Φ q) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ q v) =
          c q.1 • fderiv ℝ h (e q.2) (e v.2) + fderiv ℝ c q.1 v.1 • h (e q.2) := h2.symm
      have h6 : e v.2 = v.2.re • ((1 : ℝ), (0 : ℝ)) + v.2.im • ((0 : ℝ), (1 : ℝ)) := by simp [e]
      refine ⟨c q.1 * v.2.im, h5.trans ?_⟩
      rw [h4, h6, map_add, map_smul, map_smul, hd, map_zero, zero_smul, smul_zero, zero_add,
        add_zero, mul_smul]
    have main : ∀ q ∈ Ω, fderiv ℝ h (e q.2) (1, 0) = 0 → ∀ a b, dC π (Φ q) a = 0 →
        dC π (Φ q) b = 0 → Manifold.extDeriv (𝓡 3) (turningForm V) (Φ q) ![a, b] = 0 := by
      intro q hq hd a b ha hb
      have hs := ((hloc q hq).mfderivToContinuousLinearEquiv (by simp)).surjective
      obtain ⟨v, rfl⟩ := hs a
      obtain ⟨w, rfl⟩ := hs b
      obtain ⟨r, hr⟩ := key q hq v ha hd
      obtain ⟨s, hs⟩ := key q hq w hb hd
      refine (extDeriv_turningForm_apply hV _ _ _).trans ?_
      refine (congrArg₂ (fun y z : ℂ => 2 * (conj y * z).im) hr hs).trans ?_
      simp [Complex.mul_im]
      ring
    have heq : e (e.symm p) = p := e.apply_symm_apply p
    have h1 := main (t, e.symm p) ⟨hπ1 ht, by simpa using hp⟩ (by simpa using hd)
    simp only [Φ] at h1
    rw [heq] at h1
    exact h1 a b ha hb

end ContactClass
