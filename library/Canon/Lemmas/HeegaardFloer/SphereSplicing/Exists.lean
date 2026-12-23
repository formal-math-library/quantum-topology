/-
Two representatives whose maps agree off a disc are, with suitable potentials, a sphere apart.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ReframePotential
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.ComplexFrame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Potentials
import Canon.Lemmas.HeegaardFloer.SphereSplicing.ScaledFrame
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SimpleZeros
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Sphere
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SphereSum

/-!
# Every splicing is a sum with a sphere

Let the map of `r'` be that of `r` with a sphere spliced in.  Between complex frames along the two
maps over a disc, the change of frame winds some number `k` of times about the disc.  For `k ≥ 0` it
extends over the disc with `k` simple zeros, and with suitable potentials it carries the operator of
`r` to that of `r'`: so `r'` is the sum of `r` with a sphere of first Chern number `k`.  For `k < 0`
the two are exchanged.

## Main results

* `HeegaardFloer.SphereSplicing.exists_isSphereSum`: with suitable potentials one of the two
  representatives is the sum of the other with a sphere.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open StripRep (distFrom)
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {c : ℝ × ℝ} {C C' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A closed disc in the interior of the strip lies in a larger one. -/
theorem exists_larger_disc {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ q, distFrom c q ≤ ρ → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∃ R > ρ, ∀ q, distFrom c q ≤ R → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ := by
  have h1 : ∀ s : ℝ, distFrom c (c.1 + s, c.2) = |s| := fun s => by
    rw [distFrom_eq_norm, planeCoord]
    simp
  obtain ⟨⟨ha, -⟩, -⟩ := h (c.1 + -ρ, c.2) (by rw [h1, abs_neg, abs_of_pos hρ])
  obtain ⟨⟨-, hb⟩, -⟩ := h (c.1 + ρ, c.2) (by rw [h1, abs_of_pos hρ])
  simp only at ha hb
  have hm : 0 < min (c.1 + -ρ) (1 - (c.1 + ρ)) := lt_min ha (by linarith)
  refine ⟨ρ + min (c.1 + -ρ) (1 - (c.1 + ρ)) / 2, by linarith, fun q hq => ⟨?_, mem_univ _⟩⟩
  have h3 : |q.1 - c.1| ≤ distFrom c q := by
    simpa [distFrom] using Complex.abs_re_le_norm
      (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
  have h4 := abs_le.1 (h3.trans hq)
  have h5 := min_le_left (c.1 + -ρ) (1 - (c.1 + ρ))
  have h6 := min_le_right (c.1 + -ρ) (1 - (c.1 + ρ))
  constructor <;> linarith [h4.1, h4.2]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {φ φ' : WhitneyClass Tα Tβ x y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {r r' : StripRep d X} {R₀ R : ℝ}

/-! ### The map that splices -/

open Classical in
/-- **The spliced sphere**, when in complex frames the change of frame is a power on a ring. -/
theorem exists_isSphereSum_of_ring [NeZero d] (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (h0 : 0 < R₀) (hR : R₀ < R)
    (hdisc : ∀ q, distFrom c q ≤ R → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hmap : ∀ q ∈ strip, R₀ ≤ distFrom c q → r'.map q = r.map q)
    (hC : ContDiffOn ℝ ∞ C {q | distFrom c q < R}) (hC' : ContDiffOn ℝ ∞ C' {q | distFrom c q < R})
    (hCu : ∀ q, distFrom c q < R → IsUnit (C q) ∧ lead r J q * C q = C q * Gauge.mulI d)
    (hCu' : ∀ q, distFrom c q < R → IsUnit (C' q) ∧ lead r' J q * C' q = C' q * Gauge.mulI d)
    {n : ℕ} (hring : ∀ q, R₀ < distFrom c q → distFrom c q < R →
      frameChange r r' 0 q = C' q * firstScale d (planeCoord c q ^ n) * Ring.inverse (C q)) :
    ∃ (B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
      (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ),
      (withPotential r B).IsOver φ ∧ (withPotential r' B').IsOver φ' ∧
      (withPotential r B).IsSphereSum J (withPotential r' B') M p v := by
  obtain ⟨f, a, hf, ha, har, hfn, hf0, hfd, hf'⟩ := exists_simpleZeros n (half_pos h0)
  set p : Fin n → ℝ × ℝ := fun k => (c.1 + (a k).re, c.2 + (a k).im)
  have hpa : ∀ k, planeCoord c (p k) = a k := fun k => (planeCoord_eq_iff c _ _).2 rfl
  have hpR₀ : ∀ k, distFrom c (p k) < R₀ / 2 := fun k => by rw [distFrom_eq_norm, hpa]; exact har k
  have hpR : ∀ k, distFrom c (p k) < R := fun k => by linarith [hpR₀ k]
  set M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    if distFrom c q < R then C' q * firstScale d (f (planeCoord c q)) * Ring.inverse (C q)
    else frameChange r r' 0 q
  have hMin : ∀ q, distFrom c q < R →
      M q = C' q * firstScale d (f (planeCoord c q)) * Ring.inverse (C q) := fun q h => if_pos h
  have hMout : ∀ q, R₀ < distFrom c q → M q = frameChange r r' 0 q := fun q h => by
    by_cases hq : distFrom c q < R
    · rw [hMin q hq, hring q h hq, hfn _ (by rw [← distFrom_eq_norm]; linarith)]
    · exact if_neg hq
  have hfr : ∀ q, frameChange r r' 0 q = (r'.coframe q).comp (r.frame q) := fun q => by
    simp [frameChange]
  have hopen : IsOpen {q | distFrom c q < R} := isOpen_Iio.preimage (continuous_distFrom c)
  have hin : ∀ q, distFrom c q < R → q ∈ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hdisc q hq.le).1, mem_univ _⟩
  have hF : ContDiff ℝ ∞ fun q => firstScale d (f (planeCoord c q)) :=
    contDiff_firstScale (hf.comp (contDiff_planeCoord c))
  have hMs : ContDiffOn ℝ ∞ M strip := fun q hq => by
    rcases lt_or_ge (distFrom c q) R with h | h
    · exact ((((hC'.clm_comp hF.contDiffOn).clm_comp (IndexBridge.contDiffOn_ringInverse hC
        fun q hq => (hCu q hq).1)).congr hMin).contDiffAt (hopen.mem_nhds h)).contDiffWithinAt
    · have h1 : ∀ᶠ q' in 𝓝[strip] q, q' ∈ {q | R₀ < distFrom c q} :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage (continuous_distFrom c)).mem_nhds
          (hR.trans_le h))
      refine (contDiffWithinAt_frameChange hr hr' hq ?_).congr_of_eventuallyEq
        (h1.mono fun q' h' => hMout q' h') (hMout q (hR.trans_le h))
      filter_upwards [h1, self_mem_nhdsWithin] with q' h' hq' using hmap q' hq' (le_of_lt h')
  have hMJ : ∀ q ∈ strip, M q * lead r J q = lead r' J q * M q := fun q hq => by
    rcases lt_or_ge (distFrom c q) R with h | h
    · obtain ⟨h1, h2⟩ := hCu q h
      rw [hMin q h, mul_assoc, ← IndexBridge.mul_ringInverse_of_intertwines h1 h2.symm, ← mul_assoc,
        mul_assoc (C' q), (commute_firstScale_mulI _).eq, ← mul_assoc, ← (hCu' q h).2]
      simp only [mul_assoc]
    · have h1 := lead_mul_frameChange (c := 0) (J := J) hr hr'
        (by simpa using hmap q hq (hR.le.trans h)) hq
      rw [hMout q (hR.trans_le h), h1]
      simp
  have hMu : ∀ q ∈ strip, q ∉ range p → IsUnit (M q) := fun q hq hqp => by
    rcases lt_or_ge (distFrom c q) R with h | h
    · rw [hMin q h]
      refine ((hCu' q h).1.mul (isUnit_firstScale fun h0 => hqp ?_)).mul
        (IsUnit.ringInverse (hCu q h).1)
      obtain ⟨k, hk⟩ := (hf0 _).1 h0
      exact ⟨k, ((planeCoord_eq_iff c _ _).1 hk.symm).symm⟩
    · rw [hMout q (hR.trans_le h)]
      obtain ⟨h1, h2⟩ := frameChange_mul_frameChange (c := 0) hr hr' hq
      exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  -- the potentials
  set U : Set (ℝ × ℝ) := {q | distFrom c q < R₀ / 2}
  have hUR : U ⊆ {q | distFrom c q < R} := fun q (hq : distFrom c q < R₀ / 2) =>
    show distFrom c q < R by linarith
  have hUo : IsOpen U := isOpen_Iio.preimage (continuous_distFrom c)
  have hfU : ∀ q ∈ U, DifferentiableAt ℂ f (planeCoord c q) := fun q hq =>
    hfd.differentiableAt (Metric.isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (by rwa [← distFrom_eq_norm])))
  obtain ⟨B, B', hB, hB', hop⟩ := exists_potentials hJ hr hr' (p := p) (T := |c.2| + R) hMs hMJ hMu
    (fun q hq ht => by
      have h1 : |q.2 - c.2| ≤ distFrom c q := by
        simpa [distFrom] using Complex.abs_im_le_norm
          (Complex.equivRealProd.symm q - Complex.equivRealProd.symm c)
      have h2 : R ≤ distFrom c q := by linarith [abs_sub_abs_le_abs_sub q.2 c.2]
      exact ⟨hmap q hq (hR.le.trans h2), by rw [hMout q (hR.trans_le h2), hfr]⟩)
    hUo (fun q hq => hdisc q (le_of_lt (hUR hq))) hpR₀ (hC.mono hUR) (hC'.mono hUR)
    (fun q hq => hCu q (hUR hq)) (fun q hq => hCu' q (hUR hq)) fun q hq => by
      have h1 : HasFDerivAt (fun q => Ring.inverse (C' q) * M q * C q) _ q :=
        (hasFDerivAt_firstScale (hfU q hq)).congr_of_eventuallyEq
          (eventually_of_mem (hUo.mem_nhds hq) fun q hq => by
            have h1 := hUR hq
            beta_reduce
            rw [hMin q h1, mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (hCu q h1).1, mul_one,
              ← mul_assoc, Ring.inverse_mul_cancel _ (hCu' q h1).1, one_mul])
      rw [h1.fderiv]
      simp [mulI_mul_firstEntry]
  -- the sphere
  obtain ⟨S, hS⟩ := exists_isSpliced (u := r.map) (u' := r'.map) (c := c)
    (ρ := (R₀ + R) / 2) (by linarith) (fun q hq => hdisc q (by linarith)) (continuousOn_map hr)
    (continuousOn_map hr') fun q hq h => hmap q hq (by linarith)
  refine ⟨B, B', M, p, fun k => (ContinuousLinearMap.proj (R := ℝ) (0 : Fin d)) ∘L
    (Ring.inverse (C' (p k))), hB, hB', hJ.1, ⟨⟨hr.2.1, hr.2.2.1⟩, ⟨hr'.2.1, hr'.2.2.1⟩⟩,
    ⟨S, c, (R₀ + R) / 2, hS, fun k => by linarith [hpR₀ k], fun q hq h => ⟨hmap q hq (by linarith),
      by rw [hMout q (by linarith), hfr]; rfl⟩⟩,
    fun k l hkl => by rw [← ha.eq_iff, ← hpa k, hkl, hpa], hMs,
    fun q hq w => DFunLike.congr_fun (hMJ q hq) w, fun q hq hqp =>
      ContinuousLinearMap.isUnit_iff_bijective.1 (hMu q hq hqp), fun k =>
      (Function.surjective_eval (0 : Fin d)).comp
        (ContinuousLinearMap.isUnit_iff_bijective.1 (IsUnit.ringInverse (hCu' _ (hpR k)).1)).2,
    fun k w => ?_, fun k => ?_, fun k w => congrFun (DFunLike.congr_fun
      (IndexBridge.mul_ringInverse_of_intertwines (hCu' _ (hpR k)).1
        (hCu' _ (hpR k)).2.symm).symm w) 0, hop⟩
  · rw [hMin _ (hpR k), hpa, (hf0 _).2 ⟨k, rfl⟩]
    exact apply_eq_zero_iff_mem_range (hCu _ (hpR k)).1 (hCu' _ (hpR k)).1 w
  · have hnhds := hopen.mem_nhds (hpR k)
    obtain ⟨h1, h2⟩ := inverse_fderiv_apply_of_eq_zero
      ((hC.contDiffAt hnhds).differentiableAt (by simp))
      ((hC'.contDiffAt hnhds).differentiableAt (by simp)) (hCu _ (hpR k)).1 (hCu' _ (hpR k)).1
      (hfU _ (hpR₀ k)) (by rw [hpa]; exact (hf0 _).2 ⟨k, rfl⟩) (eventually_of_mem hnhds hMin)
    rw [hpa] at h2
    rw [fderivWithin_of_mem_nhds (mem_of_superset hnhds hin)]
    refine ⟨_, h1, (h2 _).trans_ne (by simpa using hf' k),
      (h2 _).trans (Eq.trans ?_ (congrArg _ (h2 _)).symm)⟩
    simp

/-! ### The theorem -/

/-- Complex frames along a representative over a disc. -/
theorem exists_complexFrame_lead (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (h0 : 0 ≤ R) (hdisc : ∀ q, distFrom c q ≤ R → q ∈ strip) :
    ∃ C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ C {q | distFrom c q ≤ R} ∧
      ∀ q, distFrom c q ≤ R → IsUnit (C q) ∧ lead r J q * C q = C q * Gauge.mulI d :=
  exists_complexFrame h0 (((hasUniformDerivBounds_coefficients hr hJ).1.1 ()).mono hdisc)
    fun q hq => ContinuousLinearMap.ext fun v => lead_lead hr hJ (hdisc q hq) v

/-- **Every splicing is a sum with a sphere**: when the map of `r'` is that of `r` with a sphere
spliced in, there are potentials with which one of the two is the sum of the other with a sphere. -/
theorem exists_isSphereSum (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') {S : C(OnePoint ℂ, X)} {ρ : ℝ}
    (hS : StripRep.IsSpliced r.map r'.map S c ρ) :
    ∃ (B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (n : ℕ)
      (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
      (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ),
      (withPotential r B).IsOver φ ∧ (withPotential r' B').IsOver φ' ∧
      ((withPotential r B).IsSphereSum J (withPotential r' B') M p v ∨
        (withPotential r' B').IsSphereSum J (withPotential r B) M p v) := by
  have hS' := hS
  obtain ⟨hρ, hdisc, -, H, -, hH⟩ := hS
  have hmap : ∀ q ∈ strip, ρ ≤ distFrom c q → r'.map q = r.map q := fun q hq h =>
    (hH q hq).2.1.symm.trans ((hH q hq).2.2 h 1 (right_mem_Icc.2 zero_le_one))
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hv : ∀ v w : Fin 0 → ℂ, v = w := fun v w => Subsingleton.elim v w
    exact ⟨r.potential, r'.potential, 0, fun _ => 0, Fin.elim0, Fin.elim0, hr, hr', Or.inl
      ⟨hJ.1, ⟨⟨hr.2.1, hr.2.2.1⟩, ⟨hr'.2.1, hr'.2.2.1⟩⟩,
        ⟨S, c, ρ, hS', fun k => k.elim0, fun q hq h => ⟨hmap q hq h,
          ContinuousLinearMap.ext fun v => hv _ _⟩⟩, fun k => k.elim0, contDiffOn_const,
        fun _ _ _ => hv _ _, fun _ _ _ => ⟨fun v w _ => hv v w, fun w => ⟨w, hv _ _⟩⟩,
        fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
        fun _ _ => funext fun _ => hv _ _⟩⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨R, hρR, hR⟩ := exists_larger_disc hρ hdisc
  have hstrip : ∀ q, distFrom c q ≤ R → q ∈ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self (hR q hq).1, mem_univ _⟩
  obtain ⟨C, hC, hCu⟩ := exists_complexFrame_lead hJ hr (hρ.trans hρR).le hstrip
  obtain ⟨C', hC', hCu'⟩ := exists_complexFrame_lead hJ hr' (hρ.trans hρR).le hstrip
  have hinv : ∀ q ∈ strip, frameChange r' r 0 q * frameChange r r' 0 q = 1 ∧
      frameChange r r' 0 q * frameChange r' r 0 q = 1 := fun q hq => by
    simpa using frameChange_mul_frameChange (c := 0) hr' hr hq
  -- the change of frame in the complex frames
  have hsub : {q | ρ < distFrom c q ∧ distFrom c q < R} ⊆ {q | distFrom c q ≤ R} :=
    fun q hq => le_of_lt hq.2
  have hopen : IsOpen {q | ρ < distFrom c q} := isOpen_Ioi.preimage (continuous_distFrom c)
  have hfs : ContDiffOn ℝ ∞ (frameChange r r' 0) {q | ρ < distFrom c q ∧ distFrom c q < R} :=
    fun q hq => (contDiffWithinAt_frameChange hr hr' (hstrip q (hsub hq)) <| by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hq.1), self_mem_nhdsWithin]
        with q' h hq' using hmap q' hq' (le_of_lt h)).mono fun q' hq' => hstrip q' (hsub hq')
  obtain ⟨k, W, R₁, ⟨hR₁, hR₁R⟩, hW, hWu, hG⟩ := exists_eq_mul_firstScale hρ hρR
    (G := fun q => Ring.inverse (C' q) * (frameChange r r' 0 q * C q))
    ((IndexBridge.contDiffOn_ringInverse (hC'.mono hsub) fun q hq => (hCu' q (hsub hq)).1).clm_comp
      (hfs.clm_comp (hC.mono hsub)))
    fun q h1 h2 => by
      obtain ⟨h3, h4⟩ := hCu q h2.le
      obtain ⟨h5, h6⟩ := hCu' q h2.le
      have hq := hstrip q h2.le
      have h7 := lead_mul_frameChange (c := 0) (J := J) hr hr' (by simpa using hmap q hq h1.le) hq
      simp only [sub_zero, Prod.mk.eta] at h7
      have h8 : IsUnit (frameChange r r' 0 q) := ⟨⟨_, _, (hinv q hq).2, (hinv q hq).1⟩, rfl⟩
      refine ⟨(IsUnit.ringInverse h5).mul (h8.mul h3),
        IndexBridge.commute_ringInverse_mul h5 h6.symm ?_⟩
      rw [mul_assoc, ← h4, ← mul_assoc, ← h7, mul_assoc]
  have key : ∀ q, R₁ < distFrom c q → distFrom c q < R → frameChange r r' 0 q =
      C' q * W q * firstScale d (planeCoord c q ^ k) * Ring.inverse (C q) := fun q h1 h2 => by
    rw [mul_assoc (C' q), ← hG q h1 h2, ← mul_assoc, Ring.mul_inverse_cancel _ (hCu' q h2.le).1,
      one_mul, mul_assoc, Ring.mul_inverse_cancel _ (hCu q h2.le).1, mul_one]
  have hCW : ∀ q, distFrom c q < R →
      IsUnit (C' q * W q) ∧ lead r' J q * (C' q * W q) = C' q * W q * Gauge.mulI d := fun q hq => by
    obtain ⟨h1, h2⟩ := hCu' q hq.le
    obtain ⟨h3, h4⟩ := hWu q hq
    exact ⟨h1.mul h3, by rw [← mul_assoc, h2, mul_assoc, ← h4.eq, mul_assoc]⟩
  have hlt : {q | distFrom c q < R} ⊆ {q | distFrom c q ≤ R} :=
    fun q (hq : distFrom c q < R) => hq.le
  have hCWs : ContDiffOn ℝ ∞ (fun q => C' q * W q) {q | distFrom c q < R} :=
    (hC'.mono hlt).clm_comp hW
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · obtain ⟨B, B', M, p, v, h1, h2, h3⟩ := exists_isSphereSum_of_ring hJ hr hr' (hρ.trans hR₁) hR₁R
      hR (fun q hq h => hmap q hq (hR₁.le.trans h)) (hC.mono hlt) hCWs
      (fun q hq => hCu q hq.le) hCW fun q h1 h2 => by simpa using key q h1 h2
    exact ⟨B, B', n, M, p, v, h1, h2, Or.inl h3⟩
  · obtain ⟨B', B, M, p, v, h1, h2, h3⟩ := exists_isSphereSum_of_ring hJ hr' hr (hρ.trans hR₁) hR₁R
      hR (fun q hq h => (hmap q hq (hR₁.le.trans h)).symm) hCWs (hC.mono hlt)
      hCW (fun q hq => hCu q hq.le) (n := n) fun q h1 h2 => by
        have hz : planeCoord c q ≠ 0 := norm_pos_iff.1 <| by
          rw [← distFrom_eq_norm]
          exact (hρ.trans hR₁).trans h1
        refine left_inv_eq_right_inv (hinv q (hstrip q h2.le)).1 ?_
        rw [key q h1 h2]
        calc _ = C' q * W q * (firstScale d (planeCoord c q ^ (-(n : ℤ))) *
              (Ring.inverse (C q) * C q) * firstScale d (planeCoord c q ^ n)) *
              Ring.inverse (C' q * W q) := by simp only [mul_assoc]
          _ = 1 := by
            rw [Ring.inverse_mul_cancel _ (hCu q h2.le).1, mul_one, firstScale_mul, zpow_neg,
              zpow_natCast, inv_mul_cancel₀ (pow_ne_zero n hz), firstScale_one, mul_one,
              Ring.mul_inverse_cancel _ (hCW q h2).1]
    exact ⟨B, B', n, M, p, v, h2, h1, Or.inr h3⟩

end HeegaardFloer.SphereSplicing
