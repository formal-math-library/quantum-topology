/-
A circle that crosses a spanning disc once links its boundary once.
-/
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# One transverse crossing of a spanning disc

* `HandleCalculus.DiscCrossing.exists_linkingIntegral_eq`: in space, a closed curve that meets a
  disc once, transversally and inside, has Gauss linking integral `±4π` with the boundary.
* `HandleCalculus.DiscCrossing.sphereLinkingNumber_eq_one_or_neg_one`: in the 3-sphere, the two
  components have linking number `1` or `-1`.
-/

open scoped Manifold ContDiff
open Metric Set Knot

noncomputable section

namespace HandleCalculus.DiscCrossing

/-- The points of a circle are no further from the origin than its centre and radius allow. -/
theorem norm_circleMap_le (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) : ‖circleMap c ρ t‖ ≤ ‖c‖ + ρ :=
  (norm_add_le _ _).trans (by simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hρ])

/-- Three vectors, the last two independent and the first off their span, have non-zero triple
product. -/
theorem tripleProduct_ne_zero {L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL : Function.Injective L)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ Set.range L) {a b : ℂ}
    (hab : ∀ p q : ℝ, p • a + q • b = 0 → p = 0 ∧ q = 0) :
    tripleProduct x (L a) (L b) ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have e : ∀ i, v 0 * x i + v 1 * L a i + v 2 * L b i = 0 := fun i => by
    have := congrFun hv0 i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have hsum : v 0 • x + L (v 1 • a + v 2 • b) = 0 := by
    rw [map_add, map_smul, map_smul]
    ext i
    have := e i
    simp
    linarith
  rcases eq_or_ne (v 0) 0 with h0 | h0
  · rw [h0, zero_smul, zero_add] at hsum
    obtain ⟨h1, h2⟩ := hab _ _ (hL (hsum.trans (map_zero L).symm))
    exact hv (funext fun i => by fin_cases i <;> assumption)
  · refine hx ⟨-(v 0)⁻¹ • (v 1 • a + v 2 • b), ?_⟩
    rw [map_smul, eq_neg_of_add_eq_zero_right hsum, neg_smul, smul_neg, neg_neg,
      inv_smul_smul₀ h0]

/-- **A curve through a disc links its boundary once.** -/
theorem exists_linkingIntegral_eq {K : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} {z : ℂ} {s₀ : ℝ} (hK : ContDiff ℝ 2 K)
    (hp : Function.Periodic K (2 * Real.pi))
    (hKi : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hD : ContDiff ℝ 2 D)
    (hz : ‖z‖ < 1) (h0 : K s₀ = D z)
    (honly : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, K t = D w → w = z)
    (hDi : Function.Injective (fderiv ℝ D z))
    (htr : deriv K s₀ ∉ Set.range (fderiv ℝ D z)) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      linkingIntegral K (fun t => D (Complex.exp (t * Complex.I))) = 4 * Real.pi * ε := by
  set r : ℝ := (1 - ‖z‖) / 3 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hz3 : ‖z‖ + 3 * r = 1 := by rw [hr]; ring
  have hmiss : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ z → ∀ s, K s ≠ D w := fun hw hne s h =>
    hne (honly _ (mem_closedBall_zero_iff.2 hw) s h)
  have hexp : ContDiff ℝ 2 fun t : ℝ => Complex.exp (t * Complex.I) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hcirc : ∀ {c : ℝ → ℂ} {ρ : ℝ → ℝ}, ContDiff ℝ 2 c → ContDiff ℝ 2 ρ →
      ContDiff ℝ 2 fun p : ℝ × ℝ => D (circleMap (c p.1) (ρ p.1) p.2) := fun hc hρ =>
    hD.comp ((hc.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp (hρ.comp contDiff_fst)).mul (hexp.comp contDiff_snd)))
  have hK₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => K p.2 := hK.comp contDiff_snd
  -- the boundary of the disc is carried to a small circle round the crossing
  have hshrink : linkingIntegral K (fun t => D (Complex.exp (t * Complex.I))) =
      linkingIntegral K (fun t => D (circleMap z r t)) := by
    have h := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ : ℝ => K)
      (g₂ := fun u t => D (circleMap (u * z) (1 - u + u * r) t)) hK₁
      (hcirc (Complex.ofRealCLM.contDiff.mul contDiff_const)
        ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const)))
      (fun _ => hp) (fun u t => congrArg D (periodic_circleMap _ _ t)) (u := 0) (u' := 1) ?_
    · simpa [circleMap] using h
    · intro u hu s t
      rw [uIcc_of_le zero_le_one] at hu
      have hρ : 0 ≤ 1 - u + u * r := by nlinarith [hu.1, hu.2]
      refine hmiss ((norm_circleMap_le _ hρ t).trans ?_) (fun he => ?_) s
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1]
        nlinarith [hu.1, hu.2]
      · have h1 : ((1 - u + u * r : ℝ) : ℂ) * Complex.exp (t * Complex.I) =
            ((1 - u : ℝ) : ℂ) * z := by
          rw [circleMap] at he
          push_cast at he ⊢
          linear_combination he
        have h2 := congrArg (‖·‖) h1
        simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_eq_abs, abs_of_nonneg hρ, abs_of_nonneg (show 0 ≤ 1 - u by linarith [hu.2])]
          at h2
        nlinarith [hu.1, hu.2, norm_nonneg z]
  -- moving the circle across the crossing
  let g : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun u t => D (circleMap (z + ((1 + u) * r : ℝ)) r t)
  have hg : ContDiff ℝ 2 fun p : ℝ × ℝ => g p.1 p.2 :=
    hcirc (contDiff_const.add (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.add contDiff_id).mul contDiff_const))) contDiff_const
  have hgπ : circleMap (z + ((1 + 0) * r : ℝ)) r Real.pi = z := by simp [circleMap]
  have hDz : HasFDerivAt D (fderiv ℝ D z) z := (hD.differentiable (by norm_num) z).hasFDerivAt
  have hd2 : deriv (g 0) Real.pi = fderiv ℝ D z ((r : ℂ) * -Complex.I) := by
    have hc : HasDerivAt (fun t : ℝ => circleMap (z + ((1 + 0) * r : ℝ)) r t)
        ((r : ℂ) * -Complex.I) Real.pi := by
      simpa [circleMap] using
        ((((hasDerivAt_id Real.pi).ofReal_comp.mul_const Complex.I).cexp).const_mul
          (r : ℂ)).const_add (z + ((1 + 0) * r : ℝ))
    exact (hDz.comp_hasDerivAt_of_eq Real.pi hc hgπ.symm).deriv
  have hdu : deriv (fun v => g v Real.pi) 0 = fderiv ℝ D z (r : ℂ) := by
    have hc : HasDerivAt (fun v : ℝ => circleMap (z + ((1 + v) * r : ℝ)) r Real.pi) (r : ℂ) 0 := by
      simpa [circleMap] using
        ((((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const r).ofReal_comp.const_add z).add_const
          ((r : ℂ) * Complex.exp (Real.pi * Complex.I))
    exact (hDz.comp_hasDerivAt_of_eq (0 : ℝ) hc hgπ.symm).deriv
  have hjump := linkingIntegral_sub_eq_of_crossing (g₁ := fun _ : ℝ => K) (g₂ := g)
    (a := -1) (b := 1) (s₀ := s₀) (t₀ := Real.pi) (by norm_num) one_pos hK₁ hg (fun _ => hp)
    (fun u t => congrArg D (periodic_circleMap _ _ t)) (h0.trans (congrArg D hgπ).symm) ?_ ?_
  · -- beyond the crossing there is no linking
    have hzero : linkingIntegral K (g 1) = 0 := by
      refine linkingIntegral_eq_zero_of_disc (hK.of_le (by norm_num)) hp
        ((hg.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num))
        (D := fun w => D (z + ((1 + 1) * r : ℝ) + r * w))
        (hD.continuous.comp (by fun_prop)).continuousOn (fun t => rfl) ?_
      rintro w hw ⟨s, hs⟩
      have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      refine hmiss ?_ (fun he => ?_) s hs
      · refine (norm_add_le _ _).trans ?_
        refine (add_le_add ((norm_add_le _ _)) le_rfl).trans ?_
        simp [abs_of_pos hr0]
        norm_num
        nlinarith
      · have h1 : (r : ℂ) * (2 + w) = 0 := by
          push_cast at he
          linear_combination he
        have h2 : w = -2 := by
          have := (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hr0.ne')
          linear_combination this
        rw [h2] at hw'
        norm_num at hw'
    rw [hzero, show g (-1) = fun t => D (circleMap z r t) from funext fun t => by simp [g]] at hjump
    refine ⟨-Real.sign (tripleProduct (deriv K s₀) (deriv (g 0) Real.pi)
      (deriv (fun _ : ℝ => K s₀) 0 - deriv (fun v => g v Real.pi) 0)), ?_, ?_⟩
    · rcases Real.sign_apply_eq (tripleProduct (deriv K s₀) (deriv (g 0) Real.pi)
        (deriv (fun _ : ℝ => K s₀) 0 - deriv (fun v => g v Real.pi) 0)) with h | h | h
      · exact Or.inl (by rw [h]; norm_num)
      · exact absurd (Real.sign_eq_zero_iff.1 h) (by
          rw [hd2, hdu, deriv_const, zero_sub, ← map_neg]
          exact tripleProduct_ne_zero hDi htr fun p q hpq => by
            have e1 := congrArg Complex.re hpq
            have e2 := congrArg Complex.im hpq
            simp [hr0.ne'] at e1 e2
            exact ⟨e2, e1⟩)
      · exact Or.inr (by rw [h])
    · rw [hshrink]
      linarith
  · intro u hu s t hst
    have hb : circleMap (z + ((1 + u) * r : ℝ)) r t = z := by
      by_contra hne
      refine hmiss ((norm_circleMap_le _ hr0.le t).trans ?_) hne s hst
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ (1 + u) * r by nlinarith [hu.1])]
      nlinarith [hu.2]
    have he : Complex.exp (t * Complex.I) = -((1 + u : ℝ) : ℂ) := by
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      rw [circleMap] at hb
      push_cast at hb ⊢
      exact mul_left_cancel₀ hrc (by linear_combination hb)
    have hu0 : u = 0 := by
      have := congrArg (‖·‖) he
      simp only [Complex.norm_exp_ofReal_mul_I, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 1 + u by linarith [hu.1])] at this
      linarith
    subst hu0
    refine ⟨rfl, ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hKi s s₀ (hst.trans ((congrArg D hb).trans h0.symm))
      exact ⟨k, by linarith⟩
    · rw [add_zero, Complex.ofReal_one, ← Complex.exp_pi_mul_I,
        Complex.exp_eq_exp_iff_exists_int] at he
      obtain ⟨k, hk⟩ := he
      exact ⟨k, by simpa using congrArg Complex.im hk⟩
  · rw [hd2, hdu, deriv_const, zero_sub, ← map_neg]
    exact tripleProduct_ne_zero hDi htr fun p q hpq => by
      have e1 := congrArg Complex.re hpq
      have e2 := congrArg Complex.im hpq
      simp [hr0.ne'] at e1 e2
      exact ⟨e2, e1⟩

/-- **A component that crosses a spanning disc of another once links it once.** -/
theorem sphereLinkingNumber_eq_one_or_neg_one {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {a b : Fin n} (hab : b ≠ a)
    {d : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d)
    (hdi : ∀ w ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w))
    (hda : ∀ t : ℝ, d (Complex.exp (t * Complex.I)) = L a t) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {s : ℝ} (h0 : L b s = d z)
    (honly : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, L b t = d w → w = z)
    (htr : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L b) s (1 : ℝ) ∉ Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z)) :
    L.sphereLinkingNumber b a = 1 ∨ L.sphereLinkingNumber b a = -1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a point near the pole off the components and the disc, rotated to the pole
  have hdE : ContDiff ℝ ∞ fun w : ℂ => (d w : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hd)
  let G : Option (Fin n) → ℂ → EuclideanSpace ℝ (Fin 4) := fun o =>
    o.elim (fun w => (d w : EuclideanSpace ℝ (Fin 4)))
      fun i w => (L i w.re : EuclideanSpace ℝ (Fin 4))
  have hG : ∀ o, ContDiff ℝ 1 (G o) := by
    rintro (_ | i)
    · exact hdE.of_le (by simp)
    · exact ((L.contDiff_coe_sphere i).comp Complex.reCLM.contDiff).of_le (by simp)
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℂ)
    (G := G) hG (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]; norm_num)
    (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp) one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg,
      ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)), norm_smul] at hpN
    simp at hpN
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ :=
    InnerProductGeometry.exists_rotation_path (N := (spherePole : EuclideanSpace ℝ (Fin 4)))
      (p := p) (by simp) hp1 hpN'
  have h01 : L.IsotopicB (L.rotate (R 1)) := by
    have h := Link.isotopic_of_isSmoothFamily ((Link.isSmoothFamily_const L).rotate hRs) 0 1
    simp only [hR0, Link.rotate_refl] at h
    exact h
  have hmissE : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ≠ p → Manifold.sphereEquiv (R 1) x ≠ spherePole := by
    intro x hx h
    apply hx
    have h' : (R 1) (x : EuclideanSpace ℝ (Fin 4)) = (spherePole : EuclideanSpace ℝ (Fin 4)) := by
      rw [← Manifold.coe_sphereEquiv, h]
    rw [← hR1] at h'
    exact (R 1).injective h'
  have hmiss : ∀ i t, L.rotate (R 1) i t ≠ spherePole := fun i t =>
    hmissE (L i t) fun h => hp (some i) ⟨(t : ℂ), by simpa [G] using h⟩
  have hmissd : ∀ w, Manifold.sphereEquiv (R 1) (d w) ≠ spherePole := fun w =>
    hmissE (d w) fun h => hp none ⟨w, h⟩
  obtain ⟨k', hk', hk'proj⟩ := Link.exists_toSphere_eq (L.rotate (R 1)) hmiss
  let D : ℂ → EuclideanSpace ℝ (Fin 3) := fun w =>
    stereoProj (Manifold.sphereEquiv (R 1) (d w))
  have hD : ContDiff ℝ ∞ D := contDiffOn_stereoProj.comp_contDiff
    ((R 1).toContinuousLinearEquiv.contDiff.comp hdE)
    fun w => by
      have := apply_three_ne_one_of_ne_spherePole (hmissd w)
      simpa [Manifold.coe_sphereEquiv] using this
  have hED : (fun w => ((stereoInv (D w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) = fun w => R 1 (d w : EuclideanSpace ℝ (Fin 4)) :=
    funext fun w => by
      rw [show D w = stereoProj (Manifold.sphereEquiv (R 1) (d w)) from rfl,
        stereoInv_stereoProj_of_ne_spherePole (hmissd w), Manifold.coe_sphereEquiv]
  have hEK : ∀ i, (fun t => ((stereoInv (k' i t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) = fun t => R 1 (L i t : EuclideanSpace ℝ (Fin 4)) :=
    fun i => funext fun t => by
      rw [show stereoInv (k' i t) = k'.toSphere i t from rfl, hk']
      exact Manifold.coe_sphereEquiv _ _
  have hinj : ∀ {x y}, stereoProj (Manifold.sphereEquiv (R 1) x) =
      stereoProj (Manifold.sphereEquiv (R 1) y) → Manifold.sphereEquiv (R 1) x ≠ spherePole →
      Manifold.sphereEquiv (R 1) y ≠ spherePole → x = y := fun h hx hy => by
    have := congrArg stereoInv h
    rw [stereoInv_stereoProj_of_ne_spherePole hx, stereoInv_stereoProj_of_ne_spherePole hy] at this
    exact (Manifold.sphereEquiv (R 1)).injective this
  -- the differentials, read in the space of the sphere
  have hE : ContDiff ℝ ∞ fun x => ((stereoInv x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp contMDiff_stereoInv)
  have hdD : (fderiv ℝ (fun x => ((stereoInv x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) (D z)).comp (fderiv ℝ D z) =
      ((R 1).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] _).comp
        (fderiv ℝ (fun w => (d w : EuclideanSpace ℝ (Fin 4))) z) := by
    rw [← fderiv_comp z (hE.differentiable (by simp) _) (hD.differentiable (by simp) _),
      ← (R 1).toContinuousLinearEquiv.comp_fderiv]
    exact congrArg (fderiv ℝ · z) hED
  have hι : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x) :=
    fun x => injective_mvfderiv_subtypeVal_sphere x
  have hd4 : ∀ v : ℂ, fderiv ℝ (fun w => (d w : EuclideanSpace ℝ (Fin 4))) z v =
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) (d z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z v) := fun v => by
    have := mfderiv_comp z
      (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞) |>.mdifferentiableAt
        (by simp)) (hd.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at this
    exact congrArg (fun φ => φ v) this
  obtain ⟨ε, hε, hint⟩ := exists_linkingIntegral_eq (K := k' b) (D := D) (z := z) (s₀ := s)
    ((k'.contDiff b).of_le ENat.LEInfty.out) (k'.periodic b) (fun s t h => (k'.injective h).2)
    (hD.of_le ENat.LEInfty.out) (mem_ball_zero_iff.1 hz)
    (by rw [hk'proj]; exact congrArg (fun x => stereoProj (Manifold.sphereEquiv (R 1) x)) h0)
    (fun w hw t h => honly w hw t (hinj (by rw [hk'proj] at h; exact h) (hmiss b t) (hmissd w)))
    (fun v₁ v₂ h => by
      have h1 := congrArg (fun v => fderiv ℝ (fun x =>
        ((stereoInv x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
          (D z) v) h
      have e := fun v => DFunLike.congr_fun hdD v
      simp only [ContinuousLinearMap.comp_apply] at e
      simp only [e, hd4] at h1
      exact hdi z (ball_subset_closedBall hz) (hι _ ((R 1).toContinuousLinearEquiv.injective h1)))
    (by
      rintro ⟨v, hv⟩
      apply htr
      refine ⟨v, hι _ ?_⟩
      have h1 := congrArg (fun x => fderiv ℝ (fun x =>
        ((stereoInv x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)))
          (D z) x) hv
      have e := DFunLike.congr_fun hdD v
      simp only [ContinuousLinearMap.comp_apply] at e
      simp only [e, hd4] at h1
      have hK4 : HasDerivAt (fun t => (L b t : EuclideanSpace ℝ (Fin 4)))
          (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) (L b s)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L b) s (1 : ℝ))) s := by
        have := mfderiv_comp s
          (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)
            |>.mdifferentiableAt (by simp)) ((L.contMDiff b).mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv] at this
        have hd' := ((L.contDiff_coe_sphere b).differentiable (by simp) s).hasDerivAt
        rw [← fderiv_apply_one_eq_deriv] at hd'
        exact (congrArg (fun φ => φ (1 : ℝ)) this) ▸ hd'
      have h2 : D z = k' b s := by
        rw [hk'proj]
        exact (congrArg (fun x => stereoProj (Manifold.sphereEquiv (R 1) x)) h0).symm
      have h3 : HasDerivAt (fun t => R 1 (L b t : EuclideanSpace ℝ (Fin 4)))
          (fderiv ℝ (fun x => ((stereoInv x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) (D z) (deriv (k' b) s)) s := by
        rw [← hEK b]
        exact (hE.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq s
          (((k'.contDiff b).differentiable (by simp) s).hasDerivAt) h2
      have h4 := h3.unique
        ((R 1).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s hK4)
      rw [h4] at h1
      have h5 := (R 1).toContinuousLinearEquiv.injective h1
      have key : ∀ x y, x = y → ∀ w : EuclideanSpace ℝ (Fin 3),
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x w =
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) y w := by
        rintro x y rfl w
        rfl
      exact h5.trans (key _ _ h0 _))
  rw [h01.sphereLinkingNumber_eq b a, ← hk', Link.sphereLinkingNumber_toSphere]
  have hc := k'.linkingNumber_cast hab
  have hDa : (fun t : ℝ => D (Complex.exp (t * Complex.I))) = k' a := funext fun t => by
    rw [hk'proj]
    exact congrArg (fun x => stereoProj (Manifold.sphereEquiv (R 1) x)) (hda t)
  rw [← hDa, hint, mul_div_cancel_left₀ _ (by positivity : (4 * Real.pi) ≠ 0)] at hc
  rcases hε with rfl | rfl
  · exact Or.inl (by exact_mod_cast hc)
  · exact Or.inr (by exact_mod_cast hc)

end HandleCalculus.DiscCrossing
