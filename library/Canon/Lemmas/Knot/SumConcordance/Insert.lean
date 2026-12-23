/-
Insertion of a small summand into a concordance along a tube.
-/
import Canon.Knot.Concordance
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.SpunAnnulusSum
import Canon.Lemmas.Knot.SumConcordance.Tube

/-!
# Insertion of a small summand into a concordance

Let `F` be a concordance in `ℝ³` between two right-capped knots `k₁` and `k₁'`, with a thin tube
`Knot.SumConcordance.tubeMap F N₁ N₂` around the arc `u ↦ F (0, u)` whose frame is
`((1, 0, 0), 0)`, `((0, 0, 1), 0)` near both ends, and let `k₂` be a left-capped knot written in
the chart `(s, y, z) ↦ (cos s + y, sin s, z)` around the unit circle as `t ↦ (σ t, η t, ζ t)`, a
curve inside the tube that is `t ↦ (t, 0, 0)` outside a short window.  Then
`(t, u) ↦ tubeMap F N₁ N₂ ((σ t, u), (η t, ζ t))` is a concordance from the knot that follows
`k₁` where `cos t ≤ 0` and `k₂` elsewhere to the knot that follows `k₁'` where `cos t ≤ 0` and
`k₂` elsewhere (`Knot.SumConcordance.isConcordance_insert`).
-/

open scoped ContDiff Manifold

namespace Knot

namespace SumConcordance

/-- A parameter `t` with `cos t > cos δ`, where `0 < δ < π`, differs by an integer multiple of
`2π` from a parameter of absolute value less than `δ`. -/
theorem exists_abs_lt_of_cos_lt {δ t : ℝ} (hδ : 0 < δ)
    (h : Real.cos δ < Real.cos t) : ∃ (t₀ : ℝ) (n : ℤ), t = t₀ + n * (2 * Real.pi) ∧ |t₀| < δ := by
  refine ⟨toIocMod Real.two_pi_pos (-Real.pi) t, toIocDiv Real.two_pi_pos (-Real.pi) t, ?_, ?_⟩
  · have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t
    rw [zsmul_eq_mul] at this
    exact this.symm
  · set t₀ := toIocMod Real.two_pi_pos (-Real.pi) t with ht₀
    have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) t
    have hcos : Real.cos t₀ = Real.cos t := by
      have h1 := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) t
      rw [zsmul_eq_mul] at h1
      rw [← h1, Real.cos_add_int_mul_two_pi]
    by_contra hcon
    have h2 : δ ≤ |t₀| := not_lt.1 hcon
    have h3 : |t₀| ≤ Real.pi := by
      rw [abs_le]
      constructor
      · exact hmem.1.le
      · have := hmem.2
        linarith
    have h4 : Real.cos |t₀| ≤ Real.cos δ :=
      Real.cos_le_cos_of_nonneg_of_le_pi hδ.le h3 h2
    rw [Real.cos_abs, hcos] at h4
    linarith

/-- A parameter of absolute value less than `δ ≤ π` has cosine greater than `cos δ`. -/
theorem cos_lt_cos_of_abs_lt {δ t : ℝ} (hδπ : δ ≤ Real.pi) (h : |t| < δ) :
    Real.cos δ < Real.cos t := by
  rw [← Real.cos_abs t]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) hδπ h

/-- A curve of the form `t ↦ (cos (σ t) + η t, sin (σ t), ζ t)` with nonzero velocity at `t` has
a chart curve `(σ, η, ζ)` with nonzero velocity at `t`. -/
theorem deriv_chart_ne_zero {k : ℝ → EuclideanSpace ℝ (Fin 3)} {σ η ζ : ℝ → ℝ} {t : ℝ}
    (hσ : DifferentiableAt ℝ σ t) (hη : DifferentiableAt ℝ η t) (hζ : DifferentiableAt ℝ ζ t)
    (hk : ∀ t, k t = !₂[Real.cos (σ t) + η t, Real.sin (σ t), ζ t]) (hd : deriv k t ≠ 0) :
    ¬ (deriv σ t = 0 ∧ deriv η t = 0 ∧ deriv ζ t = 0) := by
  rintro ⟨h1, h2, h3⟩
  apply hd
  have hk' : k = fun t => !₂[Real.cos (σ t) + η t, Real.sin (σ t), ζ t] := funext hk
  have hσ' : HasDerivAt σ 0 t := h1 ▸ hσ.hasDerivAt
  have hη' : HasDerivAt η 0 t := h2 ▸ hη.hasDerivAt
  have hζ' : HasDerivAt ζ 0 t := h3 ▸ hζ.hasDerivAt
  have h : HasDerivAt k (0 : EuclideanSpace ℝ (Fin 3)) t := by
    rw [hk', hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · have hc : HasDerivAt (fun s => Real.cos (σ s) + η s) (-Real.sin (σ t) * 0 + 0) t :=
        hσ'.cos.add hη'
      have hc' : HasDerivAt (fun s => Real.cos (σ s) + η s) 0 t := by simpa using hc
      simpa using hc'
    · have hc : HasDerivAt (fun s => Real.sin (σ s)) (Real.cos (σ t) * 0) t := hσ'.sin
      have hc' : HasDerivAt (fun s => Real.sin (σ s)) 0 t := by simpa using hc
      simpa using hc'
    · simpa using hζ'
  exact h.deriv

/-- **Insertion of a small summand into a concordance.**  Let `F` be a concordance in `ℝ³` from
`k₁` to `k₁'`, both running along the unit circle where `cos t > 0`, with a thin tube
`tubeMap F N₁ N₂` around the arc `u ↦ F (0, u)` whose frame is `((1, 0, 0), 0)`,
`((0, 0, 1), 0)` near both ends, and let the knot `k₂` be
`t ↦ (cos (σ t) + η t, sin (σ t), ζ t)`, where the curve `(σ, η, ζ)` lies in the tube for
`|t| < δ` and is `t ↦ (t, 0, 0)` where `cos t < cos δ₀`, with `0 < δ₀ < δ < π / 2`.  Then
`(t, u) ↦ tubeMap F N₁ N₂ ((σ t, u), (η t, ζ t))` is a concordance between the knots that follow
`k₁`, respectively `k₁'`, where `cos t ≤ 0` and `k₂` elsewhere. -/
theorem isConcordance_insert
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {N₁ N₂ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    {k₁ k₁' k₂ s s' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {σ η ζ : ℝ → ℝ} {ε δ r δ₀ : ℝ}
    (hF : ContDiff ℝ ∞ F) (hN₁ : ContDiff ℝ ∞ N₁) (hN₂ : ContDiff ℝ ∞ N₂)
    (hper : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (hinj : ∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi))
    (himm : ∀ p, Function.Injective (fderiv ℝ F p)) (hε : 0 < ε)
    (hbot : ∀ t u, u < ε → F (t, u) = (k₁ 0 t, u))
    (htop : ∀ t u, 1 - ε < u → F (t, u) = (k₁' 0 t, u))
    (hmid : ∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1)
    (hN : ∀ u, u < ε ∨ 1 - ε < u → N₁ u = (!₂[1, 0, 0], 0) ∧ N₂ u = (!₂[0, 0, 1], 0))
    (hδ : 0 < δ) (hδ2 : δ < Real.pi / 2)
    (htinj : ∀ s u y z s' u' y' z', |s| < δ → |y| < r → |z| < r → |s'| < δ → |y'| < r →
      |z'| < r → tubeMap F N₁ N₂ ((s, u), (y, z)) = tubeMap F N₁ N₂ ((s', u'), (y', z')) →
        s = s' ∧ u = u' ∧ y = y' ∧ z = z')
    (htcore : ∀ s u y z t u', |s| < δ → |y| < r → |z| < r →
      tubeMap F N₁ N₂ ((s, u), (y, z)) = F (t, u') →
        y = 0 ∧ z = 0 ∧ u = u' ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi))
    (htimm : ∀ s u y z, |s| < δ → |y| < r → |z| < r →
      Function.Injective (fderiv ℝ (tubeMap F N₁ N₂) ((s, u), (y, z))))
    (hth : ∀ s u y z, |s| < δ → |y| < r → |z| < r → 0 < u → u < 1 →
      0 < (tubeMap F N₁ N₂ ((s, u), (y, z))).2 ∧ (tubeMap F N₁ N₂ ((s, u), (y, z))).2 < 1)
    (hc₁ : ∀ t, 0 < Real.cos t → k₁ 0 t = unknotCurve t)
    (hc₁' : ∀ t, 0 < Real.cos t → k₁' 0 t = unknotCurve t)
    (hδ₀ : 0 < δ₀) (hδ₀δ : δ₀ < δ)
    (hσ : ContDiff ℝ ∞ σ) (hη : ContDiff ℝ ∞ η) (hζ : ContDiff ℝ ∞ ζ)
    (hσp : ∀ t, σ (t + 2 * Real.pi) = σ t + 2 * Real.pi)
    (hηp : ∀ t, η (t + 2 * Real.pi) = η t) (hζp : ∀ t, ζ (t + 2 * Real.pi) = ζ t)
    (hk₂ : ∀ t, k₂ 0 t = !₂[Real.cos (σ t) + η t, Real.sin (σ t), ζ t])
    (hstd : ∀ t, Real.cos t < Real.cos δ₀ → σ t = t ∧ η t = 0 ∧ ζ t = 0)
    (hwin : ∀ t, |t| < δ → |σ t| < δ ∧ |η t| < r ∧ |ζ t| < r)
    (hs : ∀ t, s 0 t = if Real.cos t ≤ 0 then k₁ 0 t else k₂ 0 t)
    (hs' : ∀ t, s' 0 t = if Real.cos t ≤ 0 then k₁' 0 t else k₂ 0 t) :
    IsConcordance s s' (fun p => tubeMap F N₁ N₂ ((σ p.1, p.2), (η p.1, ζ p.1))) := by
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    fun p => tubeMap F N₁ N₂ ((σ p.1, p.2), (η p.1, ζ p.1)) with hG
  have hδπ : δ < Real.pi := by linarith [Real.pi_pos]
  have hcosδ : Real.cos δ < Real.cos δ₀ :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hδ₀.le hδπ.le hδ₀δ
  have hcosδ0 : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ2⟩
  -- periodicity under integer multiples of the period
  have hσn : ∀ t (n : ℤ), σ (t + n * (2 * Real.pi)) = σ t + n * (2 * Real.pi) := by
    intro t n
    have hθ : Function.Periodic (fun t => σ t - t) (2 * Real.pi) := fun t => by
      show σ (t + 2 * Real.pi) - (t + 2 * Real.pi) = σ t - t
      rw [hσp]
      ring
    have h1 : σ (t + n * (2 * Real.pi)) - (t + n * (2 * Real.pi)) = σ t - t := hθ.int_mul n t
    linarith
  have hηn : ∀ t (n : ℤ), η (t + n * (2 * Real.pi)) = η t := fun t n =>
    (show Function.Periodic η (2 * Real.pi) from hηp).int_mul n t
  have hζn : ∀ t (n : ℤ), ζ (t + n * (2 * Real.pi)) = ζ t := fun t n =>
    (show Function.Periodic ζ (2 * Real.pi) from hζp).int_mul n t
  have hFn : ∀ t u (n : ℤ), F (t + n * (2 * Real.pi), u) = F (t, u) := fun t u n =>
    ThinTube.apply_add_int_mul hper t n u
  have hGn : ∀ t u (n : ℤ), G (t + n * (2 * Real.pi), u) = G (t, u) := by
    intro t u n
    simp only [hG, tubeMap]
    rw [hσn, hηn, hζn, hFn]
  have hGper : ∀ t u, G (t + 2 * Real.pi, u) = G (t, u) := by
    intro t u
    have := hGn t u 1
    simpa using this
  have hGstd : ∀ t u, Real.cos t < Real.cos δ₀ → G (t, u) = F (t, u) := by
    intro t u ht
    obtain ⟨e1, e2, e3⟩ := hstd t ht
    simp only [hG]
    rw [e1, e2, e3]
    exact tubeMap_zero F N₁ N₂ (t, u)
  have hGs : ContDiff ℝ ∞ G :=
    (contDiff_tubeMap hF hN₁ hN₂).comp (((hσ.comp contDiff_fst).prodMk contDiff_snd).prodMk
      ((hη.comp contDiff_fst).prodMk (hζ.comp contDiff_fst)))
  -- the two ends
  have hend : ∀ (k S : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ), (∀ t, F (t, u) = (k t, u)) →
      N₁ u = (!₂[1, 0, 0], 0) → N₂ u = (!₂[0, 0, 1], 0) →
      (∀ t, 0 < Real.cos t → k t = unknotCurve t) →
      (∀ t, S t = if Real.cos t ≤ 0 then k t else k₂ 0 t) → ∀ t, G (t, u) = (S t, u) := by
    intro k S u hFk hN1 hN2 hk hS t
    rcases lt_or_ge (Real.cos δ) (Real.cos t) with h | h
    · have hpos : 0 < Real.cos t := lt_trans hcosδ0 h
      obtain ⟨t₀, n, rfl, ht₀⟩ := exists_abs_lt_of_cos_lt hδ h
      obtain ⟨b1, b2, b3⟩ := hwin t₀ ht₀
      have hcσ : 0 < Real.cos (σ (t₀ + n * (2 * Real.pi))) := by
        rw [hσn, Real.cos_add_int_mul_two_pi]
        exact lt_trans hcosδ0 (cos_lt_cos_of_abs_lt hδπ.le b1)
      rw [hS, if_neg (not_le.2 hpos), hk₂]
      simp only [hG, tubeMap]
      rw [hFk, hN1, hN2, hk _ hcσ]
      refine Prod.ext ?_ (by simp)
      ext i
      fin_cases i <;> simp [unknotCurve]
    · have h' : Real.cos t < Real.cos δ₀ := lt_of_le_of_lt h hcosδ
      rw [hGstd t u h', hFk t, hS t]
      split_ifs with hc
      · rfl
      · obtain ⟨e1, e2, e3⟩ := hstd t h'
        rw [hk₂ t, e1, e2, e3, hk t (not_le.1 hc)]
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> simp [unknotCurve]
  refine ⟨Annulus.contMDiff_of_contDiff hGs, hGper, ⟨ε, hε, fun t u hu => ?_⟩,
    ⟨ε, hε, fun t u hu => ?_⟩, fun t u hu0 hu1 => ?_, fun a b u v he => ?_, fun p => ?_⟩
  · exact hend (k₁ 0) (s 0) u (fun t => hbot t u hu) (hN u (Or.inl hu)).1 (hN u (Or.inl hu)).2
      hc₁ hs t
  · exact hend (k₁' 0) (s' 0) u (fun t => htop t u hu) (hN u (Or.inr hu)).1
      (hN u (Or.inr hu)).2 hc₁' hs' t
  · -- heights
    rcases lt_or_ge (Real.cos δ) (Real.cos t) with h | h
    · obtain ⟨t₀, n, rfl, ht₀⟩ := exists_abs_lt_of_cos_lt hδ h
      obtain ⟨b1, b2, b3⟩ := hwin t₀ ht₀
      rw [hGn]
      exact hth _ _ _ _ b1 b2 b3 hu0 hu1
    · rw [hGstd t u (lt_of_le_of_lt h hcosδ)]
      exact hmid t u hu0 hu1
  · -- injectivity
    rcases lt_or_ge (Real.cos δ) (Real.cos a) with ha | ha <;>
      rcases lt_or_ge (Real.cos δ) (Real.cos b) with hb | hb
    · obtain ⟨a₀, n, rfl, ha₀⟩ := exists_abs_lt_of_cos_lt hδ ha
      obtain ⟨b₀, m, rfl, hb₀⟩ := exists_abs_lt_of_cos_lt hδ hb
      obtain ⟨a1, a2, a3⟩ := hwin a₀ ha₀
      obtain ⟨b1, b2, b3⟩ := hwin b₀ hb₀
      rw [hGn, hGn] at he
      obtain ⟨e1, e2, e3, e4⟩ := htinj _ _ _ _ _ _ _ _ a1 a2 a3 b1 b2 b3 he
      have hkk : k₂ 0 a₀ = k₂ 0 b₀ := by rw [hk₂, hk₂, e1, e3, e4]
      obtain ⟨-, j, hj⟩ := k₂.injective hkk
      refine ⟨e2, j + n - m, ?_⟩
      push_cast
      linarith
    · obtain ⟨a₀, n, rfl, ha₀⟩ := exists_abs_lt_of_cos_lt hδ ha
      obtain ⟨a1, a2, a3⟩ := hwin a₀ ha₀
      rw [hGn, hGstd b v (lt_of_le_of_lt hb hcosδ)] at he
      obtain ⟨-, -, -, m, hm⟩ := htcore _ _ _ _ _ _ a1 a2 a3 he
      exfalso
      have hb' : b = σ a₀ - m * (2 * Real.pi) := by linarith
      rw [hb', Real.cos_sub_int_mul_two_pi] at hb
      linarith [cos_lt_cos_of_abs_lt hδπ.le a1]
    · obtain ⟨b₀, m, rfl, hb₀⟩ := exists_abs_lt_of_cos_lt hδ hb
      obtain ⟨b1, b2, b3⟩ := hwin b₀ hb₀
      rw [hGn, hGstd a u (lt_of_le_of_lt ha hcosδ)] at he
      obtain ⟨-, -, -, j, hj⟩ := htcore _ _ _ _ _ _ b1 b2 b3 he.symm
      exfalso
      have ha' : a = σ b₀ - j * (2 * Real.pi) := by linarith
      rw [ha', Real.cos_sub_int_mul_two_pi] at ha
      linarith [cos_lt_cos_of_abs_lt hδπ.le b1]
    · rw [hGstd a u (lt_of_le_of_lt ha hcosδ), hGstd b v (lt_of_le_of_lt hb hcosδ)] at he
      exact hinj a b u v he
  · -- the differential
    obtain ⟨t, u⟩ := p
    refine Annulus.injective_mfderiv_of_injective_fderiv (hGs.differentiable (by simp) _) ?_
    rcases lt_or_ge (Real.cos δ) (Real.cos t) with h | h
    · obtain ⟨t₀, n, rfl, ht₀⟩ := exists_abs_lt_of_cos_lt hδ h
      obtain ⟨b1, b2, b3⟩ := hwin t₀ ht₀
      rw [ThinTube.fderiv_add_int_mul hGper t₀ n u]
      set κ : ℝ × ℝ → (ℝ × ℝ) × ℝ × ℝ := fun p => ((σ p.1, p.2), (η p.1, ζ p.1)) with hκ
      have hσd : HasFDerivAt (fun p : ℝ × ℝ => σ p.1)
          (deriv σ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, u) :=
        ((hσ.differentiable (by simp) t₀).hasDerivAt).comp_hasFDerivAt (t₀, u) hasFDerivAt_fst
      have hηd : HasFDerivAt (fun p : ℝ × ℝ => η p.1)
          (deriv η t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, u) :=
        ((hη.differentiable (by simp) t₀).hasDerivAt).comp_hasFDerivAt (t₀, u) hasFDerivAt_fst
      have hζd : HasFDerivAt (fun p : ℝ × ℝ => ζ p.1)
          (deriv ζ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, u) :=
        ((hζ.differentiable (by simp) t₀).hasDerivAt).comp_hasFDerivAt (t₀, u) hasFDerivAt_fst
      have hκd : HasFDerivAt κ
          (((deriv σ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
            ((deriv η t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (deriv ζ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))) (t₀, u) :=
        (hσd.prodMk hasFDerivAt_snd).prodMk (hηd.prodMk hζd)
      have hT : DifferentiableAt ℝ (tubeMap F N₁ N₂) (κ (t₀, u)) :=
        (contDiff_tubeMap hF hN₁ hN₂).differentiable (by simp) _
      have hcomp : fderiv ℝ G (t₀, u) = (fderiv ℝ (tubeMap F N₁ N₂) (κ (t₀, u))).comp
          (((deriv σ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
            ((deriv η t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (deriv ζ t₀ • ContinuousLinearMap.fst ℝ ℝ ℝ))) :=
        (hT.hasFDerivAt.comp (t₀, u) hκd).fderiv
      rw [hcomp]
      have hne := deriv_chart_ne_zero (hσ.differentiable (by simp) t₀)
        (hη.differentiable (by simp) t₀) (hζ.differentiable (by simp) t₀) hk₂
        (k₂.deriv_ne_zero 0 t₀)
      refine (htimm _ _ _ _ b1 b2 b3).comp ?_
      rw [injective_iff_map_eq_zero]
      intro v hv
      have e1 : deriv σ t₀ * v.1 = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ × ℝ => q.1.1) hv
      have e2 : v.2 = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ × ℝ => q.1.2) hv
      have e3 : deriv η t₀ * v.1 = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ × ℝ => q.2.1) hv
      have e4 : deriv ζ t₀ * v.1 = 0 := congrArg (fun q : (ℝ × ℝ) × ℝ × ℝ => q.2.2) hv
      have hv1 : v.1 = 0 := by
        by_contra hv1
        exact hne ⟨(mul_eq_zero.1 e1).resolve_right hv1, (mul_eq_zero.1 e3).resolve_right hv1,
          (mul_eq_zero.1 e4).resolve_right hv1⟩
      exact Prod.ext hv1 e2
    · have h' : Real.cos t < Real.cos δ₀ := lt_of_le_of_lt h hcosδ
      have hopen : IsOpen {q : ℝ × ℝ | Real.cos q.1 < Real.cos δ₀} :=
        isOpen_lt (Real.continuous_cos.comp continuous_fst) continuous_const
      have heq : G =ᶠ[nhds (t, u)] F := by
        filter_upwards [hopen.mem_nhds (show (t, u) ∈ {q : ℝ × ℝ | Real.cos q.1 < Real.cos δ₀}
          from h')] with q hq
        exact hGstd q.1 q.2 hq
      rw [heq.fderiv_eq]
      exact himm _

end SumConcordance

end Knot
