/-
Generic movies meet in regular crossings.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.AffineGeneric
import Canon.Lemmas.Knot.AlexanderOne.Chain.Crossing
import Canon.Lemmas.Knot.AlexanderOne.Chain.ThickFamily
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Generic movies

For almost all perturbations of finitely many movies, any two of finitely many of their branches
meet only in regular crossings while they move, apart from a branch meeting its own movie at one
angle, and no three meet in one point.

## Main definitions

* `Knot.AlexanderOne.Chain.perturbationDiff`

## Main results

* `Knot.AlexanderOne.Chain.ae_forall_not_triple`
* `Knot.AlexanderOne.Chain.exists_mem_generic_perturbation`

-/

open scoped ContDiff Topology
open Set Real Function Filter MeasureTheory Module

noncomputable section

namespace Knot.AlexanderOne.Chain

variable {ι : Type*} [Fintype ι] {Γ W : ι → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- One entry of the perturbations of finitely many movies. -/
def slot (m : ι) (k : Fin 3) :
    (ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => EuclideanSpace ℝ (Fin 3)) k).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Fin 3 → EuclideanSpace ℝ (Fin 3)) m)

/-- The perturbation of the separation of two branches is linear in the perturbations. -/
def perturbationDiff (i j : ι) (x : ℝ × ℝ × ℝ) :
    (ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  moveWeight x.1 • ((slot i 0 + cos x.2.1 • slot i 1 + sin x.2.1 • slot i 2) -
    (slot j 0 + cos x.2.2 • slot j 1 + sin x.2.2 • slot j 2))

omit [Fintype ι] in
/-- The values of the perturbation of a separation. -/
theorem perturbationDiff_apply (i j : ι) (x : ℝ × ℝ × ℝ)
    (τ : ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) : perturbationDiff i j x τ =
      moveWeight x.1 • ((τ i 0 + cos x.2.1 • τ i 1 + sin x.2.1 • τ i 2) -
        (τ j 0 + cos x.2.2 • τ j 1 + sin x.2.2 • τ j 2)) := rfl

omit [Fintype ι] in
/-- The separation of perturbed branches. -/
theorem separation_branch (i j : ι) (a b : ℝ → ℝ) (τ : ι → Fin 3 → EuclideanSpace ℝ (Fin 3))
    (x : ℝ × ℝ × ℝ) :
    separation (movingBranch (Γ i) (W i) (τ i) a) (movingBranch (Γ j) (W j) (τ j) b) x =
      separation (movingBranch (Γ i) (W i) 0 a) (movingBranch (Γ j) (W j) 0 b) x +
        perturbationDiff i j x τ := by
  simp only [perturbationDiff_apply, separation, movingBranch, branch, movieCurve, Pi.zero_apply]
  module

/-- The perturbation of a separation depends differentiably on time and angles. -/
theorem differentiable_perturbationDiff (i j : ι) :
    Differentiable ℝ (perturbationDiff i j) := by
  have h : ∀ (f : ℝ × ℝ × ℝ → ℝ) (_ : Differentiable ℝ f) (m : ι),
      Differentiable ℝ fun x => slot m 0 + cos (f x) • slot m 1 + sin (f x) • slot m 2 :=
    fun f hf m => ((differentiable_const _).add ((differentiable_cos.comp hf).smul_const _)).add
      ((differentiable_sin.comp hf).smul_const _)
  exact ((contDiff_moveWeight.differentiable (by simp)).comp differentiable_fst).fun_smul
    ((h _ differentiable_snd.fst i).sub (h _ differentiable_snd.snd j))

/-- The embedding of one entry of a perturbation. -/
def entry [DecidableEq ι] (m : ι) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) :=
  (ContinuousLinearMap.single ℝ (fun _ => Fin 3 → EuclideanSpace ℝ (Fin 3)) m).comp
    (ContinuousLinearMap.single ℝ (fun _ => EuclideanSpace ℝ (Fin 3)) k)

/-- For almost all perturbations a pair of branches meets only in regular crossings. -/
theorem ae_forall_crossingDet_ne_zero [MeasurableSpace (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))]
    [BorelSpace (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))]
    (μ : Measure (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]
    (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i))) (hΓ : ∀ i, ContDiff ℝ ∞ (uncurry (Γ i))) (i j : ι)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ τ ∂μ, ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
      (i ≠ j ∨ (x.2.1 : Real.Angle) ≠ x.2.2) →
      movingBranch (Γ i) (W i) (τ i) a x.1 x.2.1 = movingBranch (Γ j) (W j) (τ j) b x.1 x.2.2 →
      crossingDet (movingBranch (Γ i) (W i) (τ i) a) (movingBranch (Γ j) (W j) (τ j) b) x ≠ 0 := by
  classical
  set F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    separation (movingBranch (Γ i) (W i) 0 a) (movingBranch (Γ j) (W j) 0 b) with hF
  have hB : ∀ m {c}, ContDiff ℝ ∞ c → Differentiable ℝ (uncurry (movingBranch (Γ m) (W m) 0 c)) :=
    fun m _ hc => (contDiff_movingBranch (hΓ m) (hW m) hc).differentiable (by simp)
  have h1 : Differentiable ℝ fun x : ℝ × ℝ × ℝ => movingBranch (Γ i) (W i) 0 a x.1 x.2.1 :=
    Differentiable.comp (g := uncurry (movingBranch (Γ i) (W i) 0 a))
      (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (hB i ha)
      (differentiable_fst.prodMk differentiable_snd.fst)
  have h2 : Differentiable ℝ fun x : ℝ × ℝ × ℝ => movingBranch (Γ j) (W j) 0 b x.1 x.2.2 :=
    Differentiable.comp (g := uncurry (movingBranch (Γ j) (W j) 0 b))
      (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) (hB j hb)
      (differentiable_fst.prodMk differentiable_snd.snd)
  have hFd : Differentiable ℝ F := h1.sub h2
  have hχ : Differentiable ℝ fun x : ℝ × ℝ × ℝ => moveWeight x.1 :=
    (contDiff_moveWeight.differentiable (by simp)).comp differentiable_fst
  have key : ∀ (S : Set (ℝ × ℝ × ℝ)) (k : Fin 3) (s : ℝ × ℝ × ℝ → ℝ), IsOpen S →
      Differentiable ℝ s → (∀ u ∈ S, s u ≠ 0) →
      (∀ u ∈ S, ∀ w, perturbationDiff i j u (entry i k w) = s u • w) →
      ∀ᵐ τ ∂μ, ∀ u ∈ S, F u + perturbationDiff i j u τ = 0 →
        Injective (fderiv ℝ (fun u => F u + perturbationDiff i j u τ) u) :=
    fun S k s hS hs hs0 hi => ae_forall_injective_fderiv_affine μ hS hFd.differentiableOn
      (differentiable_perturbationDiff i j).differentiableOn hs.differentiableOn hs0
      (entry i k) (slot i k) (fun w => by simp [slot, entry]) hi (by simp)
  set M : Set (ℝ × ℝ × ℝ) := {x | x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8)}
  have hMo : IsOpen M := isOpen_Ioo.preimage continuous_fst
  have hgoal : ∀ᵐ τ ∂μ, ∀ x ∈ M, (i ≠ j ∨ (x.2.1 : Real.Angle) ≠ x.2.2) →
      F x + perturbationDiff i j x τ = 0 →
      Injective (fderiv ℝ (fun u => F u + perturbationDiff i j u τ) x) := by
    by_cases hij : i = j
    · subst hij
      have h1 := key (M ∩ {x | cos x.2.1 ≠ cos x.2.2}) 1
        (fun x => moveWeight x.1 * (cos x.2.1 - cos x.2.2))
        (hMo.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))) (hχ.mul (by fun_prop))
        (fun u hu => mul_ne_zero (moveWeight_pos hu.1).ne' (sub_ne_zero.2 hu.2)) fun u _ w => by
          simp [perturbationDiff_apply, entry, mul_smul, sub_smul]
      have h2 := key (M ∩ {x | sin x.2.1 ≠ sin x.2.2}) 2
        (fun x => moveWeight x.1 * (sin x.2.1 - sin x.2.2))
        (hMo.inter (isOpen_ne_fun (by fun_prop) (by fun_prop))) (hχ.mul (by fun_prop))
        (fun u hu => mul_ne_zero (moveWeight_pos hu.1).ne' (sub_ne_zero.2 hu.2)) fun u _ w => by
          simp [perturbationDiff_apply, entry, mul_smul, sub_smul]
      filter_upwards [h1, h2] with τ h1 h2 x hx hd hz
      by_cases hc : cos x.2.1 = cos x.2.2
      · refine h2 x ⟨hx, fun hs => hd.resolve_left (fun h => h rfl) ?_⟩ hz
        exact Real.Angle.cos_sin_inj hc hs
      · exact h1 x ⟨hx, hc⟩ hz
    · have h0 := key M 0 (fun x => moveWeight x.1) hMo hχ (fun u hu => (moveWeight_pos hu).ne')
        fun u _ w => by simp [perturbationDiff_apply, entry, Ne.symm hij]
      filter_upwards [h0] with τ h0 x hx _ hz using h0 x hx hz
  filter_upwards [hgoal] with τ h x hx hd he
  have hs : separation (movingBranch (Γ i) (W i) (τ i) a) (movingBranch (Γ j) (W j) (τ j) b) =
      fun x => F x + perturbationDiff i j x τ := funext (separation_branch i j a b τ)
  refine (crossingDet_ne_zero_iff (contDiff_movingBranch (hΓ i) (hW i) ha)
    (contDiff_movingBranch (hΓ j) (hW j) hb)
    x).2 ?_
  rw [hs]
  exact h x hx hd ((congrFun hs x).symm.trans (sub_eq_zero.2 he))

/-- The determinant of the differences of the cosines and sines at three angles. -/
def angleMinor (s t u : ℝ) : ℝ :=
  (cos s - cos t) * (sin s - sin u) - (sin s - sin t) * (cos s - cos u)

/-- Three different angles are three points of the circle on no line. -/
theorem angleMinor_ne_zero {s t u : ℝ} (hst : (s : Real.Angle) ≠ t) (hsu : (s : Real.Angle) ≠ u)
    (htu : (t : Real.Angle) ≠ u) : angleMinor s t u ≠ 0 := fun h => by
  set a := cos s - cos t with ha
  set b := sin s - sin t with hb
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => hst ?_
    refine Real.Angle.cos_sin_inj ?_ ?_ <;> nlinarith
  obtain ⟨l, hlc, hls⟩ : ∃ l : ℝ, cos s - cos u = l * a ∧ sin s - sin u = l * b := by
    refine ⟨((cos s - cos u) * a + (sin s - sin u) * b) / (a ^ 2 + b ^ 2), ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, eq_div_iff hpos.ne'] <;>
      simp only [angleMinor, ← ha, ← hb] at h
    · linear_combination -b * h
    · linear_combination a * h
  have e1 : a ^ 2 + b ^ 2 = 2 * (cos s * a + sin s * b) := by
    rw [ha, hb]
    linear_combination cos_sq_add_sin_sq t - cos_sq_add_sin_sq s
  have e2 : l ^ 2 * (a ^ 2 + b ^ 2) = 2 * l * (cos s * a + sin s * b) := by
    rw [show l ^ 2 * (a ^ 2 + b ^ 2) = (l * a) ^ 2 + (l * b) ^ 2 by ring,
      show 2 * l * (cos s * a + sin s * b) = 2 * (cos s * (l * a) + sin s * (l * b)) by ring,
      ← hlc, ← hls]
    linear_combination cos_sq_add_sin_sq u - cos_sq_add_sin_sq s
  rcases mul_eq_zero.1 (show l * (l - 1) * (a ^ 2 + b ^ 2) = 0 by
    linear_combination e2 - l * e1) with h' | h'
  · rcases mul_eq_zero.1 h' with rfl | h'
    · exact hsu (Real.Angle.cos_sin_inj (by linarith) (by linarith))
    · obtain rfl : l = 1 := by linarith
      exact htu (Real.Angle.cos_sin_inj (by linarith) (by linarith))
  · exact hpos.ne' h'

omit [Fintype ι] in
/-- An affine function of the cosine and the sine on the circles of the indices that is `1` at
one of three different indexed angles and `0` at the other two. -/
theorem exists_angleCoefficient {i j l : ι} {s t u : ℝ}
    (hts : j ≠ i ∨ (t : Real.Angle) ≠ s) (htu : j ≠ l ∨ (t : Real.Angle) ≠ u)
    (hsu : i ≠ l ∨ (s : Real.Angle) ≠ u) :
    ∃ c : ι → Fin 3 → ℝ, c j 0 + cos t * c j 1 + sin t * c j 2 = 1 ∧
      c i 0 + cos s * c i 1 + sin s * c i 2 = 0 ∧ c l 0 + cos u * c l 1 + sin u * c l 2 = 0 := by
  classical
  have hne : ∀ {v : ℝ}, (t : Real.Angle) ≠ v → 1 - cos v * cos t - sin v * sin t ≠ 0 :=
    fun {v} h h0 => by
      have : (cos t - cos v) ^ 2 + (sin t - sin v) ^ 2 = 0 := by
        linear_combination cos_sq_add_sin_sq t + cos_sq_add_sin_sq v + 2 * h0
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 this
      exact h (Real.Angle.cos_sin_inj (by simpa [sub_eq_zero] using h1)
        (by simpa [sub_eq_zero] using h2))
  obtain ⟨q, hq, hqi, hql⟩ : ∃ q : Fin 3 → ℝ, q 0 + cos t * q 1 + sin t * q 2 ≠ 0 ∧
      (i = j → q 0 + cos s * q 1 + sin s * q 2 = 0) ∧
        (l = j → q 0 + cos u * q 1 + sin u * q 2 = 0) := by
    by_cases hi : i = j <;> by_cases hl : l = j
    · refine ⟨![cos s * sin u - sin s * cos u, sin s - sin u, cos u - cos s], ?_,
        fun _ => by simp; ring, fun _ => by simp; ring⟩
      have h := angleMinor_ne_zero (hts.resolve_left (by simp [hi]))
        (htu.resolve_left (by simp [hl])) (hsu.resolve_left (by simp [hi, hl]))
      convert h using 1
      simp [angleMinor]
      ring
    · refine ⟨![1, -cos s, -sin s], ?_, fun _ => ?_, (absurd · hl)⟩
      · convert hne (hts.resolve_left (by simp [hi])) using 1
        simp
        ring
      · simp
        linear_combination -cos_sq_add_sin_sq s
    · refine ⟨![1, -cos u, -sin u], ?_, (absurd · hi), fun _ => ?_⟩
      · convert hne (htu.resolve_left (by simp [hl])) using 1
        simp
        ring
      · simp
        linear_combination -cos_sq_add_sin_sq u
    · exact ⟨![1, 0, 0], by simp, (absurd · hi), (absurd · hl)⟩
  refine ⟨Pi.single j ((q 0 + cos t * q 1 + sin t * q 2)⁻¹ • q), ?_, ?_, ?_⟩
  · simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    field_simp
  all_goals
    first
      | by_cases h : i = j
        · subst h
          simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
          linear_combination (q 0 + cos t * q 1 + sin t * q 2)⁻¹ * hqi rfl
        · simp [h]
      | by_cases h : l = j
        · subst h
          simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
          linear_combination (q 0 + cos t * q 1 + sin t * q 2)⁻¹ * hql rfl
        · simp [h]

/-- For almost all perturbations no three branches, at different angles where they belong to one
movie, pass at one time through one point. -/
theorem ae_forall_not_triple [MeasurableSpace (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))]
    [BorelSpace (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))]
    (μ : Measure (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]
    (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i))) (hΓ : ∀ i, ContDiff ℝ ∞ (uncurry (Γ i))) (i j l : ι)
    {a b d : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) :
    ∀ᵐ τ ∂μ, ∀ c s t u : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (i ≠ j ∨ (s : Real.Angle) ≠ t) →
      (i ≠ l ∨ (s : Real.Angle) ≠ u) → (j ≠ l ∨ (t : Real.Angle) ≠ u) →
      movingBranch (Γ i) (W i) (τ i) a c s = movingBranch (Γ j) (W j) (τ j) b c t →
      movingBranch (Γ i) (W i) (τ i) a c s ≠ movingBranch (Γ l) (W l) (τ l) d c u := by
  let B := fun m f => movingBranch (Γ m) (W m) 0 f
  let p₁ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1, x.2.2.1)
  let p₂ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1, x.2.2.2)
  let F : ℝ × ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun x => (separation (B i a) (B j b) (p₁ x), separation (B i a) (B l d) (p₂ x))
  let Λ : ℝ × ℝ × ℝ × ℝ → (ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun x => ContinuousLinearMap.inl ℝ _ _ ∘L perturbationDiff i j (p₁ x) +
      ContinuousLinearMap.inr ℝ _ _ ∘L perturbationDiff i l (p₂ x)
  have hsep : ∀ {m} {f}, ContDiff ℝ ∞ f → Differentiable ℝ (separation (B i a) (B m f)) :=
    fun {m f} hf =>
      (((contDiff_movingBranch (hΓ i) (hW i) ha).differentiable (by simp)).comp
        (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.1))
        (differentiable_fst.prodMk differentiable_snd.fst)).sub
      (((contDiff_movingBranch (hΓ m) (hW m) hf).differentiable (by simp)).comp
        (f := fun x : ℝ × ℝ × ℝ => (x.1, x.2.2))
        (differentiable_fst.prodMk differentiable_snd.snd))
  have hp₁ : Differentiable ℝ p₁ := by fun_prop
  have hp₂ : Differentiable ℝ p₂ := by fun_prop
  have hF : Differentiable ℝ F := ((hsep hb).comp hp₁).prodMk ((hsep hd).comp hp₂)
  have hΛ : Differentiable ℝ Λ :=
    ((differentiable_const _).clm_comp ((differentiable_perturbationDiff i j).comp hp₁)).add
      ((differentiable_const _).clm_comp ((differentiable_perturbationDiff i l).comp hp₂))
  filter_upwards [ae_forall_ne_zero_of_surjective μ
    (S := {x : ℝ × ℝ × ℝ × ℝ | x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8)})
    (isOpen_Ioo.preimage continuous_fst) hF.differentiableOn hΛ.differentiableOn (by simp)]
    with τ h c s t u hc hij hil hjl he he'
  refine h (c, s, t, u) hc (fun v => ?_) ?_
  · obtain ⟨e, het, hes, heu⟩ := exists_angleCoefficient (hij.imp Ne.symm Ne.symm) hjl hil
    obtain ⟨f, hfu, hfs, hft⟩ := exists_angleCoefficient (hil.imp Ne.symm Ne.symm)
      (hjl.imp Ne.symm Ne.symm) hij
    have hχ := (moveWeight_pos hc).ne'
    let σ : ι → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      fun m k => -(moveWeight c)⁻¹ • (e m k • v.1 + f m k • v.2)
    have hw : ∀ m θ, σ m 0 + cos θ • σ m 1 + sin θ • σ m 2 = -(moveWeight c)⁻¹ •
        ((e m 0 + cos θ * e m 1 + sin θ * e m 2) • v.1 +
          (f m 0 + cos θ * f m 1 + sin θ * f m 2) • v.2) := fun m θ => by
      simp only [σ]
      module
    refine ⟨σ, ?_⟩
    simp [Λ, p₁, p₂, perturbationDiff_apply, hw, het, hes, heu, hfu, hfs, hft, hχ]
  · have key₁ := (separation_branch i j a b τ (c, s, t)).symm.trans (sub_eq_zero.2 he)
    have key₂ := (separation_branch i l a d τ (c, s, u)).symm.trans (sub_eq_zero.2 he')
    simpa [F, Λ, p₁, p₂, B] using And.intro key₁ key₂

/-- **Small generic perturbations.** Arbitrarily small perturbations make all pairs of the given
branches meet only in regular crossings and leave no three of them a common point. -/
theorem exists_mem_generic_perturbation (hΓ : ∀ i, ContDiff ℝ ∞ (uncurry (Γ i)))
    (hW : ∀ i, ContDiff ℝ ∞ (uncurry (W i))) {κ : Type*} [Finite κ] {A : κ → ℝ → ℝ}
    (hA : ∀ k, ContDiff ℝ ∞ (A k)) {U : Set (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))}
    (hU : U ∈ 𝓝 0) :
    ∃ τ ∈ U, (∀ i j k l, ∀ x : ℝ × ℝ × ℝ, x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
      (i ≠ j ∨ (x.2.1 : Real.Angle) ≠ x.2.2) →
      movingBranch (Γ i) (W i) (τ i) (A k) x.1 x.2.1 =
        movingBranch (Γ j) (W j) (τ j) (A l) x.1 x.2.2 →
      crossingDet (movingBranch (Γ i) (W i) (τ i) (A k))
        (movingBranch (Γ j) (W j) (τ j) (A l)) x ≠ 0) ∧
      ∀ i j l k k' k'', ∀ c s t u : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) →
        (i ≠ j ∨ (s : Real.Angle) ≠ t) → (i ≠ l ∨ (s : Real.Angle) ≠ u) →
        (j ≠ l ∨ (t : Real.Angle) ≠ u) →
        movingBranch (Γ i) (W i) (τ i) (A k) c s = movingBranch (Γ j) (W j) (τ j) (A k') c t →
        movingBranch (Γ i) (W i) (τ i) (A k) c s ≠
          movingBranch (Γ l) (W l) (τ l) (A k'') c u := by
  borelize (ι → Fin 3 → EuclideanSpace ℝ (Fin 3))
  let μ : Measure (ι → Fin 3 → EuclideanSpace ℝ (Fin 3)) := (finBasis ℝ _).addHaar
  have hall : ∀ᵐ τ ∂μ, ∀ p : ι × ι × κ × κ, ∀ x : ℝ × ℝ × ℝ,
      x.1 ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (p.1 ≠ p.2.1 ∨ (x.2.1 : Real.Angle) ≠ x.2.2) →
      movingBranch (Γ p.1) (W p.1) (τ p.1) (A p.2.2.1) x.1 x.2.1 =
        movingBranch (Γ p.2.1) (W p.2.1) (τ p.2.1) (A p.2.2.2) x.1 x.2.2 →
      crossingDet (movingBranch (Γ p.1) (W p.1) (τ p.1) (A p.2.2.1))
        (movingBranch (Γ p.2.1) (W p.2.1) (τ p.2.1) (A p.2.2.2)) x ≠ 0 :=
    ae_all_iff.2 fun p => ae_forall_crossingDet_ne_zero μ hW hΓ p.1 p.2.1 (hA _) (hA _)
  have htri : ∀ᵐ τ ∂μ, ∀ p : ι × ι × ι × κ × κ × κ, ∀ c s t u : ℝ,
      c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (p.1 ≠ p.2.1 ∨ (s : Real.Angle) ≠ t) →
      (p.1 ≠ p.2.2.1 ∨ (s : Real.Angle) ≠ u) → (p.2.1 ≠ p.2.2.1 ∨ (t : Real.Angle) ≠ u) →
      movingBranch (Γ p.1) (W p.1) (τ p.1) (A p.2.2.2.1) c s =
        movingBranch (Γ p.2.1) (W p.2.1) (τ p.2.1) (A p.2.2.2.2.1) c t →
      movingBranch (Γ p.1) (W p.1) (τ p.1) (A p.2.2.2.1) c s ≠
        movingBranch (Γ p.2.2.1) (W p.2.2.1) (τ p.2.2.1) (A p.2.2.2.2.2) c u :=
    ae_all_iff.2 fun p => ae_forall_not_triple μ hW hΓ p.1 p.2.1 p.2.2.1 (hA _) (hA _) (hA _)
  obtain ⟨V, hVU, hVo, hV0⟩ := mem_nhds_iff.1 hU
  obtain ⟨τ, hτ, hτV⟩ := (Measure.dense_of_ae (hall.and htri)).exists_mem_open hVo ⟨0, hV0⟩
  exact ⟨τ, hVU hτV, fun i j k l => hτ.1 (i, j, k, l), fun i j l k k' k'' =>
    hτ.2 (i, j, l, k, k', k'')⟩

end Knot.AlexanderOne.Chain
