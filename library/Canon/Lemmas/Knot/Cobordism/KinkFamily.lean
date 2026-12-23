/-
A smooth family of links from a round circle to a circle with a kink.
-/
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Diagram.WitnessKink
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Diagram.Projection

/-!
# The circle that gets a kink

The closed curves `s ↦ (cos s · (1 - 2 κ sin s · cut (sin s)), sin s, cos s)` of `ℝ³` are knots for
every real `κ`: their last two coordinates run once around the unit circle.  Seen from above, the
knot of `κ = 0` is the round circle `Diagram.Witness.kinkDiagram false false true true` and the
knot of `κ = 1` is the circle with a kink at its top,
`Diagram.Witness.kinkDiagram true false true true`.  For `0 ≤ κ ≤ 1` the knots differ from the
first one only over the closed disc of the plane in which the kink is made.

Letting `κ` go from `0` to `1` along a smooth step gives the family of links `Knot.kinkFamily`,
whose trace `Knot.kinkTrace` is a link cobordism: the first Reidemeister move as a cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Diagram Diagram.Witness

/-- The profile `w ↦ 1 - 2 κ w cut w`: the constant `1` for `κ = 0`, and for `κ = 1` the factor
that makes a kink at the top of the circle. -/
def kinkMix (κ w : ℝ) : ℝ := 1 - 2 * κ * cut w * w

/-- For `κ = 0` the profile is that of the round circle. -/
theorem kinkMix_zero (w : ℝ) : kinkMix 0 w = kinkProfile false false w := by
  simp [kinkMix, kinkProfile]

/-- For `κ = 1` the profile is that of the circle with a kink at its top. -/
theorem kinkMix_one (w : ℝ) : kinkMix 1 w = kinkProfile true false w := by
  simp [kinkMix, kinkProfile, kinkFactor]

/-- The profile is `1` on `|w| ≤ 3/10`. -/
theorem kinkMix_of_abs_le (κ : ℝ) {w : ℝ} (h : |w| ≤ 3 / 10) : kinkMix κ w = 1 := by
  rw [kinkMix, cut_of_le (le_of_abs_le h)]
  ring

/-- For `0 ≤ κ ≤ 1` the profile lies between `-1` and `1` on `[-1, 1]`. -/
theorem abs_kinkMix_le_one {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {w : ℝ}
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) : |kinkMix κ w| ≤ 1 := by
  rw [abs_le]
  have hc0 := cut_nonneg w
  have hc1 := cut_le_one w
  rcases le_or_gt w 0 with hw0 | hw0
  · rw [kinkMix, cut_of_le (by linarith)]
    constructor <;> norm_num
  · unfold kinkMix
    have h2 : 0 ≤ κ * cut w := mul_nonneg h0 hc0
    have h3 : κ * cut w ≤ 1 := mul_le_one₀ h1 hc0 hc1
    have h4 : κ * cut w * w ≤ 1 := mul_le_one₀ h3 hw0.le hw.2
    have h5 : 0 ≤ κ * cut w * w := mul_nonneg h2 hw0.le
    constructor <;> linarith

/-- The closed curve of `ℝ³` over the profile curve of `kinkMix κ`, at the height `cos s`. -/
def kinkSpaceCurve (κ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos s * kinkMix κ (Real.sin s), Real.sin s, Real.cos s]

/-- The curve `kinkSpaceCurve κ s` is smooth in whatever `κ` and `s` are smooth functions of. -/
theorem contDiff_kinkSpaceCurve_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => kinkSpaceCurve (f x) (g x) := by
  have hc : ContDiff ℝ ∞ fun x => Real.cos (g x) := Real.contDiff_cos.comp hg
  have hs : ContDiff ℝ ∞ fun x => Real.sin (g x) := Real.contDiff_sin.comp hg
  have hm : ContDiff ℝ ∞ fun x => kinkMix (f x) (Real.sin (g x)) :=
    contDiff_const.sub (((contDiff_const.mul hf).mul (contDiff_cut.comp hs)).mul hs)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [kinkSpaceCurve] using hc.mul hm
  · simpa [kinkSpaceCurve] using hs
  · simpa [kinkSpaceCurve] using hc

/-- Each curve is smooth. -/
theorem contDiff_kinkSpaceCurve_right (κ : ℝ) : ContDiff ℝ ∞ (kinkSpaceCurve κ) :=
  contDiff_kinkSpaceCurve_comp contDiff_const contDiff_id

/-- Each curve has period `2π`. -/
theorem periodic_kinkSpaceCurve (κ : ℝ) : Function.Periodic (kinkSpaceCurve κ) (2 * Real.pi) := by
  intro s
  simp [kinkSpaceCurve]

/-- The velocity of each curve vanishes nowhere. -/
theorem deriv_kinkSpaceCurve_ne_zero (κ s : ℝ) : deriv (kinkSpaceCurve κ) s ≠ 0 := by
  intro h0
  have hd : DifferentiableAt ℝ (kinkSpaceCurve κ) s :=
    (contDiff_kinkSpaceCurve_right κ).differentiable (by simp) s
  have e1 := deriv_euclidean_apply hd 1
  have e2 := deriv_euclidean_apply hd 2
  have f1 : (fun x => kinkSpaceCurve κ x 1) = Real.sin := by
    funext x
    simp [kinkSpaceCurve]
  have f2 : (fun x => kinkSpaceCurve κ x 2) = Real.cos := by
    funext x
    simp [kinkSpaceCurve]
  rw [h0, f1, Real.deriv_sin] at e1
  rw [h0, f2, Real.deriv_cos] at e2
  have hsq := Real.sin_sq_add_cos_sq s
  have h1 : Real.cos s = 0 := by simpa using e1.symm
  have h2 : Real.sin s = 0 := by simpa using e2.symm
  rw [h1, h2] at hsq
  norm_num at hsq

/-- The knot `s ↦ (cos s · kinkMix κ (sin s), sin s, cos s)` of `ℝ³`. -/
def kinkLink (κ : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => kinkSpaceCurve κ) (fun _ => contDiff_kinkSpaceCurve_right κ)
    (fun _ => periodic_kinkSpaceCurve κ) (fun _ => deriv_kinkSpaceCurve_ne_zero κ)
    (fun i j s t h => by
      have h1 : Real.sin s = Real.sin t := by
        simpa [kinkSpaceCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h2 : Real.cos s = Real.cos t := by
        simpa [kinkSpaceCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      exact ⟨Subsingleton.elim i j, (sameParam_of_sin_eq_of_cos_eq h1 h2).2⟩)

/-- The points of the knot. -/
theorem kinkLink_apply (κ : ℝ) (i : Fin 1) (s : ℝ) : kinkLink κ i s = kinkSpaceCurve κ s := rfl

/-- The knot of `κ = 0` is the circle `s ↦ (cos s, sin s, cos s)`. -/
theorem kinkLink_zero_apply (i : Fin 1) (s : ℝ) :
    kinkLink 0 i s = !₂[Real.cos s, Real.sin s, Real.cos s] := by
  simp [kinkLink_apply, kinkSpaceCurve, kinkMix]

/-- Seen from above, the curve is the profile curve of `kinkMix κ`. -/
theorem vertProj_kinkSpaceCurve (κ s : ℝ) :
    vertProj (kinkSpaceCurve κ s) = profCurve (kinkMix κ) s := by
  rw [profCurve_apply]
  ext k
  fin_cases k <;> simp [vertProj, kinkSpaceCurve]

/-- If `kinkMix κ` is the profile of the round circle, or of the circle with a kink at its top,
that plane diagram is the vertical projection of the knot `kinkLink κ`. -/
theorem isProjectionOf_kinkLink (a : Bool) {κ : ℝ}
    (hκ : ∀ w, kinkMix κ w = kinkProfile a false w) :
    (kinkDiagram a false true true).IsProjectionOf (kinkLink κ) := by
  refine ⟨fun i t => ?_, fun i j s t e ne => ?_⟩
  · rw [kinkDiagram_apply, kinkLink_apply, vertProj_kinkSpaceCurve, profCurve_apply, hκ]
  · have h1 : (kinkDiagram a false true true).IsOver i s ↔
        Real.cos t * kinkHeight true true (Real.sin t) <
          Real.cos s * kinkHeight true true (Real.sin s) :=
      by
        unfold kinkDiagram profDiagram at e ⊢
        exact ofHeight_isOver_iff_lt _ _ _ _ _ _ _ _ _ e ne
    simpa [kinkHeight, boolSign, kinkLink_apply, kinkSpaceCurve] using h1

/-- For `0 ≤ κ ≤ 1` the knot `kinkLink κ` is the knot `kinkLink 0` outside the vertical cylinder
over the closed disc of the kink, and inside that cylinder where `kinkLink 0` is inside it. -/
theorem kinkLink_disc {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (i : Fin 1) (s : ℝ) :
    (vertProj (kinkLink 0 i s) ∉ Metric.closedBall kinkCentre (197 / 100) →
        kinkLink κ i s = kinkLink 0 i s) ∧
      (vertProj (kinkLink 0 i s) ∈ Metric.closedBall kinkCentre (197 / 100) →
        vertProj (kinkLink κ i s) ∈ Metric.closedBall kinkCentre (197 / 100)) := by
  have e : ∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ 1 →
      (vertProj (kinkLink κ' i s) ∈ Metric.closedBall kinkCentre (197 / 100) ↔
        -24 / 25 ≤ Real.cos s) := by
    intro κ' h0' h1'
    rw [kinkLink_apply, vertProj_kinkSpaceCurve]
    exact profCurve_mem_closedBall_iff (fun w hw => kinkMix_of_abs_le κ' hw)
      (fun w hw => abs_kinkMix_le_one h0' h1' hw) s
  constructor
  · intro hout
    rw [e 0 le_rfl zero_le_one, not_le] at hout
    have hs := abs_sin_le_of_cos_le hout.le
    simp only [kinkLink_apply, kinkSpaceCurve, kinkMix_of_abs_le _ hs]
  · intro hin
    rw [e κ h0 h1]
    exact (e 0 le_rfl zero_le_one).1 hin

/-- A link with the same points as the knot `kinkLink (1 / 2)` is not in general position: at the
point `(0, 1, 0)` the tangent of the knot is vertical, so the vertical projection of the link is
not an immersed curve and no plane diagram is the projection of the link. -/
theorem not_isProjectionOf_of_carrier_eq_kinkLink_half {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : L.carrier = (kinkLink (1 / 2)).carrier) (D : PlaneDiagram n) :
    ¬ D.IsProjectionOf L := by
  intro hD
  -- the link passes through the point `(0, 1, 0)`
  have hp : kinkSpaceCurve (1 / 2) (Real.pi / 2) ∈ L.carrier := by
    rw [hL]
    exact Set.mem_iUnion.2 ⟨0, Real.pi / 2, rfl⟩
  obtain ⟨i, θ₀, hθ₀⟩ := Set.mem_iUnion.1 hp
  -- every point of the link is a point of the knot
  have hmem : ∀ θ, ∃ σ, L i θ = kinkSpaceCurve (1 / 2) σ := by
    intro θ
    have h : L i θ ∈ (kinkLink (1 / 2)).carrier := by
      rw [← hL]
      exact Set.mem_iUnion.2 ⟨i, θ, rfl⟩
    obtain ⟨j, σ, hσ⟩ := Set.mem_iUnion.1 h
    exact ⟨σ, hσ.symm⟩
  have h1le : ∀ θ, L i θ 1 ≤ 1 := by
    intro θ
    obtain ⟨σ, hσ⟩ := hmem θ
    rw [hσ]
    simpa [kinkSpaceCurve] using Real.sin_le_one σ
  have h0eq : ∀ θ, L i θ 0 = L i θ 2 * kinkMix (1 / 2) (L i θ 1) := by
    intro θ
    obtain ⟨σ, hσ⟩ := hmem θ
    rw [hσ]
    simp [kinkSpaceCurve]
  have h1 : L i θ₀ 1 = 1 := by
    rw [hθ₀]
    simp [kinkSpaceCurve]
  have h2 : L i θ₀ 2 = 0 := by
    rw [hθ₀]
    simp [kinkSpaceCurve]
  have hd : DifferentiableAt ℝ (L i) θ₀ := (L.contDiff i).differentiable (by simp) θ₀
  have hd1 : HasDerivAt (fun x => L i x 1) (deriv (L i) θ₀ 1) θ₀ :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt θ₀ hd.hasDerivAt
  have hd2 : HasDerivAt (fun x => L i x 2) (deriv (L i) θ₀ 2) θ₀ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivAt θ₀ hd.hasDerivAt
  -- the second coordinate has a maximum there
  have e1 : deriv (L i) θ₀ 1 = 0 := by
    rw [← hd1.deriv]
    refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun θ => ?_)
    show L i θ 1 ≤ L i θ₀ 1
    rw [h1]
    exact h1le θ
  -- and the first coordinate is the third one times a function that vanishes there
  have hmix : kinkMix (1 / 2) 1 = 0 := by
    rw [kinkMix, cut_of_ge (by norm_num)]
    norm_num
  have hm : DifferentiableAt ℝ (kinkMix (1 / 2)) (L i θ₀ 1) := by
    have hc : ContDiff ℝ ∞ (kinkMix (1 / 2)) := by
      unfold kinkMix
      exact contDiff_const.sub ((contDiff_const.mul contDiff_cut).mul contDiff_id)
    exact hc.differentiable (by simp) _
  have e0 : deriv (L i) θ₀ 0 = 0 := by
    rw [deriv_euclidean_apply hd, funext h0eq]
    have hcomp : HasDerivAt (fun x => kinkMix (1 / 2) (L i x 1))
        (deriv (kinkMix (1 / 2)) (L i θ₀ 1) * deriv (L i) θ₀ 1) θ₀ :=
      HasDerivAt.comp (h₂ := kinkMix (1 / 2)) (h := fun x => L i x 1) θ₀ hm.hasDerivAt hd1
    have h : HasDerivAt (fun x => L i x 2 * kinkMix (1 / 2) (L i x 1))
        (deriv (L i) θ₀ 2 * kinkMix (1 / 2) (L i θ₀ 1) +
          L i θ₀ 2 * (deriv (kinkMix (1 / 2)) (L i θ₀ 1) * deriv (L i) θ₀ 1)) θ₀ :=
      hd2.mul hcomp
    rw [h.deriv, h1, h2, hmix]
    ring
  -- so the projection of the link has velocity zero there
  have hDi : D i = fun θ => vertProj (L i θ) := funext fun θ => hD.1 i θ
  apply D.deriv_ne_zero i θ₀
  have hdD : DifferentiableAt ℝ (D i) θ₀ := (D.contDiff i).differentiable (by simp) θ₀
  ext k
  rw [deriv_euclidean_apply hdD]
  fin_cases k
  · have hf : (fun x => D i x 0) = fun x => L i x 0 := by
      funext x
      rw [hDi]
      simp [vertProj]
    simpa [hf, deriv_euclidean_apply hd] using e0
  · have hf : (fun x => D i x 1) = fun x => L i x 1 := by
      funext x
      rw [hDi]
      simp [vertProj]
    simpa [hf, deriv_euclidean_apply hd] using e1

/-- The family of knots in which the round circle gets a kink: the knot `kinkLink κ`, with `κ` the
smooth step of the time that is `0` up to the time `1/3` and `1` from the time `2/3` on. -/
def kinkFamily (t : ℝ) : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  kinkLink (smoothStep (1 / 3) (2 / 3) t)

/-- The family is smooth in the time and the parameter together. -/
theorem contDiff_kinkFamily (i : Fin 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => kinkFamily p.1 i p.2 :=
  contDiff_kinkSpaceCurve_comp ((contDiff_smoothStep _ _).comp contDiff_fst) contDiff_snd

/-- Up to the time `1/3` the family is the first knot. -/
theorem kinkFamily_of_le {t : ℝ} (ht : t ≤ 1 / 3) : kinkFamily t = kinkLink 0 := by
  rw [kinkFamily, smoothStep_of_le (by norm_num) ht]

/-- From the time `2/3` on the family is the last knot. -/
theorem kinkFamily_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : kinkFamily t = kinkLink 1 := by
  rw [kinkFamily, smoothStep_of_ge (by norm_num) ht]

/-- The trace of the family of knots in which the round circle gets a kink: a link cobordism
whose level at the time `t` is the knot `kinkFamily t`. -/
def kinkTrace : LinkCobordism (kinkFamily 0) (kinkFamily 1) :=
  LinkCobordism.ofFamily kinkFamily contDiff_kinkFamily (ε := 1 / 3) (by norm_num)
    (fun t ht => by rw [kinkFamily_of_le ht.le, kinkFamily_of_le (by norm_num)])
    (fun t ht => by
      rw [kinkFamily_of_ge (by linarith : (2 : ℝ) / 3 ≤ t), kinkFamily_of_ge (by norm_num)])

end Knot
