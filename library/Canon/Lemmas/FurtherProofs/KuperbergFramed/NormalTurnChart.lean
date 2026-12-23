/-
The index of the combing after a turn about the normal of the surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn

/-!
# The combing after a turn about the normal

Turning a framing about the normal of a surface by a continuous amount changes neither the zeros of
the combing nor their indices.  So a framed Heegaard diagram stays one, and the rotations and twists
along its circles change by the amount of the turn.

## Main results

* `FurtherProofs.KuperbergFramed.hasCombingIndex_of_screw`: the index.
* `FurtherProofs.KuperbergFramed.IsCombed.of_screw`: the framed diagram.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- Two vectors orthogonal to a plane are proportional. -/
theorem mul_eq_mul_of_orthogonal {E E' D u v : Fin 3 → ℝ} (hu : ∑ i, E i * u i = 0)
    (hu' : ∑ i, E' i * u i = 0) (hv : ∑ i, E i * v i = 0) (hv' : ∑ i, E' i * v i = 0)
    (hD : E 0 * (E' 1 * D 2 - E' 2 * D 1) - E' 0 * (E 1 * D 2 - E 2 * D 1) +
      D 0 * (E 1 * E' 2 - E 2 * E' 1) ≠ 0) :
    u 0 * v 1 = u 1 * v 0 ∧ u 0 * v 2 = u 2 * v 0 ∧ u 1 * v 2 = u 2 * v 1 := by
  rw [Fin.sum_univ_three] at hu hu' hv hv'
  let c : Fin 3 → ℝ :=
    ![E 1 * E' 2 - E 2 * E' 1, E 2 * E' 0 - E 0 * E' 2, E 0 * E' 1 - E 1 * E' 0]
  have key : ∀ w : Fin 3 → ℝ, E 0 * w 0 + E 1 * w 1 + E 2 * w 2 = 0 →
      E' 0 * w 0 + E' 1 * w 1 + E' 2 * w 2 = 0 → ∀ i j, c i * w j = c j * w i := by
    intro w h1 h2 i j
    fin_cases i <;> fin_cases j <;> simp [c]
    · linear_combination E' 2 * h1 - E 2 * h2
    · linear_combination E 1 * h2 - E' 1 * h1
    · linear_combination E 2 * h2 - E' 2 * h1
    · linear_combination E' 0 * h1 - E 0 * h2
    · linear_combination E' 1 * h1 - E 1 * h2
    · linear_combination E 0 * h2 - E' 0 * h1
  have hcu := key u hu hu'
  have hcv := key v hv hv'
  have hD' : c 0 * D 0 + c 1 * D 1 + c 2 * D 2 ≠ 0 := by
    refine ne_of_eq_of_ne ?_ hD
    simp [c]
    ring
  have hk : ∀ i j k, c k * (u i * v j - u j * v i) = 0 := fun i j k => by
    linear_combination v j * hcu k i - v i * hcu k j + u k * hcv i j
  have hij : ∀ i j, u i * v j = u j * v i := fun i j => by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hD')
    linear_combination D 0 * hk i j 0 + D 1 * hk i j 1 + D 2 * hk i j 2
  exact ⟨hij 0 1, hij 0 2, hij 1 2⟩

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M} {a : M → ℝ}

/-- The vector of the differential depends continuously on the point. -/
theorem continuous_gradVec (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    Continuous fun p => gradVec F h p :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_frameGradient hF hh i)

/-- The unit normal is orthogonal to the surface. -/
theorem inner_unitNormal_frameColumn (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) {k : Fin 3} (hk : k ≠ 2) :
    inner ℝ (unitNormal F h (χ v)) (frameColumn F χ k v) = 0 := by
  have h1 := sum_frameColumn_mul_frameGradient (F := F) hh hχ hv hk
  rw [unitNormal, inner_smul_left, PiLp.inner_apply]
  simpa [gradVec_apply] using Or.inr h1

/-- The point of the plane on the unit circle. -/
theorem planePoint_exp (s : ℝ) :
    planePoint (Circle.exp s) = !₂[Real.cos s, Real.sin s, 0] := by
  rw [planePoint_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The first coordinate of a column in the turned frame. -/
theorem frameColumn_of_screw (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) (hN : gradVec F h (χ v) ≠ 0) {c : ℝ}
    (hG : ∀ w, G (χ v) w = F (χ v) (rotor (screw (π * c) (unitNormal F h (χ v))) w)) {k : Fin 3}
    (hk : k ≠ 2) : frameColumn G χ k v 0 = Real.cos (2 * π * c) * frameColumn F χ k v 0 +
      Real.sin (2 * π * c) * (frameColumn F χ k v 1 * unitNormal F h (χ v) 2 -
        frameColumn F χ k v 2 * unitNormal F h (χ v) 1) := by
  have h1 := (rotor_star_screw_of_inner_eq_zero (norm_unitNormal hN)
    (inner_unitNormal_frameColumn (F := F) hh hχ hv hk) (π * c)).1
  rw [frameColumn, symm_apply_of_rotor (normSq_screw (norm_unitNormal hN) _) hG]
  rwa [← mul_assoc] at h1

/-- **The index of the combing does not change.** -/
theorem hasCombingIndex_of_screw (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) (hχ : IsSurfaceChart o h χ) (ha : Continuous a)
    (hG : ∀ p, h p = 0 → ∀ w, G p w = F p (rotor (screw (π * a p) (unitNormal F h p)) w)) {w : ℤ}
    (hw : HasCombingIndex F χ w) : HasCombingIndex G χ w := by
  have hsurf : ∀ z, h (χ (planePoint z)) = 0 := fun z => by
    rw [← sign_eq_zero_iff, hχ.2.2.2, planePoint_apply_two, sign_zero]
  have hcp : Continuous fun z => χ (planePoint z) := hχ.1.continuous.comp planePoint.continuous
  have hE : ∀ k i, Continuous fun z : ℂ => frameColumn F χ k (planePoint z) i := fun k i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((continuous_frameColumn hF hχ.1 k).comp planePoint.continuous)
  have hn : ∀ i, Continuous fun z : ℂ => unitNormal F h (χ (planePoint z)) i := fun i => by
    have h1 : Continuous fun z => gradVec F h (χ (planePoint z)) :=
      (continuous_gradVec hF hh).comp hcp
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((h1.norm.inv₀ fun z => norm_ne_zero_iff.2 (hreg _ (hsurf z))).smul h1)
  -- the first coordinate of the columns in the frames turned by a part of the amount
  let P : Fin 3 → ℝ → ℂ → ℝ := fun k t z =>
    Real.cos (2 * π * (t * a (χ (planePoint z)))) * frameColumn F χ k (planePoint z) 0 +
      Real.sin (2 * π * (t * a (χ (planePoint z)))) *
        (frameColumn F χ k (planePoint z) 1 * unitNormal F h (χ (planePoint z)) 2 -
          frameColumn F χ k (planePoint z) 2 * unitNormal F h (χ (planePoint z)) 1)
  have hP : ∀ k, Continuous fun q : unitInterval × ℂ => P k q.1 q.2 := fun k => by
    have h1 : Continuous fun q : unitInterval × ℂ =>
        2 * π * ((q.1 : ℝ) * a (χ (planePoint q.2))) :=
      continuous_const.mul ((continuous_subtype_val.comp continuous_fst).mul
        ((ha.comp hcp).comp continuous_snd))
    exact ((Real.continuous_cos.comp h1).mul ((hE k 0).comp continuous_snd)).add
      ((Real.continuous_sin.comp h1).mul
        ((((hE k 1).mul (hn 2)).sub ((hE k 2).mul (hn 1))).comp continuous_snd))
  have hP0 : ∀ t : ℝ, ∀ z ∈ Metric.sphere (0 : ℂ) 1, ¬(P 0 t z = 0 ∧ P 1 t z = 0) := by
    rintro t z hz ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨z, hz⟩
    have hz' : z = (Circle.exp s : ℂ) := congrArg Subtype.val hs.symm
    have hunit := norm_sq_three (unitNormal F h (χ (planePoint z)))
    rw [norm_unitNormal (hreg _ (hsurf z))] at hunit
    have horth : ∀ k : Fin 3, k ≠ 2 → ∑ i, frameColumn F χ k (planePoint z) i *
        unitNormal F h (χ (planePoint z)) i = 0 := fun k hk => by
      have h3 := inner_unitNormal_frameColumn (F := F) hh hχ (planePoint_apply_two z) hk
      simpa [PiLp.inner_apply] using h3
    have hdet := (det_frameColumn_pos hF hχ (planePoint z)).ne'
    set n := unitNormal F h (χ (planePoint z)) with hndef
    set φ := 2 * π * (t * a (χ (planePoint z))) with hφ
    have h3 := Real.cos_sq_add_sin_sq φ
    have hW : ∀ k, P k t z = 0 → ∑ i, frameColumn F χ k (planePoint z) i *
        (![Real.cos φ, Real.sin φ * n 2, -(Real.sin φ * n 1)] : Fin 3 → ℝ) i = 0 := fun k hk => by
      rw [Fin.sum_univ_three, ← hk]
      simp [P, hφ, ← hndef]
      ring
    obtain ⟨e1, e2, e3⟩ := mul_eq_mul_of_orthogonal (hW 0 h1) (hW 1 h2) (horth 0 (by decide))
      (horth 1 (by decide)) hdet
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3
    have hn12 : n 1 ^ 2 + n 2 ^ 2 = 0 := by
      linear_combination (-(n 1 ^ 2 + n 2 ^ 2)) * h3 + Real.cos φ * n 1 * e1 +
        Real.cos φ * n 2 * e2 + Real.sin φ * e3
    have hn1 : n 1 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
    have hn2 : n 2 = 0 := by nlinarith [sq_nonneg (n 1), sq_nonneg (n 2)]
    have hn0 : n 0 ≠ 0 := fun h4 => by
      rw [h4, hn1, hn2] at hunit
      norm_num at hunit
    obtain ⟨b, -, -, hang⟩ := hw
    have h4 := hang s
    rw [← planePoint_exp, ← hz'] at h4
    have h5 : ∀ k : Fin 3, k ≠ 2 → frameColumn F χ k (planePoint z) 0 = 0 := fun k hk => by
      have h6 := horth k hk
      rw [Fin.sum_univ_three, hn1, hn2, mul_zero, mul_zero, add_zero, add_zero] at h6
      exact (mul_eq_zero.1 h6).resolve_right hn0
    exact h4.ne_zero (Prod.ext (h5 0 (by decide)) (h5 1 (by decide)))
  have h0 : HasWinding (fun z => ⟨P 0 0 z, P 1 0 z⟩) w := by
    obtain ⟨b, hb, hper, hang⟩ := hw
    refine HasWinding.of_isAngle hb hper fun s => ?_
    have h2 := hang s
    rw [← planePoint_exp] at h2
    have e : ∀ k, P k 0 (Circle.exp s) = frameColumn F χ k (planePoint (Circle.exp s)) 0 :=
      fun k => by simp [P]
    show IsAngle (P 0 0 (Circle.exp s)) (P 1 0 (Circle.exp s)) (b s)
    rw [e, e]
    exact h2
  have h1 := HasWinding.homotopy (H := fun t z => ⟨P 0 t z, P 1 t z⟩) (w := w)
    (continuous_complex_mk (hP 0) (hP 1)).continuousOn (fun t z hz hzero => hP0 t z hz
      ⟨congrArg Complex.re hzero, congrArg Complex.im hzero⟩) (by simpa using h0)
  obtain ⟨b, hb, hper, hang⟩ := h1.exists_isAngle fun z hz hzero => hP0 1 z hz
    ⟨by simpa using congrArg Complex.re hzero, by simpa using congrArg Complex.im hzero⟩
  refine ⟨b, hb, hper, fun s => ?_⟩
  have h2 := hang s
  have h3 : ∀ k : Fin 3, k ≠ 2 → P k (1 : unitInterval) (Circle.exp s) =
      frameColumn G χ k (planePoint (Circle.exp s)) 0 := fun k hk => by
    rw [frameColumn_of_screw hh hχ (planePoint_apply_two _) (hreg _ (hsurf _))
      (hG _ (hsurf _)) hk]
    simp [P]
  rw [← planePoint_exp]
  exact h3 0 (by decide) ▸ h3 1 (by decide) ▸ h2

/-- Charts take the plane to the surface. -/
theorem apply_eq_zero_of_mem (hχ : IsSurfaceChart o h χ) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : v 2 = 0) : h (χ v) = 0 := by
  rw [← sign_eq_zero_iff, hχ.2.2.2, hv, sign_zero]

section Charts

variable (hF : IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0) (ha : Continuous a)
  (hG : ∀ p, h p = 0 → ∀ w, G p w = F p (rotor (screw (π * a p) (unitNormal F h p)) w))

include hF hh hreg ha hG

/-- **A chart at a zero of the combing** is one for the turned framing. -/
theorem isZeroChart_of_screw {w : ℤ} (hχ : IsZeroChart o F h χ w) : IsZeroChart o G h χ w :=
  ⟨hχ.1, fun v hv hz => hχ.2.1 v hv ((isCombingZero_iff_of_screw
    (hreg _ (apply_eq_zero_of_mem hχ.1 hv.1)) (hG _ (apply_eq_zero_of_mem hχ.1 hv.1))).1 hz),
    hasCombingIndex_of_screw hF hh hreg hχ.1 ha hG hχ.2.2⟩

/-- A pair of zeros of opposite types is one for the turned framing. -/
theorem isOppositePair_of_screw (hS : IsSurfaceChart o h χ) (hχ : IsOppositePair o F h χ) :
    IsOppositePair o G h χ := by
  obtain ⟨χu, χl, hu, hl, hup, hdown, heq⟩ := hχ
  have h0 : ∀ {ψ : EuclideanSpace ℝ (Fin 3) → M}, IsSurfaceChart o h ψ →
      frameGradient G h (ψ 0) 0 = frameGradient F h (ψ 0) 0 := fun hψ =>
    (frameGradient_of_screw (hreg _ (apply_eq_zero_of_mem hψ rfl))
      (hG _ (apply_eq_zero_of_mem hψ rfl))).1
  refine ⟨χu, χl, isZeroChart_of_screw hF hh hreg ha hG hu,
    isZeroChart_of_screw hF hh hreg ha hG hl, by rwa [h0 hu.1], by rwa [h0 hl.1], ?_⟩
  rw [← heq]
  refine Set.ext fun p => and_congr_right ?_
  rintro ⟨v, hv, rfl⟩
  exact isCombingZero_iff_of_screw (hreg _ (apply_eq_zero_of_mem hS hv.1))
    (hG _ (apply_eq_zero_of_mem hS hv.1))

/-- **The chart at the singularity of index two** is one for the turned framing. -/
theorem isIndexTwoChart_of_screw (hGF : IsFraming o G) (hχ : IsIndexTwoChart o F h χ) :
    IsIndexTwoChart o G h χ :=
  isIndexTwoChart_of_hasCombingIndex hGF hχ.1 (hasCombingIndex_of_screw hF hh hreg hχ.1 ha hG
    hχ.2.2.1) (isOppositePair_of_screw hF hh hreg ha hG hχ.1 hχ.2.2.2)

end Charts

/-- **A framed Heegaard diagram stays one** when the framing is turned about the normal of the
surface by an amount which is an integer at the base points.  The rotations and the twists along the
circles change by this amount. -/
theorem IsCombed.of_screw [T2Space M] {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    {θl : Fin g → ℝ} {ϑl ψl : Fin g → ℝ → ℝ} {θu : Fin g → ℝ} {ϑu ψu : Fin g → ℝ → ℝ}
    (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) (hGF : IsFraming o G) (ha : Continuous a)
    (hG : ∀ p, h p = 0 → ∀ w, G p w = F p (rotor (screw (π * a p) (unitNormal F h p)) w))
    {k l : Fin g → ℤ} (hk : ∀ i, a (α i 1) = k i) (hl : ∀ j, a (β j 1) = l j) :
    IsCombed o G H₁ H₂ α β h θl (fun i s => ϑl i s - a (α i (Circle.exp s)) + k i)
      (fun i s => ψl i s - a (α i (Circle.exp s)) + k i) θu
      (fun j s => ϑu j s - a (β j (Circle.exp s)) + l j)
      (fun j s => ψu j s - a (β j (Circle.exp s)) + l j) := by
  have hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hC.regular p hp
    exact hi (by rw [← gradVec_apply, h0]; rfl)
  have hmem : ∀ p ∈ H₁ ∩ H₂, h p = 0 := fun p hp => by
    rw [hC.eq_lower, hC.eq_upper] at hp
    exact le_antisymm hp.1 hp.2
  have hα0 : ∀ i z, h (α i z) = 0 := fun i z =>
    hmem _ (hC.isHeegaardDiagram.lower_subset i ⟨z, rfl⟩)
  have hβ0 : ∀ j z, h (β j z) = 0 := fun j z =>
    hmem _ (hC.isHeegaardDiagram.upper_subset j ⟨z, rfl⟩)
  have hh := hC.contMDiff
  have hcirc : ∀ {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}, IsCircleRotation F h c σ ϑ ψ θ ψ₀ →
      (∀ z, h (c z) = 0) → ∀ {k : ℤ}, a (c 1) = k →
      IsCircleRotation G h c σ (fun s => ϑ s - a (c (Circle.exp s)) + k)
        (fun s => ψ s - a (c (Circle.exp s)) + k) θ ψ₀ := by
    intro c σ θ ψ₀ ϑ ψ hc hc0 k hk
    exact isCircleRotation_of_screw hc (fun z => hh.mdifferentiableAt (by simp)) hc0
      (fun z => hG _ (hc0 z)) (ha.comp hc.1.continuous) hk
  refine ⟨hGF, hC.isHeegaardDiagram, hh, hC.eq_lower, hC.eq_upper, fun p hp => ?_, fun i => ?_,
    fun j => ?_⟩
  · by_contra! h0
    have h1 := sum_frameGradient_sq_of_screw (hreg p hp) (hG p hp)
    simp only [h0] at h1
    refine hreg p hp (norm_eq_zero.1 ?_)
    rw [norm_gradVec, ← h1]
    simp
  · obtain ⟨ψ₀, hψ₀, hr, hθ, χ, hχ, hχ0⟩ := hC.lower i
    exact ⟨ψ₀, hψ₀, hcirc hr (hα0 i) (hk i), hθ, χ,
      isZeroChart_of_screw hC.isFraming hh hreg ha hG hχ, hχ0⟩
  · obtain ⟨ψ₀, hψ₀, hr, hθ, χ, hχ, hχ0⟩ := hC.upper j
    exact ⟨ψ₀, hψ₀, hcirc hr (hβ0 j) (hl j), hθ, χ,
      isZeroChart_of_screw hC.isFraming hh hreg ha hG hχ, hχ0⟩

end FurtherProofs.KuperbergFramed

end
