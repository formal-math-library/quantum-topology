/-
The dot of the line orthogonal to the image of a singular matrix.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Lines
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The dot of the opposite line

Two functions with a common fibre whose derivatives there differ by an isomorphism of the plane
count the same discs, with the same signs or with the opposite ones.  The slopes of a line and of
its orthogonal line are such functions, and the isomorphism changes the orientation.

## Main results

* `SeidelSmith.PointCondition.dotSign_eq_sign_det_mul`: the signs for the two functions.
* `SeidelSmith.PointCondition.dot_eq_neg`: functions with opposite dots.
* `SeidelSmith.dot_lineCondition_adjugate`: the dot of the orthogonal line.
* `SeidelSmith.ae_neg_inv_conj`: almost all slopes are orthogonal to almost all slopes.
-/

open FarFloer.Signs FloerAnalysis HeegaardFloer Set
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeidelSmith

namespace PointCondition

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} (o : CoherentOrientation 𝒥 Tα Tβ) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {h h' : PointCondition d X}

include hJ

/-- **The sign of a disc for another function** with the derivative changed by `A`. -/
theorem dotSign_eq_sign_det_mul {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} {A : ℂ →ₗ[ℝ] ℂ} (hA : LinearMap.det A ≠ 0)
    (h₁ : ∀ v, h'.form (stripForm u centre) v = A (h.form (stripForm u centre) v)) :
    h'.dotSign o J φ u = (SignType.sign (LinearMap.det A) : ℤ) * h.dotSign o J φ u := by
  by_cases hr : J ∈ 𝒥 ∧ ∃ r : StripRep d X, r.IsSmoothlyOver φ ∧
    (∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u p) ∧ r.IsLinearization J
  swap
  · have h₀ (H : PointCondition d X) : H.dotSign o J φ u = 0 := by
      have h₀ (ε : ℤ) : ¬ H.HasDotSign o J φ u ε := fun ⟨hJ, r, h₁, h₂, h₃, _⟩ =>
        hr ⟨hJ, r, h₁, h₂, h₃⟩
      rw [dotSign, if_neg (h₀ 1), if_neg (h₀ (-1))]
    rw [h₀, h₀, mul_zero]
  obtain ⟨hJ', r, hr, hmap, hl⟩ := hr
  have hc := centre_mem_strip
  rw [dotSign_eq_ite o hJ' hJ hr.1 hmap hl, dotSign_eq_ite o hJ' hJ hr.1 hmap hl]
  have hD := Orientation.isLinearMap_operator r J
  rw [← hmap _ hc] at h₁
  have hiff : (h'.border r centre).IsFraming (r.operator J) (stripSections d) (stripTargets d)
      (stripForms d) ↔ (h.border r centre).IsFraming (r.operator J) (stripSections d)
        (stripTargets d) (stripForms d) := by
    rw [isFraming_border_iff _ r hc hD, isFraming_border_iff _ r hc hD]
    refine and_congr_right fun _ => ?_
    let e := A.equivOfDetNeZero hA
    refine e.toEquiv.forall_congr_right.symm.trans (forall_congr' fun c => ?_)
    simp only [h₁]
    exact existsUnique_congr fun v => and_congr_right fun _ => and_congr_right fun _ =>
      e.injective.eq_iff
  by_cases hB : (h.border r centre).IsFraming (r.operator J) (stripSections d) (stripTargets d)
    (stripForms d)
  swap
  · rw [if_neg hB, if_neg (mt hiff.1 hB), mul_zero]
  rw [if_pos hB, if_pos (hiff.2 hB)]
  obtain ⟨-, hk⟩ := (isFraming_border_iff _ r hc hD).1 hB
  choose w hw using fun c => (hk c).exists
  have h₂ := sign_mul_sign_det o hJ' hr.1 hB (hiff.2 hB)
    (k := fun i : Fin 2 => w (![1, Complex.I] i)) (fun i => (hw _).1) fun i => (hw _).2.1
  have h₃ : valueMatrix (fun v => ![(h.form (r.map centre) (r.frame centre (v centre))).re,
      (h.form (r.map centre) (r.frame centre (v centre))).im])
        (fun i : Fin 2 => w (![1, Complex.I] i)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [valueMatrix, (hw _).2.2]
  have h₄ : valueMatrix (fun v => ![(h'.form (r.map centre) (r.frame centre (v centre))).re,
      (h'.form (r.map centre) (r.frame centre (v centre))).im])
        (fun i : Fin 2 => w (![1, Complex.I] i)) =
          LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [valueMatrix, h₁, (hw _).2.2, LinearMap.toMatrix_apply]
  have key : ∀ {a b : ℤ} {B C : Matrix (Fin 2) (Fin 2) ℝ}, B = LinearMap.toMatrix
      Complex.basisOneI Complex.basisOneI A → C = 1 → a * (SignType.sign B.det : ℤ) =
        b * (SignType.sign C.det : ℤ) → a = (SignType.sign (LinearMap.det A) : ℤ) * b := by
    rintro a b _ _ rfl rfl h
    rw [LinearMap.det_toMatrix, Matrix.det_one, sign_one, SignType.coe_one, mul_one] at h
    rw [← h, mul_comm, mul_assoc, ← sq]
    rcases lt_or_gt_of_ne hA with h | h <;> simp [h]
  exact key h₄ h₃ h₂

/-- Functions with a common fibre, the derivatives of which differ there by a change of orientation,
have equal numbers of discs with opposite signs. -/
theorem dotCount_eq_neg {c c' : ℂ} (hf : h'.fibre c' = h.fibre c)
    (hA : ∀ x ∈ h.fibre c, ∃ A : ℂ →ₗ[ℝ] ℂ, LinearMap.det A < 0 ∧
      ∀ v, h'.form x v = A (h.form x v)) (x y : ↥(Tα ∩ Tβ)) :
    h'.dotCount o J c' x y = -h.dotCount o J c x y := by
  simp only [dotCount, ← finsum_neg_distrib]
  refine finsum_congr fun φ => ?_
  have hm : h'.members J c' φ = h.members J c φ := by simp only [members, hf]
  rw [hm]
  refine finsum_mem_congr rfl fun u hu => ?_
  obtain ⟨A, hA, h₁⟩ := hA _ hu.2
  rw [dotSign_eq_sign_det_mul o hJ hA.ne h₁, sign_neg hA, SignType.coe_neg_one, neg_one_mul]

/-- **Functions with opposite dots.** -/
theorem dot_eq_neg {c c' : ℂ} (hf : h'.fibre c' = h.fibre c)
    (hA : ∀ x ∈ h.fibre c, ∃ A : ℂ →ₗ[ℝ] ℂ, LinearMap.det A < 0 ∧
      ∀ v, h'.form x v = A (h.form x v)) (R : Type*) [CommRing R] :
    h'.dot R o J c' = -h.dot R o J c := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  simp [dot, dotCount_eq_neg o hJ hf hA, finsum_neg_distrib]

end PointCondition

open Matrix in
/-- The slope of the line orthogonal to the image. -/
theorem slope_adjugate_conjTranspose {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 0) :
    slope A.adjugateᴴ = -(conj (slope A))⁻¹ := by
  have h1 : A.adjugateᴴ * A.adjugateᴴᴴ = (A * Aᴴ).adjugate := by
    rw [adjugate_mul_distrib, ← adjugate_conjTranspose, conjTranspose_conjTranspose]
  have h2 : (A * Aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self A
  have h3 : (A * Aᴴ).det = 0 := by rw [det_mul, hA, zero_mul]
  have h4 : conj ((A * Aᴴ) 0 0) = (A * Aᴴ) 0 0 := h2.apply 0 0
  have h5 : conj ((A * Aᴴ) 1 0) = (A * Aᴴ) 0 1 := h2.apply 0 1
  rw [slope, slope, h1, adjugate_fin_two, map_div₀, h4, h5, inv_div]
  rw [det_fin_two] at h3
  generalize A * Aᴴ = M at *
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rcases eq_or_ne (M 1 0) 0 with h6 | h6
  · rw [← h5, h6]
    simp
  · have h7 : M 0 1 ≠ 0 := by rwa [← h5, Ne, map_eq_zero]
    have h8 : M 1 1 ≠ 0 := fun h8 => by simp [h8, h6, h7] at h3
    rw [neg_div, neg_inj, div_eq_div_iff h8 h7]
    linear_combination -h3

/-- The slope of the orthogonal line changes with the opposite orientation. -/
theorem exists_hasFDerivAt_neg_inv_conj {z : ℂ} (hz : z ≠ 0) : ∃ A : ℂ →L[ℝ] ℂ,
    LinearMap.det (A : ℂ →ₗ[ℝ] ℂ) < 0 ∧ HasFDerivAt (fun z : ℂ => -(conj z)⁻¹) A z := by
  have hz' : conj z ≠ 0 := (map_ne_zero _).2 hz
  have h1 := ((hasDerivAt_inv hz').neg.hasFDerivAt.restrictScalars ℝ).comp z
    Complex.conjCLE.hasFDerivAt
  refine ⟨_, ?_, h1⟩
  let a := - -(conj z ^ 2)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hz')))
  refine (congrArg LinearMap.det (show _ = LinearMap.mulLeft ℝ a ∘ₗ
    Complex.conjAe.toLinearEquiv.toLinearMap from LinearMap.ext fun w => ?_)).trans_lt ?_
  · exact mul_comm (conj w) a
  · rw [LinearMap.det_comp, Complex.det_conjAe, mul_neg_one, neg_lt_zero]
    exact (Complex.normSq_pos.2 ha).trans_eq (Algebra.norm_complex_apply a).symm

/-- A property of almost all slopes holds for almost all orthogonal ones. -/
theorem ae_neg_inv_conj {P : ℂ → Prop} (h : ∀ᵐ c, P c) : ∀ᵐ c : ℂ, P (-(conj c)⁻¹) := by
  have h1 : MeasureTheory.volume ((fun z : ℂ => -(conj z)⁻¹) '' ({c | ¬ P c} \ {0})) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun z hz => by
      obtain ⟨A, -, hA⟩ := exists_hasFDerivAt_neg_inv_conj hz.2
      exact hA.differentiableAt.differentiableWithinAt)
        (MeasureTheory.measure_mono_null sdiff_subset h)
  filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.1 h1,
    MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℂ)] with c hc hc'
  by_contra h2
  exact hc ⟨_, ⟨h2, by simpa using hc'⟩, by simp⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {v : X → Matrix (Fin 2) (Fin 2) ℂ}

open Matrix in
/-- **The dot of the orthogonal line** is the opposite one. -/
theorem dot_lineCondition_adjugate (o : CoherentOrientation 𝒥 Tα Tβ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hdet : ∀ x, (v x).det = 0)
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j)
    (hv' : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => (v x).adjugateᴴ i j) {c : ℂ}
    (hc : c ≠ 0) (R : Type*) [CommRing R] :
    (lineCondition (fun x => (v x).adjugateᴴ) hv').dot R o J c =
      -(lineCondition v hv).dot R o J (-(conj c)⁻¹) := by
  have h0 {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : slope A ≠ 0) : A 0 ≠ 0 := fun h => hA (by
    rw [slope, not_not.1 (mt mul_conjTranspose_apply_ne_zero_iff.1 (not_not.2 h)), div_zero])
  have h1 (x : X) : slope (v x).adjugateᴴ = -(conj (slope (v x)))⁻¹ :=
    slope_adjugate_conjTranspose (hdet x)
  have h2 {s : ℂ} : -(conj s)⁻¹ = c ↔ s = -(conj c)⁻¹ := by
    constructor <;> rintro rfl <;> simp
  have h3 : -(conj c)⁻¹ ≠ 0 := by simpa using hc
  refine PointCondition.dot_eq_neg o hJ (Set.ext fun x => ?_) (fun x hx => ?_) R
  · constructor
    · rintro ⟨-, h⟩
      have h4 : slope (v x) = -(conj c)⁻¹ := h2.1 ((h1 x).symm.trans h)
      exact ⟨h0 (h4 ▸ h3), h4⟩
    · rintro ⟨-, h⟩
      have h4 : slope (v x).adjugateᴴ = c := (h1 x).trans (h2.2 h)
      exact ⟨h0 (h4 ▸ hc), h4⟩
  · have h4 : slope (v x) ≠ 0 := by
      rw [show slope (v x) = -(conj c)⁻¹ from hx.2]
      exact h3
    obtain ⟨A, hA, h5⟩ := exists_hasFDerivAt_neg_inv_conj h4
    refine ⟨A, hA, fun w => ?_⟩
    have h6 := (((lineCondition v hv).contMDiffOn.contMDiffAt
      ((lineCondition v hv).isOpen_source.mem_nhds hx.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h7 := h5.hasMFDerivAt.comp x h6
    have h8 : (lineCondition (fun x => (v x).adjugateᴴ) hv').toFun =
      (fun z : ℂ => -(conj z)⁻¹) ∘ (lineCondition v hv).toFun := funext h1
    rw [← h8] at h7
    exact DFunLike.congr_fun h7.mfderiv w

end SeidelSmith
