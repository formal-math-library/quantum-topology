/-
The infinitesimal distance of coefficients on the upper half plane with the same pairings.
-/
import Canon.Lemmas.Kleinian.Schwarzian.FirstOrder

/-!
# Coefficients with the same pairings are second-order close

Let `μ`, `ν` be carried by the upper half plane, bounded by a small `s`, and have the same
integrals against the holomorphic functions integrable there.  The sections of Ahlfors and Weill
of the Schwarzian derivatives of their solutions give the same values on the closed lower half
plane and differ by `O(s²)`.  The sections are natural under real transformations.  This is the
estimate of the distance by the norm of the functional on differentials, to first order.

## Main results

* `Kleinian.Schwarzian.exists_section`: the representative of a small coefficient.
* `Kleinian.Schwarzian.exists_section_sub_le_of_pairing`: representatives of equal pairings.
* `Kleinian.Schwarzian.beltramiPullback_halfCoefficient_schwarzianOf`: their naturality.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open MeasurableRiemann StableMappingClass.Moduli TopologicalRecursion Kleinian.Deformation
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace Kleinian.Schwarzian

/-- The section is linear: close functions give close coefficients. -/
theorem norm_halfCoefficient_sub_le {q q' : ℂ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖q z - q' z‖ ≤ δ) (z : ℂ) :
    ‖halfCoefficient q z - halfCoefficient q' z‖ ≤ 2 * δ := by
  rw [halfCoefficient, halfCoefficient]
  split_ifs with hz
  · have hb := h (conj z) (by simpa using hz)
    rw [conj_im, neg_sq] at hb
    rw [← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_real,
      Real.norm_eq_abs, sq_abs]
    linarith
  · simpa using hδ

/-- **Naturality of the representative.**  If `F ∘ g = M ∘ H` for a real transformation `g`, the
section of the Schwarzian derivative of `F` pulls back to that of `H`. -/
theorem beltramiPullback_halfCoefficient_schwarzianOf {F H : ℂ ≃ₜ ℂ}
    (hF : DifferentiableOn ℂ F {z | z.im < 0}) (hH : DifferentiableOn ℂ H {z | z.im < 0})
    {g : SL(2, ℂ)} (hg : ∀ i j, conj (g i j) = g i j) {M : SL(2, ℂ)}
    (hM : ∀ x, F.onePointCongr (moebiusAtInfinity g x) =
      moebiusAtInfinity M (H.onePointCongr x)) {z : ℂ} (hz : g 1 0 * z + g 1 1 ≠ 0) :
    beltramiPullback g (halfCoefficient (schwarzianOf (deriv F))) z =
      halfCoefficient (schwarzianOf (deriv H)) z :=
  beltramiPullback_halfCoefficient hg
    (fun _ hw => schwarzianOf_moebiusMap_mul_sq hF hH hg hM hw) hz

/-- The Schwarzian derivative of a solution conformal below is holomorphic there. -/
theorem differentiableOn_schwarzianOf {F : ℂ ≃ₜ ℂ} (hd : DifferentiableOn ℂ F {z | z.im < 0}) :
    DifferentiableOn ℂ (schwarzianOf (deriv F)) {z | z.im < 0} := by
  have d1 := hd.deriv isOpen_im_neg
  have d2 := d1.deriv isOpen_im_neg
  have hne : ∀ z ∈ {z : ℂ | z.im < 0}, deriv F z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn isOpen_im_neg hd F.injective.injOn hz
  exact ((d2.deriv isOpen_im_neg).div d1 hne).sub (((d2.div d1 hne).pow 2).const_mul (3 / 2 : ℂ))

/-- **The representative.**  The section of the Schwarzian derivative of the solution of a small
coefficient on the upper half plane is small, and its solution agrees below with that one. -/
theorem exists_section :
    ∃ C, 0 ≤ C ∧ ∀ {s : ℝ} {μ : ℂ → ℂ} {F : ℂ ≃ₜ ℂ} {p : ℂ → ℂ}, 0 < s → s < 1 / 2 → C * s < 1 →
      AEStronglyMeasurable μ volume → (∀ᵐ z, ‖μ z‖ ≤ s) → (∀ᵐ z, z.im ≤ 0 → μ z = 0) →
      F 0 = 0 → F 1 = 1 → HasWeakWirtinger F p (fun z => μ z * p z) →
      DifferentiableOn ℂ F {z | z.im < 0} ∧
        (∀ z, ‖halfCoefficient (schwarzianOf (deriv F)) z‖ ≤ C * s) ∧
        ∀ (G : ℂ ≃ₜ ℂ) (a : ℂ → ℂ), G 0 = 0 → G 1 = 1 →
          HasWeakWirtinger G a
            (fun z => halfCoefficient (schwarzianOf (deriv F)) z * a z) →
          EqOn F G {z | z.im ≤ 0} := by
  obtain ⟨C, hC, h₁⟩ := exists_schwarzianOf_le
  refine ⟨2 * C, by positivity, ?_⟩
  intro s μ F p hs hs2 hCs hμ hμb hμs F0 F1 hF
  have hzero : ∀ᵐ z : ℂ, z.im < 0 → μ z = 0 := hμs.mono fun z hz hzi => hz hzi.le
  have hd := differentiableOn_of_coefficient_eq_zero hF (ae_of_all _ fun _ => rfl) isOpen_im_neg
    hzero
  have hk : 0 ≤ 2 * C * s := by positivity
  have hq : ∀ z : ℂ, z.im < 0 → z.im ^ 2 * ‖schwarzianOf (deriv F) z‖ ≤ 2 * C * s / 2 :=
    fun z hz => (h₁ hs hs2 hμ hμb hμs F0 F1 hF z hz).trans_eq (by ring)
  have hb := norm_halfCoefficient_le hk hq
  refine ⟨hd, hb, fun G a G0 G1 hG => ?_⟩
  obtain ⟨H, b, H0, H1, hH, he⟩ := exists_eqOn_halfCoefficient hk hCs F0 F1 hF
    (ae_of_all _ fun _ => rfl) hzero hq
  rwa [eq_of_coefficient hk hCs
    (aestronglyMeasurable_halfCoefficient (differentiableOn_schwarzianOf hd)) (ae_of_all _ hb)
    G0 G1 hG (ae_of_all _ fun _ => rfl) H0 H1 hH (ae_of_all _ fun _ => rfl)]

/-- **Representatives of equal pairings.**  Small coefficients on the upper half plane with the
same pairings have representatives that differ to second order. -/
theorem exists_section_sub_le_of_pairing :
    ∃ C, 0 ≤ C ∧ ∀ {s : ℝ} {μ ν : ℂ → ℂ} {F H : ℂ ≃ₜ ℂ} {p q : ℂ → ℂ}, 0 < s → s < 1 / 2 →
      AEStronglyMeasurable μ volume → (∀ᵐ z, ‖μ z‖ ≤ s) → (∀ᵐ z, z.im ≤ 0 → μ z = 0) →
      AEStronglyMeasurable ν volume → (∀ᵐ z, ‖ν z‖ ≤ s) → (∀ᵐ z, z.im ≤ 0 → ν z = 0) →
      (∀ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} → IntegrableOn f {z | 0 < z.im} →
        ∫ z in {z : ℂ | 0 < z.im}, μ z * f z = ∫ z in {z : ℂ | 0 < z.im}, ν z * f z) →
      F 0 = 0 → F 1 = 1 → HasWeakWirtinger F p (fun z => μ z * p z) →
      H 0 = 0 → H 1 = 1 → HasWeakWirtinger H q (fun z => ν z * q z) → ∀ z,
        ‖halfCoefficient (schwarzianOf (deriv F)) z -
          halfCoefficient (schwarzianOf (deriv H)) z‖ ≤ C * s ^ 2 := by
  obtain ⟨C, hC, h₂⟩ := exists_schwarzianOf_sub_le_of_pairing
  refine ⟨2 * C, by positivity, ?_⟩
  intro s μ ν F H p q hs hs2 hμ hμb hμs hν hνb hνs hperp F0 F1 hF H0 H1 hH z
  exact (norm_halfCoefficient_sub_le (by positivity)
    (h₂ hs hs2 hμ hμb hμs hν hνb hνs hperp F0 F1 hF H0 H1 hH) z).trans_eq (by ring)

end Kleinian.Schwarzian
