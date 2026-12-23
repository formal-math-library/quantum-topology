/-
The class of the zero section generates the second homology of the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereGenerator
import Canon.Lemmas.SingularHomology.RelativeHomotopy

/-!
# The class of the zero section

The zero section of the resolved conifold, parametrised by the lines of `(z, 1)`, is a sphere whose
class generates the second homology.

## Main results

* `SkeinCount.exists_hasDerivAt_lineVector`: the parametrisation is holomorphic.
* `SkeinCount.existsUnique_zeroSection`: it is unique.
* `SkeinCount.bijective_zsmul_zeroSection`: its class generates.
-/

open AlgebraicTopology CategoryTheory ConifoldTransition JHolomorphic Set Topology
open scoped Matrix

noncomputable section

namespace SkeinCount

/-- The unit vector that stands for the line of `(z, 1)`. -/
def lineVector (z : ℂ) : Fin 3 → ℝ :=
  ![2 * z.re / (1 + ‖z‖ ^ 2), -2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)]

/-- A vector stands for the line of `(z, 1)` if its projection fixes `(z, 1)`. -/
theorem mulVec_lineProjection_iff {n : Fin 3 → ℝ} {z : ℂ} :
    lineProjection n *ᵥ ![z, 1] = ![z, 1] ↔ n = lineVector z := by
  have h : lineProjection n *ᵥ ![z, 1] = ![(2 : ℂ)⁻¹ * ((1 + n 2) * z + (n 0 - n 1 * Complex.I)),
      (2 : ℂ)⁻¹ * ((n 0 + n 1 * Complex.I) * z + (1 - n 2))] := by
    ext i
    fin_cases i <;> simp [lineProjection, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h2 : ∀ a b c d : ℂ, ![a, b] = ![c, d] ↔ a = c ∧ b = d := by simp
  have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hp : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hn : n = lineVector z ↔ n 0 * (1 + ‖z‖ ^ 2) = 2 * z.re ∧ n 1 * (1 + ‖z‖ ^ 2) = -2 * z.im ∧
      n 2 * (1 + ‖z‖ ^ 2) = ‖z‖ ^ 2 - 1 := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two, ← eq_div_iff hp, ← eq_div_iff hp,
      ← eq_div_iff hp]
    rfl
  rw [h, h2, hn, inv_mul_eq_iff_eq_mul₀ two_ne_zero, inv_mul_eq_iff_eq_mul₀ two_ne_zero,
    Complex.ext_iff, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re, Complex.add_im,
    Complex.one_im, Complex.ofReal_im, add_zero, zero_mul, sub_zero, Complex.sub_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im,
    Complex.sub_im, zero_sub, zero_add, sub_self]
  refine ⟨fun ⟨⟨a0, a1⟩, c0, c1⟩ => ?_, fun ⟨h0, h1, h3⟩ => ?_⟩
  · have h3 : (1 - n 2) * (1 + ‖z‖ ^ 2) = 2 := by
      rw [hz]
      linear_combination c0 - z.re * a0 - z.im * a1
    exact ⟨by linear_combination (1 + ‖z‖ ^ 2) * a0 + z.re * h3,
      by linear_combination -(1 + ‖z‖ ^ 2) * a1 - z.im * h3, by linear_combination -h3⟩
  · refine ⟨⟨mul_right_cancel₀ hp ?_, mul_right_cancel₀ hp ?_⟩, mul_right_cancel₀ hp ?_,
      mul_right_cancel₀ hp ?_⟩
    · linear_combination h0 + z.re * h3
    · linear_combination -h1 + z.im * h3
    · linear_combination z.re * h0 - z.im * h1 - h3 - 2 * hz
    · linear_combination z.im * h0 + z.re * h1

/-- The coordinate of a line in terms of its unit vector. -/
theorem lineVector_eq_iff {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (h : n 2 ≠ 1) {z : ℂ} :
    lineVector z = n ↔ z = ⟨n 0 / (1 - n 2), -n 1 / (1 - n 2)⟩ := by
  have ht : 1 - n 2 ≠ 0 := sub_ne_zero.2 h.symm
  have hp : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by rwa [dotProduct, Fin.sum_univ_three] at hn
  have hl : lineVector z = n ↔ 2 * z.re = n 0 * (1 + ‖z‖ ^ 2) ∧ -2 * z.im = n 1 * (1 + ‖z‖ ^ 2) ∧
      ‖z‖ ^ 2 - 1 = n 2 * (1 + ‖z‖ ^ 2) := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two, ← div_eq_iff hp, ← div_eq_iff hp,
      ← div_eq_iff hp]
    rfl
  rw [hl, Complex.ext_iff, eq_div_iff ht, eq_div_iff ht]
  refine ⟨fun ⟨h0, h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => ?_⟩
  · refine mul_right_cancel₀ hp ?_
    linear_combination h0 + z.re * h2
  · refine mul_right_cancel₀ hp ?_
    linear_combination -h1 + z.im * h2
  · have h3 : (1 - n 2) * (1 + ‖z‖ ^ 2) = 2 := by
      refine mul_right_cancel₀ ht ?_
      rw [hz]
      linear_combination ((1 - n 2) * z.re + n 0) * h0 + ((1 - n 2) * z.im - n 1) * h1 + hn'
    exact ⟨by linear_combination (1 + ‖z‖ ^ 2) * h0 - z.re * h3,
      by linear_combination -(1 + ‖z‖ ^ 2) * h1 + z.im * h3, by linear_combination h3⟩

/-- The unit vector of the line of `(z, 1)` depends continuously on `z`. -/
theorem continuous_lineVector : Continuous lineVector := by
  have hp : ∀ z : ℂ, 1 + ‖z‖ ^ 2 ≠ 0 := fun z => by positivity
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_const.mul Complex.continuous_re).div (by fun_prop) hp
  · exact (continuous_const.mul Complex.continuous_im).div (by fun_prop) hp
  · exact (Continuous.sub (by fun_prop) continuous_const).div (by fun_prop) hp

/-- The line of `(z, 1)` is that of `(1, z⁻¹)`. -/
theorem lineVector_inv {z : ℂ} (hz : z ≠ 0) : lineVector z⁻¹ =
    ![lineVector z 0, -lineVector z 1, -lineVector z 2] := by
  have h1 : ‖z‖ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h3 : 1 + (‖z‖ ^ 2)⁻¹ ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [lineVector, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq] <;>
    field_simp <;> ring

/-- The vector of a line has length one. -/
theorem lineVector_dotProduct (z : ℂ) : lineVector z ⬝ᵥ lineVector z = 1 := by
  have hp : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have hz : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [dotProduct, Fin.sum_univ_three]
  simp only [lineVector, Matrix.cons_val]
  field_simp
  rw [hz]
  ring

/-- The derivative of the unit vector of the line of `(z, 1)` along a curve. -/
theorem hasDerivAt_lineVector {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) : HasDerivAt (fun t : ℝ => lineVector ⟨f t, g t⟩)
      ![2 * f' / (1 + (f 0 ^ 2 + g 0 ^ 2)) -
          4 * f 0 * (f 0 * f' + g 0 * g') / (1 + (f 0 ^ 2 + g 0 ^ 2)) ^ 2,
        -2 * g' / (1 + (f 0 ^ 2 + g 0 ^ 2)) +
          4 * g 0 * (f 0 * f' + g 0 * g') / (1 + (f 0 ^ 2 + g 0 ^ 2)) ^ 2,
        4 * (f 0 * f' + g 0 * g') / (1 + (f 0 ^ 2 + g 0 ^ 2)) ^ 2] 0 := by
  have hN : ∀ t, 1 + ‖(⟨f t, g t⟩ : ℂ)‖ ^ 2 = 1 + (f t ^ 2 + g t ^ 2) := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hD : HasDerivAt (fun t => 1 + (f t ^ 2 + g t ^ 2)) (2 * (f 0 * f' + g 0 * g')) 0 := by
    refine ((hf.pow 2).add (hg.pow 2) |>.const_add 1).congr_deriv ?_
    ring
  have hq : 1 + (f 0 ^ 2 + g 0 ^ 2) ≠ 0 := by positivity
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (((hf.const_mul 2).div hD hq).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrArg (2 * f t / ·) (hN t))
    simp
    field_simp
    ring
  · refine (((hg.const_mul (-2)).div hD hq).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => congrArg (-2 * g t / ·) (hN t))
    simp
    field_simp
    ring
  · refine (((hD.sub_const 2).div hD hq).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    · simp
      field_simp
      ring
    · show (‖(⟨f t, g t⟩ : ℂ)‖ ^ 2 - 1) / (1 + ‖(⟨f t, g t⟩ : ℂ)‖ ^ 2) = _
      rw [hN, show ‖(⟨f t, g t⟩ : ℂ)‖ ^ 2 - 1 = 1 + (f t ^ 2 + g t ^ 2) - 2 by rw [← hN]; ring]
      rfl

/-- The zero section is a holomorphic curve: the line of `(z, 1)` depends holomorphically on `z`. -/
theorem exists_hasDerivAt_lineVector (z : ℂ) : ∃ v,
    HasDerivAt (fun t : ℝ => lineVector (z + t)) v 0 ∧
    HasDerivAt (fun t : ℝ => lineVector (z + t * Complex.I)) (lineVector z ⨯₃ v) 0 := by
  have h1 := hasDerivAt_lineVector ((hasDerivAt_id (0 : ℝ)).const_add z.re)
    (hasDerivAt_const (0 : ℝ) z.im)
  have h2 := hasDerivAt_lineVector (hasDerivAt_const (0 : ℝ) z.re)
    ((hasDerivAt_id (0 : ℝ)).const_add z.im)
  refine ⟨_, h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => congrArg lineVector
    (Complex.ext (by simp) (by simp))), (h2.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => congrArg lineVector
    (Complex.ext (by simp) (by simp)))⟩
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hp : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := by positivity
  rw [lineVector, hz, cross_apply]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The unit vector that stands for a point of the Riemann sphere. -/
def sphereVector (z : OnePoint ℂ) : Fin 3 → ℝ := z.elim ![0, 0, 1] lineVector

/-- The unit vector of a point of the Riemann sphere depends continuously on it. -/
theorem continuous_sphereVector : Continuous sphereVector := by
  refine OnePoint.continuous_iff _ |>.2 ⟨?_, continuous_lineVector⟩
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  have hf : Continuous fun n : Fin 3 → ℝ => ![n 0, -n 1, -n 2] := by fun_prop
  have h0 : ![lineVector 0 0, -lineVector 0 1, -lineVector 0 2] = sphereVector OnePoint.infty := by
    ext i
    fin_cases i <;> simp [lineVector, sphereVector]
  refine h0 ▸ Filter.Tendsto.congr' ?_
    (((hf.comp continuous_lineVector).tendsto 0).comp Filter.tendsto_inv₀_cobounded)
  filter_upwards [Bornology.isBounded_def.1 (Bornology.isBounded_singleton (x := (0 : ℂ)))]
    with z hz
  show ![lineVector z⁻¹ 0, -lineVector z⁻¹ 1, -lineVector z⁻¹ 2] = lineVector z
  rw [lineVector_inv hz]
  ext i
  fin_cases i <;> simp

/-- The unit vectors are points of the zero section. -/
theorem sphereVector_mem (z : OnePoint ℂ) :
    ((sphereVector z, 0) : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∈ zeroSection := by
  refine ⟨⟨?_, by rw [show Matrix.of (0 : Fin 2 → Fin 2 → ℂ) = 0 from rfl, Matrix.mul_zero]⟩, rfl⟩
  induction z using OnePoint.rec with
  | infty => simp [sphereVector, dotProduct, Fin.sum_univ_three]
  | coe z => exact lineVector_dotProduct z

/-- The Riemann sphere is mapped bijectively to the zero section. -/
theorem bijective_sphereVector : Function.Bijective fun z : OnePoint ℂ =>
    (⟨(sphereVector z, 0), sphereVector_mem z⟩ : zeroSection) := by
  have hne : ∀ z : ℂ, lineVector z 2 ≠ 1 := fun z h => by
    have hp : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
    have := (div_eq_one_iff_eq hp).1 h
    linarith
  refine ⟨fun a b h => ?_, fun ⟨⟨n, W⟩, ⟨hn, _⟩, hW⟩ => ?_⟩
  · have h' : sphereVector a = sphereVector b := congrArg (fun x : zeroSection => x.1.1) h
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · exact absurd (congrFun h' 2).symm (hne _)
    · exact absurd (congrFun h' 2) (hne _)
    · rename_i z w
      have hw := fun x => lineVector_eq_iff (lineVector_dotProduct w) (hne w) (z := x)
      exact congrArg _ (((hw z).1 h').trans ((hw w).1 rfl).symm)
  · obtain rfl : W = 0 := hW
    change n ⬝ᵥ n = 1 at hn
    by_cases h2 : n 2 = 1
    · refine ⟨OnePoint.infty, Subtype.ext (Prod.ext (funext fun i => ?_) rfl)⟩
      rw [dotProduct, Fin.sum_univ_three, h2] at hn
      have h0 : n 0 = 0 := by nlinarith
      have h1 : n 1 = 0 := by nlinarith
      fin_cases i
      exacts [h0.symm, h1.symm, h2.symm]
    · exact ⟨((_ : ℂ) : OnePoint ℂ), Subtype.ext (Prod.ext ((lineVector_eq_iff hn h2).2 rfl) rfl)⟩

/-- The zero section as the Riemann sphere. -/
def zeroSectionHomeomorph : OnePoint ℂ ≃ₜ zeroSection :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_sphereVector)
    ((continuous_sphereVector.prodMk continuous_const).subtype_mk _)

variable {X : Type} [TopologicalSpace X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}

/-- There is exactly one parametrisation of the zero section by the lines of `(z, 1)`. -/
theorem existsUnique_zeroSection (he : IsEmbedding e) (hr : range e = resolvedConifold) :
    ∃ P : C(OnePoint ℂ, X), (∀ z, e (P z) = (sphereVector z, 0)) ∧
      ∀ Q : OnePoint ℂ → X, Continuous Q → (∀ z : ℂ, e (Q z) ∈ zeroSection ∧
        lineProjection (e (Q z)).1 *ᵥ ![z, 1] = ![z, 1]) → Q = P := by
  have hm : ∀ z, ∃ x, e x = (sphereVector z, 0) := fun z => by
    rw [← mem_range, hr]
    exact (sphereVector_mem z).1
  choose P hP using hm
  have hPc : Continuous P := he.continuous_iff.2 <| by
    rw [show e ∘ P = fun z => (sphereVector z, 0) from funext hP]
    exact continuous_sphereVector.prodMk continuous_const
  have := he.t2Space
  exact ⟨⟨P, hPc⟩, hP, fun Q hQ h => DenseRange.equalizer OnePoint.denseRange_coe hQ hPc
    (funext fun z => he.injective <| (Prod.ext (mulVec_lineProjection_iff.1 (h z).2)
      (h z).1.2).trans (hP z).symm)⟩

/-- **The class of the zero section generates** the second homology of the resolved conifold. -/
theorem bijective_zsmul_zeroSection (he : IsEmbedding e) (hr : range e = resolvedConifold)
    {P : OnePoint ℂ → X} (hP : ∀ z, e (P z) = (sphereVector z, 0)) :
    Function.Bijective fun k : ℤ => k • sphereClass P := by
  let eh := he.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hPc : Continuous P := he.continuous_iff.2 <| by
    rw [show e ∘ P = fun z => (sphereVector z, 0) from funext hP]
    exact continuous_sphereVector.prodMk continuous_const
  let f : C(OnePoint ℂ, X) := ⟨P, hPc⟩
  let q : C(X, OnePoint ℂ) := ⟨fun x => zeroSectionHomeomorph.symm ⟨((eh x).1.1, 0),
    origin_mem_zeroSection (eh x).2⟩, by fun_prop⟩
  have hqf : q.comp f = ContinuousMap.id _ := ContinuousMap.ext fun z =>
    zeroSectionHomeomorph.symm_apply_eq.2 <| Subtype.ext <|
      (congrArg (fun x => (x.1, (0 : Fin 2 → Fin 2 → ℂ))) (hP z) :)
  let H : C(X × unitInterval, X) := ⟨fun p => eh.symm ⟨((eh p.1).1.1, (p.2 : ℝ) • (eh p.1).1.2),
    scale_mem_resolvedConifold (eh p.1).2 _⟩, by fun_prop⟩
  have h0 : ∀ x, H (x, 0) = f.comp q x := fun x => he.injective <| by
    have h := congrArg Subtype.val (zeroSectionHomeomorph.apply_symm_apply
      ⟨((eh x).1.1, 0), origin_mem_zeroSection (eh x).2⟩)
    refine Eq.trans (congrArg Subtype.val (eh.apply_symm_apply _)) (Eq.trans ?_ (hP _).symm)
    refine Eq.trans ?_ h.symm
    exact Prod.ext rfl (zero_smul ℝ (eh x).1.2)
  have h1 : ∀ x, H (x, 1) = x := fun x =>
    eh.symm_apply_eq.2 (Subtype.ext (Prod.ext rfl (one_smul ℝ (eh x).1.2)))
  let F := relativeHomology.map ℤ f (subset_univ ∅) (subset_univ (∅ : Set X)) (mapsTo_univ _ _)
    (mapsTo_empty _ _) 2
  let Q := relativeHomology.map ℤ q (subset_univ ∅) (subset_univ (∅ : Set (OnePoint ℂ)))
    (mapsTo_univ _ _) (mapsTo_empty _ _) 2
  have hFQ : F ≫ Q = 𝟙 _ :=
    (relativeHomology.map_comp ℤ f q _ _ _ _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) 2).symm.trans
      ((relativeHomology.map_congr ℤ hqf _ _ _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) 2).trans
        (relativeHomology.map_id ℤ _ _ _ 2))
  have hQF : Q ≫ F = 𝟙 _ :=
    (relativeHomology.map_comp ℤ q f _ _ _ _ _ (mapsTo_univ _ _) (mapsTo_empty _ _) 2).symm.trans
      ((relativeHomology.map_eq_of_homotopy ℤ (mapsTo_empty _ _) (mapsTo_empty _ _)
        (g := ContinuousMap.id _) H h0 h1 (fun x hx => hx.elim) 2).trans
        (relativeHomology.map_id ℤ _ _ _ 2))
  have hbij : Function.Bijective F.hom :=
    Function.bijective_iff_has_inverse.2 ⟨Q.hom, fun c => congrArg (fun g => g.hom c) hFQ,
      fun c => congrArg (fun g => g.hom c) hQF⟩
  refine (congrArg Function.Bijective (funext fun k : ℤ => ?_)).mp
    (hbij.comp bijective_zsmul_sphereClass)
  exact (map_zsmul _ k _).trans (congrArg (k • ·) (map_sphereClass f continuous_id))

end SkeinCount
