/-
Coordinates of the cylinder over the solid torus about a circle of the Hopf link.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.TubeHeight

/-!
# Coordinates of a tube

At the time zero there is one of the two circles of the Hopf link in the cylinder over the
three-sphere.  The points near this circle are given by the time, a point of the circle and a
complex number.  So round the points of the circle there are the vectors in the product of the line
and the plane.

## Main definitions

* `FurtherProofs.WebHomology.vectorSize`: the size of these vectors.
* `FurtherProofs.WebHomology.tubeMap`: the coordinates.

## Main results

* `FurtherProofs.WebHomology.tubeHeight_tubeMap`: the height in terms of the size.
* `FurtherProofs.WebHomology.abs_tubeHeight_lt_one_iff`: the points of finite height.
* `FurtherProofs.TightWeb.IsHopfSphere.apply_hopfTube_smul`: the identifications of the fibres of
  the bundle of the link depend only on phases.
-/

open scoped Manifold ContDiff Quaternion
open Set Real Function Topology

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonWeb (ThreeSphere)
open Orbifold TightWeb

/-- The size of the vectors in the product of the line and the plane. -/
def vectorSize (p : ℝ × ℂ) : ℝ := tubeSize (‖p.2‖ ^ 2) (p.1 ^ 2)

private theorem sq_add_sq_ne_zero {p : ℝ × ℂ} (hp : p ≠ 0) : p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := fun h => by
  refine hp (Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 ?_) (norm_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 ?_))) <;> nlinarith [sq_nonneg ‖p.2‖, sq_nonneg p.1]

theorem vectorSize_pos {p : ℝ × ℂ} (hp : p ≠ 0) : 0 < vectorSize p :=
  tubeSize_pos (sq_nonneg _) (sq_nonneg _) <| (add_comm _ _).trans_gt <|
    (by positivity : 0 ≤ p.1 ^ 2 + ‖p.2‖ ^ 2).lt_of_ne' (sq_add_sq_ne_zero hp)

theorem vectorSize_smul {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℂ) :
    vectorSize (r • p) = r ^ 2 * vectorSize p := by
  rw [vectorSize, vectorSize, ← tubeSize_mul (pow_ne_zero 2 hr)]
  simp [mul_pow]

theorem contDiffAt_vectorSize {p : ℝ × ℂ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ vectorSize p :=
  (contDiffAt_tubeSize (p := (‖p.2‖ ^ 2, p.1 ^ 2)) (sq_add_sq_ne_zero hp)).comp p
    ((contDiff_snd.norm_sq ℝ).prodMk (contDiff_fst.pow 2)).contDiffAt

/-- The coordinates of the cylinder over the solid torus about a circle. -/
def tubeMap (b : Bool) : OpenPartialHomeomorph (ℝ × Circle × ℂ) (ℝ × ThreeSphere) :=
  (IsOpenEmbedding.id.prodMap (isOpenEmbedding_hopfTube b)).toOpenPartialHomeomorph

theorem tubeMap_symm_tubeMap (b : Bool) (q : ℝ × Circle × ℂ) : (tubeMap b).symm (tubeMap b q) = q :=
  (tubeMap b).left_inv (mem_univ q)

theorem isLocalDiffeomorph_tubeMap (b : Bool) : IsLocalDiffeomorph
    (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tubeMap b) :=
  IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
    (isLocalDiffeomorph_hopfTube b)

theorem contMDiffAt_comp_tubeMap_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (b : Bool) {q : ℝ × Circle × ℂ} {f : ℝ × Circle × ℂ → M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) I ∞ f q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ (fun p => f ((tubeMap b).symm p)) (tubeMap b q) := by
  have h1 := (Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt fun q _ =>
    isLocalDiffeomorph_tubeMap b q).contMDiffAt
      ((tubeMap b).open_target.mem_nhds ((tubeMap b).map_source (mem_univ q)))
  rw [← tubeMap_symm_tubeMap b q] at hf
  exact hf.comp _ h1

theorem orderedMap_hopfTube (b : Bool) (q : Circle × ℂ) : orderedMap b (hopfTube b q) =
    ((√(1 + ‖q.2‖ ^ 2))⁻¹ • (q.1 : ℂ), (√(1 + ‖q.2‖ ^ 2))⁻¹ • q.2) := by
  cases b <;> simp [orderedMap, sphereMap, hopfTube, Complex.ext_iff]

/-- **The height** in terms of the size. -/
theorem tubeHeight_tubeMap (b : Bool) (q : ℝ × Circle × ℂ) : tubeHeight b (tubeMap b q) =
    (1 - vectorSize (q.1, q.2.2)) / (1 + vectorSize (q.1, q.2.2)) := by
  set r := (√(1 + ‖q.2.2‖ ^ 2))⁻¹
  have hr : 0 < r := by positivity
  have h1 := orderedMap_hopfTube b q.2
  have h2 : ‖(orderedMap b (hopfTube b q.2)).1‖ = r := by
    rw [h1, norm_smul, Circle.norm_coe, mul_one, norm_of_nonneg hr.le]
  have h3 : ‖(orderedMap b (hopfTube b q.2)).2‖ = r * ‖q.2.2‖ := by
    rw [h1, norm_smul, norm_of_nonneg hr.le]
  have h4 : tubeDistance b (q.1, hopfTube b q.2) = r ^ 2 * vectorSize (q.1, q.2.2) := by
    rw [tubeDistance, h2, h3, vectorSize, ← tubeSize_mul (by positivity), mul_pow, mul_pow,
      mul_comm (q.1 ^ 2)]
  show tubeHeight b (q.1, hopfTube b q.2) = _
  rw [tubeHeight, h2, h4, ← mul_one_sub, ← mul_one_add, mul_div_mul_left _ _ (by positivity)]

private theorem injective_orderedMap (b : Bool) : Injective (orderedMap b) := fun x y h => by
  have h1 : sphereMap x = sphereMap y := by
    cases b
    exacts [h, Prod.swap_injective h]
  exact SeibergWitten.TorsionSide.Unknot.ext_coord (congrArg Prod.fst h1) (congrArg Prod.snd h1)

private theorem exists_hopfTube_eq {b : Bool} {x : ThreeSphere} (hx : (orderedMap b x).1 ≠ 0) :
    ∃ q, hopfTube b q = x := by
  have h0 := norm_pos_iff.2 hx
  have h1 := norm_orderedMap b x
  set z := orderedMap b x
  have h2 : √(1 + ‖‖z.1‖⁻¹ • z.2‖ ^ 2) = ‖z.1‖⁻¹ := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_smul, norm_inv, norm_norm]
    field_simp
    linarith
  have h3 : ‖‖z.1‖⁻¹ • z.1‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  refine ⟨(⟨‖z.1‖⁻¹ • z.1, mem_sphere_zero_iff_norm.2 h3⟩, ‖z.1‖⁻¹ • z.2), ?_⟩
  refine injective_orderedMap b ?_
  rw [orderedMap_hopfTube, h2, inv_inv]
  exact Prod.ext (smul_inv_smul₀ h0.ne' _) (smul_inv_smul₀ h0.ne' _)

/-- **The points of finite height** are those of the tube off the circle. -/
theorem abs_tubeHeight_lt_one_iff {b : Bool} {p : ℝ × ThreeSphere} :
    |tubeHeight b p| < 1 ↔ ∃ q : ℝ × Circle × ℂ, (q.1, q.2.2) ≠ 0 ∧ tubeMap b q = p := by
  constructor
  · intro hp
    have h1 : (orderedMap b p.2).1 ≠ 0 := fun h => by
      have h1 := (add_tubeDistance_pos b p).ne'
      have h2 : tubeHeight b p = -1 := by
        rw [tubeHeight, div_eq_iff h1, h]
        simp
      simp [h2] at hp
    obtain ⟨q, hq⟩ := exists_hopfTube_eq h1
    have h2 : tubeMap b (p.1, q) = p := Prod.ext rfl hq
    refine ⟨(p.1, q), fun h => ?_, h2⟩
    have h3 := tubeHeight_tubeMap b (p.1, q)
    rw [h, h2] at h3
    simp [h3, vectorSize, tubeSize] at hp
  · rintro ⟨q, hq, rfl⟩
    have h1 := vectorSize_pos hq
    rw [tubeHeight_tubeMap, abs_lt, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
    constructor <;> linarith

/-- The identifications of the fibres depend only on the phases. -/
theorem _root_.FurtherProofs.TightWeb.IsHopfSphere.apply_hopfTube_smul
    [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
    {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h₀ : IsHopfSphere F₀ U₀)
    (b : Bool) (a : Circle) (v : ℂ) {r : ℝ} (hr : 0 < r) :
    U₀ (hopfTube b (a, r • v)) = U₀ (hopfTube b (a, v)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]
  have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let w : Circle := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 h1⟩
  have h2 {r : ℝ} (hr : 0 < r) :
      U₀ (hopfTube b (a, r * w)) = torusTurn (if b then (w, a) else (a, w)) := by
    rw [hopfTube_mul _ _ _ hr, h₀.eq_torusTurn]
    split_ifs <;> rfl
  have h3 (r : ℝ) : r • v = (r * ‖v‖ : ℝ) * w := by
    show _ = ((r * ‖v‖ : ℝ) : ℂ) * (‖v‖⁻¹ • v)
    rw [← Complex.real_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), mul_one]
  have h4 := norm_pos_iff.2 hv
  rw [h3, h2 (mul_pos hr h4), ← one_smul ℝ v, h3, h2 (mul_pos one_pos h4)]

end FurtherProofs.WebHomology
