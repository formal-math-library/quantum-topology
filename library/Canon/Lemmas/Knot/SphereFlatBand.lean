/-
The flat band of the 3-sphere and the pages of the open book, as oriented surfaces.
-/
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Surface.PlanarType
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Flat surfaces of the 3-sphere and their oriented boundaries

The image `Knot.flatBand` in the 3-sphere of the flat annulus of the plane `z = 0` is the band
`|x₃| ≤ 3/5` of the great 2-sphere `x₂ = 0`.  Its two boundary circles, directed as its boundary,
are `Knot.annulusLink.toSphere`.  With one of them turned round, no unit normal field of the band
has both circles running in the positive direction.

This file collects these facts, and the same for the pages of the open book of the great circle,
in terms that do not mention fibred links.

## Main results

* `Knot.flatBand_velocity`, `Knot.det_flatBand`: the band with the normal `e₂`.
* `Knot.OpenBook.page_velocity`: the pages with their normals.
* `Knot.false_of_normal_flatBand`: the band with one circle turned round has no positive normal.
-/

noncomputable section

namespace Knot

open scoped Manifold ContDiff
open Metric Set

/-- The band `|x₃| ≤ 3/5` of the great 2-sphere `x₂ = 0`: the image of the flat annulus. -/
def flatBand : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  stereoInv '' planeAnnulus

/-- The coordinates of the points of the band. -/
theorem mem_flatBand_iff {x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    x ∈ flatBand ↔ (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧
      |(x : EuclideanSpace ℝ (Fin 4)) 3| ≤ 3 / 5 := by
  constructor
  · rintro ⟨p, ⟨h2, hlo, hhi⟩, rfl⟩
    have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by rw [norm_sq_eq_sum_three, h2]; ring
    refine ⟨by rw [stereoInv_apply]; simp [h2], ?_⟩
    rw [stereoInv_apply]
    simp only [Matrix.cons_val]
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), hn]
    constructor <;> linarith
  · rintro ⟨h2, h3⟩
    rw [abs_le] at h3
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere x
    have hne : (x : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by linarith [h3.2]
    refine ⟨stereoProj x, ?_, Subtype.ext (stereoInv_stereoProj hx hne)⟩
    have h := norm_sq_eq_sum_four (x : EuclideanSpace ℝ (Fin 4))
    rw [hx, one_pow, h2] at h
    have h1 : (0 : ℝ) < 1 - (x : EuclideanSpace ℝ (Fin 4)) 3 := by linarith [h3.2]
    have e : ∀ i : Fin 3, stereoProj (x : EuclideanSpace ℝ (Fin 4)) i =
        (x : EuclideanSpace ℝ (Fin 4)) i.castSucc / (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) := by
      intro i
      fin_cases i <;> simp [stereoProj, div_eq_inv_mul]
    have hsq : stereoProj (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        stereoProj (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
        (1 + (x : EuclideanSpace ℝ (Fin 4)) 3) / (1 - (x : EuclideanSpace ℝ (Fin 4)) 3) := by
      rw [e, e]
      simp only [show (Fin.castSucc (0 : Fin 3)) = (0 : Fin 4) from rfl,
        show (Fin.castSucc (1 : Fin 3)) = (1 : Fin 4) from rfl]
      field_simp
      linear_combination -h
    refine ⟨?_, ?_, ?_⟩
    · rw [e, show (Fin.castSucc (2 : Fin 3)) = (2 : Fin 4) from rfl, h2, zero_div]
    · rw [hsq, le_div_iff₀ h1]; linarith [h3.1]
    · rw [hsq, div_le_iff₀ h1]; linarith [h3.2]

/-- The band is an annulus. -/
theorem isOfType_flatBand : Surface.IsOfType ↥flatBand 0 2 0 :=
  isOfType_stereoInv_image (Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm)

/-- The band is a smooth surface off its boundary circles. -/
theorem isSurfaceAt_flatBand {p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : p ∈ flatBand \ annulusLink.toSphere.carrier) :
    IsSurfaceAt flatBand p := by
  obtain ⟨⟨q, hq, rfl⟩, hpc⟩ := hp
  rw [Link.carrier_toSphere] at hpc
  exact (isSurfaceAt_planeAnnulus ⟨hq, fun h => hpc ⟨q, h, rfl⟩⟩).stereoInv_image

/-- The band has the two circles as its edge. -/
theorem isSurfaceWithEdgeAt_flatBand {p : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : p ∈ annulusLink.toSphere.carrier) :
    IsSurfaceWithEdgeAt flatBand annulusLink.toSphere.carrier p := by
  rw [Link.carrier_toSphere] at hp ⊢
  obtain ⟨q, hq, rfl⟩ := hp
  exact (isSurfaceWithEdgeAt_planeAnnulus hq).stereoInv_image

/-- The upper circle of the band runs counterclockwise. -/
theorem annulusLink_toSphere_zero (t : ℝ) :
    (annulusLink.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[4 / 5 * Real.cos t, 4 / 5 * Real.sin t, 0, 3 / 5] := by
  have h : ‖annulusCurve 0 t‖ ^ 2 = 4 := by
    rw [norm_sq_eq_sum_three]
    have := Real.cos_sq_add_sin_sq t
    simp [annulusCurve_zero]
    nlinarith
  show (stereoInv (annulusCurve 0 t) : EuclideanSpace ℝ (Fin 4)) = _
  rw [stereoInv_apply, h, annulusCurve_zero]
  ext j
  fin_cases j <;> simp <;> ring

/-- The lower circle of the band runs clockwise. -/
theorem annulusLink_toSphere_one (t : ℝ) :
    (annulusLink.toSphere 1 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[4 / 5 * Real.cos t, -(4 / 5 * Real.sin t), 0, -(3 / 5)] := by
  have h : ‖annulusCurve 1 t‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_eq_sum_three]
    have := Real.cos_sq_add_sin_sq t
    simp [annulusCurve_one]
    nlinarith
  show (stereoInv (annulusCurve 1 t) : EuclideanSpace ℝ (Fin 4)) = _
  rw [stereoInv_apply, h, annulusCurve_one]
  ext j
  fin_cases j <;> simp <;> ring

/-- The velocity of a horizontal circle of radius `r`, run with the angular speed `e`. -/
theorem hasDerivAt_circleAt (r h e t : ℝ) :
    HasDerivAt
      (fun s => (!₂[r * Real.cos s, e * (r * Real.sin s), 0, h] : EuclideanSpace ℝ (Fin 4)))
      !₂[-(r * Real.sin t), e * (r * Real.cos t), 0, 0] t := by
  have h1 : HasDerivAt (fun s => (r * Real.cos s) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      (e * (r * Real.sin s)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
      h • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
      ((r * -Real.sin t) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
        (e * (r * Real.cos t)) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) t :=
    (((((Real.hasDerivAt_cos t).const_mul r).smul_const _).add
      ((((Real.hasDerivAt_sin t).const_mul r).const_mul e).smul_const _)).add_const _)
  convert h1 using 1
  · funext s
    ext j
    fin_cases j <;> simp
  · ext j
    fin_cases j <;> simp

/-- The velocity of the upper circle. -/
theorem deriv_annulusLink_toSphere_zero (t : ℝ) :
    deriv (fun s => (annulusLink.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t =
      !₂[-(4 / 5 * Real.sin t), 4 / 5 * Real.cos t, 0, 0] := by
  simp_rw [annulusLink_toSphere_zero]
  simpa using (hasDerivAt_circleAt (4 / 5) (3 / 5) 1 t).deriv

/-- The velocity of the lower circle. -/
theorem deriv_annulusLink_toSphere_one (t : ℝ) :
    deriv (fun s => (annulusLink.toSphere 1 s : EuclideanSpace ℝ (Fin 4))) t =
      !₂[-(4 / 5 * Real.sin t), -(4 / 5 * Real.cos t), 0, 0] := by
  simp_rw [annulusLink_toSphere_one]
  simpa using (hasDerivAt_circleAt (4 / 5) (-(3 / 5)) (-1) t).deriv

/-- The velocity of a curve of the 3-sphere is orthogonal to its starting point. -/
theorem inner_velocity_eq_zero {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {w : EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ s, 0 ≤ s → ‖γ s‖ = 1) (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (γ 0) w = 0 := by
  have h2 : HasDerivWithinAt (fun s => inner ℝ (γ s) (γ s)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (1 : ℝ)).congr
      (fun s hs => by rw [real_inner_self_eq_norm_sq, hγ s hs, one_pow])
      (by rw [real_inner_self_eq_norm_sq, hγ 0 le_rfl, one_pow])
  have h := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hw.inner ℝ hw) h2
  linarith [real_inner_comm (γ 0) w]

/-- A curve of the band has velocity in the great 2-sphere, and at the circles it does not point
out of the band. -/
theorem flatBand_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {w : EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ Subtype.val '' flatBand) (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    w 2 = 0 ∧ inner ℝ (γ 0) w = 0 ∧ (γ 0 3 = 3 / 5 → w 3 ≤ 0) ∧ (γ 0 3 = -(3 / 5) → 0 ≤ w 3) := by
  have hmem : ∀ s, 0 ≤ s → ‖γ s‖ = 1 ∧ γ s 2 = 0 ∧ |γ s 3| ≤ 3 / 5 := fun s hs => by
    obtain ⟨x, hx, hxs⟩ := hγ s hs
    rw [← hxs]
    exact ⟨norm_eq_of_mem_sphere x, mem_flatBand_iff.1 hx⟩
  have hc : ∀ i : Fin 4, HasDerivWithinAt (fun s => γ s i) (w i) (Ici 0) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  refine ⟨?_, inner_velocity_eq_zero (fun s hs => (hmem s hs).1) hw, fun h => ?_, fun h => ?_⟩
  · have h2 : HasDerivWithinAt (fun s => γ s 2) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => (hmem s hs).2.1) (hmem 0 le_rfl).2.1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hc 2) h2
  · exact nonpos_of_hasDerivWithinAt_Ici (hc 3) fun s hs =>
      h.symm ▸ (abs_le.1 (hmem s hs).2.2).2
  · have := nonpos_of_hasDerivWithinAt_Ici (g := fun s => -γ s 3) (hc 3).neg fun s hs => by
      simp only [h, neg_neg]
      linarith [(abs_le.1 (hmem s hs).2.2).1]
    linarith

/-- With the normal `e₂` both circles of the band run in the positive direction. -/
theorem det_flatBand {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {w : EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ Subtype.val '' flatBand) (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) w = 0 ∧
      ∀ i t, γ 0 = annulusLink.toSphere i t →
        0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)).ofLp,
          (deriv (fun s => (annulusLink.toSphere i s : EuclideanSpace ℝ (Fin 4))) t).ofLp]).det := by
  obtain ⟨h2, hx, hup, hdown⟩ := flatBand_velocity hγ hw
  refine ⟨by simp [EuclideanSpace.inner_single_left, h2], fun i t h0 => ?_⟩
  have hcs := Real.cos_sq_add_sin_sq t
  rw [PiLp.inner_apply, Fin.sum_univ_four] at hx
  rw [h0] at hup hdown hx ⊢
  fin_cases i
  · simp only [Fin.zero_eta] at *
    rw [deriv_annulusLink_toSphere_zero]
    rw [annulusLink_toSphere_zero] at hup hx ⊢
    simp [h2] at hup hx ⊢
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h2, Fin.succAbove]
    nlinarith [hup]
  · simp only [Fin.mk_one] at *
    rw [deriv_annulusLink_toSphere_one]
    rw [annulusLink_toSphere_one] at hdown hx ⊢
    simp [h2] at hdown hx ⊢
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h2, Fin.succAbove]
    nlinarith [hdown]

/-- The band with its lower circle turned round. -/
def mixedBandLink : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  annulusLink.toSphere.reorient ![false, true]

/-- Turning a circle round does not move the link. -/
theorem carrier_mixedBandLink : mixedBandLink.carrier = annulusLink.toSphere.carrier :=
  Link.carrier_reorient _ _

/-- **The directions matter.**  No continuous field of unit tangent vectors of the sphere is
normal to the band with both circles of `mixedBandLink` running in the positive direction. -/
theorem false_of_normal_flatBand (ν : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hν : Continuous ν)
    (hu : ∀ x ∈ flatBand, ‖ν x‖ = 1 ∧ inner ℝ (ν x) (x : EuclideanSpace ℝ (Fin 4)) = 0)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (w : EuclideanSpace ℝ (Fin 4)),
      (∀ s, 0 ≤ s → γ s ∈ Subtype.val '' flatBand) → HasDerivWithinAt γ w (Ici 0) 0 →
        inner ℝ (ν (γ 0)) w = 0 ∧ ∀ i t, γ 0 = mixedBandLink i t →
          0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (ν (γ 0)).ofLp,
            (deriv (fun s => (mixedBandLink i s : EuclideanSpace ℝ (Fin 4))) t).ofLp]).det) :
    False := by
  set α := Real.arcsin (3 / 5)
  have hsα : Real.sin α = 3 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcα : Real.cos α = 4 / 5 := by
    rw [Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hα0 : 0 < α := Real.arcsin_pos.2 (by norm_num)
  have hα1 : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by norm_num)
  let pt : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun a s =>
    !₂[Real.cos a * Real.cos s, Real.cos a * Real.sin s, 0, Real.sin a]
  have hmem : ∀ a ∈ Icc (-α) α, ∀ s, pt a s ∈ Subtype.val '' flatBand := by
    intro a ha s
    have hn : ‖pt a s‖ = 1 := by
      have h := norm_sq_eq_sum_four (pt a s)
      simp [pt] at h
      have h1 : ‖pt a s‖ ^ 2 = 1 := by
        rw [h]; linear_combination Real.cos a ^ 2 * Real.cos_sq_add_sin_sq s +
          Real.cos_sq_add_sin_sq a
      exact (sq_eq_one_iff.1 h1).resolve_right (by linarith [norm_nonneg (pt a s)])
    refine ⟨⟨pt a s, mem_sphere_zero_iff_norm.2 hn⟩, mem_flatBand_iff.2 ⟨by simp [pt], ?_⟩, rfl⟩
    simp only [pt, Matrix.cons_val]
    rw [abs_le, ← hsα, ← Real.sin_neg]
    constructor
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [ha.2]) ha.1
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.1]) hα1.le ha.2
  let c : ℝ → ℝ := fun a => ν (pt a 0) 2
  -- the meridian starting at `a` towards `b`
  have hmer : ∀ a ∈ Icc (-α) α, ∀ b ∈ Icc (-α) α, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ s, 0 ≤ s → γ s ∈ Subtype.val '' flatBand) ∧ γ 0 = pt a 0 ∧
      HasDerivWithinAt γ ((b - a) • !₂[-Real.sin a, 0, 0, Real.cos a]) (Ici 0) 0 := by
    intro a ha b hb
    refine ⟨fun s => pt (a + (b - a) * (1 - Real.exp (-s))) 0, fun s hs => hmem _ ?_ 0, by simp, ?_⟩
    · have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h0 := Real.exp_pos (-s)
      constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
    · have hin : HasDerivAt (fun s => a + (b - a) * (1 - Real.exp (-s))) (b - a) 0 := by
        simpa using ((((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1).const_mul (b - a)).const_add a
      have hout : HasDerivAt (fun x => Real.cos x • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          Real.sin x • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
          (-Real.sin a • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
            Real.cos a • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
          (a + (b - a) * (1 - Real.exp (-0))) := by
        rw [show a + (b - a) * (1 - Real.exp (-0)) = a by simp]
        exact ((Real.hasDerivAt_cos a).smul_const _).add ((Real.hasDerivAt_sin a).smul_const _)
      have hpt : ∀ x, pt x 0 = Real.cos x • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
          Real.sin x • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := fun x => by
        ext j; fin_cases j <;> simp [pt]
      refine ((hout.scomp (0 : ℝ) hin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => hpt _)).hasDerivWithinAt.congr_deriv ?_
      congr 1
      ext j
      fin_cases j <;> simp
  have hvert : ∀ a ∈ Icc (-α) α, c a ^ 2 = 1 ∧
      ν (pt a 0) = EuclideanSpace.single (2 : Fin 4) (c a) := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := hmem a ha 0
    obtain ⟨h1, h0⟩ := hu x hx
    rw [hxa] at h1 h0
    have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb : ∃ b ∈ Icc (-α) α, b ≠ a := by
      by_cases h : a = α
      · exact ⟨-α, ⟨le_rfl, by linarith⟩, by linarith⟩
      · exact ⟨α, ⟨by linarith, le_rfl⟩, Ne.symm h⟩
    obtain ⟨b, hb, hne⟩ := hb
    obtain ⟨γ, hγ, hγ0, hw⟩ := hmer a ha b hb
    have e1 := (ho γ _ hγ hw).1
    rw [hγ0, inner_smul_right, mul_eq_zero, or_iff_right (sub_ne_zero.2 hne)] at e1
    have hcirc : HasDerivWithinAt (pt a) !₂[0, Real.cos a, 0, 0] (Ici 0) 0 := by
      have h := (hasDerivAt_circleAt (Real.cos a) (Real.sin a) 1 0).hasDerivWithinAt (s := Ici 0)
      simpa [pt] using h
    have e2 := (ho (pt a) _ (fun s _ => hmem a ha s) hcirc).1
    show ν (pt a 0) 2 ^ 2 = 1 ∧ ν (pt a 0) = EuclideanSpace.single (2 : Fin 4) (ν (pt a 0) 2)
    generalize ν (pt a 0) = v at h0 h1 e1 e2 ⊢
    simp [PiLp.inner_apply, Fin.sum_univ_four, pt] at h0 e1 e2
    have n1 : v 1 = 0 := e2.resolve_left hca.ne'
    have hcs := Real.cos_sq_add_sin_sq a
    have n0 : v 0 = 0 := by
      linear_combination Real.cos a * h0 - Real.sin a * e1 - v 0 * hcs
    have n3 : v 3 = 0 := by
      linear_combination Real.sin a * h0 + Real.cos a * e1 - v 3 * hcs
    have hn := norm_sq_eq_sum_four v
    rw [h1, n0, n1, n3] at hn
    refine ⟨by linarith, ?_⟩
    ext j
    fin_cases j <;> simp [n0, n1, n3]
  have hneg : (-α) ∈ Icc (-α) α := ⟨le_rfl, by linarith⟩
  have hpos : α ∈ Icc (-α) α := ⟨by linarith, le_rfl⟩
  have hd0 : ∀ t, deriv (fun s => (mixedBandLink 0 s : EuclideanSpace ℝ (Fin 4))) t =
      !₂[-(4 / 5 * Real.sin t), 4 / 5 * Real.cos t, 0, 0] := deriv_annulusLink_toSphere_zero
  have hd1 : deriv (fun s => (mixedBandLink 1 s : EuclideanSpace ℝ (Fin 4))) 0 =
      !₂[0, 4 / 5, 0, 0] := by
    have e : (fun s => (mixedBandLink 1 s : EuclideanSpace ℝ (Fin 4))) =
        fun s => !₂[4 / 5 * Real.cos s, 1 * (4 / 5 * Real.sin s), 0, -(3 / 5)] := by
      funext s
      show (annulusLink.toSphere 1 (-s) : EuclideanSpace ℝ (Fin 4)) = _
      rw [annulusLink_toSphere_one]
      simp
    rw [e, (hasDerivAt_circleAt _ _ _ _).deriv]
    simp
  have hup : 0 ≤ c α := by
    obtain ⟨γ, hγ, hγ0, hw⟩ := hmer α hpos (-α) hneg
    have h := (ho γ _ hγ hw).2 0 0 (by
      rw [hγ0]
      show _ = (annulusLink.toSphere 0 0 : EuclideanSpace ℝ (Fin 4))
      rw [annulusLink_toSphere_zero]
      simp [pt, hsα, hcα])
    rw [hγ0, (hvert α hpos).2, hd0] at h
    simp [pt, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hsα, hcα] at h
    by_contra hc
    nlinarith [not_le.1 hc]
  have hdown : c (-α) ≤ 0 := by
    obtain ⟨γ, hγ, hγ0, hw⟩ := hmer (-α) hneg α hpos
    have h := (ho γ _ hγ hw).2 1 0 (by
      rw [hγ0]
      show _ = (annulusLink.toSphere 1 (-0) : EuclideanSpace ℝ (Fin 4))
      rw [annulusLink_toSphere_one]
      simp [pt, hsα, hcα])
    rw [hγ0, (hvert (-α) hneg).2, hd1] at h
    simp [pt, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, hsα, hcα] at h
    by_contra hc
    nlinarith [not_le.1 hc]
  have hcont : Continuous c := by
    refine (EuclideanSpace.proj (2 : Fin 4)).continuous.comp (hν.comp ?_)
    show Continuous fun a => (!₂[_, _, _, _] : EuclideanSpace ℝ (Fin 4))
    fun_prop
  obtain ⟨a, ha, hca⟩ := intermediate_value_Icc (by linarith : -α ≤ α) hcont.continuousOn
    ⟨hdown, hup⟩
  have := (hvert a ha).1
  rw [hca] at this
  norm_num at this

namespace OpenBook

/-- A curve of the page at `θ` has velocity orthogonal to the normal `(0, iθ)`, and at the axis
the great circle runs in the positive direction. -/
theorem page_velocity (θ : Circle) {γ : ℝ → EuclideanSpace ℝ (Fin 4)}
    {w : EuclideanSpace ℝ (Fin 4)} (hγ : ∀ s, 0 ≤ s → γ s ∈ Subtype.val '' page θ)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) :
    inner ℝ (pt 0 (Complex.I * θ)) w = 0 ∧
      ∀ i t, γ 0 = Knot.unknot.toSphere i t →
        0 ≤ (Matrix.of ![(γ 0).ofLp, w.ofLp, (pt 0 (Complex.I * θ)).ofLp,
          (deriv (fun s => (Knot.unknot.toSphere i s : EuclideanSpace ℝ (Fin 4))) t).ofLp]).det := by
  have hθ : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe θ
    rw [Complex.normSq_apply] at this
    linarith
  have hr : ∀ s, 0 ≤ s → ∃ r : ℝ, 0 ≤ r ∧ γ s 2 = r * (θ : ℂ).re ∧ γ s 3 = r * (θ : ℂ).im := by
    intro s hs
    obtain ⟨x, ⟨r, hr, hxr⟩, hxs⟩ := hγ s hs
    refine ⟨r, hr, ?_, ?_⟩
    · simpa [hxs] using congrArg Complex.re hxr
    · simpa [hxs] using congrArg Complex.im hxr
  have hc : ∀ i : Fin 4, HasDerivWithinAt (fun s => γ s i) (w i) (Ici 0) 0 := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
      |>.comp_hasDerivWithinAt (0 : ℝ) hw
  have horth : -(θ : ℂ).im * w 2 + (θ : ℂ).re * w 3 = 0 := by
    refine (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _
      (((hc 2).const_mul _).add ((hc 3).const_mul _))
      ((hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr (fun s hs => ?_) ?_)
    · obtain ⟨r, -, h2, h3⟩ := hr s hs
      simp only [Pi.add_apply, h2, h3]; ring
    · obtain ⟨r, -, h2, h3⟩ := hr 0 le_rfl
      simp only [Pi.add_apply, h2, h3]; ring
  refine ⟨by simp [PiLp.inner_apply, Fin.sum_univ_four, pt]; linarith, fun i t h0 => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  have hd : deriv (fun s => (Knot.unknot.toSphere 0 s : EuclideanSpace ℝ (Fin 4))) t =
      !₂[-Real.sin t, Real.cos t, 0, 0] := by
    simp_rw [unknot_toSphere_apply]
    simpa using (hasDerivAt_circleAt 1 0 1 t).deriv
  have hin : 0 ≤ (θ : ℂ).re * w 2 + (θ : ℂ).im * w 3 := by
    have h := nonpos_of_hasDerivWithinAt_Ici
      (g := fun s => -((θ : ℂ).re * γ s 2 + (θ : ℂ).im * γ s 3))
      (((hc 2).const_mul _).add ((hc 3).const_mul _)).neg fun s hs => by
        obtain ⟨r, hr0, h2, h3⟩ := hr s hs
        have e : ∀ q : ℝ, (θ : ℂ).re * (q * (θ : ℂ).re) + (θ : ℂ).im * (q * (θ : ℂ).im) = q :=
          fun q => by linear_combination q * hθ
        simp only [h2, h3, e, h0, unknot_toSphere_apply]
        simp
        exact hr0
    linarith
  have hcs := Real.cos_sq_add_sin_sq t
  rw [hd, h0, unknot_toSphere_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, pt]
  nlinarith

end OpenBook

end Knot

end
