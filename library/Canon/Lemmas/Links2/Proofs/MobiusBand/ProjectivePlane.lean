/-
The projective plane without a point and the official open Möbius band.
-/
import Canon.Lemmas.Links2.Proofs.MobiusBand.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ProjectiveBand
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The projective plane without a point is the open Möbius band

`Canon.Witnesses.ProjectiveBand.Moebius` is the projective plane without a point, the official
`Published2.OpenMobiusBand` is the strip `[0, 1] × ℝ` with its edges glued by a half turn.  They are
homeomorphic, and the core of the band goes to the projective line.

## Main results

* `Published2.Links.MobiusBand.projectiveHomeomorph`: the homeomorphism.
* `Published2.Links.MobiusBand.image_core`: it carries the core onto the projective line.
-/

noncomputable section

open Set Topology
open Canon (RealProjectivePlane)
open Canon.MobiusBand (wrap deck)
open Canon.Witnesses.ProjectiveBand (Moebius band bandCore bandProj projectiveLine)
open Published2 (OpenMobiusBand)
open scoped Real

namespace Published2.Links.MobiusBand

/-- The line, pressed together to the interval of heights between the poles of the sphere. -/
def height : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
  Homeomorph.unitBall.trans (Homeomorph.setCongr (by simp [Real.ball_eq_Ioo]))

/-- The height of a point of the line. -/
theorem height_apply (t : ℝ) : (height t : ℝ) = (√(1 + ‖t‖ ^ 2))⁻¹ * t := rfl

/-- Opposite points of the line have opposite heights. -/
theorem height_neg (t : ℝ) : (height (-t) : ℝ) = -height t := by
  simp [height_apply]

/-- The point of the line of height zero is zero. -/
theorem height_eq_zero {t : ℝ} : (height t : ℝ) = 0 ↔ t = 0 := by
  have h : (√(1 + ‖t‖ ^ 2))⁻¹ ≠ 0 := by positivity
  rw [height_apply, mul_eq_zero, or_iff_right h]

/-- The plane over the projective plane without a point: half a turn around the axis of the sphere
for each unit of the first coordinate. -/
def planeMap (v : EuclideanSpace ℝ (Fin 2)) : Moebius :=
  bandCore (π * v 0, height (v 1))

/-- The map of the plane is continuous. -/
theorem continuous_planeMap : Continuous planeMap :=
  (Canon.Witnesses.ProjectiveBand.continuous_bandProj.subtype_mk _).comp (by fun_prop)

/-- The map of the plane is open. -/
theorem isOpenMap_planeMap : IsOpenMap planeMap := fun U hU => by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × Ioo (-1 : ℝ) 1 :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans
      (Homeomorph.finTwoArrow)).trans ((Homeomorph.mulLeft₀ π Real.pi_ne_zero).prodCongr height)
  have h : planeMap '' U = Subtype.val ⁻¹' (bandProj '' (e '' U)) := by
    rw [image_image]
    ext p
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, congrArg Subtype.val h⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, Subtype.ext h⟩⟩
  rw [h]
  exact (Canon.Witnesses.ProjectiveBand.isOpenMap_bandProj _ (e.isOpenMap U hU)).preimage
    continuous_subtype_val

/-- A deck transformation of the plane over the band does not change the point of the projective
plane. -/
theorem planeMap_deck (v : EuclideanSpace ℝ (Fin 2)) : planeMap (deck 1 v) = planeMap v := by
  refine Subtype.ext ?_
  have h := Canon.Witnesses.ProjectiveBand.bandProj_twist (π * v 0) (height (v 1))
    (height (-v 1)) (height_neg _)
  rw [← mul_add_one] at h
  simpa [planeMap, bandCore, deck] using h

/-- The same for every deck transformation. -/
theorem planeMap_deck_int (k : ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeMap (deck k v) = planeMap v := by
  have hadd : ∀ (k : ℤ) v, deck (k + 1) v = deck 1 (deck k v) := fun k v => by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [deck, add_assoc]
    · simp [deck, zpow_add_one₀]
  induction k using Int.induction_on with
  | zero =>
    congr 1
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [deck]
  | succ n ih => rw [hadd, planeMap_deck, ih]
  | pred n ih => rw [← ih, ← planeMap_deck (deck (-n - 1) v), ← hadd, sub_add_cancel]

/-- The strip with its edges glued by a half turn, mapped to the projective plane. -/
def toProjective : OpenMobiusBand → Moebius :=
  Quot.lift (fun p => planeMap !₂[(p.1 : ℝ), p.2]) fun p q ⟨h, hq⟩ => by
    obtain ⟨s, t⟩ := p
    obtain rfl : s = 0 := h
    rw [hq, ← planeMap_deck]
    congr 1
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [deck]

/-- The map of the band is that of the plane. -/
theorem toProjective_wrap (v : EuclideanSpace ℝ (Fin 2)) :
    toProjective (bandHomeomorph.symm (wrap v)) = planeMap v := by
  rw [← planeMap_deck_int (-⌊v 0⌋) v, ← Canon.MobiusBand.wrap_deck_zpow (-⌊v 0⌋) v]
  set w := deck (-⌊v 0⌋) v with hw
  have h0 : w 0 = Int.fract (v 0) := by simp [hw, deck, Int.fract, sub_eq_add_neg]
  have h : w = !₂[w 0, w 1] := PiLp.ext fun i => by fin_cases i <;> rfl
  have h1 := bandHomeomorph_mk ⟨w 0, h0 ▸ Int.fract_nonneg _, h0 ▸ (Int.fract_lt_one _).le⟩ (w 1)
  rw [← h] at h1
  rw [← h1, Homeomorph.symm_apply_apply]
  exact congrArg planeMap h.symm

/-- Points of the plane over the same point of the projective plane differ by a deck
transformation. -/
theorem exists_deck_of_planeMap_eq {v w : EuclideanSpace ℝ (Fin 2)}
    (h : planeMap v = planeMap w) : ∃ k : ℤ, v = deck k w := by
  rcases RealProjectivePlane.mk_eq_mk_iff.1 (congrArg Subtype.val h) with h | h
  · have h' := Canon.Witnesses.ProjectiveBand.isOpenEmbedding_band.injective h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h')
    refine ⟨2 * m, PiLp.ext fun i => ?_⟩
    fin_cases i
    · have : π * (v 0 - w 0 - 2 * m) = 0 := by linear_combination hm
      have := (mul_eq_zero.1 this).resolve_left Real.pi_ne_zero
      simp [deck]
      linarith
    · simpa [deck, zpow_mul] using height.injective (congrArg Prod.snd h')
  · have hneg : -band (Circle.exp (π * w 0), height (w 1)) =
        band (Circle.exp (π * (w 0 + 1)), height (-w 1)) := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [band, mul_add_one, Circle.exp_add, height_neg]
    have h' := Canon.Witnesses.ProjectiveBand.isOpenEmbedding_band.injective (h.trans hneg)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h')
    refine ⟨2 * m + 1, PiLp.ext fun i => ?_⟩
    fin_cases i
    · have : π * (v 0 - w 0 - 2 * m - 1) = 0 := by linear_combination hm
      have := (mul_eq_zero.1 this).resolve_left Real.pi_ne_zero
      simp [deck]
      linarith
    · simpa [deck, zpow_mul, zpow_add_one₀] using height.injective (congrArg Prod.snd h')

/-- The plane covers the projective plane without a point. -/
theorem surjective_planeMap : Function.Surjective planeMap := by
  rintro ⟨p, hp⟩
  obtain ⟨x, rfl⟩ := RealProjectivePlane.surjective_mk p
  have hn := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  set a := (x : EuclideanSpace ℝ (Fin 3)) 0
  set b := (x : EuclideanSpace ℝ (Fin 3)) 1
  set c := (x : EuclideanSpace ℝ (Fin 3)) 2
  have hab : 0 < a ^ 2 + b ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h => hp ?_
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have hc : c = 1 ∨ c = -1 := sq_eq_one_iff.1 (by nlinarith)
    refine RealProjectivePlane.mk_eq_mk_iff.2 (hc.imp (fun hc => ?_) fun hc => ?_) <;>
      refine Subtype.ext (PiLp.ext fun i => ?_) <;> fin_cases i <;>
      simp [Canon.Witnesses.ProjectiveBand.pole, a, b, c, ha, hb, hc]
  have hc : c ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one c).1 (by linarith))
  have hr : √(1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hr2 : √(1 - c ^ 2) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    linarith
  let z : Circle := ⟨⟨a / √(1 - c ^ 2), b / √(1 - c ^ 2)⟩, by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp only [div_pow, hr2]
    field_simp⟩
  refine ⟨!₂[Complex.arg z / π, height.symm ⟨c, hc⟩],
    Subtype.ext (congrArg RealProjectivePlane.mk (Subtype.ext (PiLp.ext fun i => ?_)))⟩
  have hz : Circle.exp (π * (Complex.arg z / π)) = z := by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  fin_cases i
  · simpa [band, hz] using mul_div_cancel₀ a hr
  · simpa [band, hz] using mul_div_cancel₀ b hr
  · simp [band, c]

/-- The map of the band to the projective plane without a point is a homeomorphism. -/
theorem isHomeomorph_toProjective : IsHomeomorph toProjective := by
  have hw : Function.Surjective fun v => bandHomeomorph.symm (wrap v) :=
    bandHomeomorph.symm.surjective.comp Canon.MobiusBand.surjective_wrap
  have hc : Continuous fun v => bandHomeomorph.symm (wrap v) :=
    bandHomeomorph.symm.continuous.comp Canon.MobiusBand.continuous_wrap
  refine ⟨?_, fun U hU => ?_, fun x y hxy => ?_, fun p => ?_⟩
  · refine continuous_quot_lift _ (continuous_planeMap.comp ((PiLp.continuous_toLp 2 _).comp ?_))
    exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  · have : toProjective '' U = planeMap '' ((fun v => bandHomeomorph.symm (wrap v)) ⁻¹' U) := by
      rw [← image_preimage_eq U hw, image_image, image_preimage_eq U hw]
      exact image_congr fun v _ => toProjective_wrap v
    rw [this]
    exact isOpenMap_planeMap _ (hU.preimage hc)
  · obtain ⟨v, rfl⟩ := hw x
    obtain ⟨w, rfl⟩ := hw y
    simp only [toProjective_wrap] at hxy
    obtain ⟨k, rfl⟩ := exists_deck_of_planeMap_eq hxy
    simp only [Canon.MobiusBand.wrap_deck_zpow]
  · obtain ⟨v, rfl⟩ := surjective_planeMap p
    exact ⟨_, toProjective_wrap v⟩

/-- The open Möbius band is homeomorphic to the projective plane without a point. -/
def projectiveHomeomorph : OpenMobiusBand ≃ₜ Moebius :=
  isHomeomorph_toProjective.homeomorph toProjective

/-- The core of the band is the middle line of the strip. -/
theorem range_core :
    range OpenMobiusBand.core = range fun s : unitInterval => OpenMobiusBand.mk (s, 0) := by
  have key : ∀ s : unitInterval, (s : ℝ) < 1 →
      OpenMobiusBand.core (Circle.exp (2 * π * s)) = OpenMobiusBand.mk (s, 0) := fun s hs => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * s)))
    refine congrArg (fun s => OpenMobiusBand.mk (s, 0)) (Subtype.ext ?_)
    change Int.fract (Complex.arg (Circle.exp (2 * π * s)) / (2 * π)) = s
    rw [hm, show (2 * π * s + m * (2 * π)) / (2 * π) = s + m by field_simp, Int.fract_add_intCast,
      Int.fract_eq_self.2 ⟨s.2.1, hs⟩]
  refine subset_antisymm (range_subset_iff.2 fun z => ⟨_, rfl⟩) (range_subset_iff.2 fun s => ?_)
  rcases s.2.2.lt_or_eq with hs | hs
  · exact ⟨_, key s hs⟩
  · refine ⟨_, (key 0 zero_lt_one).trans ?_⟩
    exact Quot.sound ⟨rfl, Prod.ext (Subtype.ext hs) neg_zero.symm⟩

/-- The homeomorphism carries the core of the band onto the projective line. -/
theorem image_core :
    projectiveHomeomorph '' range OpenMobiusBand.core = {p | p.1 ∈ projectiveLine} := by
  have key : ∀ (s : unitInterval) (t : ℝ),
      (projectiveHomeomorph (OpenMobiusBand.mk (s, t))).1 ∈ projectiveLine ↔ t = 0 := fun s t =>
    Canon.Witnesses.ProjectiveBand.bandProj_mem_projectiveLine_iff.trans height_eq_zero
  rw [range_core, ← range_comp]
  refine subset_antisymm (range_subset_iff.2 fun s => (key s 0).2 rfl) fun p hp => ?_
  obtain ⟨⟨s, t⟩, rfl⟩ := projectiveHomeomorph.surjective p
  obtain rfl := (key s t).1 hp
  exact ⟨s, rfl⟩

end Published2.Links.MobiusBand
