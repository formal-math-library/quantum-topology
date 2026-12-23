/-
The core of a disc of a movie in the four-ball.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscTrack
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cores of discs of movies

A movie without triple points whose crossings are regular and whose first curve is embedded gives
a disc in the four-ball with embedded boundary and only transverse double points.  The heights
above the crossings can be stretched, so that the circle is at any radius above the base.

## Main definitions

* `Knot.AlexanderOne.Chain.DiscMovie.stretchMap`, `Knot.AlexanderOne.Chain.DiscMovie.core`

## Main results

* `Knot.AlexanderOne.Chain.exists_side`
* `Knot.AlexanderOne.Chain.DiscMovie.injOn_core_sphere`
* `Knot.AlexanderOne.Chain.DiscMovie.encard_core_le`
* `Knot.AlexanderOne.Chain.DiscMovie.surjective_core`
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- A continuous function without zeros has one sign. -/
theorem exists_side {φ : ℝ → ℝ} (hφ : Continuous φ) (h0 : ∀ t, φ t ≠ 0) :
    ∃ σ : ℝ, σ * σ = 1 ∧ ∀ t, 0 < σ * φ t := by
  by_cases hpos : 0 < φ 0
  · refine ⟨1, by norm_num, fun t => ?_⟩
    by_contra hneg
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := t) hφ.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨by linarith, hpos.le⟩))
    exact h0 x hx
  · refine ⟨-1, by norm_num, fun t => ?_⟩
    by_contra hneg
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := t) hφ.continuousOn
      (Set.mem_uIcc.2 (Or.inl ⟨not_lt.1 hpos, by linarith⟩))
    exact h0 x hx

namespace DiscMovie

variable (D : DiscMovie)

/-- The heights stretched above the moving ones, so that the base goes to `R`. -/
def stretch (R h : ℝ) : ℝ :=
  h + (R - D.base) * ramp (D.base - D.slope / 16) (D.base - D.slope / 32) h

/-- The disc with stretched heights. -/
def stretchMap (R : ℝ) (q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((D.map q).1, D.stretch R (D.map q).2)

/-- The core in the four-ball. -/
def core (R : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  depthPoint (D.stretchMap R (p, 0))

/-- Stretching is smooth. -/
theorem contDiff_stretch (R : ℝ) : ContDiff ℝ ∞ (D.stretch R) :=
  contDiff_id.add (contDiff_const.mul (contDiff_ramp _ _))

/-- The stretched disc is smooth. -/
theorem contDiff_stretchMap (R : ℝ) : ContDiff ℝ ∞ (D.stretchMap R) :=
  (contDiff_fst.comp D.contDiff_map).prodMk
    ((D.contDiff_stretch R).comp (contDiff_snd.comp D.contDiff_map))

/-- The core is smooth. -/
theorem contDiff_core (R : ℝ) : ContDiff ℝ ∞ (D.core R) :=
  contDiff_depthPoint.comp ((D.contDiff_stretchMap R).comp (contDiff_id.prodMk contDiff_const))

/-- Low heights are not moved. -/
theorem stretch_of_le {h : ℝ} (hh : h ≤ D.base - D.slope / 16) (R : ℝ) : D.stretch R h = h := by
  rw [stretch, ramp_of_le (by linarith [D.slope_pos]) hh]
  ring

/-- High heights are raised by the distance of the base from `R`. -/
theorem stretch_of_ge {h : ℝ} (hh : D.base - D.slope / 32 ≤ h) (R : ℝ) :
    D.stretch R h = h + (R - D.base) := by
  rw [stretch, ramp_of_ge (by linarith [D.slope_pos]) hh, mul_one]

variable {R : ℝ} (hR : D.base ≤ R)
include hR

/-- Heights are not lowered. -/
theorem le_stretch (h : ℝ) : h ≤ D.stretch R h :=
  le_add_of_nonneg_right (mul_nonneg (by linarith) (smoothTransition.nonneg _))

/-- Stretching is increasing. -/
theorem strictMono_stretch : StrictMono (D.stretch R) := fun x y h =>
  add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (monotone_ramp (by linarith [D.slope_pos]) h.le) (by linarith))

/-- The derivative of stretching. -/
theorem one_le_deriv_stretch (h : ℝ) : 1 ≤ deriv (D.stretch R) h := by
  have hd : HasDerivAt (D.stretch R) (1 + (R - D.base) *
      deriv (ramp (D.base - D.slope / 16) (D.base - D.slope / 32)) h) h :=
    (hasDerivAt_id h).add (((contDiff_ramp _ _).differentiable (by simp) h).hasDerivAt.const_mul _)
  rw [hd.deriv]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (monotone_ramp (by linarith [D.slope_pos])).deriv_nonneg)

/-- The differential of the stretched disc is bijective on the core. -/
theorem bijective_fderiv_stretchMap (p : EuclideanSpace ℝ (Fin 2)) :
    Bijective (fderiv ℝ (D.stretchMap R) (p, 0)) := by
  have hm := ((D.contDiff_map.differentiable (by simp)) (p, 0)).hasFDerivAt
  have hd : HasFDerivAt (D.stretchMap R) _ (p, 0) :=
    hm.fst.prodMk (((D.contDiff_stretch R).differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp
      (p, 0) hm.snd)
  rw [hd.fderiv]
  set L := (((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
    (fderiv ℝ D.map (p, 0))).prod (((1 : ℝ →L[ℝ] ℝ).smulRight
      (deriv (D.stretch R) (D.map (p, 0)).2)).comp
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ D.map (p, 0)))))
  have hi : Injective L := (injective_iff_map_eq_zero L).2 fun x hx => by
    have h0 : (1 : ℝ) ≤ deriv (D.stretch R) (D.map (p, 0)).2 := D.one_le_deriv_stretch hR _
    simp [L, Prod.ext_iff] at hx
    refine (injective_iff_map_eq_zero _).1 (D.bijective_fderiv_map p).1 x (Prod.ext hx.1 ?_)
    exact hx.2.resolve_right (by linarith)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × ℝ)) (by simp)).1 hi⟩

/-- The height of the core is positive. -/
theorem stretchMap_zero_snd_pos (p : EuclideanSpace ℝ (Fin 2)) :
    0 < (D.stretchMap R (p, 0)).2 := by
  show 0 < D.stretch R (D.map (p, 0)).2
  rw [D.map_zero_snd]
  exact (D.heightAt_pos _).trans_le (D.le_stretch hR _)

/-- A point of the core is at the radius of its height. -/
theorem norm_core (p : EuclideanSpace ℝ (Fin 2)) :
    ‖D.core R p‖ = D.stretch R (D.heightAt ‖p‖) := by
  rw [core, norm_depthPoint (D.stretchMap_zero_snd_pos hR p).le]
  exact congrArg (D.stretch R) (D.map_zero_snd p)

/-- Points of the core are equal only where those of the disc are. -/
theorem map_eq_of_core_eq {p q : EuclideanSpace ℝ (Fin 2)} (h : D.core R p = D.core R q) :
    D.map (p, 0) = D.map (q, 0) := by
  have hn : D.stretch R (D.heightAt ‖p‖) = D.stretch R (D.heightAt ‖q‖) := by
    rw [← D.norm_core hR, ← D.norm_core hR, h]
  have h2 : (D.map (p, 0)).2 = (D.map (q, 0)).2 := by
    rw [D.map_zero_snd, D.map_zero_snd, (D.strictMono_stretch hR).injective hn]
  refine Prod.ext (stereoInv_injective (Subtype.ext (smul_right_injective _
    (D.stretchMap_zero_snd_pos hR p).ne' ?_))) h2
  simp only [core, depthPoint, stretchMap] at h ⊢
  rwa [← h2] at h

variable (hinj : ∀ s t, D.curve 0 s = D.curve 0 t → (s : Real.Angle) = t)
include hinj

/-- The boundary is embedded. -/
theorem injOn_core_sphere : InjOn (D.core R) (sphere 0 1) := fun p hp q _ he => by
  by_contra hne
  obtain ⟨c, s, t, hc, -, rfl, -, -⟩ := D.exists_crossing hinj hne (D.map_eq_of_core_eq hR he)
  have h : 0 < 1 + D.slope * c := by nlinarith [hc.1, D.slope_pos, D.slope_lt_one]
  rw [mem_sphere_zero_iff_norm, norm_polarPoint h.le] at hp
  nlinarith [hc.2, D.slope_pos]

/-- Without triple points of the movie the core has none. -/
theorem encard_core_le
    (htri : ∀ c s t u : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (s : Real.Angle) ≠ t →
      (s : Real.Angle) ≠ u → (t : Real.Angle) ≠ u → D.movie c s = D.movie c t →
      D.movie c s ≠ D.movie c u)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 4)) :
    (A ∩ D.core R ⁻¹' {x}).encard ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hTs, hT⟩ := Set.exists_subset_encard_eq (k := 3)
    (Order.add_one_le_of_lt (not_le.1 hgt))
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Set.encard_eq_three.1 hT
  obtain ⟨-, hp⟩ := hTs (mem_insert _ _)
  obtain ⟨-, hq⟩ := hTs (mem_insert_of_mem _ (mem_insert _ _))
  obtain ⟨-, hr⟩ := hTs (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
  simp only [mem_preimage, mem_singleton_iff] at hp hq hr
  obtain ⟨c, s, t, hc, hst, rfl, rfl, he⟩ :=
    D.exists_crossing hinj hpq (D.map_eq_of_core_eq hR (hp.trans hq.symm))
  obtain ⟨c', s', u, hc', -, hs', rfl, he'⟩ :=
    D.exists_crossing hinj hpr (D.map_eq_of_core_eq hR (hp.trans hr.symm))
  have hA := D.slope_pos
  have h0 : 0 < 1 + D.slope * c := by nlinarith [hc.1, D.slope_lt_one]
  have h0' : 0 < 1 + D.slope * c' := by nlinarith [hc'.1, D.slope_lt_one]
  have hcc : c = c' := by
    have := congrArg norm hs'
    rw [norm_polarPoint h0.le, norm_polarPoint h0'.le, add_right_inj] at this
    exact mul_left_cancel₀ hA.ne' this
  subst hcc
  have hss : (s : Real.Angle) = s' := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs'
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs'
    simp [polarPoint, h0.ne'] at h1 h2
    exact Real.Angle.cos_sin_inj h1 h2
  have hpol : ∀ {a b : ℝ}, (a : Real.Angle) = b →
      polarPoint (1 + D.slope * c) a = polarPoint (1 + D.slope * c) b := by
    intro a b h
    have hc1 : cos a = cos b := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
    have hs1 : sin a = sin b := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
    ext i
    fin_cases i <;> simp [polarPoint, hc1, hs1]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hss.symm
  have he'' : D.movie c s = D.movie c u := by
    rw [← he', show s' = s + k * (2 * π) by linarith]
    exact ((periodic_branch D.thick 0 c).int_mul k s).symm
  exact htri c s t u hc hst (fun h => hpr (hpol h)) (fun h => hqr (hpol h)) he he''

/-- Regular crossings of the movie give transverse double points of the core. -/
theorem surjective_core
    (hreg : ∀ c s t : ℝ, c ∈ Ioo (-3 / 8 : ℝ) (-1 / 8) → (s : Real.Angle) ≠ t →
      D.movie c s = D.movie c t → crossingDet D.movie D.movie (c, s, t) ≠ 0)
    {p q : EuclideanSpace ℝ (Fin 2)} (hne : p ≠ q) (he : D.core R p = D.core R q) :
    Surjective fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      fderiv ℝ (D.core R) p w.1 - fderiv ℝ (D.core R) q w.2 := by
  obtain ⟨c, s, t, hc, hst, rfl, rfl, hm⟩ := D.exists_crossing hinj hne (D.map_eq_of_core_eq hR he)
  have hsur := D.surjective_sub_fderiv (c := c) (s := s) (t := t) (by linarith [hc.1])
    (hreg c s t hc hst hm)
  set x := polarPoint (1 + D.slope * c) s
  set y := polarPoint (1 + D.slope * c) t
  have hmap : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 2) => D.map (p, 0) :=
    (D.contDiff_map.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  -- the change of heights and the passage to the ball
  set χ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun z => depthPoint (z.1, D.stretch R z.2) with hχ
  have hχd : Differentiable ℝ χ := (contDiff_depthPoint.comp (contDiff_fst.prodMk
    ((D.contDiff_stretch R).comp contDiff_snd))).differentiable (by simp)
  have hx : fderiv ℝ (D.core R) x = (fderiv ℝ χ (D.map (x, 0))).comp
      (fderiv ℝ (fun p => D.map (p, 0)) x) :=
    fderiv_comp (g := χ) (f := fun p => D.map (p, 0)) x (hχd _) (hmap x)
  have hy : fderiv ℝ (D.core R) y = (fderiv ℝ χ (D.map (x, 0))).comp
      (fderiv ℝ (fun p => D.map (p, 0)) y) := by
    rw [D.map_eq_of_core_eq hR he]
    exact fderiv_comp (g := χ) (f := fun p => D.map (p, 0)) y (hχd _) (hmap y)
  have hL : Surjective (fderiv ℝ χ (D.map (x, 0))) := by
    have hd : Surjective (fderiv ℝ depthPoint (D.stretchMap R (x, 0))) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ depthPoint (D.stretchMap R (x, 0)) : EuclideanSpace ℝ (Fin 3) × ℝ →ₗ[ℝ]
          EuclideanSpace ℝ (Fin 4))) (by simp)).1
        (injective_fderiv_depthPoint (D.stretchMap_zero_snd_pos hR x))
    have e1 := fderiv_comp (g := depthPoint) (f := D.stretchMap R) (x, 0)
      ((contDiff_depthPoint.differentiable (by simp)) _)
      (((D.contDiff_stretchMap R).differentiable (by simp)) _)
    have e2 := fderiv_comp (g := χ) (f := D.map) (x, 0) (hχd _)
      ((D.contDiff_map.differentiable (by simp)) _)
    have hs : Surjective (fderiv ℝ (fun q => χ (D.map q)) (x, 0)) := by
      show Surjective (fderiv ℝ (depthPoint ∘ D.stretchMap R) (x, 0))
      rw [e1]
      exact hd.comp (D.bijective_fderiv_stretchMap hR x).2
    intro z
    obtain ⟨w, hw⟩ := hs z
    exact ⟨fderiv ℝ D.map (x, 0) w, by rw [← hw]; exact (congrArg (fun L => L w) e2).symm⟩
  intro v
  obtain ⟨z, rfl⟩ := hL v
  obtain ⟨w, rfl⟩ := hsur z
  exact ⟨w, by simp [hx, hy]⟩

end DiscMovie

end Knot.AlexanderOne.Chain
