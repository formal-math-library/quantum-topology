/-
A monotone strand family turns monotonically around the axis.
-/
import Canon.Diagram.AnnularPresents
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.TangleClosure.StrandFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Closed monotone strands turn around the axis

If the strands of one member of a strand family rise everywhere, then a link running along them
turns monotonically about the axis, in either direction, and the half-plane at angle `0` meets it
once for each strand.

## Main results

* `Knot.StrandFamily.planeDet_ne_zero_of_monotone`: the turning.
* `Knot.StrandFamily.encard_meetings_of_monotone`: the count.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Diagram

namespace StrandFamily

variable {n : ℕ} (E : StrandFamily n)

/-- The vertical projection of an image is a turning point of the plane. -/
theorem vertProj_closureMap (p : ℂ × ℝ) :
    vertProj (closureMap p) = !₂[(3 / 2 + p.1.re / 2) * Real.cos (2 * Real.pi * p.2),
      (3 / 2 + p.1.re / 2) * Real.sin (2 * Real.pi * p.2)] := by
  ext i
  fin_cases i <;> simp [vertProj, closureMap]

variable {u : ℝ} {r : Fin n} {S : ℝ → ℝ} {t : ℝ}

/-- **A curve along a rising strand turns monotonically about the axis.** -/
theorem planeDet_ne_zero_of_monotone (hS : DifferentiableAt ℝ S t) (hS' : deriv S t ≠ 0)
    (hpos : 0 < (deriv (E.curve u r) (S t)).2) :
    planeDet (vertProj (E.point u r (S t)))
      (deriv (fun x => vertProj (E.point u r (S x))) t) ≠ 0 := by
  have he : HasDerivAt (fun x => E.curve u r (S x)) (deriv S t • deriv (E.curve u r) (S t)) t :=
    ((E.contDiff_curve u r).differentiable (by simp) (S t)).hasDerivAt.scomp t hS.hasDerivAt
  set v := deriv S t • deriv (E.curve u r) (S t) with hv
  set R : ℝ → ℝ := fun x => 3 / 2 + (E.curve u r (S x)).1.re / 2 with hR
  set A : ℝ → ℝ := fun x => 2 * Real.pi * (E.curve u r (S x)).2 with hA
  have hz : HasDerivAt (fun x => (E.curve u r (S x)).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t he
  have hh : HasDerivAt (fun x => (E.curve u r (S x)).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t he
  have hR' : HasDerivAt R (v.1.re / 2) t :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz).div_const 2).const_add _
  have hA' : HasDerivAt A (2 * Real.pi * v.2) t := hh.const_mul _
  have hfun : (fun x => vertProj (E.point u r (S x))) =
      fun x => !₂[R x * Real.cos (A x), R x * Real.sin (A x)] := by
    funext x
    exact vertProj_closureMap _
  have hd : HasDerivAt (fun x => (!₂[R x * Real.cos (A x), R x * Real.sin (A x)] :
      EuclideanSpace ℝ (Fin 2)))
      !₂[v.1.re / 2 * Real.cos (A t) + R t * (-Real.sin (A t) * (2 * Real.pi * v.2)),
        v.1.re / 2 * Real.sin (A t) + R t * (Real.cos (A t) * (2 * Real.pi * v.2))] t := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (f := fun x => ![R x * Real.cos (A x), R x * Real.sin (A x)])
      (f' := ![v.1.re / 2 * Real.cos (A t) + R t * (-Real.sin (A t) * (2 * Real.pi * v.2)),
        v.1.re / 2 * Real.sin (A t) + R t * (Real.cos (A t) * (2 * Real.pi * v.2))]) ?_)
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hR'.mul hA'.cos
    · exact hR'.mul hA'.sin
  rw [hfun, hd.deriv, show vertProj (E.point u r (S t)) =
    !₂[R t * Real.cos (A t), R t * Real.sin (A t)] from congrFun hfun t]
  simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hRpos : 0 < R t := closureRadius_pos (E.mem_disc _ _ _)
  have hv2 : v.2 ≠ 0 := by
    rw [hv, Prod.smul_snd]
    exact smul_ne_zero hS' hpos.ne'
  have hkey : R t ^ 2 * (2 * Real.pi * v.2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hRpos.ne') (mul_ne_zero (by positivity) hv2)
  intro h0
  apply hkey
  linear_combination h0 - R t ^ 2 * (2 * Real.pi * v.2) * Real.cos_sq_add_sin_sq (A t)

/-- On a rising member the height over one period is `0` only at the parameter `0`. -/
theorem height_pos_of_monotone (hpos : ∀ i s, 0 < (deriv (E.curve u i) s).2) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < (E.curve u i s).2 := by
  have hd : ∀ x, HasDerivAt (fun x => (E.curve u i x).2) (deriv (E.curve u i) x).2 x := fun x =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt x
      ((E.contDiff_curve u i).differentiable (by simp) x).hasDerivAt
  have hmono : StrictMono fun x => (E.curve u i x).2 :=
    strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact hpos i x
  exact (E.height_mem u i 0 (left_mem_Ico.2 zero_lt_one)).1.trans_lt (hmono hs.1)

/-- The parameter `0` is at height `0`. -/
theorem height_zero (i : Fin n) :
    (E.curve u i 0).2 = 0 := by
  have hd : ∀ (j : Fin n) x, HasDerivAt (fun x => (E.curve u j x).2)
      (deriv (E.curve u j) x).2 x := fun j x =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt x
      ((E.contDiff_curve u j).differentiable (by simp) x).hasDerivAt
  refine le_antisymm ?_ (E.height_mem u i 0 (left_mem_Ico.2 zero_lt_one)).1
  obtain ⟨j, rfl⟩ := E.next.surjective i
  have h1 : (E.curve u j 1).2 = (E.curve u (E.next j) 0).2 + 1 := by
    simpa using congrArg Prod.snd (E.curve_add_one u j 0)
  have hle : (E.curve u j 1).2 ≤ 1 := by
    refine le_of_tendsto ((hd j 1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))) ?_
    filter_upwards [Ico_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
    exact (E.height_mem u j x hx).2.le
  linarith

/-- **The half-plane at angle `0` meets a rising member once on each strand.** -/
theorem encard_meetings_of_monotone (hpos : ∀ i s, 0 < (deriv (E.curve u i) s).2) :
    {q | q ∈ closureMap '' E.carrier u ∧
      ∃ a > 0, vertProj q = AnnularPD.rayPoint 0 a}.encard = n := by
  have hset : {q | q ∈ closureMap '' E.carrier u ∧
      ∃ a > 0, vertProj q = AnnularPD.rayPoint 0 a} = range fun i => E.point u i 0 := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, a, ha, hq⟩
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
      refine ⟨i, ?_⟩
      have hR := closureRadius_pos (E.mem_disc u i s)
      rw [vertProj_closureMap] at hq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hq
      simp only [AnnularPD.rayPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero,
        Real.sin_zero, mul_one, mul_zero] at h0 h1
      have hsin : Real.sin (2 * Real.pi * (E.curve u i s).2) = 0 :=
        (mul_eq_zero.1 h1).resolve_left hR.ne'
      have hcos : 0 < Real.cos (2 * Real.pi * (E.curve u i s).2) :=
        pos_of_mul_pos_right (h0 ▸ ha) hR.le
      have hh := E.height_mem u i s hs
      have hc1 : Real.cos (2 * Real.pi * (E.curve u i s).2) = 1 := by
        nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * (E.curve u i s).2),
          Real.cos_le_one (2 * Real.pi * (E.curve u i s).2)]
      have hz : 2 * Real.pi * (E.curve u i s).2 = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith [Real.pi_pos, hh.1])
          (by nlinarith [Real.pi_pos, hh.2])).1 hc1
      rcases hs.1.eq_or_lt with rfl | h
      · rfl
      · have := E.height_pos_of_monotone hpos i ⟨h, hs.2⟩
        nlinarith [Real.pi_pos]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨_, mem_iUnion.2 ⟨i, 0, left_mem_Ico.2 zero_lt_one, rfl⟩, rfl⟩, _,
        closureRadius_pos (E.mem_disc u i 0), ?_⟩
      show vertProj (closureMap (E.curve u i 0)) = _
      rw [vertProj_closureMap, E.height_zero i, mul_zero]
      rfl
  have hinj : Function.Injective fun i => E.point u i 0 := fun i j h => E.eq_of_point_eq h
  rw [hset, ← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]

end StrandFamily

end Knot
