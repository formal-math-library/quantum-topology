/-
Vectors of three coordinates with given phases.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.MoveLevel
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutPlane

/-!
# Vectors with given phases

A vector in `ℂ³` on a given line is stretched, so that the squares of its coordinates grow by given
numbers.  This does not change the direction of the diagonal of its symmetric matrix if the numbers
are inverse to the squares.  The phases of a point of the projective plane occur on each level and
at each distance from the core of the solid tori.

## Main definitions

* `FurtherProofs.SkeinTriangle.stretch a q l`: the vector whose coordinates have the squares
  `(l + a j) * share j q`.
* `FurtherProofs.SkeinTriangle.rayPoint`: the point with positive coordinates on a given level, at
  a given distance from the core.

## Main results

* `FurtherProofs.SkeinTriangle.coneMap_stretch`: the symmetric matrix.
* `FurtherProofs.SkeinTriangle.exists_monomial_mem`: the phases occur on each level.
-/

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (pairing)
open FurtherProofs.InstantonKnot.Circuit
open scoped Manifold ContDiff ComplexConjugate
open Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {a : Fin 3 → ℝ} {p p' q : ProjectivePlane} {l b : ℝ}

/-! ### The diagonal -/

theorem coneMap_one_fst (q : ProjectivePlane) :
    (coneMap (1, q)).1 = ∑ k, (share k q : ℂ) * root k := one_smul ℝ _

theorem coneMap_fst (x : ℝ × ProjectivePlane) : (coneMap x).1 = x.1 * (coneMap (1, x.2)).1 := by
  rw [coneMap_one_fst]
  rfl

/-- The diagonal determines the parts of the coordinates. -/
theorem share_eq_re_coneMap (j : Fin 3) (q : ProjectivePlane) :
    share j q = (2 * ((coneMap (1, q)).1 * conj (root j : ℂ)).re + 1) / 3 := by
  rw [coneMap_one_fst, re_sum_mul_conj_root fun k => share k q, sum_share]
  ring

/-! ### Stretched vectors -/

/-- The matrix of a vector whose coordinates are multiplied by positive numbers. -/
theorem coneMap_monomial (r : Fin 3 → ℝ) (q : ProjectivePlane) :
    coneMap (∑ j, Real.exp (r j) ^ 2 * share j q, monomial (Equiv.refl _) r q) =
      (∑ j, ((Real.exp (r j) ^ 2 * share j q : ℝ) : ℂ) * root j, WithLp.toLp 2 fun k =>
        Real.exp (r (k + 1)) * Real.exp (r (k + 2)) * (pairing q (k + 1, k + 2)).re) := by
  have hN := (sum_exp_mul_share_pos (Equiv.refl _) r q).ne'
  simp only [Equiv.refl_apply] at hN
  refine Prod.ext ?_ (PiLp.ext fun k => ?_)
  · simp only [coneMap, share_monomial, Equiv.refl_apply, Prod.smul_fst, Complex.real_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hN]
  · simp only [coneMap, pairing_monomial, Equiv.refl_apply, Prod.smul_snd, PiLp.smul_apply,
      smul_eq_mul, Complex.div_ofReal_re, Complex.re_ofReal_mul]
    exact mul_div_cancel₀ _ hN

/-- A vector of length one on the line `q`, after the squares of its coordinates are multiplied by
the numbers `l + a j`. -/
def stretch (a : Fin 3 → ℝ) (q : ProjectivePlane) (l : ℝ) : ℝ × ProjectivePlane :=
  (∑ j, (l + a j) * share j q, monomial (Equiv.refl _) (fun j => Real.log √(l + a j)) q)

/-- The place over which this vector lies. -/
def stretchPlace (a : Fin 3 → ℝ) (q : ProjectivePlane) (l : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k =>
    (√3)⁻¹ * (√(l + a (k + 1)) * √(l + a (k + 2)) * (pairing q (k + 1, k + 2)).re)

/-- **The matrix of a stretched vector**, if each square grows by the same number. -/
theorem coneMap_stretch (ha : ∀ j, 0 < l + a j) (hb : ∀ j, a j * share j q = b) :
    coneMap (stretch a q l) = (l * (coneMap (1, q)).1, √3 • stretchPlace a q l) := by
  have h1 (j : Fin 3) : Real.exp (Real.log √(l + a j)) = √(l + a j) :=
    Real.exp_log (Real.sqrt_pos.2 (ha j))
  have h2 := coneMap_monomial (fun j => Real.log √(l + a j)) q
  simp only [h1, Real.sq_sqrt (ha _).le] at h2
  refine h2.trans (Prod.ext ?_ (PiLp.ext fun k => ?_))
  · simp only [coneMap_one_fst, add_mul, hb, Complex.ofReal_add, Complex.ofReal_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc, sum_root, mul_zero, add_zero]
  · exact (mul_inv_cancel_left₀ (by positivity) _).symm

theorem stretch_fst (hb : ∀ j, a j * share j q = b) : (stretch a q l).1 = l + 3 * b := by
  simp only [stretch, add_mul, hb, Finset.sum_add_distrib, ← Finset.mul_sum, sum_share]
  simp

/-- The place moves outwards. -/
theorem norm_stretchPlace_le {l' : ℝ} (h : l ≤ l') :
    ‖stretchPlace a q l‖ ≤ ‖stretchPlace a q l'‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [stretchPlace, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr

theorem continuous_stretchPlace : Continuous (stretchPlace a q) := by
  unfold stretchPlace
  fun_prop

/-! ### The phases -/

theorem norm_tube_eq_of_share_eq (h : ∀ j, share j p = share j p') :
    angle p = angle p' ∧ ‖(tube 0 p).2‖ = ‖(tube 0 p').2‖ := by
  rw [norm_tube, norm_tube, angle, angle]
  simp only [imbalance, h, true_and]

/-- A point is off the core if no coordinate vanishes. -/
theorem tube_ne_zero_iff (hp : imbalance p ≠ 0) (e : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) :
    (tube 0 p).2 ≠ 0 ↔ ∀ j, share j (monomial e r p) ≠ 0 := by
  simp only [Ne, share_monomial_eq_zero_iff]
  refine ⟨fun h j => share_ne_zero_of_tube_ne_zero h _, fun h => norm_ne_zero_iff.1 ?_⟩
  have h1 (j : Fin 3) : 0 < share j p := (share_nonneg j p).lt_of_ne' (by simpa using h (e.symm j))
  rw [norm_tube]
  exact (div_pos (Real.sqrt_pos.2 (mul_pos (mul_pos (h1 0) (h1 1)) (h1 2)))
    (norm_pos_iff.2 hp)).ne'

/-- Points with the same coordinates in the solid tori have the same phases. -/
theorem exists_eq_monomial_of_tube_eq (hp : imbalance p ≠ 0) (hp' : imbalance p' ≠ 0)
    (h : tube 0 p = tube 0 p') (hw : (tube 0 p).2 ≠ 0) :
    ∃ r, p' = monomial (Equiv.refl _) r p := by
  have h1 := share_ne_zero_of_tube_ne_zero hw
  have h2 := share_ne_zero_of_tube_ne_zero (h ▸ hw)
  rw [← back_angle (k := 0) hp (h1 1) (h1 2), ← back_angle (k := 0) hp' (h2 1) (h2 2), ← h]
  exact exists_back_eq_monomial (Or.inl hw) (Or.inl hw)

/-- The parts of the coordinates may be changed, with the same phases. -/
theorem exists_share_monomial_eq (e : Equiv.Perm (Fin 3)) (hp : ∀ j, share j p ≠ 0)
    (hq : ∀ j, share j q ≠ 0) : ∃ r, ∀ j, share j (monomial e r q) = share j p := by
  have h (j : Fin 3) : Real.exp (Real.log (share j p / share (e j) q) / 2) ^ 2 * share (e j) q =
      share j p := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Real.exp_log (div_pos ((share_nonneg _ _).lt_of_ne' (hp j))
        ((share_nonneg _ _).lt_of_ne' (hq _))), div_mul_cancel₀ _ (hq _)]
  exact ⟨fun j => Real.log (share j p / share (e j) q) / 2, fun j => by
    simp only [share_monomial, h, sum_share, div_one]⟩

/-- The point with positive coordinates on the level `x.1`, at the distance `exp x.2` from the
core. -/
def rayPoint (x : Circle × ℝ) : ProjectivePlane := (chart 0).symm (x.1, (1, (Real.exp x.2 : ℂ)))

private theorem ray_mem_target (x : Circle × ℝ) :
    (x.1, ((1 : Circle), (Real.exp x.2 : ℂ))) ∈ (chart 0).target := by
  rw [chart_target]
  exact Or.inl (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem rayPoint_spec {x : Circle × ℝ} (hx : x.1 ≠ -1) : rayPoint x ∈ cutPlane ∧
    angle (rayPoint x) = x.1 ∧ ‖(tube 0 (rayPoint x)).2‖ = Real.exp x.2 := by
  have h1 := (chart 0).map_target (ray_mem_target x)
  have h2 := (chart_apply 0 _).symm.trans ((chart 0).right_inv (ray_mem_target x))
  rw [chart_source] at h1
  have h3 : angle (rayPoint x) = x.1 := congrArg Prod.fst h2
  refine ⟨⟨h1.2.2, h3.trans_ne hx⟩, h3, ?_⟩
  rw [show (tube 0 (rayPoint x)).2 = Real.exp x.2 from congrArg (fun x => x.2.2) h2,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem contMDiff_rayPoint : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ rayPoint := fun x => by
  have h : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
      fun x : Circle × ℝ => (x.1, ((1 : Circle), (Real.exp x.2 : ℂ))) :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff.comp contMDiff_snd))
  exact ((chart 0).symm.contMDiffOn_toFun.contMDiffAt
    ((chart 0).open_target.mem_nhds (ray_mem_target x))).comp x h.contMDiffAt

/-- **The phases occur on each level**, at each distance from the core. -/
theorem exists_monomial_mem (e : Equiv.Perm (Fin 3)) (hq : ∀ j, share j q ≠ 0) {z : Circle}
    (hz : z ≠ -1) {w : ℝ} (hw : 0 < w) : ∃ r, monomial e r q ∈ cutPlane ∧
      angle (monomial e r q) = z ∧ ‖(tube 0 (monomial e r q)).2‖ = w := by
  obtain ⟨h1, h2, h3⟩ := rayPoint_spec (x := (z, Real.log w)) hz
  rw [Real.exp_log hw] at h3
  obtain ⟨r, hr⟩ := exists_share_monomial_eq e
    (share_ne_zero_of_tube_ne_zero (norm_pos_iff.1 (hw.trans_eq h3.symm))) hq
  obtain ⟨h4, h5⟩ := norm_tube_eq_of_share_eq hr
  have h6 : imbalance (monomial e r q) = imbalance (rayPoint (z, Real.log w)) := by
    simp only [imbalance, hr]
  exact ⟨r, ⟨h6.trans_ne h1.1, (h4.trans h2).trans_ne hz⟩, h4.trans h2, h5.trans h3⟩

end FurtherProofs.SkeinTriangle
