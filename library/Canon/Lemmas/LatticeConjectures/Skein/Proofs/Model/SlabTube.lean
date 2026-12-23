/-
The collars of a drawn thickened ribbon graph in the coordinates of slabs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarMeet
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.TopSystem
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Slab tubes

The collar of a plaquette in the coordinates of its slab: the angle round the axis gives the time,
the distance `ρ` from the axis the height `3 / 4 - ρ / 8`, and two thirds of the vertical
coordinate the offset across. So the loop at distance `2` runs at the height `1 / 2`, and the
distance `1` is exactly on the frontier of `collarBody`.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.slabTube`: the tube of a plaquette.

## Main results

* `LatticeConjectures.Skein.ThickGraph.slabTube_polar`: the tube in polar coordinates.
* `LatticeConjectures.Skein.ThickGraph.isPositiveMap_slabTube`: it is a positive map.
* `LatticeConjectures.Skein.ThickGraph.slabTube_eq_iff`: tubes do not meet.
* `LatticeConjectures.Skein.ThickGraph.slabTube_mem_collarBody_iff`,
  `LatticeConjectures.Skein.ThickGraph.slabTube_notMem_core`: where tubes meet the bodies.
-/

open CombinatorialMapB Set Function RibbonGraphB Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The point of the plane below a point of space. -/
def planarPoint (q : ℝ × ℝ × ℝ) : ℂ :=
  ⟨q.1, q.2.1⟩

/-- The size of the point of the plane is the distance from the axis. -/
theorem norm_planarPoint (q : ℝ × ℝ × ℝ) : ‖planarPoint q‖ = planarNorm q := by
  rw [Complex.norm_def, planarNorm, Complex.normSq_mk, planarPoint, sq, sq]

/-- The angle of a point of the plane seen from another one in the same half plane. -/
theorem coe_arg_eq_add_arctan {a b x y : ℝ} (h : 0 < a * x + b * y) :
    (Complex.arg ⟨x, y⟩ : Real.Angle) =
      ↑(Complex.arg ⟨a, b⟩ + arctan ((a * y - b * x) / (a * x + b * y))) := by
  set z : ℂ := ⟨x, y⟩
  set c : ℂ := ⟨a, b⟩
  set w : ℂ := z * (starRingEnd ℂ) c
  have hre : w.re = a * x + b * y := by simp [w, z, c]; ring
  have him : w.im = a * y - b * x := by simp [w, z, c]; ring
  have hz : z ≠ 0 := fun e => by
    obtain ⟨hx, hy⟩ := Complex.ext_iff.1 e
    simp only [z, Complex.zero_re, Complex.zero_im] at hx hy
    simp [hx, hy] at h
  have hc : (starRingEnd ℂ) c ≠ 0 := fun e => by
    rw [map_eq_zero] at e
    obtain ⟨hx, hy⟩ := Complex.ext_iff.1 e
    simp only [c, Complex.zero_re, Complex.zero_im] at hx hy
    simp [hx, hy] at h
  have hw : arctan ((a * y - b * x) / (a * x + b * y)) = w.arg := by
    rw [← him, ← hre, ← Complex.tan_arg]
    have hlt := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre ▸ h)))
    exact arctan_tan hlt.1 hlt.2
  rw [hw, Real.Angle.coe_add, Complex.arg_mul_coe_angle hz hc, Complex.arg_conj_coe_angle]
  abel

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The tube of a plaquette in the coordinates of its slab. -/
def slabTube (p : P) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  G.collarTube L p (loopPeriod L p / (2 * π) * Complex.arg (planarPoint q),
    3 / 4 - planarNorm q / 8, 2 * q.2.2 / 3)

variable {G L}

/-- Angles that differ by whole turns give one point of the collar. -/
theorem collarTube_angle_congr (p : P) {φ φ' : ℝ} (h : (φ : Real.Angle) = φ') (z : ℝ × ℝ) :
    G.collarTube L p (loopPeriod L p / (2 * π) * φ, z) =
      G.collarTube L p (loopPeriod L p / (2 * π) * φ', z) := by
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show loopPeriod L p / (2 * π) * φ =
      loopPeriod L p / (2 * π) * φ' + m * loopPeriod L p by
    rw [show φ = φ' + 2 * π * m by linarith]; field_simp]
  exact collarTube_add_period p _ z m

/-- The tube in polar coordinates. -/
theorem slabTube_polar (p : P) {ρ : ℝ} (hρ : 0 < ρ) (φ w : ℝ) :
    G.slabTube L p (ρ * cos φ, ρ * sin φ, w) =
      G.collarTube L p (loopPeriod L p / (2 * π) * φ, 3 / 4 - ρ / 8, 2 * w / 3) := by
  have hpoint : planarPoint (ρ * cos φ, ρ * sin φ, w) =
      ρ * (((φ : Real.Angle).cos : ℂ) + ((φ : Real.Angle).sin : ℂ) * Complex.I) := by
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe]
    apply Complex.ext <;> simp [planarPoint, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have hnorm : planarNorm (ρ * cos φ, ρ * sin φ, w) = ρ := planarNorm_polar hρ.le φ w
  simp only [slabTube, hnorm]
  refine collarTube_angle_congr p ?_ _
  rw [hpoint]
  exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ φ

/-- A point of the shell gives a point of the domain of the collar, of height between `3 / 8` and
`11 / 16`. -/
theorem slabTube_height_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ slabWide) (hr : 1 / 2 < planarNorm q)
    (θ : ℝ) : 3 / 4 - planarNorm q / 8 ∈ Ioo (3 / 8 : ℝ) (11 / 16) ∧
      (θ, 3 / 4 - planarNorm q / 8, 2 * q.2.2 / 3) ∈ collarDom := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  refine ⟨⟨by linarith, by linarith⟩, trivial, ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
    by dsimp only; linarith, by dsimp only; linarith⟩

/-- The tube is smooth with positive Jacobian. -/
theorem isPositiveAt_slabTube (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ slabWide)
    (hr : 1 / 2 < planarNorm q) : IsPositiveAt (G.slabTube L p) q := by
  obtain ⟨a, b, w⟩ := q
  obtain ⟨-, hdom⟩ := slabTube_height_mem hq hr
    (loopPeriod L p / (2 * π) * Complex.arg ⟨a, b⟩)
  set k := loopPeriod L p / (2 * π)
  set θ := Complex.arg ⟨a, b⟩
  set ρ := planarNorm (a, b, w) with hρdef
  have hk : 0 < k := div_pos (loopPeriod_pos p) (by positivity)
  have hρ : 0 < ρ := by linarith
  have hsum : ρ ^ 2 = a ^ 2 + b ^ 2 := by rw [hρdef, planarNorm, sq_sqrt (by positivity)]
  have hN : 0 < a * a + b * b := by nlinarith
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
    (k * (θ + arctan ((a * z.2.1 - b * z.1) / (a * z.1 + b * z.2.1))),
      3 / 4 - √(z.1 ^ 2 + z.2.1 ^ 2) / 8, 2 * z.2.2 / 3) with hf
  have hfq : f (a, b, w) = (k * θ, 3 / 4 - ρ / 8, 2 * w / 3) := by
    simp [hf, mul_comm a b, hρdef, planarNorm]
  have heq : G.slabTube L p =ᶠ[𝓝 (a, b, w)] fun z => G.collarTube L p (f z) := by
    have hc : Continuous fun z : ℝ × ℝ × ℝ => a * z.1 + b * z.2.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds (mem_Ioi.2 hN))] with z hz
    exact collarTube_angle_congr p (coe_arg_eq_add_arctan hz) _
  have hpos : IsPositiveAt f (a, b, w) := by
    have h₁ : ∀ {g : ℝ → ℝ} {g' s : ℝ}, HasDerivAt g g' s → g s = 0 →
        HasDerivAt (fun u => k * (θ + arctan (g u))) (k * g') s := fun hg h0 => by
      simpa [h0] using ((hg.arctan).const_add θ).const_mul k
    refine isPositiveAt_of_partial ?_ (a := (k * (-b / (a * a + b * b)), -(a / ρ) / 8, 0))
      (b := (k * (a / (a * a + b * b)), -(b / ρ) / 8, 0)) (c := (0, 0, 2 / 3)) ?_ ?_ ?_ ?_
    · have hden : a * (a, b, w).1 + b * (a, b, w).2.1 ≠ 0 := hN.ne'
      refine (contDiffAt_const.mul (contDiffAt_const.add ((contDiff_arctan.contDiffAt).comp _
        (((contDiffAt_const.mul (contDiffAt_fst.comp _ contDiffAt_snd)).sub
          (contDiffAt_const.mul contDiffAt_fst)).div
        ((contDiffAt_const.mul contDiffAt_fst).add
          (contDiffAt_const.mul (contDiffAt_fst.comp _ contDiffAt_snd))) hden)))).prodMk ?_
      refine ContDiffAt.prodMk ?_ ((contDiffAt_const.mul
        (contDiffAt_snd.comp _ contDiffAt_snd)).div_const _)
      exact contDiffAt_const.sub ((((contDiffAt_fst.pow 2).add
        ((contDiffAt_fst.comp _ contDiffAt_snd).pow 2)).sqrt (by
          change a ^ 2 + b ^ 2 ≠ 0
          nlinarith)).div_const _)
    · dsimp only [f]
      refine (h₁ ?_ (by ring)).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const ..))
      · refine ((((hasDerivAt_id a).const_mul b).const_sub (a * b)).div
          (((hasDerivAt_id a).const_mul a).add_const (b * b)) hN.ne').congr_deriv ?_
        simp only [id_eq]
        rw [show a * b - b * a = 0 by ring, zero_mul, sub_zero, pow_two,
          mul_div_mul_right _ _ hN.ne', mul_one]
      · refine (((((hasDerivAt_id a).pow 2).add_const (b ^ 2)).sqrt (by
          simp only [id_eq, Pi.pow_apply]
          nlinarith)).div_const 8 |>.const_sub (3 / 4)).congr_deriv ?_
        rw [hρdef, planarNorm]
        simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one]
        ring
    · dsimp only [f]
      refine (h₁ ?_ (by ring)).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_const ..))
      · refine ((((hasDerivAt_id b).const_mul a).sub_const (b * a)).div
          (((hasDerivAt_id b).const_mul b).const_add (a * a)) hN.ne').congr_deriv ?_
        simp only [id_eq]
        rw [show a * b - b * a = 0 by ring, zero_mul, sub_zero, pow_two,
          mul_div_mul_right _ _ hN.ne', mul_one]
      · refine (((((hasDerivAt_id b).pow 2).const_add (a ^ 2)).sqrt (by
          simp only [id_eq, Pi.pow_apply]
          nlinarith)).div_const 8 |>.const_sub (3 / 4)).congr_deriv ?_
        rw [hρdef, planarNorm]
        simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, pow_one, Nat.add_one_sub_one, mul_one]
        ring
    · dsimp only [f]
      refine (hasDerivAt_const ..).prodMk ((hasDerivAt_const ..).prodMk ?_)
      simpa using ((hasDerivAt_id w).const_mul 2).div_const 3
    · simp only [det3]
      calc (0 : ℝ) < k / (12 * ρ) := by positivity
        _ = k / (12 * ρ) * ((a * a + b * b) / (a * a + b * b)) := by rw [div_self hN.ne', mul_one]
        _ = _ := by ring
  exact (IsPositiveAt.comp (isPositiveAt_collarTube p (hfq ▸ hdom)) hpos).congr heq

/-- Two values of tubes agree only at one plaquette and one point. -/
theorem slabTube_eq_iff {p p' : P} {q q' : ℝ × ℝ × ℝ} (hq : q ∈ slabWide)
    (hr : 1 / 2 < planarNorm q) (hq' : q' ∈ slabWide) (hr' : 1 / 2 < planarNorm q') :
    G.slabTube L p q = G.slabTube L p' q' ↔ p = p' ∧ q = q' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨rfl, h₂, m, hm⟩ := (collarTube_eq_iff (slabTube_height_mem hq hr _).2
    (slabTube_height_mem hq' hr' _).2).1 h
  simp only [Prod.mk.injEq] at h₂
  dsimp only at hm
  have hT := loopPeriod_pos (L := L) p
  have harg : Complex.arg (planarPoint q') = Complex.arg (planarPoint q) + 2 * π * m := by
    field_simp at hm
    nlinarith
  have hm0 : m = 0 := by
    have b := Complex.arg_mem_Ioc (planarPoint q)
    have b' := Complex.arg_mem_Ioc (planarPoint q')
    have l₁ : (-1 : ℝ) < m := by nlinarith [pi_pos, b.2, b'.1]
    have l₂ : (m : ℝ) < 1 := by nlinarith [pi_pos, b.1, b'.2]
    have l₁' : (-1 : ℤ) < m := by exact_mod_cast l₁
    have l₂' : m < 1 := by exact_mod_cast l₂
    omega
  subst hm0
  have hz : planarPoint q' = planarPoint q := Complex.ext_norm_arg
    (by rw [norm_planarPoint, norm_planarPoint]; linarith [h₂.1]) (by simpa using harg)
  obtain ⟨hx, hy⟩ := Complex.ext_iff.1 hz
  exact ⟨rfl, Prod.ext hx.symm (Prod.ext hy.symm (by linarith [h₂.2]))⟩

/-- The tube is a positive map of the shell. -/
theorem isPositiveMap_slabTube (p : P) :
    IsPositiveMap (G.slabTube L p) {q ∈ slabWide | 1 / 2 < planarNorm q} where
  contDiffOn _ hq := (isPositiveAt_slabTube p hq.1 hq.2).1.contDiffWithinAt
  injOn _ hq _ hq' h := ((slabTube_eq_iff hq.1 hq.2 hq'.1 hq'.2).1 h).2
  det_pos _ hq := (isPositiveAt_slabTube p hq.1 hq.2).2

/-- A tube lies in the body of level `11 / 16`. -/
theorem slabTube_mem_bodyAt (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ slabWide)
    (hr : 1 / 2 < planarNorm q) : G.slabTube L p q ∈ G.bodyAt (11 / 16) :=
  (collarTube_mem_bodyAt_iff (by constructor <;> norm_num) p (slabTube_height_mem hq hr _).2).2
    (slabTube_height_mem hq hr 0).1.2

/-- A tube lies in the closed body of level `21 / 32` from the distance `3 / 4` on. -/
theorem slabTube_mem_closedBodyAt [Finite V] [Finite E] (p : P) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ slabWide) (hr : 3 / 4 ≤ planarNorm q) :
    G.slabTube L p q ∈ G.closedBodyAt (21 / 32) :=
  (collarTube_mem_closedBodyAt_iff (by constructor <;> norm_num) p
    (slabTube_height_mem hq (by linarith) _).2).2 (by dsimp only; linarith)

/-- A tube meets the body exactly beyond the distance `1`. -/
theorem slabTube_mem_collarBody_iff (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ slabWide)
    (hr : 1 / 2 < planarNorm q) : G.slabTube L p q ∈ G.collarBody ↔ 1 < planarNorm q := by
  rw [slabTube, collarBody, collarTube_mem_bodyAt_iff (by constructor <;> norm_num) p
    (slabTube_height_mem hq hr _).2]
  constructor <;> intro h <;> dsimp only at * <;> linarith

/-- A tube avoids the core. -/
theorem slabTube_notMem_core (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ slabWide)
    (hr : 1 / 2 < planarNorm q) : G.slabTube L p q ∉ G.core :=
  collarTube_notMem_core p (slabTube_height_mem hq hr _).2
    (by dsimp only; linarith [(slabTube_height_mem hq hr 0).1.1])

end ThickGraph

end LatticeConjectures.Skein
