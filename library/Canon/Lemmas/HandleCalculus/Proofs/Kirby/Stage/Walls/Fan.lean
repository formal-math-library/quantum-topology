/-
Spun fans of segments in the level of a column cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Column

/-!
# Spun fans

Segments from a point of the plane in the directions of an interval of angles, on each of which
the planar function of the cut is positive between two simple zeros, spin to spheres of the level:
the circle over an inner point and the point over an end.

## Main definitions

* `HandleCalculus.Calculus.planarCut`: the planar function of a column cut.
* `HandleCalculus.Calculus.Fan`, `HandleCalculus.Calculus.Fan.point`: a fan and its spun points.
* `HandleCalculus.Calculus.Fan.IsValid`: the planar function has the two zeros on each segment.

## Main results

* `HandleCalculus.Calculus.Fan.exists_chart`: the spun points are charts of a copy of the level.
-/

noncomputable section

open Set Metric Function Filter Module
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump cutFun)

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {k n : ℕ} {c : Fin n → ℂ}

/-- The planar function whose spinning the column cut is. -/
def planarCut (k : ℕ) (c : Fin n → ℂ) (w : ℂ) : ℝ :=
  ((1 / 2) ^ 2 - ‖w‖ ^ 2) *
    (1 - ∑ i, bump (holeRadius k ^ 2 / 4) (holeRadius k ^ 2) (‖w - c i‖ ^ 2))

/-- The column cut is the squared first coordinate less the planar function. -/
theorem columnCut_eq (p : E4) :
    columnCut k c p = ‖firstCoord p‖ ^ 2 - planarCut k c (secondCoord p) := by
  have h : ‖firstCoord p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [firstCoord, sq]
  rw [columnCut, cutFun, planarCut, h]

/-- A fan of segments: the point they start from, the middle direction, the two distances of
their ends by the angle, and the factor of the planar function without zeros. -/
structure Fan where
  /-- The point the segments start from. -/
  centre : ℂ
  /-- The direction of the angle zero. -/
  dir : ℂ
  /-- The distance of the first end. -/
  near : ℝ → ℝ
  /-- The distance of the second end. -/
  far : ℝ → ℝ
  /-- The factor of the planar function, by distance and angle. -/
  factor : ℝ × ℝ → ℝ

namespace Fan

variable (F : Fan)

/-- The direction of an angle. -/
def ray (θ : ℝ) : ℂ := F.dir * Complex.exp (θ * Complex.I)

/-- The middle of a segment. -/
def mid (θ : ℝ) : ℝ := (F.near θ + F.far θ) / 2

/-- Half the length of a segment. -/
def half (θ : ℝ) : ℝ := (F.far θ - F.near θ) / 2

/-- The distance from the start of a point given by its height. -/
def dist (z : E3 × ℝ) : ℝ := F.mid z.2 + F.half z.2 * z.1 2

/-- The radius over a segment. -/
def scale (z : E3 × ℝ) : ℝ := F.half z.2 * √(F.factor (F.dist z, z.2))

/-- The spun point with given phase, height and angle. -/
def point (z : E3 × ℝ) : E4 :=
  join (F.scale z • (⟨z.1 0, z.1 1⟩ : ℂ)) (F.centre + F.dist z • F.ray z.2)

/-- The distance of a point of four-space from the start of the segments. -/
def coordDist (p : E4) : ℝ := ‖secondCoord p - F.centre‖

/-- The angle of a point of four-space, near the angle `θ₀`. -/
def coordAngle (θ₀ : ℝ) (p : E4) : ℝ :=
  θ₀ + ((secondCoord p - F.centre) / F.ray θ₀).arg

/-- Phase, height and angle of a point of four-space. -/
def coord (θ₀ : ℝ) (p : E4) : E3 × ℝ :=
  (!₂[(F.half (F.coordAngle θ₀ p) * √(F.factor (F.coordDist p, F.coordAngle θ₀ p)))⁻¹ *
        (firstCoord p).re,
      (F.half (F.coordAngle θ₀ p) * √(F.factor (F.coordDist p, F.coordAngle θ₀ p)))⁻¹ *
        (firstCoord p).im,
      (F.coordDist p - F.mid (F.coordAngle θ₀ p)) / F.half (F.coordAngle θ₀ p)], F.coordAngle θ₀ p)

/-- The fan has the two zeros of the planar function on each segment of an angle in `Θ`. -/
structure IsValid (k : ℕ) (c : Fin n → ℂ) (Θ : Set ℝ) : Prop where
  /-- The direction is a unit vector. -/
  norm_dir : ‖F.dir‖ = 1
  /-- The angles form an open set. -/
  isOpen : IsOpen Θ
  /-- The first end is off the start. -/
  near_pos : ∀ θ ∈ Θ, 0 < F.near θ
  /-- The segments are not degenerate. -/
  lt : ∀ θ ∈ Θ, F.near θ < F.far θ
  /-- The first end depends smoothly on the angle. -/
  near_smooth : ∀ θ ∈ Θ, ContDiffAt ℝ ∞ F.near θ
  /-- The second end depends smoothly on the angle. -/
  far_smooth : ∀ θ ∈ Θ, ContDiffAt ℝ ∞ F.far θ
  /-- The factor is smooth and positive on the segments, and the planar function is its product
  with the two linear factors there. -/
  factor_spec : ∀ θ ∈ Θ, ∀ s ∈ Icc (F.near θ) (F.far θ),
    ContDiffAt ℝ ∞ F.factor (s, θ) ∧ 0 < F.factor (s, θ) ∧
      planarCut k c (F.centre + s • F.ray θ) = (s - F.near θ) * (F.far θ - s) * F.factor (s, θ)

/-- A positive multiple of a direction, divided by a direction. -/
theorem smul_ray_div (hd : ‖F.dir‖ = 1) (s θ θ₀ : ℝ) :
    s • F.ray θ / F.ray θ₀ = (s : ℂ) * Complex.exp ((θ - θ₀ : ℝ) * Complex.I) := by
  have hd0 : F.dir ≠ 0 := fun h => by simp [h] at hd
  rw [Complex.real_smul, ray, ray]
  push_cast
  rw [sub_mul, Complex.exp_sub]
  field_simp

/-- The directions are unit vectors. -/
theorem norm_ray (hd : ‖F.dir‖ = 1) (θ : ℝ) : ‖F.ray θ‖ = 1 := by
  simp [ray, Complex.norm_exp_ofReal_mul_I, hd]

variable {F} {Θ : Set ℝ} (hF : F.IsValid k c Θ)

/-- The distances of the spun points lie between those of the ends. -/
theorem dist_mem (hF : F.IsValid k c Θ) (v : S2) {θ : ℝ} (hθ : θ ∈ Θ) :
    F.dist ((v : E3), θ) ∈ Icc (F.near θ) (F.far θ) := by
  have h1 : |(v : E3) 2| ≤ 1 := by
    have := PiLp.norm_apply_le (v : E3) (2 : Fin 3)
    rwa [norm_eq_of_mem_sphere, Real.norm_eq_abs] at this
  have h2 := hF.lt θ hθ
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  simp only [dist, mid, half]
  constructor <;> nlinarith

include hF

/-- The spun points lie in the level. -/
theorem columnCut_point (v : S2) {θ : ℝ} (hθ : θ ∈ Θ) :
    columnCut k c (F.point ((v : E3), θ)) = 0 := by
  have h1 : (v : E3) 0 ^ 2 + (v : E3) 1 ^ 2 + (v : E3) 2 ^ 2 = 1 := by
    have h2 : ‖(v : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
  obtain ⟨-, hq, he⟩ := hF.factor_spec θ hθ _ (dist_mem hF v hθ)
  rw [columnCut_eq, point, Kirby.Straightening.firstCoord_join,
    Kirby.Straightening.secondCoord_join, he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, scale,
    mul_pow, Real.sq_sqrt hq.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [dist, mid, half]
  linear_combination ((F.far θ - F.near θ) / 2) ^ 2 *
    F.factor ((F.near θ + F.far θ) / 2 + (F.far θ - F.near θ) / 2 * (v : E3) 2, θ) * h1

/-- The radius over an inner point is positive. -/
theorem scale_pos (v : S2) {θ : ℝ} (hθ : θ ∈ Θ) : 0 < F.scale ((v : E3), θ) := by
  obtain ⟨-, hq, -⟩ := hF.factor_spec θ hθ _ (dist_mem hF v hθ)
  exact mul_pos (by have := hF.lt θ hθ; simp only [half]; linarith) (Real.sqrt_pos.2 hq)

/-- The coordinates give back phase, height and angle. -/
theorem coord_point (v : S2) {θ θ₀ : ℝ} (hθ : θ ∈ Θ) (h : |θ - θ₀| < Real.pi) :
    F.coord θ₀ (F.point ((v : E3), θ)) = ((v : E3), θ) := by
  have hd := dist_mem hF v hθ
  have hd0 : 0 < F.dist ((v : E3), θ) := (hF.near_pos θ hθ).trans_le hd.1
  have hs := (scale_pos hF v hθ).ne'
  have hsub : secondCoord (F.point ((v : E3), θ)) - F.centre =
      F.dist ((v : E3), θ) • F.ray θ := by
    rw [point, Kirby.Straightening.secondCoord_join, add_sub_cancel_left]
  have hdist : F.coordDist (F.point ((v : E3), θ)) = F.dist ((v : E3), θ) := by
    rw [coordDist, hsub, norm_smul, norm_ray F hF.norm_dir, mul_one,
      Real.norm_of_nonneg hd0.le]
  have hang : F.coordAngle θ₀ (F.point ((v : E3), θ)) = θ := by
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    rw [coordAngle, hsub, smul_ray_div F hF.norm_dir, Complex.arg_real_mul _ hd0,
      Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨h1, by linarith⟩, add_sub_cancel]
  have hh : F.half θ ≠ 0 := by
    have := hF.lt θ hθ
    simp only [half]
    exact (by linarith : (0 : ℝ) < _).ne'
  have hs' : F.half θ * √(F.factor (F.dist ((v : E3), θ), θ)) ≠ 0 := hs
  simp only [coord, hdist, hang]
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i
  · simp [point, scale, Kirby.Straightening.firstCoord_join, ← mul_assoc]
    field_simp
    rw [mul_div_cancel_left₀ _ (right_ne_zero_of_mul hs')]
  · simp [point, scale, Kirby.Straightening.firstCoord_join, ← mul_assoc]
    field_simp
    rw [mul_div_cancel_left₀ _ (right_ne_zero_of_mul hs')]
  · simp [dist, hh]

/-- Spun points with angles less than a turn apart are equal only with equal parameters. -/
theorem eq_of_point_eq {v v' : S2} {θ θ' : ℝ} (hθ : θ ∈ Θ) (hθ' : θ' ∈ Θ)
    (h : |θ - θ'| < 2 * Real.pi) (he : F.point ((v : E3), θ) = F.point ((v' : E3), θ')) :
    v = v' ∧ θ = θ' := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have ha : |θ - (θ + θ') / 2| < Real.pi := by rw [abs_lt]; constructor <;> linarith
  have hb : |θ' - (θ + θ') / 2| < Real.pi := by rw [abs_lt]; constructor <;> linarith
  have := (coord_point hF v hθ ha).symm.trans (he ▸ coord_point hF v' hθ' hb)
  exact ⟨Subtype.ext (congrArg Prod.fst this), congrArg Prod.snd this⟩

/-- A point of the level over a segment is a spun point. -/
theorem exists_point_eq {p : E4} (hp : columnCut k c p = 0) {θ s : ℝ} (hθ : θ ∈ Θ)
    (hs : s ∈ Icc (F.near θ) (F.far θ)) (hw : secondCoord p = F.centre + s • F.ray θ) :
    ∃ v : S2, F.point ((v : E3), θ) = p := by
  obtain ⟨-, hq, he⟩ := hF.factor_spec θ hθ s hs
  have hh : 0 < F.half θ := by have := hF.lt θ hθ; simp only [half]; linarith
  set a := F.half θ * √(F.factor (s, θ)) with ha
  have ha0 : 0 < a := mul_pos hh (Real.sqrt_pos.2 hq)
  set x : E3 := !₂[a⁻¹ * (firstCoord p).re, a⁻¹ * (firstCoord p).im, (s - F.mid θ) / F.half θ]
  have hn : ‖x‖ = 1 := by
    rw [columnCut_eq, hw, he, sub_eq_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at hp
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    have hne : F.far θ - F.near θ ≠ 0 := by have := hF.lt θ hθ; linarith
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [x, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow, inv_pow,
      Real.sq_sqrt hq.le, div_pow, half, mid]
    field_simp
    linear_combination 4 * hp
  refine ⟨⟨x, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
  have hd : F.dist (x, θ) = s := by
    simp only [dist, x, Matrix.cons_val]
    field_simp
    ring
  have hz : F.scale (x, θ) • (⟨x 0, x 1⟩ : ℂ) = firstCoord p := by
    rw [scale, hd]
    apply Complex.ext <;> simp [x, ← ha, ← mul_assoc, mul_inv_cancel₀ ha0.ne']
  show F.point (x, θ) = p
  rw [point, hd, hz, ← hw, Kirby.Straightening.join_coords]

/-- The spun point depends smoothly on its parameters. -/
theorem contMDiffAt_point (z : S2 × ℝ) (hz : z.2 ∈ Θ) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (fun z : S2 × ℝ => F.point ((z.1 : E3), z.2)) z := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hincl : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3 × ℝ) ∞
      (fun z : S2 × ℝ => ((z.1 : E3), z.2)) z :=
    ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd) z
  refine ContDiffAt.comp_contMDiffAt (g := F.point) ?_ hincl
  obtain ⟨hfs, hfp, -⟩ := hF.factor_spec z.2 hz _ (dist_mem hF z.1 hz)
  set x : E3 × ℝ := ((z.1 : E3), z.2)
  have hco : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun y : E3 × ℝ => y.1 i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x contDiffAt_fst
  have hn : ContDiffAt ℝ ∞ (fun y : E3 × ℝ => F.near y.2) x :=
    (hF.near_smooth z.2 hz).comp x contDiffAt_snd
  have hf : ContDiffAt ℝ ∞ (fun y : E3 × ℝ => F.far y.2) x :=
    (hF.far_smooth z.2 hz).comp x contDiffAt_snd
  have hh : ContDiffAt ℝ ∞ (fun y : E3 × ℝ => F.half y.2) x := (hf.sub hn).div_const 2
  have hd : ContDiffAt ℝ ∞ F.dist x := ((hn.add hf).div_const 2).add (hh.mul (hco 2))
  have hs : ContDiffAt ℝ ∞ F.scale x :=
    hh.mul ((ContDiffAt.comp (g := F.factor) (f := fun y : E3 × ℝ => (F.dist y, y.2)) x hfs
      (hd.prodMk contDiffAt_snd)).sqrt hfp.ne')
  have hc : ContDiffAt ℝ ∞ (fun y : E3 × ℝ => (⟨y.1 0, y.1 1⟩ : ℂ)) x := by
    have e : (fun y : E3 × ℝ => (⟨y.1 0, y.1 1⟩ : ℂ)) =
        fun y => Complex.equivRealProdCLM.symm (y.1 0, y.1 1) := by
      funext y
      apply Complex.ext <;> simp
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x ((hco 0).prodMk (hco 1))
  have hr : ContDiffAt ℝ ∞ (fun y : E3 × ℝ => F.ray y.2) x :=
    contDiffAt_const.mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp.contDiffAt)
  exact Kirby.Straightening.contDiff_join.contDiffAt.comp x
    ((hs.smul hc).prodMk (contDiffAt_const.add (hd.smul hr)))

/-- The coordinates are smooth at the spun points. -/
theorem contDiffAt_coord (v : S2) {θ : ℝ} (hθ : θ ∈ Θ) :
    ContDiffAt ℝ ∞ (F.coord θ) (F.point ((v : E3), θ)) := by
  set p := F.point ((v : E3), θ) with hp
  obtain ⟨hfs, hfp, -⟩ := hF.factor_spec θ hθ _ (dist_mem hF v hθ)
  have hd0 : 0 < F.dist ((v : E3), θ) := (hF.near_pos θ hθ).trans_le (dist_mem hF v hθ).1
  have hsub : secondCoord p - F.centre = F.dist ((v : E3), θ) • F.ray θ := by
    rw [hp, point, Kirby.Straightening.secondCoord_join, add_sub_cancel_left]
  have hsec : ContDiffAt ℝ ∞ (fun q : E4 => secondCoord q - F.centre) p :=
    Kirby.Straightening.contDiff_secondCoord.contDiffAt.sub contDiffAt_const
  have hr : ContDiffAt ℝ ∞ F.coordDist p := hsec.norm ℝ (by
    rw [hsub]
    exact smul_ne_zero hd0.ne' fun h => by simpa [h] using norm_ray F hF.norm_dir θ)
  have hdiv : (secondCoord p - F.centre) / F.ray θ = (F.dist ((v : E3), θ) : ℂ) := by
    rw [hsub, smul_ray_div F hF.norm_dir]
    simp
  have harg : ContDiffAt ℝ ∞ Complex.arg ((secondCoord p - F.centre) / F.ray θ) := by
    rw [show Complex.arg = fun z => (Complex.log z).im from
      funext fun z => (Complex.log_im z).symm]
    refine Complex.imCLM.contDiff.contDiffAt.comp _
      ((Complex.contDiffAt_log ?_).restrict_scalars ℝ)
    rw [hdiv, Complex.ofReal_mem_slitPlane]
    exact hd0
  have ha : ContDiffAt ℝ ∞ (F.coordAngle θ) p :=
    contDiffAt_const.add (ContDiffAt.comp (g := Complex.arg)
      (f := fun q : E4 => (secondCoord q - F.centre) / F.ray θ) p harg (hsec.div_const _))
  have hap : F.coordAngle θ p = θ := congrArg Prod.snd
    (coord_point hF v hθ (by simpa using Real.pi_pos) : F.coord θ p = _)
  have hrp : F.coordDist p = F.dist ((v : E3), θ) := by
    rw [coordDist, hsub, norm_smul, norm_ray F hF.norm_dir, mul_one,
      Real.norm_of_nonneg hd0.le]
  have hn : ContDiffAt ℝ ∞ (fun q => F.near (F.coordAngle θ q)) p :=
    ContDiffAt.comp (g := F.near) p (by rw [hap]; exact hF.near_smooth θ hθ) ha
  have hf : ContDiffAt ℝ ∞ (fun q => F.far (F.coordAngle θ q)) p :=
    ContDiffAt.comp (g := F.far) p (by rw [hap]; exact hF.far_smooth θ hθ) ha
  have hh : ContDiffAt ℝ ∞ (fun q => F.half (F.coordAngle θ q)) p := (hf.sub hn).div_const 2
  have hh0 : F.half (F.coordAngle θ p) ≠ 0 := by
    rw [hap]
    have := hF.lt θ hθ
    simp only [half]
    exact (by linarith : (0 : ℝ) < _).ne'
  have hq : ContDiffAt ℝ ∞ (fun q => √(F.factor (F.coordDist q, F.coordAngle θ q))) p :=
    (ContDiffAt.comp (g := F.factor) (f := fun q => (F.coordDist q, F.coordAngle θ q)) p
      (by rw [hap, hrp]; exact hfs) (hr.prodMk ha)).sqrt (by simp only [comp_apply, hap, hrp]; exact hfp.ne')
  have hinv := (hh.mul hq).inv (mul_ne_zero hh0
    (by rw [hap, hrp]; exact (Real.sqrt_pos.2 hfp).ne'))
  refine (contDiffAt_euclidean.2 fun i => ?_).prodMk ha
  fin_cases i
  · exact hinv.mul (Complex.reCLM.contDiff.contDiffAt.comp p
      Kirby.Straightening.contDiff_firstCoord.contDiffAt)
  · exact hinv.mul (Complex.imCLM.contDiff.contDiffAt.comp p
      Kirby.Straightening.contDiff_firstCoord.contDiffAt)
  · exact (hr.sub ((hn.add hf).div_const 2)).div hh hh0

/-- The differential of the spun point is injective. -/
theorem injective_mfderiv_point (z : S2 × ℝ) (hz : z.2 ∈ Θ) :
    Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 4)
      (fun z : S2 × ℝ => F.point ((z.1 : E3), z.2)) z) := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set P : S2 × ℝ → E4 := fun z => F.point ((z.1 : E3), z.2)
  let j : S2 × ℝ → E3 × ℝ := Prod.map Subtype.val id
  have hev : F.coord z.2 ∘ P =ᶠ[𝓝 z] j := by
    have ho : IsOpen {y : S2 × ℝ | y.2 ∈ Θ ∧ |y.2 - z.2| < Real.pi} :=
      (hF.isOpen.preimage continuous_snd).inter
        (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
    filter_upwards [ho.mem_nhds ⟨hz, by simpa using Real.pi_pos⟩] with y hy
    exact coord_point hF y.1 hy.1 hy.2
  have hval : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) z.1 :=
    (contMDiff_coe_sphere (m := (∞ : WithTop ℕ∞)) z.1).mdifferentiableAt (by simp)
  have hj : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) j z) := by
    rw [mfderiv_prodMap hval mdifferentiableAt_id]
    refine Injective.prodMap (injective_mvfderiv_subtypeVal_sphere z.1) ?_
    rw [mfderiv_id]
    exact injective_id
  have hcomp := mfderiv_comp (I'' := 𝓘(ℝ, E3 × ℝ)) z
    ((contDiffAt_coord hF z.1 hz).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiffAt_point hF z hz).mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq] at hcomp
  have hj' : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E3 × ℝ) j z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hj
  rw [hcomp] at hj'
  exact Injective.of_comp hj'

/-- **The spun points are charts of a copy of the level.** -/
theorem exists_chart {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} [Nonempty Y.carrier]
    (hN : (columnNode k c).IsRegular)
    (hj : IsLevelCopy (columnNode k c) (Manifold.Orientation.euclidean 4) Y j) :
    ∃ φ : S2 × ℝ → Y.carrier, ∀ z, z.2 ∈ Θ → j (φ z) = F.point ((z.1 : E3), z.2) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ φ z := by
  set P : S2 × ℝ → E4 := fun z => F.point ((z.1 : E3), z.2)
  refine ⟨invFun j ∘ P, fun z hz => ?_⟩
  have hmem : MapsTo P (Prod.snd ⁻¹' Θ) (columnNode k c).level :=
    fun y hy => columnCut_point hF y.1 hy
  have ho : IsOpen (Prod.snd ⁻¹' Θ : Set (S2 × ℝ)) := hF.isOpen.preimage continuous_snd
  have hs := hj.contMDiffOn_invFun hN
    (fun y hy => (contMDiffAt_point hF y hy).contMDiffWithinAt) hmem
  have hjP : ∀ y : S2 × ℝ, y.2 ∈ Θ → j ((invFun j ∘ P) y) = P y := fun y hy =>
    hj.apply_invFun (hmem hy)
  refine ⟨hjP z hz, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_⟩
  · filter_upwards [ho.mem_nhds hz] with y hy
    exact hs.contMDiffAt (ho.mem_nhds hy)
  · exact hj.bijective_mfderiv (by simp)
      ((hs.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp))
      (eventually_of_mem (ho.mem_nhds hz) hjP) (injective_mfderiv_point hF z hz)

end Fan

end HandleCalculus.Calculus

end
