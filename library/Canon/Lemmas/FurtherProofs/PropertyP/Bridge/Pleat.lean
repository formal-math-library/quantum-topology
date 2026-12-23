/-
Functions on a torus with a hole times a line whose zeros are surfaces with folds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.MarkedPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A pleated surface over a torus with a hole

The surface `c (z) + t = quickAngle (t)` over a torus with a hole, less two points, has three sheets
where `c` is small.  They are joined along folds around the two points, next to which `c` is large.
Here are four functions with the same behaviour at the ends.  The zeros of the first one are this
surface, and the zeros of the last one are a graph off a small disc.

## Main definitions

* `FurtherProofs.PropertyP.IsRimmed c`: the function `c` next to the two points.
* `FurtherProofs.PropertyP.foldedPleat`, `FurtherProofs.PropertyP.levelPleat`,
  `FurtherProofs.PropertyP.lowPleat`, `FurtherProofs.PropertyP.flatPleat`: the four functions.

## Main results

* `FurtherProofs.PropertyP.IsRimmed.contDiffOn_foldedPleat` and the same for the other functions.
* `FurtherProofs.PropertyP.IsRimmed.foldedPleat_add` and the same for the other functions: they are
  functions on the torus.
-/

open scoped ContDiff
open Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The difference of the squares of `sin (π (x - 1 / 2))` and `sin (π (y - 1 / 2))`. -/
def saddleLevel (z : ℂ) : ℝ := (cos (2 * π * z.re) - cos (2 * π * z.im)) / 2

/-- The sum of the squares of `sin (π (x - 1 / 2))` and `sin (π (y - 1 / 2))`. -/
def saddleDist (z : ℂ) : ℝ := (2 + cos (2 * π * z.re) + cos (2 * π * z.im)) / 2

/-- An angle which tends to `π` as the level tends to `1`. -/
def rimAngle (s : ℝ) : ℝ := π - 2 * arctan (16 * √(1 - s))

/-- The function `c` on the torus with a hole is less than `1`, but next to the two marked points it
is the angle `rimAngle` or its negative. -/
structure IsRimmed (c : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ c markedPlane
  add_eq {z : ℂ} (m n : ℤ) : z ∈ markedPlane → c (z + ⟨m, n⟩) = c z
  eq_right {z : ℂ} : z ∈ markedPlane → 63 / 64 < saddleLevel z → c z = rimAngle (saddleLevel z)
  eq_left {z : ℂ} : z ∈ markedPlane → saddleLevel z < -(63 / 64) →
    c z = -rimAngle (-saddleLevel z)
  abs_lt {z : ℂ} : z ∈ markedPlane → |saddleLevel z| ≤ 63 / 64 → |c z| < 1

/-- A function which is `1` off neighbourhoods of the hole and of the two marked points. -/
def rimBump (a b e : ℝ) (z : ℂ) : ℝ :=
  smoothTransition (a - 20 * saddleDist z) * smoothTransition (b * (1 - saddleLevel z ^ 2) - e)

/-- The function `c`, but the level of the saddle off neighbourhoods of the hole and of the marked
points. -/
def mixedLevel (c : ℂ → ℝ) (z : ℂ) : ℝ :=
  c z + rimBump 34 200 2 z * (saddleLevel z - c z)

/-- A function of the time which grows, but for a small fold next to the saddle. -/
def lowFold (z : ℂ) (t : ℝ) : ℝ :=
  10 / 3 * t * (((10 / 3 * t) ^ 2 - 1) / 1600 + saddleDist z +
    smoothTransition (4 * saddleDist z - 2) * (1 - saddleDist z))

/-- The zeros are the surface with folds around the marked points. -/
def foldedPleat (c : ℂ → ℝ) (q : ℂ × ℝ) : ℝ := c q.1 + (q.2 - quickAngle q.2)

/-- The function `c` is replaced by the level of the saddle. -/
def levelPleat (c : ℂ → ℝ) (q : ℂ × ℝ) : ℝ := mixedLevel c q.1 + (q.2 - quickAngle q.2)

/-- The folds are taken away off a disc around the saddle. -/
def lowPleat (c : ℂ → ℝ) (q : ℂ × ℝ) : ℝ :=
  levelPleat c q + rimBump 31 3000 1 q.1 * (lowFold q.1 q.2 - (q.2 - quickAngle q.2))

/-- The surface is flat off the disc. -/
def flatPleat (c : ℂ → ℝ) (q : ℂ × ℝ) : ℝ :=
  lowPleat c q - rimBump 30 1500 1 q.1 *
    smoothTransition (332 * saddleDist q.1 + 316 * saddleLevel q.1 - 2) * mixedLevel c q.1

/-! ### The functions are smooth -/

theorem contDiff_saddleLevel : ContDiff ℝ ∞ saddleLevel := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  exact ((contDiff_cos.comp (contDiff_const.mul h1)).sub
    (contDiff_cos.comp (contDiff_const.mul h2))).div_const 2

theorem contDiff_saddleDist : ContDiff ℝ ∞ saddleDist := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  exact ((contDiff_const.add (contDiff_cos.comp (contDiff_const.mul h1))).add
    (contDiff_cos.comp (contDiff_const.mul h2))).div_const 2

theorem contDiff_rimBump (a b e : ℝ) : ContDiff ℝ ∞ (rimBump a b e) :=
  (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_saddleDist))).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul
      (contDiff_const.sub (contDiff_saddleLevel.pow 2))).sub contDiff_const))

theorem contDiff_lowFold : ContDiff ℝ ∞ fun q : ℂ × ℝ => lowFold q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => saddleDist q.1 := contDiff_saddleDist.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ => smoothTransition (4 * saddleDist q.1 - 2) :=
    smoothTransition.contDiff.comp (by fun_prop)
  unfold lowFold
  fun_prop

section Rimmed

variable {c : ℂ → ℝ} (hc : IsRimmed c)

include hc

theorem IsRimmed.contDiffOn_mixedLevel : ContDiffOn ℝ ∞ (mixedLevel c) markedPlane :=
  hc.contDiffOn.add ((contDiff_rimBump _ _ _).contDiffOn.mul
    (contDiff_saddleLevel.contDiffOn.sub hc.contDiffOn))

theorem IsRimmed.contDiffOn_foldedPleat :
    ContDiffOn ℝ ∞ (foldedPleat c) {q : ℂ × ℝ | q.1 ∈ markedPlane} :=
  (hc.contDiffOn.comp contDiffOn_fst fun _ hq => hq).add
    (contDiff_snd.sub (contDiff_quickAngle.comp contDiff_snd)).contDiffOn

theorem IsRimmed.contDiffOn_levelPleat :
    ContDiffOn ℝ ∞ (levelPleat c) {q : ℂ × ℝ | q.1 ∈ markedPlane} :=
  (hc.contDiffOn_mixedLevel.comp contDiffOn_fst fun _ hq => hq).add
    (contDiff_snd.sub (contDiff_quickAngle.comp contDiff_snd)).contDiffOn

theorem IsRimmed.contDiffOn_lowPleat :
    ContDiffOn ℝ ∞ (lowPleat c) {q : ℂ × ℝ | q.1 ∈ markedPlane} :=
  hc.contDiffOn_levelPleat.add (((contDiff_rimBump _ _ _).comp contDiff_fst).mul
    (contDiff_lowFold.sub (contDiff_snd.sub (contDiff_quickAngle.comp contDiff_snd)))).contDiffOn

theorem IsRimmed.contDiffOn_flatPleat :
    ContDiffOn ℝ ∞ (flatPleat c) {q : ℂ × ℝ | q.1 ∈ markedPlane} := by
  have h1 : ContDiff ℝ ∞ fun z =>
      smoothTransition (332 * saddleDist z + 316 * saddleLevel z - 2) :=
    smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_saddleDist).add
      (contDiff_const.mul contDiff_saddleLevel)).sub contDiff_const)
  exact hc.contDiffOn_lowPleat.sub ((((contDiff_rimBump _ _ _).comp contDiff_fst).mul
    (h1.comp contDiff_fst)).contDiffOn.mul
      (hc.contDiffOn_mixedLevel.comp contDiffOn_fst fun _ hq => hq))

end Rimmed

/-! ### The functions live on the torus -/

theorem saddleLevel_add (z : ℂ) (m n : ℤ) : saddleLevel (z + ⟨m, n⟩) = saddleLevel z := by
  simp only [saddleLevel, Complex.add_re, Complex.add_im, mul_add]
  rw [mul_comm (2 * π) (m : ℝ), mul_comm (2 * π) (n : ℝ), cos_add_int_mul_two_pi,
    cos_add_int_mul_two_pi]

theorem saddleDist_add (z : ℂ) (m n : ℤ) : saddleDist (z + ⟨m, n⟩) = saddleDist z := by
  simp only [saddleDist, Complex.add_re, Complex.add_im, mul_add]
  rw [mul_comm (2 * π) (m : ℝ), mul_comm (2 * π) (n : ℝ), cos_add_int_mul_two_pi,
    cos_add_int_mul_two_pi]

section Torus

variable {c : ℂ → ℝ} (hc : IsRimmed c) {z : ℂ} (hz : z ∈ markedPlane) (m n : ℤ) (t : ℝ)

include hc hz

theorem IsRimmed.mixedLevel_add : mixedLevel c (z + ⟨m, n⟩) = mixedLevel c z := by
  rw [mixedLevel, mixedLevel, rimBump, rimBump, saddleLevel_add, saddleDist_add, hc.add_eq m n hz]

theorem IsRimmed.foldedPleat_add : foldedPleat c (z + ⟨m, n⟩, t) = foldedPleat c (z, t) := by
  rw [foldedPleat, foldedPleat, hc.add_eq m n hz]

theorem IsRimmed.levelPleat_add : levelPleat c (z + ⟨m, n⟩, t) = levelPleat c (z, t) := by
  rw [levelPleat, levelPleat, hc.mixedLevel_add hz m n]

theorem IsRimmed.lowPleat_add : lowPleat c (z + ⟨m, n⟩, t) = lowPleat c (z, t) := by
  simp only [lowPleat, hc.levelPleat_add hz m n, rimBump, lowFold, saddleLevel_add, saddleDist_add]

theorem IsRimmed.flatPleat_add : flatPleat c (z + ⟨m, n⟩, t) = flatPleat c (z, t) := by
  simp only [flatPleat, hc.lowPleat_add hz m n, rimBump, saddleLevel_add, saddleDist_add,
    hc.mixedLevel_add hz m n]

end Torus

end FurtherProofs.PropertyP
