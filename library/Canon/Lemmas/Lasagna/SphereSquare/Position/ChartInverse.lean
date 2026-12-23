/-
Inverses of the complex charts of the product of two spheres.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Inverses of the charts of `S² × S²`

The three charts of `Lasagna.SphereSquare` have smooth left inverses given by explicit formulas
in the coordinates of `ℝ³ × ℝ³`.  Hence they are injective local diffeomorphisms with open
images.

## Main definitions

* `Lasagna.SphereSquare.northCoord`, `Lasagna.SphereSquare.southCoord`: stereographic coordinates.
* `Lasagna.SphereSquare.plainCoords`, `Lasagna.SphereSquare.fibreEndCoords`,
  `Lasagna.SphereSquare.sectionEndCoords`: the left inverses of the three charts.

## Main results

* `Lasagna.SphereSquare.isLocalDiffeomorph_plainChart`,
  `Lasagna.SphereSquare.isLocalDiffeomorph_fibreEndChart`,
  `Lasagna.SphereSquare.isLocalDiffeomorph_sectionEndChart`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set Function

noncomputable section

namespace Lasagna.SphereSquare

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The horizontal part `P₀ + i P₁` of a vector of three-space, as a complex number. -/
def horizontal (P : E3) : ℂ := (P 0 : ℂ) + (P 1 : ℂ) * Complex.I

/-- The stereographic coordinate from the north pole: `x` at the point `(x : 1)`. -/
def northCoord (P : E3) : ℂ := horizontal P / ((1 - P 2 : ℝ) : ℂ)

/-- The stereographic coordinate from the south pole: `ξ` at the point `(1 : ξ)`. -/
def southCoord (P : E3) : ℂ := conj (horizontal P) / ((1 + P 2 : ℝ) : ℂ)

/-- The coordinates of a point in the chart along `{north} × S²`. -/
def fibreEndCoords (P : E3 × E3) : ℂ × ℂ := (southCoord P.1, southCoord P.2)

/-- The coordinates of a point in the plain chart. -/
def plainCoords (P : E3 × E3) : ℂ × ℂ :=
  let x := northCoord P.1
  let c := horizontal P.2
  (x, (c + 2 * (P.2 2 : ℂ) * x - x * x * conj c) /
    ((1 - P.2 2 + 2 * (conj x * c).re + Complex.normSq x * (1 + P.2 2) : ℝ) : ℂ))

/-- The coordinates of a point in the chart along the antidiagonal. -/
def sectionEndCoords (P : E3 × E3) : ℂ × ℂ :=
  let x := northCoord P.1
  let c := horizontal P.2
  (x, (2 * (P.2 2 : ℂ) * conj x + conj c - conj x * conj x * c) /
    ((1 + P.2 2 - 2 * (x * conj c).re + Complex.normSq x * (1 - P.2 2) : ℝ) : ℂ))

/-- The horizontal part of a point given by homogeneous coordinates. -/
theorem horizontal_spherePoint {z : ℂ × ℂ} (hz : z ≠ 0) :
    horizontal (spherePoint z) =
      2 * (z.1 * conj z.2) / ((Complex.normSq z.1 + Complex.normSq z.2 : ℝ) : ℂ) := by
  rw [coe_spherePoint hz, horizontal, eq_comm, div_eq_inv_mul, ← Complex.ofReal_inv]
  apply Complex.ext <;> simp [projectiveVec]

/-- The height of a point given by homogeneous coordinates. -/
theorem height_spherePoint {z : ℂ × ℂ} (hz : z ≠ 0) :
    (spherePoint z : E3) 2 =
      (Complex.normSq z.1 - Complex.normSq z.2) / (Complex.normSq z.1 + Complex.normSq z.2) := by
  rw [coe_spherePoint hz]
  simp [projectiveVec, div_eq_inv_mul]

/-- The sum of the squared norms of nonzero homogeneous coordinates is positive. -/
theorem normSq_add_pos {z : ℂ × ℂ} (hz : z ≠ 0) :
    0 < Complex.normSq z.1 + Complex.normSq z.2 := by
  rw [← norm_projectiveVec]
  exact norm_pos_iff.2 (projectiveVec_ne_zero hz)

/-- The southern denominator at a point given by homogeneous coordinates. -/
theorem one_add_height {z : ℂ × ℂ} (hz : z ≠ 0) :
    1 + (spherePoint z : E3) 2 =
      2 * Complex.normSq z.1 / (Complex.normSq z.1 + Complex.normSq z.2) := by
  have := (normSq_add_pos hz).ne'
  rw [height_spherePoint hz]
  field_simp
  ring

/-- The northern denominator at a point given by homogeneous coordinates. -/
theorem one_sub_height {z : ℂ × ℂ} (hz : z ≠ 0) :
    1 - (spherePoint z : E3) 2 =
      2 * Complex.normSq z.2 / (Complex.normSq z.1 + Complex.normSq z.2) := by
  have := (normSq_add_pos hz).ne'
  rw [height_spherePoint hz]
  field_simp
  ring

/-- The northern coordinate of `(z₀ : z₁)`. -/
theorem northCoord_spherePoint {z : ℂ × ℂ} (h : z.2 ≠ 0) :
    northCoord (spherePoint z) = z.1 / z.2 := by
  have hz : z ≠ 0 := fun e => h (congrArg Prod.snd e)
  have hn : ((Complex.normSq z.1 + Complex.normSq z.2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (normSq_add_pos hz).ne'
  rw [northCoord, horizontal_spherePoint hz, one_sub_height hz, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.normSq_eq_conj_mul_self (z := z.2)]
  have hc : conj z.2 ≠ 0 := by simpa using h
  field_simp

/-- The southern coordinate of `(z₀ : z₁)`. -/
theorem southCoord_spherePoint {z : ℂ × ℂ} (h : z.1 ≠ 0) :
    southCoord (spherePoint z) = z.2 / z.1 := by
  have hz : z ≠ 0 := fun e => h (congrArg Prod.fst e)
  have hn : ((Complex.normSq z.1 + Complex.normSq z.2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (normSq_add_pos hz).ne'
  rw [southCoord, horizontal_spherePoint hz, one_add_height hz, map_div₀, map_mul, map_mul,
    Complex.conj_conj, map_ofNat, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.normSq_eq_conj_mul_self (z := z.1)]
  have hc : conj z.1 ≠ 0 := by simpa using h
  field_simp

/-- A pair `(x, 1)` is not zero. -/
theorem mk_one_ne_zero (x : ℂ) : (x, (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

/-- A pair `(1, x)` is not zero. -/
theorem one_mk_ne_zero (x : ℂ) : ((1 : ℂ), x) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)

/-- The denominator of the coordinates along the antidiagonal at a point `(a : b)`. -/
theorem sectionDen_spherePoint {a b : ℂ} (hz : (a, b) ≠ (0 : ℂ × ℂ)) (x : ℂ) :
    1 + (spherePoint (a, b) : E3) 2 - 2 * (x * conj (horizontal (spherePoint (a, b)))).re +
        Complex.normSq x * (1 - (spherePoint (a, b) : E3) 2) =
      2 * Complex.normSq (a - x * b) / (Complex.normSq a + Complex.normSq b) := by
  have hn := (normSq_add_pos hz).ne'
  rw [one_add_height hz, one_sub_height hz, horizontal_spherePoint hz]
  simp only [map_div₀, map_mul, Complex.conj_conj, map_ofNat, Complex.conj_ofReal, ← mul_div_assoc,
    Complex.div_ofReal_re]
  field_simp
  simp [Complex.normSq_apply]
  ring

/-- The denominator of the plain coordinates at a point `(a : b)`. -/
theorem plainDen_spherePoint {a b : ℂ} (hz : (a, b) ≠ (0 : ℂ × ℂ)) (x : ℂ) :
    1 - (spherePoint (a, b) : E3) 2 + 2 * (conj x * horizontal (spherePoint (a, b))).re +
        Complex.normSq x * (1 + (spherePoint (a, b) : E3) 2) =
      2 * Complex.normSq (b + conj x * a) / (Complex.normSq a + Complex.normSq b) := by
  have hn := (normSq_add_pos hz).ne'
  rw [one_add_height hz, one_sub_height hz, horizontal_spherePoint hz]
  simp only [← mul_div_assoc, Complex.div_ofReal_re]
  field_simp
  simp [Complex.normSq_apply]
  ring

/-- `1 + |x|²` as a complex number does not vanish. -/
theorem one_add_mul_conj_ne_zero (x : ℂ) : 1 + x * conj x ≠ 0 := by
  intro h
  rw [Complex.mul_conj] at h
  have := congrArg Complex.re h
  simp at this
  linarith [Complex.normSq_nonneg x]

/-- The coordinates along the antidiagonal undo the chart. -/
theorem sectionEndCoords_sectionEndChart (z : ℂ × ℂ) :
    sectionEndCoords ((sectionEndChart z).1, (sectionEndChart z).2) = z := by
  obtain ⟨x, v⟩ := z
  have hz := sectionEndChart_snd_ne_zero x v
  have hx : northCoord (spherePoint (x, 1)) = x := by
    rw [northCoord_spherePoint one_ne_zero, div_one]
  have hd : 1 + x * v - x * (v - conj x) = 1 + x * conj x := by ring
  simp only [sectionEndCoords, sectionEndChart, hx, sectionDen_spherePoint hz, hd]
  refine Prod.ext rfl ?_
  rw [horizontal_spherePoint hz, height_spherePoint hz]
  have hn : ((Complex.normSq (1 + x * v) + Complex.normSq (v - conj x) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (normSq_add_pos hz).ne'
  have h1 := one_add_mul_conj_ne_zero x
  have h2 : conj (1 + x * conj x) ≠ 0 := (map_ne_zero _).2 h1
  dsimp only
  generalize Complex.normSq _ + Complex.normSq _ = N at hn ⊢
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_conj,
    Complex.normSq_eq_conj_mul_self] at hn ⊢
  field_simp
  simp only [map_add, map_sub, map_mul, map_one, Complex.conj_conj]
  ring

/-- The plain coordinates undo the plain chart. -/
theorem plainCoords_plainChart (z : ℂ × ℂ) :
    plainCoords ((plainChart z).1, (plainChart z).2) = z := by
  obtain ⟨x, y⟩ := z
  have hz := plainChart_snd_ne_zero x y
  have hx : northCoord (spherePoint (x, 1)) = x := by
    rw [northCoord_spherePoint one_ne_zero, div_one]
  have hd : 1 - conj x * y + conj x * (y + x) = 1 + x * conj x := by ring
  simp only [plainCoords, plainChart, hx, plainDen_spherePoint hz, hd]
  refine Prod.ext rfl ?_
  rw [horizontal_spherePoint hz, height_spherePoint hz]
  have hn : ((Complex.normSq (y + x) + Complex.normSq (1 - conj x * y) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (normSq_add_pos hz).ne'
  have h1 := one_add_mul_conj_ne_zero x
  have h2 : conj (1 + x * conj x) ≠ 0 := (map_ne_zero _).2 h1
  dsimp only
  generalize Complex.normSq _ + Complex.normSq _ = N at hn ⊢
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_conj,
    Complex.normSq_eq_conj_mul_self] at hn ⊢
  field_simp
  simp only [map_add, map_sub, map_mul, map_one, Complex.conj_conj]
  ring

/-- The coordinates along `{north} × S²` undo the chart. -/
theorem fibreEndCoords_fibreEndChart (z : ℂ × ℂ) :
    fibreEndCoords ((fibreEndChart z).1, (fibreEndChart z).2) = z := by
  simp [fibreEndCoords, fibreEndChart, southCoord_spherePoint]

/-- The chart along `{north} × S²` is injective. -/
theorem fibreEndChart_injective : Injective fibreEndChart := fun a b h => by
  rw [← fibreEndCoords_fibreEndChart a, h, fibreEndCoords_fibreEndChart]

/-- The chart along the antidiagonal is injective. -/
theorem sectionEndChart_injective : Injective sectionEndChart := fun a b h => by
  rw [← sectionEndCoords_sectionEndChart a, h, sectionEndCoords_sectionEndChart]

/-- The horizontal part is smooth. -/
theorem contDiff_horizontal : ContDiff ℝ ∞ horizontal := by
  have h : ∀ i, ContDiff ℝ ∞ fun P : E3 => ((P i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))
  exact (h 0).add ((h 1).mul contDiff_const)

/-- The northern coordinate is smooth off the north pole. -/
theorem contDiffAt_northCoord {P : E3} (h : 1 - P 2 ≠ 0) : ContDiffAt ℝ ∞ northCoord P := by
  refine contDiff_horizontal.contDiffAt.mul (ContDiffAt.inv ?_ (Complex.ofReal_ne_zero.2 h))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp P
    (contDiffAt_const.sub (contDiff_piLp_apply (p := 2)).contDiffAt)

/-- The southern coordinate is smooth off the south pole. -/
theorem contDiffAt_southCoord {P : E3} (h : 1 + P 2 ≠ 0) : ContDiffAt ℝ ∞ southCoord P := by
  refine (Complex.conjCLE.contDiff.comp contDiff_horizontal).contDiffAt.mul
    (ContDiffAt.inv ?_ (Complex.ofReal_ne_zero.2 h))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp P
    (contDiffAt_const.add (contDiff_piLp_apply (p := 2)).contDiffAt)

/-- A smooth map into `S² × S²` with a left inverse that extends smoothly to `ℝ³ × ℝ³` near the
value is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_leftInverse {f : ℂ × ℂ → S2 × S2} {g : E3 × E3 → ℂ × ℂ}
    (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ f)
    (hgf : ∀ z, g ((f z).1, (f z).2) = z) {z : ℂ × ℂ}
    (hg : ContDiffAt ℝ ∞ g ((f z).1, (f z).2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ f z := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E3 × E3) ∞
      fun p : S2 × S2 => ((p.1 : E3), (p.2 : E3)) :=
    (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_snd)
  have hG : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ)
      (g ∘ fun p : S2 × S2 => ((p.1 : E3), (p.2 : E3))) (f z) :=
    (ContMDiffAt.comp (f z) hg.contMDiffAt (hi (f z))).mdifferentiableAt (by simp)
  have hid : (g ∘ fun p : S2 × S2 => ((p.1 : E3), (p.2 : E3))) ∘ f = id := funext hgf
  have hd := mfderiv_comp z hG ((hf z).mdifferentiableAt (by simp))
  rw [hid, mfderiv_id] at hd
  have hinj : Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) f z) := fun a b h => by
    exact (DFunLike.congr_fun hd a).trans ((congrArg (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ)
      (g ∘ fun p : S2 × S2 => ((p.1 : E3), (p.2 : E3))) (f z)) h).trans
        (DFunLike.congr_fun hd b).symm)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hf y)
    ⟨hinj, ?_⟩
  let L : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) f z
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hinj
  rw [Module.finrank_prod, Module.finrank_prod, Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- **The chart along `{north} × S²` is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_fibreEndChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ fibreEndChart := fun z => by
  refine isLocalDiffeomorphAt_of_leftInverse contMDiff_fibreEndChart
    fibreEndCoords_fibreEndChart ?_
  have h : ∀ w : ℂ, 1 + (spherePoint (1, w) : E3) 2 ≠ 0 := fun w => by
    rw [one_add_height (one_mk_ne_zero w)]
    have := normSq_add_pos (one_mk_ne_zero w)
    simp only [map_one] at this ⊢
    positivity
  exact (ContDiffAt.comp (f := Prod.fst) _ (contDiffAt_southCoord (h z.1)) contDiffAt_fst).prodMk
    (ContDiffAt.comp (f := Prod.snd) _ (contDiffAt_southCoord (h z.2)) contDiffAt_snd)

/-- The northern coordinate of the first factor is smooth at a point `((x : 1), q)`. -/
theorem contDiffAt_northCoord_fst (x : ℂ) (Q : E3) :
    ContDiffAt ℝ ∞ (fun P : E3 × E3 => northCoord P.1) ((spherePoint (x, 1) : E3), Q) := by
  refine ContDiffAt.comp (f := Prod.fst) _ (contDiffAt_northCoord ?_) contDiffAt_fst
  rw [one_sub_height (mk_one_ne_zero x)]
  have := normSq_add_pos (mk_one_ne_zero x)
  simp only [map_one] at this ⊢
  positivity

/-- **The chart along the antidiagonal is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_sectionEndChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ sectionEndChart := fun z => by
  refine isLocalDiffeomorphAt_of_leftInverse contMDiff_sectionEndChart
    sectionEndCoords_sectionEndChart ?_
  set P : E3 × E3 := ((sectionEndChart z).1, (sectionEndChart z).2)
  have hx : ContDiffAt ℝ ∞ (fun P : E3 × E3 => northCoord P.1) P :=
    contDiffAt_northCoord_fst z.1 _
  have hcj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hc : ContDiffAt ℝ ∞ (fun P : E3 × E3 => horizontal P.2) P :=
    (contDiff_horizontal.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun P : E3 × E3 => P.2 2) P :=
    ((contDiff_piLp_apply (p := 2)).comp contDiff_snd).contDiffAt
  refine hx.prodMk ?_
  refine (ContDiffAt.mul ?_ (ContDiffAt.inv ?_ ?_))
  · exact (((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp P h2)).mul
      (hcj.contDiffAt.comp P hx)).add (hcj.contDiffAt.comp P hc)).sub
      (((hcj.contDiffAt.comp P hx).mul (hcj.contDiffAt.comp P hx)).mul hc)
  · refine Complex.ofRealCLM.contDiff.contDiffAt.comp P (((contDiffAt_const.add h2).sub
      (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp P
        (hx.mul (hcj.contDiffAt.comp P hc))))).add (ContDiffAt.mul ?_ (contDiffAt_const.sub h2)))
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp P hx).mul
      (Complex.reCLM.contDiff.contDiffAt.comp P hx)).add
      ((Complex.imCLM.contDiff.contDiffAt.comp P hx).mul
        (Complex.imCLM.contDiff.contDiffAt.comp P hx))
  · have e : northCoord P.1 = z.1 := congrArg Prod.fst (sectionEndCoords_sectionEndChart z)
    have hz := sectionEndChart_snd_ne_zero z.1 z.2
    rw [e]
    refine Complex.ofReal_ne_zero.2 ?_
    simp only [P, sectionEndChart]
    rw [sectionDen_spherePoint hz]
    refine div_ne_zero (mul_ne_zero two_ne_zero ?_) (normSq_add_pos hz).ne'
    rw [show 1 + z.1 * z.2 - z.1 * (z.2 - conj z.1) = 1 + z.1 * conj z.1 by ring]
    exact Complex.normSq_eq_zero.not.2 (one_add_mul_conj_ne_zero _)

/-- **The plain chart is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_plainChart :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) ∞ plainChart := fun z => by
  refine isLocalDiffeomorphAt_of_leftInverse contMDiff_plainChart plainCoords_plainChart ?_
  set P : E3 × E3 := ((plainChart z).1, (plainChart z).2)
  have hx : ContDiffAt ℝ ∞ (fun P : E3 × E3 => northCoord P.1) P :=
    contDiffAt_northCoord_fst z.1 _
  have hcj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  have hc : ContDiffAt ℝ ∞ (fun P : E3 × E3 => horizontal P.2) P :=
    (contDiff_horizontal.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun P : E3 × E3 => P.2 2) P :=
    ((contDiff_piLp_apply (p := 2)).comp contDiff_snd).contDiffAt
  refine hx.prodMk ?_
  refine (ContDiffAt.mul ?_ (ContDiffAt.inv ?_ ?_))
  · exact (hc.add ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp P h2)).mul
      hx)).sub ((hx.mul hx).mul (hcj.contDiffAt.comp P hc))
  · refine Complex.ofRealCLM.contDiff.contDiffAt.comp P (((contDiffAt_const.sub h2).add
      (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp P
        ((hcj.contDiffAt.comp P hx).mul hc)))).add (ContDiffAt.mul ?_ (contDiffAt_const.add h2)))
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp P hx).mul
      (Complex.reCLM.contDiff.contDiffAt.comp P hx)).add
      ((Complex.imCLM.contDiff.contDiffAt.comp P hx).mul
        (Complex.imCLM.contDiff.contDiffAt.comp P hx))
  · have e : northCoord P.1 = z.1 := congrArg Prod.fst (plainCoords_plainChart z)
    have hz := plainChart_snd_ne_zero z.1 z.2
    rw [e]
    refine Complex.ofReal_ne_zero.2 ?_
    simp only [P, plainChart]
    rw [plainDen_spherePoint hz]
    refine div_ne_zero (mul_ne_zero two_ne_zero ?_) (normSq_add_pos hz).ne'
    rw [show 1 - conj z.1 * z.2 + conj z.1 * (z.2 + z.1) = 1 + z.1 * conj z.1 by ring]
    exact Complex.normSq_eq_zero.not.2 (one_add_mul_conj_ne_zero _)

/-- The images of the charts of open sets are open. -/
theorem isOpenMap_plainChart : IsOpenMap plainChart :=
  isLocalDiffeomorph_plainChart.isLocalHomeomorph.isOpenMap

end Lasagna.SphereSquare

end
