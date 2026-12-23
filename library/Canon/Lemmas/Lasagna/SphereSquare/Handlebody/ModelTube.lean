/-
A symmetric zero-framed tube of the complex Hopf link.
-/
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.HopfTubeLinking
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Lasagna.SphereSquare.Coordinates

/-!
# The model tube of the 0-framed Hopf link

In `ℂ²` the first solid torus is `(t, b) ↦ (√(1 + |b|²) e^{it}, b) / √(1 + 2|b|²)`, which fills
the part `|w| < |z|` of the sphere, and the second is this one with the coordinates exchanged.
Both parallels are unlinked from their components.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.modelTube`: the tube.
* `Lasagna.SphereSquare.Handlebody.complexCoords_modelTube_zero`,
  `Lasagna.SphereSquare.Handlebody.complexCoords_modelTube_one`: its coordinates.
* `Lasagna.SphereSquare.Handlebody.sphereLinkingNumber_modelTube`: it is 0-framed.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube Kirby

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The width of the first coordinate, as a function of `N = |b|²`. -/
def widthFst (N : ℝ) : ℝ := √((1 + N) / (1 + 2 * N))

/-- The width of the second coordinate, as a function of `N = |b|²`. -/
def widthSnd (N : ℝ) : ℝ := (√(1 + 2 * N))⁻¹

/-- The first width is positive. -/
theorem widthFst_pos {N : ℝ} (hN : 0 ≤ N) : 0 < widthFst N :=
  Real.sqrt_pos.2 (by positivity)

/-- The second width is positive. -/
theorem widthSnd_pos {N : ℝ} (hN : 0 ≤ N) : 0 < widthSnd N :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The two solid tori as maps into `ℝ⁴`. -/
def modelTubeFun (i : Fin 2) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then tubeFun 0 (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) 1 p.2)
  else coTubeFun (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) 1 p.2)

/-- The first solid torus. -/
theorem modelTubeFun_zero (p : ℝ × ℂ) :
    modelTubeFun 0 p = tubeFun 0 (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) 1 p.2) :=
  if_pos rfl

/-- The second solid torus. -/
theorem modelTubeFun_one (p : ℝ × ℂ) :
    modelTubeFun 1 p = coTubeFun (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) 1 p.2) :=
  if_neg (by decide)

/-- The solid tori are smooth. -/
theorem contDiff_modelTubeFun (i : Fin 2) : ContDiff ℝ ∞ (modelTubeFun i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [funext modelTubeFun_zero]
    exact contDiff_comp_univBall (contDiff_tubeFun 0) _
  · rw [funext modelTubeFun_one]
    exact contDiff_comp_univBall contDiff_coTubeFun _

/-- The differentials of the solid tori are injective. -/
theorem fderiv_modelTubeFun_injective (i : Fin 2) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (modelTubeFun i) p) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [funext modelTubeFun_zero]
    exact fderiv_comp_univBall_injective (contDiff_tubeFun 0) one_pos p
      (fderiv_tubeFun_injective 0 _)
  · rw [funext modelTubeFun_one]
    exact fderiv_comp_univBall_injective contDiff_coTubeFun one_pos p
      (fderiv_coTubeFun_injective _)

/-- The solid tori lie on the unit sphere. -/
theorem modelTubeFun_mem_sphere (i : Fin 2) (p : ℝ × ℂ) :
    modelTubeFun i p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [modelTubeFun_zero]
    exact tubeFun_mem_sphere 0 _
  · rw [modelTubeFun_one]
    exact coTubeFun_mem_sphere _

/-- The solid tori have period `2π`. -/
theorem modelTubeFun_add_two_pi (i : Fin 2) (t : ℝ) (w : ℂ) :
    modelTubeFun i (t + 2 * Real.pi, w) = modelTubeFun i (t, w) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [modelTubeFun_zero, modelTubeFun_zero]
    exact tubeFun_add_two_pi 0 t _
  · rw [modelTubeFun_one, modelTubeFun_one]
    exact coTubeFun_add_two_pi t _

/-- The two solid tori are disjoint. -/
theorem modelTubeFun_zero_ne_one (p q : ℝ × ℂ) : modelTubeFun 0 p ≠ modelTubeFun 1 q := by
  intro h
  rw [modelTubeFun_zero, modelTubeFun_one] at h
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) 1 p.2
  set v' := OpenPartialHomeomorph.univBall (0 : ℂ) 1 q.2
  have hv : ‖v‖ < 1 := norm_univBall_lt one_pos p.2
  have hv' : ‖v'‖ < 1 := norm_univBall_lt one_pos q.2
  have hz : (rho (p.1, v))⁻¹ = (rho (q.1, v'))⁻¹ * ‖v'‖ := by
    rw [← norm_zCoord_tubeFun 0 (p.1, v), ← norm_zCoord_coTubeFun (q.1, v'), h]
  have hw : (rho (p.1, v))⁻¹ * ‖v‖ = (rho (q.1, v'))⁻¹ := by
    rw [← norm_wCoord_tubeFun 0 (p.1, v), ← norm_wCoord_coTubeFun (q.1, v'), h]
  have hpos : 0 < (rho (q.1, v'))⁻¹ := inv_pos.2 (rho_pos _)
  have hprod : ‖v'‖ * ‖v‖ < 1 := by nlinarith [norm_nonneg v, norm_nonneg v']
  have h3 : (rho (q.1, v'))⁻¹ * (‖v'‖ * ‖v‖) = (rho (q.1, v'))⁻¹ := by
    rw [← mul_assoc, ← hz, hw]
  nlinarith

/-- Points of the solid tori with one image have one disc coordinate. -/
theorem modelTubeFun_injective (i j : Fin 2) (s t : ℝ) (w w' : ℂ)
    (h : modelTubeFun i (s, w) = modelTubeFun j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    rw [modelTubeFun_zero, modelTubeFun_zero] at h
    obtain ⟨h1, h2⟩ := tubeFun_injective 0 h
    exact ⟨rfl, ThinTube.injective_univBall h1, h2⟩
  · exact fun h => absurd h (modelTubeFun_zero_ne_one _ _)
  · exact fun h => absurd h.symm (modelTubeFun_zero_ne_one _ _)
  · intro h
    rw [modelTubeFun_one, modelTubeFun_one] at h
    obtain ⟨h1, h2⟩ := coTubeFun_injective h
    exact ⟨rfl, ThinTube.injective_univBall h1, h2⟩

/-- The cores are those of the complex Hopf link. -/
theorem modelTubeFun_core (i : Fin 2) (t : ℝ) : modelTubeFun i (t, 0) = hopfTubeFun 0 i (t, 0) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [modelTubeFun_zero, hopfTubeFun_zero]
    simp only [OpenPartialHomeomorph.univBall_apply_zero]
  · rw [modelTubeFun_one, hopfTubeFun_one]
    simp only [OpenPartialHomeomorph.univBall_apply_zero]

/-- The symmetric tube of the complex Hopf link. -/
def modelTube : Knot.Tube complexHopf where
  toFun i := Set.codRestrict (modelTubeFun i) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (modelTubeFun_mem_sphere i)
  contMDiff' i := contMDiff_codRestrict (contDiff_modelTubeFun i) (modelTubeFun_mem_sphere i)
  periodic' i t w := Subtype.ext (modelTubeFun_add_two_pi i t w)
  mfderiv_injective' i p := mfderiv_codRestrict_injective (contDiff_modelTubeFun i)
    (modelTubeFun_mem_sphere i) p (fderiv_modelTubeFun_injective i p)
  injective' i j s t w w' h := modelTubeFun_injective i j s t w w' (congrArg Subtype.val h)
  core' i t := Subtype.ext (modelTubeFun_core i t)

/-- The point underlying a point of the model tube. -/
theorem coe_modelTube (i : Fin 2) (p : ℝ × ℂ) :
    (modelTube i p : EuclideanSpace ℝ (Fin 4)) = modelTubeFun i p :=
  rfl

/-- Dividing the disc of the great circle's tube by the unit disc's widths. -/
theorem inv_rho_univBall (t : ℝ) (b : ℂ) :
    (rho (t, OpenPartialHomeomorph.univBall (0 : ℂ) 1 b))⁻¹ = widthFst (Complex.normSq b) ∧
      (rho (t, OpenPartialHomeomorph.univBall (0 : ℂ) 1 b))⁻¹ • OpenPartialHomeomorph.univBall
        (0 : ℂ) 1 b = widthSnd (Complex.normSq b) • b := by
  have hN : 0 ≤ Complex.normSq b := Complex.normSq_nonneg b
  have hb : ‖b‖ ^ 2 = Complex.normSq b := Complex.sq_norm b
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) 1 b = (√(1 + Complex.normSq b))⁻¹ • b := by
    rw [Knot.univBall_zero_apply one_pos, one_mul, hb]
  have hr : rho (t, OpenPartialHomeomorph.univBall (0 : ℂ) 1 b) =
      √((1 + 2 * Complex.normSq b) / (1 + Complex.normSq b)) := by
    unfold rho
    congr 1
    rw [e, norm_smul, mul_pow, hb, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  constructor
  · rw [hr, widthFst, ← Real.sqrt_inv, inv_div]
  · rw [hr, e, smul_smul, widthSnd, ← mul_inv, ← Real.sqrt_mul (by positivity),
      div_mul_cancel₀ _ (by positivity : (1 + Complex.normSq b : ℝ) ≠ 0)]

/-- The coordinates of the first solid torus. -/
theorem complexCoords_modelTube_zero (t : ℝ) (b : ℂ) :
    complexCoords (modelTube 0 (t, b) : EuclideanSpace ℝ (Fin 4)) =
      (widthFst (Complex.normSq b) • Complex.exp (t * Complex.I),
        widthSnd (Complex.normSq b) • b) := by
  obtain ⟨h1, h2⟩ := inv_rho_univBall t b
  rw [coe_modelTube, modelTubeFun_zero]
  refine Prod.ext ?_ ?_
  · refine (show _ = zCoord _ from rfl).trans ?_
    rw [zCoord_tubeFun, h1, Complex.real_smul]
  · refine (show _ = wCoord _ from rfl).trans ?_
    rw [wCoord_tubeFun, ← h2, Complex.real_smul]
    simp [twist, mul_comm]

/-- The coordinates of the second solid torus. -/
theorem complexCoords_modelTube_one (t : ℝ) (b : ℂ) :
    complexCoords (modelTube 1 (t, b) : EuclideanSpace ℝ (Fin 4)) =
      (widthSnd (Complex.normSq b) • b,
        widthFst (Complex.normSq b) • Complex.exp (t * Complex.I)) := by
  obtain ⟨h1, h2⟩ := inv_rho_univBall t b
  rw [coe_modelTube, modelTubeFun_one]
  refine Prod.ext ?_ ?_
  · refine (show _ = zCoord _ from rfl).trans ?_
    rw [zCoord_coTubeFun, ← h2, Complex.real_smul]
  · refine (show _ = wCoord _ from rfl).trans ?_
    rw [wCoord_coTubeFun, h1]
    simp [Complex.real_smul]

/-- **The model tube is 0-framed.** -/
theorem sphereLinkingNumber_modelTube (i : Fin 2) :
    (modelTube.corePair i).sphereLinkingNumber 0 1 = 0 := by
  have h2 : √(1 + (1 : ℝ) ^ 2) = √2 := by norm_num
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have hs : (0 : ℂ) ≠ (((√3)⁻¹ : ℝ) : ℂ) := fun h => by
      simpa using (Complex.ofReal_eq_zero.1 h.symm)
    have e : (hopfTube 0).curvePair 0 0 0 (((√3)⁻¹ : ℝ) : ℂ) (Or.inr hs) =
        modelTube.corePair 0 := by
      refine Knot.Link.ext fun a t => Subtype.ext ?_
      show hopfTubeFun 0 (![0, 0] a) (t, ![0, (((√3)⁻¹ : ℝ) : ℂ)] a) =
        modelTubeFun 0 (t, ((a : ℕ) : ℂ))
      fin_cases a
      · simp [hopfTubeFun_zero, modelTubeFun_zero]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hopfTubeFun_zero,
          modelTubeFun_zero]
        refine congrArg (tubeFun 0) (Prod.ext rfl ?_)
        have h3 : (1 : ℝ) + (√3)⁻¹ ^ 2 = 4 / 3 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have h4 : √(4 / 3 : ℝ) = 2 / √3 := by
          rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [Knot.univBall_zero_apply Kirby.sqrt_two_pos', Knot.univBall_zero_apply one_pos,
          Nat.cast_one, norm_one, h2, Complex.norm_real, Real.norm_eq_abs, sq_abs, h3, h4,
          Complex.real_smul, Complex.real_smul, mul_one, ← Complex.ofReal_mul]
        congr 1
        field_simp
        rw [Real.sqrt_div_self, one_div]
    rw [← e, ((hopfTube 0).curvePair_isotopic_corePair 0 hs).sphereLinkingNumber_eq 0 1,
      sphereLinkingNumber_corePair_hopfTube]
    rfl
  · have hs : (0 : ℂ) ≠ (((√7)⁻¹ : ℝ) : ℂ) := fun h => by
      simpa using (Complex.ofReal_eq_zero.1 h.symm)
    have e : modelTube.curvePair 1 1 0 (((√7)⁻¹ : ℝ) : ℂ) (Or.inr hs) =
        (hopfTube 0).corePair 1 := by
      refine Knot.Link.ext fun a t => Subtype.ext ?_
      show modelTubeFun (![1, 1] a) (t, ![0, (((√7)⁻¹ : ℝ) : ℂ)] a) =
        hopfTubeFun 0 1 (t, ((a : ℕ) : ℂ))
      fin_cases a
      · simp [hopfTubeFun_one, modelTubeFun_one]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hopfTubeFun_one,
          modelTubeFun_one]
        refine congrArg coTubeFun (Prod.ext rfl ?_)
        have h3 : (1 : ℝ) + (√7)⁻¹ ^ 2 = 8 / 7 := by
          rw [inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have h4 : √(8 / 7 : ℝ) = 2 * √2 / √7 := by
          rw [Real.sqrt_div (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        rw [Knot.univBall_zero_apply (by norm_num : (0 : ℝ) < 1 / 2),
          Knot.univBall_zero_apply one_pos, Nat.cast_one, norm_one, h2, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, h3, h4, Complex.real_smul, Complex.real_smul, mul_one,
          ← Complex.ofReal_mul]
        congr 1
        field_simp
    rw [← (modelTube.curvePair_isotopic_corePair 1 hs).sphereLinkingNumber_eq 0 1, e,
      sphereLinkingNumber_corePair_hopfTube]
    rfl

end Lasagna.SphereSquare.Handlebody
