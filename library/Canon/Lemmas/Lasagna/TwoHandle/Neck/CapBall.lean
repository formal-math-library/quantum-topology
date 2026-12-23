/-
The reparametrised split ball whose plane completes the tip of a fold.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.AxisBoost
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The cap of the tip

The split ball on the side of the tip has a parametrisation that carries the flat disc to a disc
continuing the tip: a boost carries the disc to the plane through the seam, and a shear along the
axis, the identity on the sphere, moves it to a graph over the disc of the seam that is the cone
near the rim.  On the sphere this is a diffeomorphism that carries the round unknot to the link
of the side.

## Main definitions and results

* `Lasagna.FoldModel.capProfile`: the height of the disc as a function of the radius.
* `Lasagna.FoldModel.capBall`: the ball; `Lasagna.FoldModel.capSphere`: its change of sphere.
* `Lasagna.FoldModel.isMappedTo_capSphere`: the change carries the round unknot to the side link.
* `Lasagna.FoldModel.image_capBall_flatDisc`: the image of the flat disc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module

noncomputable section

namespace Lasagna.FoldModel

local instance : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The height of the seam on the sphere of the split ball. -/
def seamHeight : ℝ := √5 / 5

theorem seamHeight_bounds : 44 / 100 < seamHeight ∧ seamHeight < 45 / 100 := by
  have h := sq_sqrt_five
  have h0 := Real.sqrt_nonneg 5
  constructor <;> unfold seamHeight <;> nlinarith

theorem abs_seamHeight_lt_one : |seamHeight| < 1 := by
  obtain ⟨h1, h2⟩ := seamHeight_bounds
  rw [abs_of_pos (by linarith)]
  linarith

theorem seamHeight_sq : seamHeight ^ 2 = 1 / 5 := by
  unfold seamHeight; linear_combination (1 / 25 : ℝ) * sq_sqrt_five

/-- The radius of the seam on that sphere is twice its height. -/
theorem sqrt_one_sub_seamHeight_sq : √(1 - seamHeight ^ 2) = 2 * seamHeight := by
  rw [Real.sqrt_eq_iff_eq_sq (by linarith [seamHeight_sq]) (by linarith [seamHeight_bounds.1])]
  linarith [seamHeight_sq]

/-- The radius, made constant near the centre. -/
def capRamp (r : ℝ) : ℝ := 1 / 4 + (r - 1 / 4) * Real.smoothTransition (5 * r - 5 / 2)

theorem capRamp_of_le {r : ℝ} (h : r ≤ 1 / 2) : capRamp r = 1 / 4 := by
  rw [capRamp, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

theorem capRamp_of_ge {r : ℝ} (h : 7 / 10 ≤ r) : capRamp r = r := by
  rw [capRamp, Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem le_capRamp (r : ℝ) : 1 / 4 ≤ capRamp r := by
  rcases le_or_gt r (1 / 2) with h | h
  · rw [capRamp_of_le h]
  · unfold capRamp
    nlinarith [Real.smoothTransition.nonneg (5 * r - 5 / 2)]

theorem capRamp_mono {r s : ℝ} (h : r ≤ s) : capRamp r ≤ capRamp s := by
  rcases le_or_gt r (1 / 2) with hr | hr
  · rw [capRamp_of_le hr]; exact le_capRamp s
  · exact add_le_add le_rfl (mul_le_mul (by linarith)
      (Real.smoothTransition.monotone (by linarith)) (Real.smoothTransition.nonneg _)
      (by linarith))

theorem contDiff_capRamp_sqrt : ContDiff ℝ ∞ fun q : ℝ => capRamp (√q) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  rcases lt_or_ge q (1 / 4) with h | h
  · refine (contDiffAt_const (c := (1 : ℝ) / 4)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with p hp
    refine capRamp_of_le (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    linarith [mem_Iio.1 hp]
  · have hs : ContDiffAt ℝ ∞ Real.sqrt q := Real.contDiffAt_sqrt (by linarith)
    exact contDiffAt_const.add ((hs.sub contDiffAt_const).mul
      (Real.smoothTransition.contDiff.contDiffAt.comp q
        ((contDiffAt_const.mul hs).sub contDiffAt_const)))

/-- The height of the disc over the radius `r` in the coordinates of the split ball. -/
def capProfile (r : ℝ) : ℝ :=
  seamHeight - (4 * seamHeight ^ 2 - r ^ 2) / (2 * (2 * seamHeight + capRamp r))

theorem capProfile_den_pos (r : ℝ) : 0 < 2 * (2 * seamHeight + capRamp r) := by
  linarith [le_capRamp r, seamHeight_bounds.1]

theorem capProfile_of_ge {r : ℝ} (h : 7 / 10 ≤ r) : capProfile r = r / 2 := by
  have := (capProfile_den_pos r).ne'
  rw [capRamp_of_ge h] at this
  have e : (4 * seamHeight ^ 2 - r ^ 2) / (2 * (2 * seamHeight + r)) = seamHeight - r / 2 := by
    rw [div_eq_iff this]; ring
  rw [capProfile, capRamp_of_ge h, e]
  ring

theorem capProfile_rim : capProfile (2 * seamHeight) = seamHeight := by
  rw [capProfile_of_ge (by linarith [seamHeight_bounds.1])]; ring

/-- The disc rises towards the rim. -/
theorem capProfile_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) : capProfile r ≤ capProfile s := by
  rcases le_or_gt (7 / 10) r with h1 | h1
  · rw [capProfile_of_ge h1, capProfile_of_ge (h1.trans h)]; linarith
  have hk : (7 : ℝ) / 10 ≤ 2 * seamHeight := by linarith [seamHeight_bounds.1]
  have key : ∀ t, r ≤ t → t ≤ 2 * seamHeight → capProfile r ≤ capProfile t := fun t ht htk =>
    sub_le_sub_left (div_le_div₀ (by nlinarith) (by nlinarith) (capProfile_den_pos r)
      (by linarith [capRamp_mono ht])) _
  rcases le_or_gt s (2 * seamHeight) with h2 | h2
  · exact key s h h2
  · refine (key _ (by linarith) le_rfl).trans ?_
    rw [capProfile_rim, capProfile_of_ge (by linarith)]
    linarith

/-- The squared radius of a point about the axis. -/
def axisSq (z : Space) : ℝ := z 1 ^ 2 + z 2 ^ 2

theorem contDiff_axisSq : ContDiff ℝ ∞ axisSq :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)

theorem axisSq_nonneg (z : Space) : 0 ≤ axisSq z := by unfold axisSq; positivity

theorem contDiff_capProfile_sqrt_axisSq :
    ContDiff ℝ ∞ fun z : Space => capProfile (√(axisSq z)) := by
  have e : (fun z : Space => capProfile (√(axisSq z))) = fun z => seamHeight -
      (4 * seamHeight ^ 2 - axisSq z) / (2 * (2 * seamHeight + capRamp (√(axisSq z)))) :=
    funext fun z => by rw [capProfile, Real.sq_sqrt (axisSq_nonneg z)]
  rw [e]
  exact contDiff_const.sub ((contDiff_const.sub contDiff_axisSq).div
    (contDiff_const.mul (contDiff_const.add (contDiff_capRamp_sqrt.comp contDiff_axisSq)))
    fun z => (capProfile_den_pos _).ne')

/-- The strength of the shear. -/
def capCoeff (z : Space) : ℝ := -(1 / (2 * (2 * seamHeight + capRamp (√(axisSq z)))))

theorem abs_capCoeff_le (z : Space) : |capCoeff z| ≤ 100 / 226 := by
  have h := capProfile_den_pos (√(axisSq z))
  rw [capCoeff, abs_neg, abs_of_pos (by positivity), div_le_div_iff₀ h (by norm_num)]
  linarith [le_capRamp (√(axisSq z)), seamHeight_bounds.1]

theorem capCoeff_neg (z : Space) : capCoeff z < 0 := by
  rw [capCoeff, neg_lt_zero]
  exact div_pos one_pos (capProfile_den_pos _)

theorem contDiff_capCoeff : ContDiff ℝ ∞ capCoeff :=
  (contDiff_const.div (contDiff_const.mul (contDiff_const.add
    (contDiff_capRamp_sqrt.comp contDiff_axisSq))) fun _ => (capProfile_den_pos _).ne').neg

/-- The shear along the axis: the identity on the unit sphere. -/
def capShear (z : Space) : Space :=
  z + (capCoeff z * (1 - ‖z‖ ^ 2)) • EuclideanSpace.single 0 1

theorem capShear_apply (z : Space) :
    capShear z 0 = z 0 + capCoeff z * (1 - ‖z‖ ^ 2) ∧ capShear z 1 = z 1 ∧ capShear z 2 = z 2 ∧
      capShear z 3 = z 3 := by
  simp [capShear]

theorem contDiff_capShear : ContDiff ℝ ∞ capShear :=
  contDiff_id.add ((contDiff_capCoeff.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).smul
    contDiff_const)

theorem capCoeff_capShear (z : Space) : capCoeff (capShear z) = capCoeff z := by
  obtain ⟨-, h1, h2, -⟩ := capShear_apply z
  simp [capCoeff, axisSq, h1, h2]

/-- The shear is injective near the unit ball. -/
theorem capShear_injective {z w : Space} (hz : |z 0| ≤ 11 / 10) (hw : |w 0| ≤ 11 / 10)
    (h : capShear z = capShear w) : z = w := by
  obtain ⟨a0, a1, a2, a3⟩ := capShear_apply z
  obtain ⟨b0, b1, b2, b3⟩ := capShear_apply w
  rw [h] at a0 a1 a2 a3
  have hc : capCoeff z = capCoeff w := by rw [← capCoeff_capShear z, h, capCoeff_capShear]
  have e1 : z 1 = w 1 := a1.symm.trans b1
  have e2 : z 2 = w 2 := a2.symm.trans b2
  have e3 : z 3 = w 3 := a3.symm.trans b3
  have e : (z 0 - w 0) * (1 - capCoeff z * (z 0 + w 0)) = 0 := by
    have := a0.symm.trans b0
    rw [norm_sq z, norm_sq w, ← hc, e1, e2, e3] at this
    linear_combination this
  have hb : |capCoeff z * (z 0 + w 0)| < 1 := by
    rw [abs_mul]
    nlinarith [abs_capCoeff_le z, abs_nonneg (capCoeff z), abs_nonneg (z 0 + w 0),
      abs_add_le (z 0) (w 0)]
  have e0 : z 0 = w 0 := by
    rcases mul_eq_zero.1 e with h' | h'
    · linarith
    · linarith [le_abs_self (capCoeff z * (z 0 + w 0))]
  ext i
  fin_cases i <;> assumption

/-- The shear carries the unit ball onto itself. -/
theorem capShear_image : capShear '' closedBall 0 1 = closedBall 0 1 := by
  have hle : ∀ z : Space, ‖z‖ ≤ 1 ↔ z 0 ^ 2 ≤ 1 - (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := fun z => by
    rw [← sq_le_one_iff₀ (norm_nonneg z), norm_sq]
    constructor <;> intro h <;> linarith
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    have hc := abs_capCoeff_le z
    have hn : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    have hn0 := hn
    rw [norm_sq] at hn0
    obtain ⟨a0, a1, a2, a3⟩ := capShear_apply z
    rw [hle, a0, a1, a2, a3]
    set E := 1 - ‖z‖ ^ 2 with hE
    have hE0 : 0 ≤ E := by rw [hE]; linarith
    have hE1 : E ≤ 1 := by rw [hE]; nlinarith [norm_nonneg z]
    have hz0 : |z 0| ≤ 1 := (PiLp.norm_apply_le z (0 : Fin 4)).trans hz
    have hEt : E ≤ 1 - |z 0| ^ 2 := by
      rw [sq_abs, hE, norm_sq]; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    have hneg : 2 * z 0 * capCoeff z + capCoeff z ^ 2 * E ≤ 1 := by
      have h1 : z 0 * capCoeff z ≤ |z 0| * |capCoeff z| := (le_abs_self _).trans (abs_mul _ _).le
      have h2 : capCoeff z ^ 2 * E ≤ |capCoeff z| ^ 2 * (1 - |z 0| ^ 2) := by
        rw [sq_abs (capCoeff z)]
        exact mul_le_mul_of_nonneg_left hEt (sq_nonneg _)
      have hC := abs_nonneg (capCoeff z)
      have h3 : 0 ≤ (1 - |z 0|) * (|capCoeff z| * (2 - |capCoeff z| * (1 + |z 0|))) :=
        mul_nonneg (by linarith) (mul_nonneg hC (by nlinarith [abs_nonneg (z 0)]))
      nlinarith
    have : (2 * z 0 * capCoeff z + capCoeff z ^ 2 * E) * E ≤ E := mul_le_of_le_one_left hE0 hneg
    have hEe : E = 1 - (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) := by rw [hE, norm_sq]
    nlinarith
  · intro y hy
    rw [mem_closedBall_zero_iff] at hy
    set e := √(1 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) with he
    have hy2 := (hle y).1 hy
    have hsum : 0 ≤ 1 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by nlinarith
    have he2 : e ^ 2 = 1 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := Real.sq_sqrt hsum
    have hy0 : |y 0| ≤ e := by
      rw [← sq_abs] at hy2
      nlinarith [Real.sqrt_nonneg (1 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)), abs_nonneg (y 0)]
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (α := ℝ) (a := -e) (b := e)
      (f := fun t => t + capCoeff y * (e ^ 2 - t ^ 2))
      (by linarith [abs_nonneg (y 0)]) (by fun_prop)
      (show y 0 ∈ Icc _ _ by
        constructor <;> simp only [neg_sq, sub_self, mul_zero, add_zero] <;>
          linarith [neg_abs_le (y 0), le_abs_self (y 0)])
    refine ⟨!₂[t, y 1, y 2, y 3], mem_closedBall_zero_iff.2 ((hle _).2 ?_), ?_⟩
    · simp
      nlinarith [ht.1, ht.2]
    · have hc : capCoeff (!₂[t, y 1, y 2, y 3] : Space) = capCoeff y := by
        simp [capCoeff, axisSq]
      obtain ⟨a0, a1, a2, a3⟩ := capShear_apply !₂[t, y 1, y 2, y 3]
      rw [hc, norm_sq] at a0
      ext i
      fin_cases i <;> simp [a0, a1, a2, a3]
      linarith [show t + capCoeff y * (e ^ 2 - t ^ 2) = y 0 from hte,
        show capCoeff y * (e ^ 2 - t ^ 2) =
          capCoeff y * (1 - (t ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) by rw [he2]; ring]

/-- The rotation of the coordinates that puts the flat disc across the axis. -/
def capTurn : Space ≃ₗᵢ[ℝ] Space where
  toFun y := !₂[y 3, y 0, -y 1, y 2]
  invFun y := !₂[y 1, -y 2, y 3, y 0]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c y := by ext i; fin_cases i <;> simp
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq]
    simp
    ring

theorem capTurn_apply (y : Space) : capTurn y = !₂[y 3, y 0, -y 1, y 2] := rfl

theorem det_capTurn :
    LinearMap.det (capTurn.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, capTurn_apply,
    Fin.succAbove]
  norm_num

/-- The rotation and the boost: it carries the flat disc to the plane of the seam. -/
def capFlat (y : Space) : Space := Manifold.ballBoost seamHeight (capTurn y)

theorem capFlat_apply (y : Space) :
    capFlat y = !₂[(y 3 + seamHeight) / (1 + seamHeight * y 3),
      2 * seamHeight * y 0 / (1 + seamHeight * y 3),
      -(2 * seamHeight * y 1) / (1 + seamHeight * y 3),
      2 * seamHeight * y 2 / (1 + seamHeight * y 3)] := by
  rw [capFlat, Manifold.ballBoost_apply abs_seamHeight_lt_one, sqrt_one_sub_seamHeight_sq,
    capTurn_apply]
  simp [neg_div]

theorem capFlat_plane {y : Space} (h : y 3 = 0) :
    capFlat y = !₂[seamHeight, 2 * seamHeight * y 0, -(2 * seamHeight * y 1),
      2 * seamHeight * y 2] := by
  rw [capFlat_apply, h]
  simp

/-- The change of the sphere. -/
def capSphere : sphere (0 : Space) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : Space) 1 :=
  ({ toEquiv := Manifold.sphereEquiv capTurn
     contMDiff_toFun := (Manifold.contMDiff_sphereEquiv capTurn).of_le le_top
     contMDiff_invFun := (Manifold.contMDiff_sphereEquiv capTurn.symm).of_le le_top } :
    sphere (0 : Space) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : Space) 1).trans
      (Manifold.axisBoost abs_seamHeight_lt_one)

theorem coe_capSphere (p : sphere (0 : Space) 1) : (capSphere p : Space) = capFlat p := rfl

theorem preserves_capSphere :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) capSphere := by
  have h₁ : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv capTurn) :=
    (Manifold.contMDiff_sphereEquiv capTurn).of_le le_top
  have h := Manifold.Orientation.Preserves.comp (Manifold.preserves_axisBoost abs_seamHeight_lt_one)
    ((Manifold.preserves_sphereEquiv_iff 3 capTurn).2 (det_capTurn ▸ one_pos))
    ((Manifold.axisBoost abs_seamHeight_lt_one).mdifferentiable (by simp))
    (h₁.mdifferentiable (by simp))
  exact h

theorem capDenom_pos {y : Space} (hy : ‖y‖ < 103 / 100) : 0 < 1 + seamHeight * (capTurn y) 0 := by
  obtain ⟨h1, h2⟩ := seamHeight_bounds
  have h := (PiLp.norm_apply_le (capTurn y) (0 : Fin 4)).trans_lt
    ((capTurn.norm_map y).trans_lt hy)
  rw [Real.norm_eq_abs, abs_lt] at h
  nlinarith

theorem abs_capFlat_le {y : Space} (hy : ‖y‖ < 103 / 100) : |capFlat y 0| ≤ 11 / 10 := by
  obtain ⟨h1, h2⟩ := seamHeight_bounds
  have hd := capDenom_pos hy
  have h := (PiLp.norm_apply_le y (3 : Fin 4)).trans_lt hy
  rw [Real.norm_eq_abs, abs_lt] at h
  have hy3 : (capTurn y) 0 = y 3 := by simp [capTurn_apply]
  rw [hy3] at hd
  rw [capFlat_apply]
  simp only [Matrix.cons_val_zero]
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  constructor <;> nlinarith

theorem norm_capFlat_of_norm_eq_one {y : Space} (hy : ‖y‖ = 1) : ‖capFlat y‖ = 1 :=
  norm_eq_of_mem_sphere (capSphere ⟨y, mem_sphere_zero_iff_norm.2 hy⟩)

theorem capFlat_image : capFlat '' closedBall 0 1 = closedBall 0 1 := by
  have hsub : ∀ h : ℝ, |h| < 1 → ∀ z : Space, ‖z‖ ≤ 1 → ‖Manifold.ballBoost h z‖ ≤ 1 := by
    intro h hh z hz
    have hd := Manifold.denom_pos_of_norm_le hh hz
    have h1 := Manifold.norm_sq_ballBoost hh hd.ne'
    have h2 : 0 ≤ 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
    have : 0 ≤ 1 - ‖Manifold.ballBoost h z‖ ^ 2 :=
      h1 ▸ mul_nonneg (div_nonneg h2 (sq_nonneg _)) (by nlinarith [norm_nonneg z])
    nlinarith [norm_nonneg (Manifold.ballBoost h z)]
  have hh := abs_seamHeight_lt_one
  have hh' : |(-seamHeight)| < 1 := by rwa [abs_neg]
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    exact hsub _ hh _ ((capTurn.norm_map y).trans_le hy)
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨capTurn.symm (Manifold.ballBoost (-seamHeight) z), mem_closedBall_zero_iff.2
      ((capTurn.symm.norm_map _).trans_le (hsub _ hh' z hz)), ?_⟩
    rw [capFlat, capTurn.apply_symm_apply]
    have h := Manifold.ballBoost_neg_ballBoost hh' (Manifold.denom_pos_of_norm_le hh' hz).ne'
    rwa [neg_neg] at h

theorem det_fderiv_capShear_pos {z : Space} (hz : |z 0| ≤ 11 / 10) :
    0 < LinearMap.det (fderiv ℝ capShear z : Space →ₗ[ℝ] Space) := by
  set φ : Space → ℝ := fun y => capCoeff y * (1 - ‖y‖ ^ 2) with hφ
  have hφd : HasFDerivAt φ (fderiv ℝ φ z) z :=
    ((contDiff_capCoeff.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).differentiable
      (by simp) z).hasFDerivAt
  have h0 : fderiv ℝ φ z (EuclideanSpace.single 0 1) = -(2 * capCoeff z * z 0) := by
    have hl : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add z
    refine (hφd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
    have e : (φ ∘ fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
        fun t => capCoeff z * (1 - ((z 0 + t) ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) := by
      funext t
      simp [hφ, capCoeff, axisSq, norm_sq]
    rw [e]
    refine ((((((hasDerivAt_id (0 : ℝ)).const_add (z 0)).pow 2).add_const (z 1 ^ 2)).add_const
      (z 2 ^ 2)).add_const (z 3 ^ 2) |>.const_sub 1 |>.const_mul (capCoeff z)).congr_deriv ?_
    simp
    ring
  have hD : HasFDerivAt capShear (ContinuousLinearMap.id ℝ Space +
      (fderiv ℝ φ z).smulRight (EuclideanSpace.single 0 1)) z :=
    (hasFDerivAt_id z).add (hφd.smul_const _)
  rw [hD.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_of_isUpperTriangular]
  · have hb : |capCoeff z * z 0| < 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_capCoeff_le z, abs_nonneg (capCoeff z), abs_nonneg (z 0)]
    simp [Fin.prod_univ_four, LinearMap.toMatrix_apply, h0]
    linarith [le_abs_self (capCoeff z * z 0)]
  · intro i j (hij : j < i)
    fin_cases i <;> fin_cases j <;> simp_all [LinearMap.toMatrix_apply]

theorem contDiffAt_capFlat {y : Space} (hy : ‖y‖ < 103 / 100) : ContDiffAt ℝ ∞ capFlat y :=
  (Manifold.contDiffAt_ballBoost abs_seamHeight_lt_one (capDenom_pos hy).ne').comp y
    capTurn.contDiff.contDiffAt

/-- The parametrisation of the split ball by which its flat disc completes the tip. -/
def capMap (y : Space) : Space := splitCentre true + (1 / 4 : ℝ) • capShear (capFlat y)

theorem contDiffAt_capMap {y : Space} (hy : ‖y‖ < 103 / 100) : ContDiffAt ℝ ∞ capMap y :=
  contDiffAt_const.add
    ((contDiff_capShear.contDiffAt.comp y (contDiffAt_capFlat hy)).const_smul _)

theorem injOn_capMap : InjOn capMap (ball 0 (103 / 100)) := fun y hy y' hy' h => by
  rw [mem_ball_zero_iff] at hy hy'
  have h1 := capShear_injective (abs_capFlat_le hy) (abs_capFlat_le hy')
    (smul_right_injective Space (by norm_num : (1 / 4 : ℝ) ≠ 0) (add_left_cancel h))
  have h2 := congrArg (Manifold.ballBoost (-seamHeight)) h1
  simp only [capFlat] at h2
  rw [Manifold.ballBoost_neg_ballBoost abs_seamHeight_lt_one (capDenom_pos hy).ne',
    Manifold.ballBoost_neg_ballBoost abs_seamHeight_lt_one (capDenom_pos hy').ne'] at h2
  exact capTurn.injective h2

theorem det_fderiv_capMap_pos {y : Space} (hy : ‖y‖ < 103 / 100) :
    0 < LinearMap.det (fderiv ℝ capMap y : Space →ₗ[ℝ] Space) := by
  have hT : HasFDerivAt capTurn (capTurn.toContinuousLinearEquiv : Space →L[ℝ] Space) y :=
    capTurn.toContinuousLinearEquiv.hasFDerivAt
  have hB := ((Manifold.contDiffAt_ballBoost abs_seamHeight_lt_one
    (capDenom_pos hy).ne').differentiableAt (by simp)).hasFDerivAt
  have hS := (contDiff_capShear.differentiable (by simp) (capFlat y)).hasFDerivAt
  have h : HasFDerivAt capMap ((1 / 4 : ℝ) • (fderiv ℝ capShear (capFlat y)).comp
      ((fderiv ℝ (Manifold.ballBoost seamHeight) (capTurn y)).comp
        (capTurn.toContinuousLinearEquiv : Space →L[ℝ] Space))) y :=
    ((hS.comp y (hB.comp y hT)).const_smul (1 / 4 : ℝ)).const_add (splitCentre true)
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine mul_pos (by positivity) (mul_pos (det_fderiv_capShear_pos (abs_capFlat_le hy))
    (mul_pos (Manifold.det_fderiv_ballBoost_pos abs_seamHeight_lt_one (capDenom_pos hy)) ?_))
  exact det_capTurn ▸ one_pos

/-- **The split ball on the side of the tip, reparametrised.** -/
def capBall : Ball (Manifold.Orientation.euclidean 4) where
  toFun := capMap
  exists_open' := ⟨ball 0 (103 / 100), isOpen_ball, closedBall_subset_ball (by norm_num),
    fun y hy => (contDiffAt_capMap (mem_ball_zero_iff.1 hy)).contMDiffAt.contMDiffWithinAt,
    injOn_capMap, fun y hy => Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2
      ((det_fderiv_capMap_pos (mem_ball_zero_iff.1 hy)).trans_eq
        (Manifold.Orientation.basisFun_det_apply_single
          (fderiv ℝ capMap y : Space →ₗ[ℝ] Space)).symm),
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩

/-- It has the image of the split ball. -/
theorem image_capBall : capBall.image = closedBall (splitCentre true) (1 / 4) := by
  have e : capMap = (fun z => splitCentre true + (1 / 4 : ℝ) • z) ∘ (capShear ∘ capFlat) := rfl
  show capMap '' _ = _
  rw [e, image_comp, image_comp, capFlat_image, capShear_image]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [norm_smul] using hz
  · intro hx
    rw [mem_closedBall_iff_norm] at hx
    refine ⟨(4 : ℝ) • (x - splitCentre true), mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul]; norm_num; linarith
    · simp [smul_smul]

/-- On the sphere it is the split ball after the change of sphere. -/
theorem sphereMap_capBall (p : sphere (0 : Space) 1) :
    capBall.sphereMap p = splitCentre true + (1 / 4 : ℝ) • (capSphere p : Space) := by
  show splitCentre true + (1 / 4 : ℝ) • capShear (capFlat p) = _
  rw [coe_capSphere, capShear, norm_capFlat_of_norm_eq_one (norm_eq_of_mem_sphere p)]
  simp

/-- On the sphere the differential of the parametrisation keeps the outward side. -/
theorem inner_fderiv_capMap_pos (p : sphere (0 : Space) 1) {w : Space}
    (h : 0 < inner ℝ ((4 : ℝ) • fderiv ℝ capMap p w) (capSphere p : Space)) :
    0 < inner ℝ w (p : Space) := by
  have hh := abs_seamHeight_lt_one
  have hp1 : ‖(p : Space)‖ = 1 := norm_eq_of_mem_sphere p
  have hp : ‖(p : Space)‖ < 103 / 100 := by rw [hp1]; norm_num
  set G : Space → Space := fun y => capShear (capFlat y) with hG
  have hGd : DifferentiableAt ℝ G p := (contDiff_capShear.contDiffAt.comp _
    (contDiffAt_capFlat hp)).differentiableAt (by simp)
  have e4 : (4 : ℝ) • fderiv ℝ capMap p w = fderiv ℝ G p w := by
    have hm : HasFDerivAt capMap ((1 / 4 : ℝ) • fderiv ℝ G p) (p : Space) :=
      (hGd.hasFDerivAt.const_smul (1 / 4 : ℝ)).const_add (splitCentre true)
    rw [hm.fderiv]
    simp [smul_smul]
  have hGp : G p = (capSphere p : Space) := by
    rw [hG, coe_capSphere]
    simp [capShear, norm_capFlat_of_norm_eq_one hp1]
  set M : Space → ℝ := fun y => (1 - seamHeight ^ 2) / (1 + seamHeight * capTurn y 0) ^ 2 *
    (1 - 2 * capFlat y 0 * capCoeff (capFlat y) -
      capCoeff (capFlat y) ^ 2 * (1 - ‖capFlat y‖ ^ 2)) with hM
  have hkey : ∀ y : Space, ‖y‖ < 103 / 100 → 1 - ‖G y‖ ^ 2 = (1 - ‖y‖ ^ 2) * M y := fun y hy => by
    have hb : 1 - ‖capFlat y‖ ^ 2 =
        (1 - seamHeight ^ 2) / (1 + seamHeight * capTurn y 0) ^ 2 * (1 - ‖y‖ ^ 2) := by
      rw [capFlat, Manifold.norm_sq_ballBoost hh (capDenom_pos hy).ne', capTurn.norm_map]
    obtain ⟨a0, a1, a2, a3⟩ := capShear_apply (capFlat y)
    have hs : 1 - ‖G y‖ ^ 2 = (1 - ‖capFlat y‖ ^ 2) * (1 - 2 * capFlat y 0 * capCoeff (capFlat y) -
        capCoeff (capFlat y) ^ 2 * (1 - ‖capFlat y‖ ^ 2)) := by
      simp only [hG]
      rw [norm_sq, a0, a1, a2, a3, norm_sq (capFlat y)]
      ring
    rw [hs, hb]
    simp only [hM, hb]
    ring
  have hMp : 0 < M p := by
    have h0 : capFlat p 0 = (capSphere p : Space) 0 := by rw [coe_capSphere]
    have hz : |capFlat p 0| ≤ 1 := by
      rw [h0]
      exact (PiLp.norm_apply_le (capSphere p : Space) (0 : Fin 4)).trans
        (norm_eq_of_mem_sphere _).le
    have hc : |capFlat p 0 * capCoeff (capFlat p)| < 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_capCoeff_le (capFlat p), abs_nonneg (capCoeff (capFlat p)),
        abs_nonneg (capFlat p 0)]
    simp only [hM]
    refine mul_pos (div_pos ?_ (pow_pos (capDenom_pos hp) 2)) ?_
    · rw [seamHeight_sq]; norm_num
    · rw [norm_capFlat_of_norm_eq_one hp1]
      linarith [le_abs_self (capFlat p 0 * capCoeff (capFlat p))]
  have hMd : DifferentiableAt ℝ M p := by
    have hF := (contDiffAt_capFlat hp).differentiableAt (by simp)
    have hC : DifferentiableAt ℝ (fun y => capCoeff (capFlat y)) p :=
      (contDiff_capCoeff.differentiable (by simp) _).comp _ hF
    have h0 : DifferentiableAt ℝ (fun y => capFlat y 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.comp _ hF
    have ht : DifferentiableAt ℝ (fun y : Space => capTurn y 0) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.comp _
        capTurn.toContinuousLinearEquiv.differentiableAt
    have hD : DifferentiableAt ℝ (fun y : Space => (1 + seamHeight * capTurn y 0) ^ 2) p :=
      ((differentiableAt_const _).add ((differentiableAt_const _).mul ht)).pow 2
    have h1 : DifferentiableAt ℝ (fun y : Space =>
        (1 - seamHeight ^ 2) / (1 + seamHeight * capTurn y 0) ^ 2) p :=
      DifferentiableAt.fun_mul (differentiableAt_const _)
        (hD.inv (pow_ne_zero 2 (capDenom_pos hp).ne'))
    exact h1.mul (((differentiableAt_const _).sub (((differentiableAt_const _).mul h0).mul hC)).sub
      ((hC.pow 2).mul ((differentiableAt_const _).sub (hF.norm_sq ℝ))))
  have hl : HasDerivAt (fun t : ℝ => (p : Space) + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (p : Space)
  have hd1 : HasDerivAt (fun t : ℝ => 1 - ‖G ((p : Space) + t • w)‖ ^ 2)
      (-(2 * inner ℝ (G p) (fderiv ℝ G p w))) 0 := by
    have h1 := (hGd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).norm_sq
    simpa using h1.const_sub 1
  have hd2 : HasDerivAt (fun t : ℝ => (1 - ‖(p : Space) + t • w‖ ^ 2) * M ((p : Space) + t • w))
      (-(2 * inner ℝ (p : Space) w) * M p) 0 := by
    have h2 := (hl.norm_sq.const_sub 1).mul
      (hMd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
    refine h2.congr_deriv ?_
    simp [hp1]
  have hev : (fun t : ℝ => 1 - ‖G ((p : Space) + t • w)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => (1 - ‖(p : Space) + t • w‖ ^ 2) * M ((p : Space) + t • w) := by
    filter_upwards [hl.continuousAt.norm.eventually_lt continuousAt_const
      (show ‖(p : Space) + (0 : ℝ) • w‖ < 103 / 100 by simpa using hp)] with t ht
    exact hkey _ ht
  have heq := hd1.unique (hd2.congr_of_eventuallyEq hev)
  rw [e4, real_inner_comm, ← hGp] at h
  rw [real_inner_comm]
  by_contra hcon
  nlinarith [not_lt.1 hcon]

/-- A smooth map carries the multiples of the velocity of a curve to those of its image. -/
private theorem tangentMap_smul_velocity {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] {f : S → S}
    (hf : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) f x) {γ δ : ℝ → S} (h : ∀ t, f (γ t) = δ t) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t) (c : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) f ⟨γ t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)⟩ =
      ⟨δ t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) δ t (1 : ℝ)⟩ := by
  obtain rfl : f ∘ γ = δ := funext h
  rw [mfderiv_comp t (hf _) hγ]
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (map_smul _ c _))

/-- **The change of sphere carries the round unknot to the link of the side of the tip.** -/
theorem isMappedTo_capSphere : roundUnknot.IsMappedTo capSphere (sideLink true) := by
  have h5 : 2 * seamHeight = 2 * √5 / 5 := by unfold seamHeight; ring
  have hpt : ∀ t, capSphere (Knot.SphereTube.greatCircle 0 t) = (sideCircle true).curve 0 t :=
    fun t => Subtype.ext (by
      rw [coe_capSphere, FlatDisc.coe_greatCircle_eq_plane,
        capFlat_plane (by simp [FlatDisc.plane_apply]),
        show (((sideCircle true).curve 0 t : sphere (0 : Space) 1) : Space) =
          (sideCircle true).point 0 t from (sideCircle true).coe_sweep_zero 0 t]
      ext i
      fin_cases i <;> simp [FlatDisc.plane_apply, AxisCircles.point, sideCircle, seamHeight] <;>
        left <;> ring)
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) capSphere x :=
    fun x => capSphere.mdifferentiable (by simp) x
  have htan : ∀ t (c : ℝ), tangentMap (𝓡 3) (𝓡 3) capSphere ⟨Knot.SphereTube.greatCircle 0 t,
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩ =
      ⟨(sideCircle true).curve 0 t,
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ((sideCircle true).curve 0) t (1 : ℝ)⟩ := fun t c =>
    tangentMap_smul_velocity hd hpt
      ((Knot.SphereTube.greatCircle.contMDiff 0).mdifferentiable (by simp) t) c
  have hfield : ∀ t, tangentMap (𝓡 3) (𝓡 3) capSphere
      ((Knot.SphereTube.tube 0).coreField 1 0 t) = (sideCircle true).fieldVector 0 t := fun t => by
    have hinj : Function.Injective (tangentMap (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : Space) 1 → Space)) := by
      rintro ⟨p, v⟩ ⟨q, w⟩ e
      obtain rfl : p = q := Subtype.ext (congrArg Bundle.TotalSpace.proj e)
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (injective_mvfderiv_subtypeVal_sphere p
        (eq_of_heq (Bundle.TotalSpace.mk.injEq _ _ _ _ |>.mp e).2)))
    apply hinj
    have hc : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) x :=
      fun x => (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) x
    set u := FlatDisc.plane !₂[Real.cos t, Real.sin t]
    have hu : ‖u‖ < 103 / 100 := by
      rw [FlatDisc.norm_plane]
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      norm_num
    have hF := (contDiffAt_capFlat hu).differentiableAt (by simp)
    have hcomp : ∀ v : TangentBundle (𝓡 3) (sphere (0 : Space) 1),
        MDifferentiableAt (𝓡 4) (𝓡 4) capFlat v.proj.1 →
        tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space)
          (tangentMap (𝓡 3) (𝓡 3) capSphere v) =
        tangentMap (𝓡 4) (𝓡 4) capFlat
          (tangentMap (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) v) := fun v hv => by
      rw [← tangentMap_comp_at v (hc _) (hd _), ← tangentMap_comp_at v hv (hc _)]
      rfl
    have hcore := FlatDisc.tangentMap_coe_coreField t
    have hproj := congrArg Bundle.TotalSpace.proj hcore
    rw [(sideCircle true).tangentMap_coe_fieldVector 0 t,
      hcomp _ (by rw [show (((Knot.SphereTube.tube 0).coreField 1 0 t).proj : Space) = u from hproj]
                  exact hF.mdifferentiableAt), hcore]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show capFlat u = (sideCircle true).point 0 t
      rw [← show (((sideCircle true).curve 0 t : sphere (0 : Space) 1) : Space) =
        (sideCircle true).point 0 t from (sideCircle true).coe_sweep_zero 0 t]
      rw [← hpt, coe_capSphere, FlatDisc.coe_greatCircle_eq_plane]
    · show mfderiv (𝓡 4) (𝓡 4) capFlat u FlatDisc.normalVector = _
      rw [mfderiv_eq_fderiv]
      have hl : HasDerivAt (fun s : ℝ => u + s • FlatDisc.normalVector)
          FlatDisc.normalVector 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const FlatDisc.normalVector).const_add u
      refine (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
      have e : (capFlat ∘ fun s : ℝ => u + s • FlatDisc.normalVector) = fun s : ℝ =>
          capFlat u + s • ((2 * seamHeight) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) := by
        funext s
        have h3 : u 3 = 0 := by simp [u, FlatDisc.plane_apply]
        rw [Function.comp_apply, capFlat_plane (by simp [FlatDisc.normalVector, h3]),
          capFlat_plane h3]
        ext i
        fin_cases i <;> simp [FlatDisc.normalVector]
        ring
      rw [e]
      refine (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add (capFlat u)).congr_deriv ?_
      rw [one_smul, h5, show (sideCircle true).field 0 = 4 * fieldLength from rfl, fieldLength]
      congr 1
      ring
  constructor
  · ext v
    constructor
    · rintro ⟨_, ⟨t, c, hc, rfl⟩, rfl⟩
      exact ⟨0, t, c, hc, htan t c⟩
    · rintro ⟨i, t, c, hc, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, ⟨t, c, hc, rfl⟩, htan t c⟩
  · ext v
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨0, t, hfield t⟩
    · rintro ⟨i, t, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨_, ⟨t, rfl⟩, hfield t⟩

/-- **The flat disc goes to the graph of the profile over the disc of the seam.** -/
theorem image_capBall_flatDisc : capBall.toFun '' flatDisc = {x : Space | x 3 = 0 ∧
    x 0 = 1 / 2 + capProfile (4 * √(axisSq x)) / 4 ∧ 4 * √(axisSq x) ≤ 2 * seamHeight} := by
  have hh : 0 < seamHeight := by linarith [seamHeight_bounds.1]
  have hcoord : ∀ y : Space, y 2 = 0 → y 3 = 0 → capMap y =
      !₂[1 / 2 + capProfile (2 * seamHeight * ‖y‖) / 4, seamHeight * y 0 / 2,
        -(seamHeight * y 1) / 2, 0] := fun y h2 h3 => by
    have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by rw [norm_sq, h2, h3]; ring
    have hax : axisSq (capFlat y) = (2 * seamHeight * ‖y‖) ^ 2 := by
      rw [capFlat_plane h3, axisSq, mul_pow, hn]; simp; ring
    have hnf : 1 - ‖capFlat y‖ ^ 2 = 4 * seamHeight ^ 2 - (2 * seamHeight * ‖y‖) ^ 2 := by
      rw [capFlat_plane h3, norm_sq, mul_pow _ ‖y‖, hn]
      simp [h2]
      linear_combination (-5 : ℝ) * seamHeight_sq
    obtain ⟨a0, a1, a2, a3⟩ := capShear_apply (capFlat y)
    rw [capCoeff, hax, Real.sqrt_sq (by positivity), hnf] at a0
    have hz : capFlat y 0 = seamHeight ∧ capFlat y 1 = 2 * seamHeight * y 0 ∧
        capFlat y 2 = -(2 * seamHeight * y 1) ∧ capFlat y 3 = 0 := by
      rw [capFlat_plane h3]; simp [h2]
    rw [hz.1] at a0
    rw [hz.2.1] at a1
    rw [hz.2.2.1] at a2
    rw [hz.2.2.2] at a3
    obtain ⟨c0, c1, c2, c3⟩ := splitCentre_apply true
    ext i
    fin_cases i <;> simp [capMap, a0, a1, a2, a3, c0, c1, c2, c3]
    · have := (capProfile_den_pos (2 * seamHeight * ‖y‖)).ne'
      rw [capProfile]; field_simp; ring
    · ring
    · ring
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h2, h3⟩, rfl⟩
    show capMap y ∈ _
    rw [hcoord y h2 h3]
    have hax : ∀ a : Space, a = !₂[1 / 2 + capProfile (2 * seamHeight * ‖y‖) / 4,
        seamHeight * y 0 / 2, -(seamHeight * y 1) / 2, 0] →
        4 * √(axisSq a) = 2 * seamHeight * ‖y‖ := by
      rintro a rfl
      rw [show axisSq _ = (seamHeight * ‖y‖ / 2) ^ 2 by
        simp [axisSq, div_pow, mul_pow, norm_sq, h2, h3]; ring, Real.sqrt_sq (by positivity)]
      ring
    refine ⟨by simp, ?_, ?_⟩
    · rw [hax _ rfl]; simp
    · rw [hax _ rfl]; exact mul_le_of_le_one_right (by positivity) hy
  · rintro ⟨h3, h0, hr⟩
    set y : Space := !₂[2 * x 1 / seamHeight, -(2 * x 2) / seamHeight, 0, 0] with hy
    have hny : 2 * seamHeight * ‖y‖ = 4 * √(axisSq x) := by
      have e : (2 * seamHeight * ‖y‖) ^ 2 = (4 * √(axisSq x)) ^ 2 := by
        rw [mul_pow, mul_pow 4, Real.sq_sqrt (axisSq_nonneg x), norm_sq, axisSq]
        simp [hy]
        field_simp
        ring
      exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 e
    refine ⟨y, ⟨?_, by simp [hy], by simp [hy]⟩, ?_⟩
    · exact le_of_mul_le_mul_left (by rw [mul_one, hny]; exact hr)
        (by positivity : (0:ℝ) < 2 * seamHeight)
    · show capMap y = x
      rw [hcoord y (by simp [hy]) (by simp [hy]), hny, ← h0]
      ext i
      fin_cases i <;> simp [hy, h3] <;> field_simp

end Lasagna.FoldModel

end
