/-
The complex part of a quaternion between two frames crosses zero where their first vectors meet.
-/
import Canon.Lemmas.KnotContact.DualField.Crossings
import Canon.Lemmas.KnotContact.DualField.SpaceFrame

/-!
# Crossings of frames

The frames `T` and `F` have the first vectors `P` and `-W`.  The complex part of the quaternion from
`T` to `F` is zero where `P = W`.  If there the difference `P - W` has a derivative of rank two,
this is a crossing, positive if the derivative keeps the orientation of the plane normal to `P`.

## Main results

* `KnotContact.crossesZero_complexPart`
* `KnotContact.crossesZero_rays`
-/

open Asymptotics Complex ComplexConjugate Filter Metric Quaternion Set Topology
open Manifold.ClosedBall.PositiveFrames (imVector)
open scoped ContDiff Quaternion Real RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Vectors as imaginary quaternions. -/
def imQuatLM : Space →ₗ[ℝ] ℍ[ℝ] where
  toFun := imQuat
  map_add' _ _ := QuaternionAlgebra.ext (add_zero 0).symm rfl rfl rfl
  map_smul' r _ := QuaternionAlgebra.ext (mul_zero r).symm rfl rfl rfl

/-- The complex part as a linear map. -/
def complexPartLM : ℍ[ℝ] →ₗ[ℝ] ℂ where
  toFun := complexPart
  map_add' x y := by apply Complex.ext <;> simp [complexPart]
  map_smul' r x := by apply Complex.ext <;> simp [complexPart]

variable {T F : sphere (0 : ℍ[ℝ]) 1}

theorem mul_complexPart {P W : Space} (hT : (adPair T).1 = imQuat P)
    (hF : (adPair F).1 = imQuat (-W)) {i : ℍ[ℝ]}
    (hi : i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0) :
    star (T : ℍ[ℝ]) * imQuat (P - W) * F =
      i * (star (T : ℍ[ℝ]) * F) + star (T : ℍ[ℝ]) * F * i := by
  obtain ⟨i₀, i₁, i₂, i₃⟩ := hi
  obtain rfl : i = ⟨0, 1, 0, 0⟩ := QuaternionAlgebra.ext i₀ i₁ i₂ i₃
  have e : imQuat (P - W) = imQuat P + imQuat (-W) := by
    rw [sub_eq_add_neg]
    exact imQuatLM.map_add P (-W)
  have key : ∀ i : ℍ[ℝ], (T : ℍ[ℝ]) * i * star (T : ℍ[ℝ]) = imQuat P →
      (F : ℍ[ℝ]) * i * star (F : ℍ[ℝ]) = imQuat (-W) → star (T : ℍ[ℝ]) * imQuat (P - W) * F =
        i * (star (T : ℍ[ℝ]) * F) + star (T : ℍ[ℝ]) * F * i := by
    intro i h1 h2
    rw [e, ← h1, ← h2, mul_add, add_mul]
    simp only [mul_assoc, star_mul_sphere, mul_one]
    simp only [← mul_assoc, star_mul_sphere, one_mul]
  exact key _ hT hF

theorem complexPart_eq {P W : Space} (hT : (adPair T).1 = imQuat P)
    (hF : (adPair F).1 = imQuat (-W)) : complexPart (star (T : ℍ[ℝ]) * F) =
      -(I / 2) * complexPart (star (T : ℍ[ℝ]) * imQuat (P - W) * F) := by
  have key : ∀ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 →
      complexPart (star (T : ℍ[ℝ]) * F) =
        -(I / 2) * complexPart (star (T : ℍ[ℝ]) * imQuat (P - W) * F) := by
    intro i hi
    rw [mul_complexPart hT hF hi]
    obtain ⟨i₀, i₁, i₂, i₃⟩ := hi
    apply Complex.ext <;> simp [complexPart, i₀, i₁, i₂, i₃] <;> ring
  exact key ⟨0, 1, 0, 0⟩ ⟨rfl, rfl, rfl, rfl⟩

/-- The complex part vanishes where the first vectors meet. -/
theorem complexPart_eq_zero_iff {P W : Space} (hT : (adPair T).1 = imQuat P)
    (hF : (adPair F).1 = imQuat (-W)) : complexPart (star (T : ℍ[ℝ]) * F) = 0 ↔ P = W := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 →
        star (T : ℍ[ℝ]) * imQuat (P - W) * F = 0 := by
      intro i hi
      rw [mul_complexPart hT hF hi]
      generalize star (T : ℍ[ℝ]) * (F : ℍ[ℝ]) = q at h
      have h1 : q.re = 0 := congrArg Complex.re h
      have h2 : q.imI = 0 := congrArg Complex.im h
      obtain ⟨i₀, i₁, i₂, i₃⟩ := hi
      ext <;> simp [h1, h2, i₀, i₁, i₂, i₃]
    have h1 := key ⟨0, 1, 0, 0⟩ ⟨rfl, rfl, rfl, rfl⟩
    have h2 : imQuat (P - W) = 0 := by
      calc imQuat (P - W) = (T : ℍ[ℝ]) * (star (T : ℍ[ℝ]) * imQuat (P - W) * F) *
            star (F : ℍ[ℝ]) := by
            simp only [← mul_assoc, mul_star_sphere, one_mul]
            rw [mul_assoc, mul_star_sphere, mul_one]
        _ = 0 := by rw [h1, mul_zero, zero_mul]
    have h3 := imVector_imQuat (P - W)
    rw [h2] at h3
    refine sub_eq_zero.1 (h3.symm.trans ?_)
    ext i
    fin_cases i <;> rfl
  · rw [complexPart_eq hT hF, h, sub_self, show imQuat 0 = 0 from imQuatLM.map_zero, mul_zero,
      zero_mul, show complexPart 0 = 0 from complexPartLM.map_zero, mul_zero]

/-- A vector normal to the common first vector of two frames lies between them as a complex
number. -/
theorem im_conj_mul_complexPart {P x y : Space} (hT : (adPair T).1 = imQuat P)
    (hF : (adPair F).1 = imQuat (-P)) (hx : ⟪P, x⟫ = 0) (hy : ⟪P, y⟫ = 0) :
    (conj (complexPart (star (T : ℍ[ℝ]) * imQuat x * F)) *
      complexPart (star (T : ℍ[ℝ]) * imQuat y * F)).im = ⟪P, cross x y⟫ := by
  have key : ∀ i p : ℍ[ℝ], i.re = 0 → i.imI = 1 → i.imJ = 0 → i.imK = 0 → p = imQuat P →
      (T : ℍ[ℝ]) * i * star (T : ℍ[ℝ]) = p → (F : ℍ[ℝ]) * i * star (F : ℍ[ℝ]) = -p →
      (conj (complexPart (star (T : ℍ[ℝ]) * imQuat x * F)) *
        complexPart (star (T : ℍ[ℝ]) * imQuat y * F)).im = ⟪P, cross x y⟫ := by
    intro i p i₀ i₁ i₂ i₃ hp h1 h2
    have h3 : i * star (T : ℍ[ℝ]) = star (T : ℍ[ℝ]) * p := by
      rw [← h1]
      simp only [← mul_assoc, star_mul_sphere, one_mul]
    have h4 : (F : ℍ[ℝ]) * i = -(p * F) := by
      rw [← neg_mul, ← h2]
      simp only [mul_assoc, star_mul_sphere, mul_one]
    have h5 : ∀ z : Space, ⟪P, z⟫ = 0 → p * imQuat z = -(imQuat z * p) := fun z hz => by
      rw [← imVector_imQuat P, ← imVector_imQuat z, ← hp,
        inner_imVector (by rw [hp]; rfl)] at hz
      have h6 : ∀ a b : ℍ[ℝ], a.re = 0 → b.re = 0 → (a * star b).re = 0 → a * b = -(b * a) := by
        intro a b ha hb hab
        simp [ha, hb] at hab
        ext <;> simp [ha, hb] <;> linarith
      exact h6 _ _ (by rw [hp]; rfl) rfl hz
    have h6 : ∀ z : Space, ⟪P, z⟫ = 0 → (star (T : ℍ[ℝ]) * imQuat z * F).imJ = 0 ∧
        (star (T : ℍ[ℝ]) * imQuat z * F).imK = 0 := fun z hz => by
      have h7 : i * (star (T : ℍ[ℝ]) * imQuat z * F) = star (T : ℍ[ℝ]) * imQuat z * F * i := by
        rw [mul_assoc _ (F : ℍ[ℝ]), h4, ← mul_assoc, ← mul_assoc, h3, mul_assoc _ p, h5 z hz]
        noncomm_ring
      generalize star (T : ℍ[ℝ]) * imQuat z * F = a at h7
      have h8 := congrArg QuaternionAlgebra.imJ h7
      have h9 := congrArg QuaternionAlgebra.imK h7
      simp [i₀, i₁, i₂, i₃] at h8 h9
      constructor <;> linarith
    have h7 : star (star (T : ℍ[ℝ]) * imQuat x * F) * (star (T : ℍ[ℝ]) * imQuat y * F) * i =
        star (F : ℍ[ℝ]) * (imQuat x * imQuat y * p) * F := by
      have e : star (imQuat x) = -imQuat x := Quaternion.star_eq_neg.2 rfl
      rw [mul_assoc, mul_assoc _ (F : ℍ[ℝ]), h4, star_mul, star_mul, star_star, e]
      calc star (F : ℍ[ℝ]) * (-imQuat x * T) * (star (T : ℍ[ℝ]) * imQuat y * -(p * F)) =
            star (F : ℍ[ℝ]) * (imQuat x * ((T : ℍ[ℝ]) * star (T : ℍ[ℝ])) * imQuat y * p) * F := by
            noncomm_ring
        _ = _ := by rw [mul_star_sphere, mul_one]
    have hcomm : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
      simp
      ring
    have h8 : ∀ z : ℍ[ℝ], (star (F : ℍ[ℝ]) * z * F).re = z.re := fun z => by
      rw [hcomm, ← mul_assoc, mul_star_sphere, one_mul]
    have h9 : ∀ a b : ℍ[ℝ], a.imJ = 0 ∧ a.imK = 0 → b.imJ = 0 ∧ b.imK = 0 →
        (star a * b * i).re = -(conj (complexPart a) * complexPart b).im := by
      rintro a b ⟨a₂, a₃⟩ ⟨b₂, b₃⟩
      simp [complexPart, i₀, i₁, i₂, i₃, a₂, a₃, b₂, b₃]
    have h10 := (h9 _ _ (h6 x hx) (h6 y hy)).symm.trans
      ((congrArg QuaternionAlgebra.re h7).trans (h8 _))
    have h11 : ∀ a b c : ℍ[ℝ], a.re = 0 → b.re = 0 → c.re = 0 → -(a * b * c).re =
        c.imI * (a.imJ * b.imK - a.imK * b.imJ) + c.imJ * (a.imK * b.imI - a.imI * b.imK) +
          c.imK * (a.imI * b.imJ - a.imJ * b.imI) := fun a b c ha hb hc => by
      simp [ha, hb, hc]
      ring
    rw [neg_eq_iff_eq_neg.1 h10, hp, h11 _ _ _ rfl rfl rfl]
    simp [imQuat, cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  exact key _ _ rfl rfl rfl rfl rfl hT (hF.trans (imQuatLM.map_neg P))

/-- A map with a linear part of rank two crosses zero. -/
theorem crossesZero_of_linear {h : ℂ → ℂ} {z₀ : ℂ} {Λ : ℂ →ₗ[ℝ] ℂ} (b : Bool)
    (hdet : 0 < (bif b then 1 else -1) * (conj (Λ 1) * Λ I).im)
    (H : (fun z => h z - Λ (z - z₀)) =o[𝓝 z₀] fun z => z - z₀) : CrossesZero h z₀ b := by
  set a := (Λ 1 - I * Λ I) / 2 with ha
  set c := (Λ 1 + I * Λ I) / 2 with hc
  have h1 : ∀ v, Λ v = a * v + c * conj v := fun v => by
    have h2 : Λ v = v.re * Λ 1 + v.im * Λ I := by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by
        apply Complex.ext <;> simp]
      rw [map_add, map_smul, map_smul, real_smul, real_smul]
    have h3 : (v.re : ℂ) = (v + conj v) / 2 := by rw [add_conj]; push_cast; ring
    have h4 : (v.im : ℂ) = -I * (v - conj v) / 2 := by
      rw [sub_conj]
      push_cast
      linear_combination (v.im : ℂ) * I_sq
    rw [h2, h3, h4, ha, hc]
    ring
  have h2 : ‖a‖ ^ 2 - ‖c‖ ^ 2 = (conj (Λ 1) * Λ I).im := by
    rw [ha, hc, Complex.sq_norm, Complex.sq_norm]
    simp [normSq_apply]
    ring
  cases b
  · refine crossesZero_of_isLittleO (a := c) (c := a) ?_ ?_
    · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      simp only [cond_false] at hdet
      linarith
    · refine H.congr_left fun z => ?_
      rw [h1]
      simp [conjIf, add_comm]
  · refine crossesZero_of_isLittleO (a := a) (c := c) ?_ ?_
    · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      simp only [cond_true] at hdet
      linarith
    · refine H.congr_left fun z => ?_
      rw [h1]
      simp [conjIf]

/-- **Crossings of frames.** -/
theorem crossesZero_complexPart {T F : ℂ → sphere (0 : ℍ[ℝ]) 1} {P W : ℂ → Space} {z₀ : ℂ}
    (hT : ContinuousAt T z₀) (hF : ContinuousAt F z₀)
    (hTP : ∀ᶠ z in 𝓝 z₀, (adPair (T z)).1 = imQuat (P z))
    (hFW : ∀ᶠ z in 𝓝 z₀, (adPair (F z)).1 = imQuat (-W z)) (h₀ : P z₀ = W z₀)
    {D : ℂ →L[ℝ] Space} (hD : HasFDerivAt (fun z => P z - W z) D z₀)
    (hn : ∀ v, ⟪P z₀, D v⟫ = 0) (b : Bool)
    (hdet : 0 < (bif b then 1 else -1) * ⟪P z₀, cross (D 1) (D I)⟫) :
    CrossesZero (fun z => complexPart (star (T z : ℍ[ℝ]) * F z)) z₀ b := by
  let Λ : ℂ →ₗ[ℝ] ℂ := (-(I / 2)) • (complexPartLM ∘ₗ LinearMap.mulRight ℝ (F z₀ : ℍ[ℝ]) ∘ₗ
    LinearMap.mulLeft ℝ (star (T z₀ : ℍ[ℝ])) ∘ₗ imQuatLM ∘ₗ D.toLinearMap)
  have hΛ : ∀ v, Λ v = -(I / 2) * complexPart (star (T z₀ : ℍ[ℝ]) * imQuat (D v) * F z₀) :=
    fun v => rfl
  have hx₀ : P z₀ - W z₀ = 0 := sub_eq_zero.2 h₀
  refine crossesZero_of_linear (Λ := Λ) b ?_ ?_
  · have h1 := im_conj_mul_complexPart hTP.self_of_nhds (by rw [hFW.self_of_nhds, h₀]) (hn 1) (hn I)
    have h2 : (conj (Λ 1) * Λ I).im = 1 / 4 * ⟪P z₀, cross (D 1) (D I)⟫ := by
      have h3 : ∀ α β : ℂ,
          conj (-(I / 2) * α) * (-(I / 2) * β) = ((1 / 4 : ℝ) : ℂ) * (conj α * β) := fun α β => by
          simp only [map_mul, map_neg, map_div₀, conj_I, conj_ofNat]
          push_cast
          linear_combination -(1 / 4) * conj α * β * I_sq
      rw [← h1, hΛ, hΛ, h3, im_ofReal_mul]
    rw [h2, mul_left_comm]
    exact mul_pos (by norm_num) hdet
  · let ι : Space →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap imQuatLM
    let κ : ℍ[ℝ] →L[ℝ] ℂ := LinearMap.toContinuousLinearMap complexPartLM
    set x : ℂ → ℍ[ℝ] := fun z => ι (P z - W z) with hx
    have hxo : (fun z => x z - ι (D (z - z₀))) =o[𝓝 z₀] fun z => z - z₀ := by
      refine ((ι.isBigO_comp _ _).trans_isLittleO hD.isLittleO).congr_left fun z => ?_
      rw [hx₀, sub_zero, map_sub]
    have hxO : x =O[𝓝 z₀] fun z => z - z₀ := by
      refine ((ι.isBigO_comp _ _).trans hD.isBigO_sub).congr_left fun z => ?_
      rw [hx₀, sub_zero]
    have ht : (fun z => star (T z : ℍ[ℝ]) - star (T z₀ : ℍ[ℝ])) =o[𝓝 z₀] fun _ => (1 : ℂ) :=
      (isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2
        ((continuous_star.comp continuous_subtype_val).continuousAt.comp hT))
    have hf : (fun z => (F z : ℍ[ℝ]) - F z₀) =o[𝓝 z₀] fun _ => (1 : ℂ) :=
      (isLittleO_one_iff ℂ).2 (tendsto_sub_nhds_zero_iff.2
        (continuous_subtype_val.continuousAt.comp hF))
    have hfO : (fun z => (F z : ℍ[ℝ])) =O[𝓝 z₀] fun _ => (1 : ℂ) :=
      (continuous_subtype_val.continuousAt.comp hF).tendsto.isBigO_one ℂ
    have hc : ∀ q : ℍ[ℝ], (fun _ : ℂ => q) =O[𝓝 z₀] fun _ => (1 : ℂ) := fun q =>
      isBigO_const_const _ one_ne_zero _
    have h1 : (fun z => star (T z : ℍ[ℝ]) * x z * F z -
        star (T z₀ : ℍ[ℝ]) * ι (D (z - z₀)) * F z₀) =o[𝓝 z₀] fun z => z - z₀ := by
      refine ((((ht.mul_isBigO hxO).mul_isBigO hfO).add
        (((hc (star (T z₀ : ℍ[ℝ]))).mul hxO).mul_isLittleO hf)).add
          (((hc (star (T z₀ : ℍ[ℝ]))).mul_isLittleO hxo).mul_isBigO (hc (F z₀)))).congr
            (fun z => ?_) fun z => ?_
      · noncomm_ring
      · ring
    refine (((κ.isBigO_comp _ _).trans_isLittleO h1).const_mul_left (-(I / 2))).congr' ?_
      EventuallyEq.rfl
    filter_upwards [hTP, hFW] with z h2 h3
    rw [complexPart_eq h2 h3, hΛ, map_sub, mul_sub]
    rfl

/-- The derivative of the direction of a vector. -/
theorem hasFDerivAt_direction {p : Space} (hp : p ≠ 0) :
    ∃ E : Space →L[ℝ] Space, HasFDerivAt (fun x : Space => ‖x‖⁻¹ • x) E p ∧
      ∀ x, E x = ‖p‖⁻¹ • (x - (‖p‖⁻¹ ^ 2 * ⟪p, x⟫) • p) := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have h1 : HasFDerivAt (fun x : Space => ‖x‖) ((1 / (2 * √(‖p‖ ^ 2))) • (2 • innerSL ℝ p)) p :=
    ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.sqrt (pow_ne_zero 2 hn)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
  have h2 := ((hasDerivAt_inv hn).comp_hasFDerivAt p h1).smul (hasFDerivAt_id p)
  refine ⟨_, h2, fun x => ?_⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
    innerSL_apply_apply, Real.sqrt_sq (norm_nonneg p), id_eq, smul_sub, smul_smul, nsmul_eq_mul,
    smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp
  norm_num

/-- **Meetings with rays.**  Where a map meets the ray of the field `w` with a derivative of full
rank, the complex part of frames over its covectors and over `w` crosses zero. -/
theorem crossesZero_rays {u : ℂ → Phase} {w : Space → Space} {z₀ : ℂ} {u' : ℂ →L[ℝ] Phase}
    {w' : Space →L[ℝ] Space} (hu : HasFDerivAt u u' z₀) (hw : HasFDerivAt w w' (u z₀).1)
    (hw₀ : w (u z₀).1 ≠ 0) {r : ℝ} (hr : 0 < r) (h : (u z₀).2 = r • w (u z₀).1)
    {T F : ℂ → sphere (0 : ℍ[ℝ]) 1} (hT : ContinuousAt T z₀) (hF : ContinuousAt F z₀)
    (hTP : ∀ᶠ z in 𝓝 z₀, (adPair (T z)).1 = imQuat (direction (u z)))
    (hFW : ∀ᶠ z in 𝓝 z₀, (adPair (F z)).1 = imQuat (-(‖w (u z).1‖⁻¹ • w (u z).1))) (b : Bool)
    (hdet : 0 < (bif b then 1 else -1) * ⟪w (u z₀).1,
      cross ((u' 1).2 - r • w' (u' 1).1) ((u' I).2 - r • w' (u' I).1)⟫) :
    CrossesZero (fun z => complexPart (star (T z : ℍ[ℝ]) * F z)) z₀ b := by
  have hp : (u z₀).2 ≠ 0 := h ▸ smul_ne_zero hr.ne' hw₀
  obtain ⟨E, hE, hEx⟩ := hasFDerivAt_direction hp
  have hsmul : ∀ x : Space, ‖r • x‖⁻¹ • r • x = ‖x‖⁻¹ • x := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hr.ne', one_mul]
  have h1 : HasFDerivAt (fun z => direction (u z))
      (E ∘L ContinuousLinearMap.snd ℝ Space Space ∘L u') z₀ :=
    HasFDerivAt.comp (f := fun z => (u z).2) (g := fun x : Space => ‖x‖⁻¹ • x) z₀ hE hu.snd
  have h2 : HasFDerivAt (fun z => ‖w (u z).1‖⁻¹ • w (u z).1)
      (E ∘L (r • (w' ∘L ContinuousLinearMap.fst ℝ Space Space ∘L u'))) z₀ := by
    have h3 : HasFDerivAt (fun x : Space => ‖x‖⁻¹ • x) E (r • w (u z₀).1) := h ▸ hE
    have h4 : HasFDerivAt (fun z => r • w (u z).1)
        (r • (w' ∘L ContinuousLinearMap.fst ℝ Space Space ∘L u')) z₀ :=
      (HasFDerivAt.comp (f := fun z => (u z).1) z₀ hw hu.fst).const_smul r
    exact (HasFDerivAt.comp (f := fun z => r • w (u z).1) z₀ h3 h4).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (hsmul _).symm)
  have hv : ∀ v, (E ∘L ContinuousLinearMap.snd ℝ Space Space ∘L u' -
      E ∘L (r • (w' ∘L ContinuousLinearMap.fst ℝ Space Space ∘L u'))) v =
        E ((u' v).2 - r • w' (u' v).1) := fun v => by
    rw [map_sub]
    rfl
  have hn : ‖(u z₀).2‖ ≠ 0 := norm_ne_zero_iff.2 hp
  refine crossesZero_complexPart hT hF hTP hFW (by rw [direction, h, hsmul]) (h1.sub h2)
    (fun v => ?_) b ?_
  · rw [hv, hEx, direction, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  · rw [hv, hv, hEx, hEx]
    have hc : ∀ p x y : Space, ∀ a b c : ℝ, ⟪c • p, cross (c • (x - a • p)) (c • (y - b • p))⟫ =
        c ^ 3 * ⟪p, cross x y⟫ := fun p x y a b c => by
      simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
      ring
    have hr' : ∀ x, ⟪(u z₀).2, x⟫ = r * ⟪w (u z₀).1, x⟫ := fun x => by
      rw [h, real_inner_smul_left]
    rw [direction, hc, hr', ← mul_assoc _ r, mul_left_comm]
    have := norm_pos_iff.2 hp
    exact mul_pos (by positivity) hdet

end KnotContact
