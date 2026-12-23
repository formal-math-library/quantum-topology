/-
Charts along the torus in which the pieces are sectors and the turns close the corners.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Models
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Tube
import Canon.HandleCalculus.Trisection

/-!
# The corner charts

Around a point of the torus the chart `chart m m'` has the pieces as sector blocks, and in it
the map of each model reads as `HandleCalculus.cornerMap`.

* `HandleCalculus.Stabilising.exists_cornerCharts`: the corner condition for each piece.
-/

open Set Metric Filter Complex Topology
open scoped Real ContDiff Manifold
open Trisection.SphereTrisection (S4 plane cap capInv capDiffeo capInv_cap)

noncomputable section

namespace HandleCalculus.Stabilising

/-- The last two coordinates as a complex number. -/
def normal (x : E4) : ℂ := ⟨x 2, x 3⟩

/-- Four coordinates squeezed into angles around `(m, m')` and a small complex number. -/
def squeeze (m m' : ℝ) (x : E4) : ℝ × ℝ × ℂ :=
  (m + Real.arctan (x 0), m' + Real.arctan (x 1), (√(1 + ‖normal x‖ ^ 2) * 8)⁻¹ • normal x)

/-- The inverse of `squeeze`. -/
def unsqueeze (m m' : ℝ) (q : ℝ × ℝ × ℂ) : E4 :=
  let w := (√(1 - ‖(8 : ℝ) • q.2.2‖ ^ 2))⁻¹ • ((8 : ℝ) • q.2.2)
  !₂[Real.tan (q.1 - m), Real.tan (q.2.1 - m'), w.re, w.im]

theorem contDiff_normal : ContDiff ℝ ∞ normal := by
  have e : normal = fun x => ofRealCLM (x 2) + ofRealCLM (x 3) * I := by
    funext x; refine Complex.ext ?_ ?_ <;> simp [normal]
  rw [e]; fun_prop

theorem norm_squeeze_normal_sq (w : ℂ) :
    ‖(√(1 + ‖w‖ ^ 2) * 8)⁻¹ • w‖ ^ 2 = ‖w‖ ^ 2 / ((1 + ‖w‖ ^ 2) * 64) := by
  rw [norm_smul, mul_pow, norm_inv, norm_mul, inv_pow, mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  norm_num
  field_simp

theorem norm_squeeze_normal_lt (w : ℂ) : ‖(√(1 + ‖w‖ ^ 2) * 8)⁻¹ • w‖ < 1 / 8 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), norm_squeeze_normal_sq,
      div_lt_iff₀ (by positivity)]
  linarith [sq_nonneg ‖w‖]

/-- `squeeze` as a partial diffeomorphism. -/
def squeezeDiffeo (m m' : ℝ) :
    PartialDiffeomorph (𝓡 4) 𝓘(ℝ, ℝ × ℝ × ℂ) E4 (ℝ × ℝ × ℂ) ∞ where
  toFun := squeeze m m'
  invFun := unsqueeze m m'
  source := univ
  target := Ioo (m - π / 2) (m + π / 2) ×ˢ Ioo (m' - π / 2) (m' + π / 2) ×ˢ ball 0 (1 / 8)
  map_source' x _ := by
    have h0 := Real.arctan_mem_Ioo (x 0)
    have h1 := Real.arctan_mem_Ioo (x 1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, mem_ball_zero_iff.2 (norm_squeeze_normal_lt _)⟩ <;>
      simp only [squeeze] <;> linarith [h0.1, h0.2, h1.1, h1.2]
  map_target' _ _ := mem_univ _
  left_inv' x _ := by
    have e : (8 : ℝ) • ((√(1 + ‖normal x‖ ^ 2) * 8)⁻¹ • normal x) =
        (√(1 + ‖normal x‖ ^ 2))⁻¹ • normal x := by
      rw [smul_smul]; congr 1; field_simp
    have hpos : 0 < √(1 + ‖normal x‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    have e' : √(1 - ‖(√(1 + ‖normal x‖ ^ 2))⁻¹ • normal x‖ ^ 2) =
        (√(1 + ‖normal x‖ ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 hpos), norm_smul, norm_inv,
        Real.norm_of_nonneg hpos.le, mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← mul_inv,
        ← sq, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    simp only [unsqueeze, squeeze]
    rw [e, e', inv_inv, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [normal, Real.tan_arctan]
  right_inv' q hq := by
    obtain ⟨hα, hγ, hW⟩ := hq
    rw [mem_ball_zero_iff] at hW
    have h8 : ‖(8 : ℝ) • q.2.2‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]; linarith
    set v := (8 : ℝ) • q.2.2 with hv
    have hs : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hn : normal (unsqueeze m m' q) = (√(1 - ‖v‖ ^ 2))⁻¹ • v := by
      refine Complex.ext ?_ ?_ <;> simp [normal, unsqueeze, ← hv]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [squeeze, unsqueeze]
      simp [Real.arctan_tan (x := q.1 - m) (by linarith [hα.1]) (by linarith [hα.2])]
    · simp only [squeeze, unsqueeze]
      simp [Real.arctan_tan (x := q.2.1 - m') (by linarith [hγ.1]) (by linarith [hγ.2])]
    · have hsq : √(1 + ‖(√(1 - ‖v‖ ^ 2))⁻¹ • v‖ ^ 2) = (√(1 - ‖v‖ ^ 2))⁻¹ := by
        have hp := Real.sqrt_pos.2 hs
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 hp),
          norm_smul (√(1 - ‖v‖ ^ 2))⁻¹ v, norm_inv,
          Real.norm_of_nonneg hp.le, mul_pow, inv_pow, Real.sq_sqrt hs.le, ← mul_inv,
          ← sq, Real.sq_sqrt hs.le]
        field_simp
        ring
      simp only [squeeze]
      rw [hn, hsq, hv, smul_smul, smul_smul]
      convert one_smul ℝ q.2.2
      have := (Real.sqrt_pos.2 hs).ne'
      rw [← hv]
      field_simp
  open_source := isOpen_univ
  open_target := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_ball)
  contMDiffOn_toFun x _ := by
    have h : ContDiffAt ℝ ∞ (squeeze m m') x := by
      refine (contDiffAt_const.add ?_).prodMk ((contDiffAt_const.add ?_).prodMk ?_)
      · exact (Real.contDiff_arctan.comp (by fun_prop)).contDiffAt
      · exact (Real.contDiff_arctan.comp (by fun_prop)).contDiffAt
      · exact ((((contDiff_const.add (contDiff_normal.norm_sq ℝ)).sqrt fun x => by
          positivity).mul contDiff_const).inv fun x => by positivity).contDiffAt.smul
            contDiff_normal.contDiffAt
    exact h.contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun q hq := by
    obtain ⟨hα, hγ, hW⟩ := hq
    rw [mem_ball_zero_iff] at hW
    have h8 : 0 < 1 - ‖(8 : ℝ) • q.2.2‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
      nlinarith [norm_nonneg q.2.2]
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ =>
        (√(1 - ‖(8 : ℝ) • q.2.2‖ ^ 2))⁻¹ • ((8 : ℝ) • q.2.2)) q := by
      have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => (8 : ℝ) • q.2.2) q :=
        (contDiff_snd.snd.contDiffAt (x := q)).const_smul (8 : ℝ)
      exact (((contDiffAt_const.sub (hv.norm_sq ℝ)).sqrt h8.ne').inv
        (Real.sqrt_pos.2 h8).ne').smul hv
    have hc : ∀ t : ℝ, t ∈ Ioo (-(π / 2)) (π / 2) → ContDiffAt ℝ ∞ Real.tan t := fun t ht =>
      Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ht).ne'
    have h : ContDiffAt ℝ ∞ (unsqueeze m m') q := by
      refine contDiffAt_piLp' 2 fun i => ?_
      fin_cases i
      · exact (hc _ ⟨by linarith [hα.1], by linarith [hα.2]⟩).comp q
          (contDiffAt_fst.sub contDiffAt_const)
      · exact (hc _ ⟨by linarith [hγ.1], by linarith [hγ.2]⟩).comp q
          (contDiff_snd.fst.contDiffAt.sub contDiffAt_const)
      · exact reCLM.contDiff.contDiffAt.comp q hw
      · exact imCLM.contDiff.contDiffAt.comp q hw
    exact h.contMDiffAt.contMDiffWithinAt

/-- The chart at the point of the torus with angles `m`, `m'`. -/
def chartDiffeo (m m' : ℝ) : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 S4 ∞ :=
  (squeezeDiffeo m m').trans (tubeDiffeo m m')

/-- The chart as a map. -/
def chart (m m' : ℝ) (x : E4) : S4 := tubePoint (squeeze m m' x)

variable {m m' : ℝ}

theorem source_chartDiffeo : (chartDiffeo m m').source = univ := by
  refine eq_univ_of_forall fun x => ⟨mem_univ x, ?_⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ :
      squeeze m m' x ∈ Ioo (m - π / 2) (m + π / 2) ×ˢ Ioo (m' - π / 2) (m' + π / 2) ×ˢ
        ball 0 (1 / 8) := (squeezeDiffeo m m').map_source (mem_univ x)
  have := Real.pi_pos
  show squeeze m m' x ∈ Ioo (m - π) (m + π) ×ˢ Ioo (m' - π) (m' + π) ×ˢ ball 0 (1 / 2)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ball_subset_ball (by norm_num) h5⟩

theorem isChart_of_source_univ {F : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 S4 ∞}
    (h : F.source = univ) : IsOpenEmbedding F ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ F :=
  ⟨F.toOpenPartialHomeomorph.isOpenEmbedding h, fun x =>
    ⟨F, h ▸ mem_univ x, fun _ _ => rfl⟩⟩

theorem norm_squeeze_lt (x : E4) : ‖(squeeze m m' x).2.2‖ < 1 / 2 :=
  (norm_squeeze_normal_lt _).trans (by norm_num)

theorem spaceCoord_chart (x : E4) :
    spaceCoord (chart m m' x : E5) = tubeSpace (squeeze m m' x).2.1 (squeeze m m' x).2.2 :=
  spaceCoord_tubePoint (norm_squeeze_lt x)

/-- In the chart the number `bipolar` is a positive multiple of the last two coordinates. -/
theorem exists_bip_chart (x : E4) : ∃ t : ℝ, 0 < t ∧ bip (chart m m' x) = t • normal x := by
  have hW : ‖(squeeze m m' x).2.2‖ < 1 := (norm_squeeze_lt x).trans (by norm_num)
  rw [bip, spaceCoord_chart, (bipolar_tubeSpace hW).1]
  refine ⟨_, mul_pos (div_pos (by positivity [core_pos]) (normSq_one_sub_pos hW))
    (inv_pos.2 (by positivity)), smul_smul _ _ _⟩

theorem chart_preimage_piece (c : Fin 3) : chart m m' ⁻¹' piece c = sectorBlock c := by
  ext x
  obtain ⟨t, ht, h⟩ := exists_bip_chart (m := m) (m' := m') x
  change plane (bip (chart m m' x)) ∈ Trisection.sector c ↔
    (!₂[x 2, x 3] : EuclideanSpace ℝ (Fin 2)) ∈ Trisection.sector c
  have e : plane (t • normal x) = t • (!₂[x 2, x 3] : EuclideanSpace ℝ (Fin 2)) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [plane, normal]
  rw [h, e, Trisection.SphereTrisection.smul_mem_sector ht]

theorem isTrisectionChart_chart : IsTrisectionChart piece (chart m m') := by
  obtain ⟨h1, h2⟩ := isChart_of_source_univ (source_chartDiffeo (m := m) (m' := m'))
  exact ⟨h1, h2, chart_preimage_piece⟩

theorem vec_tubeSpace {γ : ℝ} {W : ℂ} (hW : ‖W‖ < 1) (h0 : W ≠ 0) :
    vec (tubeSpace γ W) = ((1 - ‖W‖ ^ 2) / (2 * ‖W‖)) • dirPoint γ := by
  have hN := normSq_one_sub_pos hW
  have hc := core_ne_zero
  have hn := norm_ne_zero_iff.2 h0
  rw [vec, (bipolar_tubeSpace hW).1, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp only [tubeSpace, smul_smul, ← Complex.sq_norm W]
  congr 1
  field_simp
  ring

theorem two_le_radius_tubeSpace {γ : ℝ} {W : ℂ} (hW : ‖W‖ < 1 / 8) (h0 : W ≠ 0) :
    2 ≤ radius (vec (tubeSpace γ W)) := by
  have hn := norm_pos_iff.2 h0
  rw [vec_tubeSpace (hW.trans (by norm_num)) h0, radius, Real.le_sqrt zero_le_two (by positivity),
    norm_smul, norm_dirPoint, mul_one, Real.norm_eq_abs, sq_abs]
  have : 3 ≤ (1 - ‖W‖ ^ 2) / (2 * ‖W‖) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-- A turn in the coordinates of the tube. -/
theorem sliceMap_turn_tubePoint {m₀ : ℝ} {P : AngleChange} {α γ : ℝ} {W : ℂ}
    (hW : ‖W‖ < 1 / 8) (h0 : W ≠ 0) {β : ℝ} (hβ : β ∈ Ioc (m₀ - π) (m₀ + π))
    (h : P.toFun (radius (vec (tubeSpace γ W))) (angle m₀ W) = β) :
    sliceMap (turnMap m₀ P) (tubePoint (α, γ, W)) = tubePoint (α, γ, ‖W‖ • dirPoint β) := by
  have hn := norm_pos_iff.2 h0
  have hW2 : ‖W‖ < 1 / 2 := hW.trans (by norm_num)
  have hW' : ‖‖W‖ • dirPoint β‖ = ‖W‖ := by
    rw [norm_smul, norm_dirPoint, norm_norm, mul_one]
  have h0' : ‖W‖ • dirPoint β ≠ 0 := fun e => by rw [e, norm_zero] at hW'; exact hn.ne hW'
  have hW1 : ‖W‖ < 1 := hW2.trans (by norm_num)
  have hW1' : ‖‖W‖ • dirPoint β‖ < 1 := hW'.symm ▸ hW1
  have hb : ∀ V : ℂ, V ≠ 0 → ‖V‖ < 1 → bipolar (tubeSpace γ V) ≠ 0 ∧
      angle m₀ (bipolar (tubeSpace γ V)) = angle m₀ V := fun V hV hV1 => by
    rw [(bipolar_tubeSpace hV1).1]
    have hk : 0 < 4 * core ^ 2 / normSq (1 - V) :=
      div_pos (by positivity [core_pos]) (normSq_one_sub_pos hV1)
    refine ⟨smul_ne_zero hk.ne' hV, ?_⟩
    conv_lhs => arg 2; arg 2; rw [← norm_smul_dirPoint_angle m₀ V]
    rw [smul_smul]
    exact angle_smul_dirPoint (mul_pos hk (norm_pos_iff.2 hV)) (angle_mem_Ioc _ _)
  have hturn : turnMap m₀ P (tubeSpace γ W) = tubeSpace γ (‖W‖ • dirPoint β) := by
    rw [turnMap_eq_point (hb W h0 hW1).1, newAngle, (hb W h0 hW1).2, h]
    conv_rhs => rw [← point_vec_angle m₀ (hb _ h0' hW1').1, (hb _ h0' hW1').2,
      angle_smul_dirPoint hn hβ, vec_tubeSpace hW1' h0', hW', ← vec_tubeSpace hW1 h0]
  have hs := heightSq_tubeSpace_lt (γ := γ) hW2
  have hs' := heightSq_tubeSpace_lt (γ := γ) (W := ‖W‖ • dirPoint β) (hW'.symm ▸ hW2)
  change Schoenflies.sphereRetraction 4 _ = Schoenflies.sphereRetraction 4 _
  congr 1
  rw [coe_tubePoint (q := (α, γ, W)) hW2, sliceVal, tubeVal, spaceCoord_assemble, zCoord_assemble,
    if_pos hs, hturn, smul_smul, ← Real.sqrt_mul (div_nonneg (by linarith) (by linarith)),
    div_mul_cancel₀ _ (by linarith)]
  rfl

/-- A turn that fixes the circle fixes the torus. -/
theorem sliceMap_turn_of_zero {m₀ : ℝ} {P : AngleChange} {α γ : ℝ} :
    sliceMap (turnMap m₀ P) (tubePoint (α, γ, 0)) = tubePoint (α, γ, 0) := by
  refine sliceMap_eq_self (if_pos ?_)
  rw [spaceCoord_tubePoint (q := (α, γ, 0)) (by simp), (bipolar_tubeSpace (by simp)).1, smul_zero]

/-- The last two coordinates turned by a quarter turn. -/
def quarterTurn : E4 ≃ₗᵢ[ℝ] E4 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (2 : Fin 4) 3)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The third coordinate negated. -/
def flipThird : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem quarterTurn_apply (x : E4) : quarterTurn x = !₂[x 0, x 1, -x 3, x 2] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [quarterTurn, LinearIsometryEquiv.piLpCongrRight, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft'_apply, Equiv.swap_apply_def]

theorem flipThird_apply (x : E4) : flipThird x = !₂[x 0, x 1, -x 2, x 3] := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [flipThird, LinearIsometryEquiv.piLpCongrRight]

/-- A linear automorphism as a partial diffeomorphism. -/
def linearDiffeo (L : E4 ≃ₗᵢ[ℝ] E4) : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
  L.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph

theorem normal_quarterTurn (x : E4) : normal (quarterTurn x) = I * normal x := by
  rw [quarterTurn_apply]; refine Complex.ext ?_ ?_ <;> simp [normal]

theorem normal_cornerMap (c : Fin 3) (x : E4) :
    normal (cornerMap c x) =
      ‖normal x‖ • dirPoint (2 * π * (c : ℝ) / 3 + 2 * arg (normal x) / 3) := by
  refine Complex.ext ?_ ?_ <;> simp [cornerMap, normal, dirPoint]

/-- A turn in the chart: the first two coordinates stay and the last two turn. -/
theorem sliceMap_turn_chart {m₀ : ℝ} {P : AngleChange} {x y : E4} {β : ℝ}
    (h01 : y 0 = x 0 ∧ y 1 = x 1) (hy : normal y = ‖normal x‖ • dirPoint β)
    (hβ : β ∈ Ioc (m₀ - π) (m₀ + π))
    (h : normal x ≠ 0 → ∀ C, 2 ≤ C → P.toFun C (angle m₀ (normal x)) = β) :
    sliceMap (turnMap m₀ P) (chart m m' x) = chart m m' y := by
  rcases eq_or_ne (normal x) 0 with h0 | h0
  · have hy0 : normal y = 0 := by rw [hy, h0, norm_zero, zero_smul]
    simp only [chart, squeeze, h0, hy0, h01.1, h01.2, smul_zero]
    exact sliceMap_turn_of_zero
  · set k := (√(1 + ‖normal x‖ ^ 2) * 8)⁻¹
    have hk : 0 < k := inv_pos.2 (by positivity)
    have hne : k • normal x ≠ 0 := smul_ne_zero hk.ne' h0
    have hW := norm_squeeze_normal_lt (normal x)
    have hang : angle m₀ (k • normal x) = angle m₀ (normal x) := by
      conv_lhs => rw [← norm_smul_dirPoint_angle m₀ (normal x), smul_smul]
      exact angle_smul_dirPoint (mul_pos hk (norm_pos_iff.2 h0)) (angle_mem_Ioc _ _)
    rw [chart, chart, squeeze, squeeze, h01.1, h01.2]
    refine (sliceMap_turn_tubePoint hW hne hβ ?_).trans ?_
    · rw [hang]
      exact h h0 _ (two_le_radius_tubeSpace hW hne)
    · congr 3
      rw [hy, norm_smul, norm_smul, norm_dirPoint, norm_norm, mul_one,
        Real.norm_of_nonneg hk.le, smul_smul]

theorem arg_normal_mem {x : E4} (hx : 0 ≤ x 3) : arg (normal x) ∈ Icc 0 π :=
  ⟨arg_nonneg_iff.2 hx, arg_le_pi _⟩

theorem angle_normal {x : E4} (hx : 0 ≤ x 3) (h0 : normal x ≠ 0) :
    angle (π / 2) (normal x) = arg (normal x) := by
  obtain ⟨h1, h2⟩ := arg_normal_mem hx
  have e : angle (π / 2) (‖normal x‖ • dirPoint (arg (normal x))) = arg (normal x) :=
    angle_smul_dirPoint (norm_pos_iff.2 h0)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rwa [real_smul, dirPoint_eq_exp, norm_mul_exp_arg_mul_I] at e

theorem openSphere_chart {x : E4} (hx : 0 ≤ x 3) :
    openSphere (chart m m' x) = chart m m' (cornerMap 0 x) := by
  obtain ⟨h1, h2⟩ := arg_normal_mem hx
  refine sliceMap_turn_chart ⟨by simp [cornerMap], by simp [cornerMap]⟩ (normal_cornerMap 0 x)
    ?_ fun h0 C hC => ?_
  · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, zero_add]
    constructor <;> linarith [Real.pi_pos]
  · rw [angle_normal hx h0]
    refine (openAngle_of_ge hC _).trans ?_
    simp
    ring

theorem middleSphere_chart {x : E4} (hx : 0 ≤ x 3) :
    middleSphere (chart m m' (quarterTurn x)) = chart m m' (cornerMap 1 x) := by
  obtain ⟨h1, h2⟩ := arg_normal_mem hx
  have hn : ‖normal (quarterTurn x)‖ = ‖normal x‖ := by simp [normal_quarterTurn]
  refine sliceMap_turn_chart ⟨by simp [cornerMap, quarterTurn_apply],
    by simp [cornerMap, quarterTurn_apply]⟩ (by rw [hn, normal_cornerMap]) ?_ fun h0 C _ => ?_
  · simp only [Fin.val_one, Nat.cast_one, mul_one]
    constructor <;> linarith [Real.pi_pos]
  · rw [normal_quarterTurn] at h0 ⊢
    have h0' := right_ne_zero_of_mul h0
    have e : I * normal x = ‖normal x‖ • dirPoint (π / 2 + arg (normal x)) := by
      rw [real_smul, ← dirPoint_mul, mul_left_comm, dirPoint_eq_exp (arg _),
        norm_mul_exp_arg_mul_I]
      congr 1
      refine Complex.ext ?_ ?_ <;> simp [dirPoint]
    rw [e, angle_smul_dirPoint (norm_pos_iff.2 h0')
      ⟨by linarith [Real.pi_pos], by linarith⟩]
    simp only [middleChange, Fin.val_one, Nat.cast_one]
    ring

theorem mirror_chart (x : E4) :
    mirror (chart m m' x) = chart m m' !₂[x 0, x 1, x 2, -x 3] := by
  set W := (squeeze m m' x).2.2 with hW
  have hn : normal !₂[x 0, x 1, x 2, -x 3] = starRingEnd ℂ (normal x) := by
    refine Complex.ext ?_ ?_ <;> simp [normal]
  have hs : squeeze m m' !₂[x 0, x 1, x 2, -x 3] =
      ((squeeze m m' x).1, (squeeze m m' x).2.1, starRingEnd ℂ W) := by
    simp [squeeze, hW, hn, Complex.real_smul, map_mul]
    exact Or.inl (Or.inl (map_ofNat _ 8).symm)
  have ht : ∀ γ, tubeSpace γ (starRingEnd ℂ W) =
      ((tubeSpace γ W).1, -(tubeSpace γ W).2) := fun γ => by
    have e : normSq (1 - starRingEnd ℂ W) = normSq (1 - W) := by
      rw [← normSq_conj (1 - W), map_sub (starRingEnd ℂ), map_one]
    simp [tubeSpace, e, neg_div]
  refine Subtype.ext ?_
  rw [show chart m m' !₂[x 0, x 1, x 2, -x 3] = tubePoint _ from rfl, hs,
    coe_tubePoint (by simpa using norm_squeeze_lt x), tubeVal]
  change assemble (zCoord _) ((spaceCoord _).1, -(spaceCoord _).2) = _
  rw [show chart m m' x = tubePoint _ from rfl, coe_tubePoint (norm_squeeze_lt x), tubeVal,
    zCoord_assemble, spaceCoord_assemble, ht]
  simp [heightSq, hW]

theorem cornerMap_two {x : E4} (hx : 0 ≤ x 3) :
    cornerMap 2 x = !₂[cornerMap 0 (flipThird x) 0, cornerMap 0 (flipThird x) 1,
      cornerMap 0 (flipThird x) 2, -cornerMap 0 (flipThird x) 3] := by
  rcases eq_or_ne (normal x) 0 with h0 | h0
  · have h2 : x 2 = 0 := congrArg re h0
    have h3 : x 3 = 0 := congrArg im h0
    refine PiLp.ext fun i => ?_
    fin_cases i <;> simp [cornerMap, flipThird_apply, h2, h3, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · obtain ⟨h1, h2⟩ := arg_normal_mem hx
    have hflip : (⟨-x 2, x 3⟩ : ℂ) = ‖normal x‖ • dirPoint (π - arg (normal x)) := by
      have h := norm_mul_exp_arg_mul_I (normal x)
      rw [← dirPoint_eq_exp, ← real_smul] at h
      have hre := congrArg re h
      have him := congrArg im h
      simp only [smul_re, smul_im, smul_eq_mul, dirPoint, normal] at hre him
      refine Complex.ext ?_ ?_
      · simp [dirPoint, normal, hre]
      · simp [dirPoint, normal, him]
    have harg : arg (⟨-x 2, x 3⟩ : ℂ) = π - arg (normal x) := by
      rw [hflip, real_smul, arg_real_mul _ (norm_pos_iff.2 h0), dirPoint_eq_exp, exp_mul_I,
        arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩]
    have hnorm : ‖(⟨-x 2, x 3⟩ : ℂ)‖ = ‖normal x‖ := by
      simp [hflip, norm_dirPoint]
    have e : 2 * π * ((2 : Fin 3) : ℕ) / 3 + 2 * arg (⟨x 2, x 3⟩ : ℂ) / 3 =
        -(2 * (π - arg (normal x)) / 3) + 2 * π := by
      simp [normal]; ring
    refine PiLp.ext fun i => ?_
    fin_cases i
    · simp [cornerMap, flipThird_apply]
    · simp [cornerMap, flipThird_apply]
    · simp only [cornerMap, flipThird_apply]
      simp only [Fin.isValue, Matrix.cons_val, Fin.reduceFinMk]
      rw [e, Real.cos_add_two_pi, Real.cos_neg, harg, hnorm]
      simp [normal]
    · simp only [cornerMap, flipThird_apply]
      simp only [Fin.isValue, Matrix.cons_val, Fin.reduceFinMk]
      rw [e, Real.sin_add_two_pi, Real.sin_neg, harg, hnorm]
      simp [normal]

theorem mirror_openSphere_chart {x : E4} (hx : 0 ≤ x 3) :
    mirror (openSphere (chart m m' (flipThird x))) = chart m m' (cornerMap 2 x) := by
  rw [openSphere_chart (by simpa [flipThird_apply] using hx), mirror_chart, ← cornerMap_two hx]

/-- A point of the torus is the centre of a chart. -/
theorem exists_chart_zero {p : S4} (hp : bip p = 0) : ∃ m m', chart m m' 0 = p := by
  obtain ⟨hh, hs, -⟩ := mem_of_bipolar_eq_zero hp
  have hz : zCoord (p : E5) ≠ 0 := fun h => by
    have := norm_zCoord_sq p
    rw [h, hs, norm_zero] at this
    norm_num [core] at this
  have hu : (spaceCoord (p : E5)).1 ≠ 0 := fun h => by
    simp only [heightSq, h, hh, norm_zero] at hs
    norm_num [core] at hs
  have hkey : ∀ w : ℂ, w ≠ 0 → w ∈ branchDomain (angle 0 w) ∧
      angle (angle 0 w) w = angle 0 w := fun w hw => by
    have e := norm_smul_dirPoint_angle 0 w
    have hmem : angle 0 w ∈ Ioo (angle 0 w - π) (angle 0 w + π) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    constructor
    · have h := smul_dirPoint_mem_branchDomain (norm_pos_iff.2 hw) hmem
      rwa [e] at h
    · have h := angle_smul_dirPoint (norm_pos_iff.2 hw) (Ioo_subset_Ioc_self hmem)
      rwa [e] at h
  refine ⟨angle 0 (zCoord (p : E5)), angle 0 (spaceCoord (p : E5)).1, ?_⟩
  have htr : transverse (spaceCoord (p : E5)) = 0 := by
    rw [transverse, show bipolar (spaceCoord (p : E5)) = 0 from hp, smul_zero]
  have h := (tubeDiffeo (angle 0 (zCoord (p : E5))) (angle 0 (spaceCoord (p : E5)).1)).right_inv
    (x := p) ⟨(hkey _ hz).1, (hkey _ hu).1, by rw [htr]; exact mem_ball_self (by norm_num)⟩
  refine Eq.trans ?_ h
  change tubePoint (squeeze _ _ 0) = tubePoint (angle _ (zCoord (p : E5)),
    angle _ (spaceCoord (p : E5)).1, transverse (spaceCoord (p : E5)))
  have e0 : normal (0 : E4) = 0 := by refine Complex.ext ?_ ?_ <;> simp [normal]
  simp [squeeze, e0, (hkey _ hz).2, (hkey _ hu).2, htr]

/-- The corner chart of a model: a turn, the chart, and the inverse of the model's map. -/
def modelChart (L : E4 ≃ₗᵢ[ℝ] E4) (G : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 S4 ∞) (m m' : ℝ) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
  ((linearDiffeo L).trans (chartDiffeo m m')).trans G.symm

theorem modelChart_spec (L : E4 ≃ₗᵢ[ℝ] E4) (G : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 S4 ∞)
    (hG : ∀ x, chart m m' x ∈ G.target) :
    IsOpenEmbedding (modelChart L G m m') ∧
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (modelChart L G m m') ∧
      ∀ x, G (modelChart L G m m' x) = chart m m' (L x) := by
  have hs : (modelChart L G m m').source = univ := eq_univ_of_forall fun x =>
    ⟨⟨mem_univ x, source_chartDiffeo.ge (mem_univ _)⟩, hG (L x)⟩
  exact ⟨(modelChart L G m m').toOpenPartialHomeomorph.isOpenEmbedding hs,
    fun x => ⟨modelChart L G m m', hs ▸ mem_univ x, fun _ _ => rfl⟩,
    fun x => G.right_inv (hG (L x))⟩

theorem chart_mem_capTarget (x : E4) : chart m m' x ∈ capDiffeo.target := by
  have h := heightSq_tubeSpace_lt (γ := (squeeze m m' x).2.1)
      (norm_squeeze_lt (m := m) (m' := m') x)
  rw [← spaceCoord_chart] at h
  have h2 : (spaceCoord (chart m m' x : E5)).2 ^ 2 < 1 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt h
  change 0 < 1 + (spaceCoord (chart m m' x : E5)).2
  nlinarith

theorem chart_mem_ringTarget (x : E4) : chart m m' x ∈ ringDiffeo.target := by
  have hs := heightSq_tubeSpace_lt (γ := (squeeze m m' x).2.1)
      (norm_squeeze_lt (m := m) (m' := m') x)
  have hz : zCoord (chart m m' x : E5) ≠ 0 := fun h => by
    have := norm_zCoord_sq (chart m m' x)
    rw [h, spaceCoord_chart, norm_zero] at this
    linarith
  refine ⟨hz, ?_⟩
  have hW : ‖(squeeze m m' x).2.2‖ < 1 / 8 := norm_squeeze_normal_lt _
  set W := (squeeze m m' x).2.2
  have hN := normSq_one_sub_pos (W := W) (hW.trans (by norm_num))
  have hbound : -1 < (spaceCoord (chart m m' x : E5)).2 / core := by
    rw [spaceCoord_chart]
    simp only [tubeSpace]
    rw [mul_div_assoc, mul_div_cancel_left₀ _ core_ne_zero, lt_div_iff₀ hN]
    have h1 := abs_le.1 (Complex.abs_im_le_norm W)
    have h2 := abs_le.1 (Complex.abs_re_le_norm W)
    have h3 : (1 - W.re) ^ 2 ≤ normSq (1 - W) := by
      simp [normSq_apply]; nlinarith
    nlinarith
  linarith

theorem bip_eq_zero_of_mem_iInter {p : S4} (h : p ∈ ⋂ c, piece c) : bip p = 0 := by
  rw [mem_iInter] at h
  refine plane_injective (((Trisection.SphereTrisection.mem_sector_inter_iff _).1
    ⟨h 0, h 1, h 2⟩).trans ?_)
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [plane]

theorem iInter_piece_eq : (⋂ c, piece c) = {p | bip p = 0} := by
  refine subset_antisymm (fun p => bip_eq_zero_of_mem_iInter) fun p hp => mem_iInter.2 fun c => ?_
  change plane (bip p) ∈ Trisection.sector c
  rw [show bip p = 0 from hp]
  exact plane_zero_mem_sector c

theorem cap_mem_iff (q : E4) :
    q ∈ Trisection.model 0 ↔ 0 ≤ (spaceCoord (cap q : E5)).2 := by
  rw [Trisection.TorusDiagram.model_zero, mem_closedBall_zero_iff]
  exact (Trisection.SphereTrisection.cap_four_nonneg_iff q).1.symm

theorem chart_height (x : E4) :
    ∃ t : ℝ, 0 < t ∧ (spaceCoord (chart m m' x : E5)).2 = t * x 3 := by
  obtain ⟨t, ht, h⟩ := exists_bip_chart (m := m) (m' := m') x
  have h' := congrArg im h
  simp [bip, bipolar, normal] at h'
  exact ⟨t / (2 * core), div_pos ht (by positivity [core_pos]), by
    field_simp [core_ne_zero]; linarith⟩

/-- The corner condition for the opened half sphere, before or after a reflection. -/
theorem exists_openCorner {L : E4 ≃ₗᵢ[ℝ] E4} (hL : ∀ x, L x 3 = x 3) {q : E4}
    (hq0 : bip (cap q) = 0) :
    ∃ (m m' : ℝ) (a : E4 → E4), IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧
      a 0 = q ∧ a ⁻¹' Trisection.model 0 = {x : E4 | 0 ≤ x 3} ∧
      ∀ x, cap (a x) = chart m m' (L x) := by
  obtain ⟨m, m', hc⟩ := exists_chart_zero hq0
  obtain ⟨h1, h2, h3⟩ := modelChart_spec L capDiffeo (chart_mem_capTarget (m := m) (m' := m'))
  refine ⟨m, m', _, h1, h2, ?_, ?_, h3⟩
  · change capInv (chart m m' (L 0)) = q
    rw [map_zero, hc, capInv_cap]
  · ext x
    obtain ⟨t, ht, h⟩ := chart_height (m := m) (m' := m') (L x)
    rw [mem_preimage, cap_mem_iff, show cap (modelChart L capDiffeo m m' x) = _ from h3 x, h, hL,
      mem_ofPred_eq, mul_nonneg_iff_of_pos_left ht]

/-- The corner condition for each piece. -/
theorem exists_cornerCharts (c : Fin 3) {q : E4} (hq : q ∈ Trisection.model (params c))
    (hqs : pieceMap c q ∈ ⋂ c', piece c') :
    ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
      a ⁻¹' Trisection.model (params c) = {x : E4 | 0 ≤ x 3} ∧
      IsTrisectionChart piece φ ∧ ∀ x, 0 ≤ x 3 → pieceMap c (a x) = φ (cornerMap c x) := by
  have h0 := bip_eq_zero_of_mem_iInter hqs
  fin_cases c
  · have hq0 : bip (cap q) = 0 :=
      (isOpening_zero.bip_eq_zero_iff (image_cap.subset (mem_image_of_mem _ hq))).1 h0
    obtain ⟨m, m', a, h1, h2, h3, h4, h5⟩ :=
      exists_openCorner (L := LinearIsometryEquiv.refl ℝ E4) (fun _ => rfl) hq0
    refine ⟨a, chart m m', h1, h2, h3, h4, isTrisectionChart_chart, fun x hx => ?_⟩
    change openSphere (cap (a x)) = _
    rw [h5]
    exact openSphere_chart hx
  · have hq0 : bip (ring q) = 0 :=
      (isOpening_one.bip_eq_zero_iff (image_ring.subset (mem_image_of_mem _ hq))).1 h0
    obtain ⟨m, m', hc⟩ := exists_chart_zero hq0
    obtain ⟨h1, h2, h3⟩ :=
      modelChart_spec quarterTurn ringDiffeo (chart_mem_ringTarget (m := m) (m' := m'))
    refine ⟨_, chart m m', h1, h2, ?_, ?_, isTrisectionChart_chart, fun x hx => ?_⟩
    · change ringInv (chart m m' (quarterTurn 0)) = q
      rw [map_zero, hc]
      exact ringDiffeo.left_inv (model_one_subset_ringSource hq)
    · ext x
      have hsrc : modelChart quarterTurn ringDiffeo m m' x ∈ ringSource :=
        ringDiffeo.map_target (chart_mem_ringTarget _)
      obtain ⟨t, ht, h⟩ := exists_bip_chart (m := m) (m' := m') (quarterTurn x)
      have hre : (bip (chart m m' (quarterTurn x))).re = -(t * x 3) := by
        rw [h]
        simp [quarterTurn_apply, normal]
      change modelChart quarterTurn ringDiffeo m m' x ∈ Trisection.model 1 ↔ 0 ≤ x 3
      rw [mem_model_one_iff, ← spaceCoord_ring hsrc,
        show ring (modelChart quarterTurn ringDiffeo m m' x) = _ from h3 x]
      simp only [bip, bipolar] at hre
      constructor <;> intro hh <;> nlinarith
    · change middleSphere (ring (modelChart quarterTurn ringDiffeo m m' x)) = _
      rw [show ring (modelChart quarterTurn ringDiffeo m m' x) = _ from h3 x]
      exact middleSphere_chart hx
  · have hbo : bip (openSphere (cap q)) = 0 := by
      change bip (mirror (openSphere (cap q))) = 0 at h0
      rw [bip_mirror, map_eq_zero] at h0
      exact h0
    have hq0 : bip (cap q) = 0 :=
      (isOpening_zero.bip_eq_zero_iff (image_cap.subset (mem_image_of_mem _ hq))).1 hbo
    obtain ⟨m, m', a, h1, h2, h3, h4, h5⟩ :=
      exists_openCorner (L := flipThird) (fun x => by simp [flipThird_apply]) hq0
    refine ⟨a, chart m m', h1, h2, h3, h4, isTrisectionChart_chart, fun x hx => ?_⟩
    change mirror (openSphere (cap (a x))) = _
    rw [h5]
    exact mirror_openSphere_chart hx

end HandleCalculus.Stabilising

end
