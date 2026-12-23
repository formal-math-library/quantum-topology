/-
Spanning discs of the circles of a column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Crossings
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Erase
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Transfer
import Canon.Bridge.Proofs.Knot.Sphere

/-!
# Discs over the walls

The circle over a centre bounds in the sphere the disc over the segment from the centre out to
the rim.  Off the circles the surgery map carries this disc into the wall and nothing else, so a
closed curve which crosses the wall once crosses the disc once.

## Main definitions

* `HandleCalculus.Calculus.sideSegment`: the segment of a row on one side.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.mem_sideSegment_iff`
* `HandleCalculus.Calculus.exists_sideDisc`
* `HandleCalculus.Calculus.crossesOnce_of_crossesOnceAt`
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree SpatialFramedLink toSphereThree unitPoint)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)
open HandleCalculus.HollowCut (bump)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {k n : ℕ} {c : Fin n → ℂ} {e : ℝ} {l : Fin k} {i : Fin n}
  {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin n → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}

/-- The segment of the row from the hole on the side `e` outwards. -/
def sideSegment (k : ℕ) (e : ℝ) (l : Fin k) : Set ℂ :=
  {w | w.im = rowHeight k l ∧ 1 / 8 ≤ e * w.re}

/-- The left wall lies over the left segment. -/
theorem mem_leftWall_iff (y : Y.carrier) :
    y ∈ leftWall k j l ↔ secondCoord (j y) ∈ sideSegment k (-1) l := by
  refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

/-- The right wall lies over the right segment. -/
theorem mem_rightWall_iff (y : Y.carrier) :
    y ∈ rightWall k j l ↔ secondCoord (j y) ∈ sideSegment k 1 l := by
  refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

namespace IsColumnLevel

/-- The holes of other centres lie off the segment. -/
theorem lt_norm_sub_of_mem_sideSegment (h : IsColumnLevel k c Y j A ψ σ α β m)
    (hc : ∀ i, ∃ a l', |a| = (1 / 8 : ℝ) ∧ c i = ⟨a, rowHeight k l'⟩) (he : e = 1 ∨ e = -1)
    (hi : c i = ⟨e / 8, rowHeight k l⟩) {w : ℂ} (hw : w ∈ sideSegment k e l) {i' : Fin n}
    (hne : i' ≠ i) : holeRadius k < ‖w - c i'‖ := by
  obtain ⟨a, l', ha, hi'⟩ := hc i'
  obtain ⟨hg, -⟩ := rowGap_mem k
  have h8 : holeRadius k = rowGap k / 8 := rfl
  rcases eq_or_ne l l' with rfl | hl
  · have hne' : a ≠ e / 8 := fun hae => by
      have hsep := h.circles.sep i' i hne
      rw [unitCentre, unitCentre, hi', hi, hae, sub_self, norm_zero] at hsep
      linarith [h.circles.pos]
    have hea : e * a = -(1 / 8) := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 8) |>.1 ha with rfl | rfl <;>
        rcases he with rfl | rfl <;> first | (norm_num; done) | norm_num at hne'
    have h1 : |(w - c i').re| ≤ ‖w - c i'‖ := Complex.abs_re_le_norm _
    have h2 : e * (w - c i').re ≤ |(w - c i').re| := by
      rcases he with rfl | rfl
      · rw [one_mul]
        exact le_abs_self _
      · rw [neg_one_mul]
        exact neg_le_abs _
    have h3 : e * (w - c i').re = e * w.re - e * a := by rw [hi', Complex.sub_re, mul_sub]
    linarith [hw.2, (holeRadius_mem k).2]
  · have h1 := rowGap_le_abs_sub hl
    have h2 := Complex.abs_im_le_norm (w - c i')
    rw [hi', Complex.sub_im, hw.1] at h2
    rw [hi']
    linarith

/-- **Off the circles the surgery map keeps the segment.** -/
theorem mem_sideSegment_iff (h : IsColumnLevel k c Y j A ψ σ α β m)
    (hc : ∀ i, ∃ a l', |a| = (1 / 8 : ℝ) ∧ c i = ⟨a, rowHeight k l'⟩) (he : e = 1 ∨ e = -1)
    (hi : c i = ⟨e / 8, rowHeight k l⟩) {q : SphereThree}
    (hq : q ∉ (roundFramedLink h.circles).toLink.sphereImage) :
    secondCoord (j (ψ q)) ∈ sideSegment k e l ↔ planeCoord A q ∈ sideSegment k e l := by
  by_cases hfar : ∀ i', i' ≠ i → holeRadius k ≤ ‖planeCoord A q - c i'‖
  · obtain ⟨a, ha, hy⟩ := h.exists_pos_smul_eq hq hfar
    change secondCoord (j (ψ q)) - c i = a • (planeCoord A q - c i) at hy
    have h1 := congrArg Complex.im hy
    have h2 := congrArg Complex.re hy
    simp only [Complex.sub_im, Complex.sub_re, Complex.smul_im, Complex.smul_re, smul_eq_mul, hi]
      at h1 h2
    set y := secondCoord (j (ψ q))
    set w := planeCoord A q
    have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
    have h3 : e * y.re - 1 / 8 = a * (e * w.re - 1 / 8) := by
      linear_combination e * h2 + (1 / 8 - a / 8) * hee
    refine ⟨fun ⟨hy1, hy2⟩ => ⟨?_, ?_⟩, fun ⟨hw1, hw2⟩ => ⟨?_, ?_⟩⟩
    · have := (mul_eq_zero.1 (h1.symm.trans (sub_eq_zero.2 hy1))).resolve_left ha.ne'
      linarith
    · have := (mul_nonneg_iff_of_pos_left ha).1 (h3 ▸ sub_nonneg.2 hy2)
      linarith
    · rw [hw1, sub_self, mul_zero] at h1
      linarith
    · have := mul_nonneg ha.le (sub_nonneg.2 hw2)
      linarith
  · push Not at hfar
    obtain ⟨i', hne, hi'⟩ := hfar
    refine iff_of_false (fun hy => ?_) fun hw =>
      lt_asymm hi' (h.lt_norm_sub_of_mem_sideSegment hc he hi hw hne)
    have hlt := h.lt_norm_sub_of_mem_sideSegment hc he hi hy hne
    have hsec : secondCoord ((1 / 2 : ℝ) • A.symm q.1) = planeCoord A q := by
      apply Complex.ext <;> simp [secondCoord, planeCoord]
    rw [h.apply q hq, holeMap, Kirby.Straightening.secondCoord_join, hsec] at hlt
    have hr := (holeRadius_mem k).1
    have hpos : 0 < ‖planeCoord A q - c i'‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 (h.ne_centre hq i')))
    have hle := (isHoleSystem_of_isCutData h.cutData).norm_sq_holePush_le h.radial.eq_self
      h.radial.strictMono (pow_le_pow_left₀ (norm_nonneg _) hi'.le 2) hpos (by
        have h0 := h.radial.strictMono hpos
        rw [h.radial.map_zero] at h0
        exact ((by positivity : 0 < holeRadius k ^ 2 / 4).trans h0).le)
    exact not_le.2 hlt ((sq_le_sq₀ (norm_nonneg _) hr.le).1 hle)

end IsColumnLevel

/-- **The disc over the segment.** -/
theorem exists_sideDisc (h : IsColumnLevel k c Y j A ψ σ α β m) (he : e = 1 ∨ e = -1)
    (hi : c i = ⟨e / 8, rowHeight k l⟩) :
    ∃ Δ : ℂ → S3, IsSpanningDisc (spatialLink (roundFramedLink h.circles)).toLink i Δ ∧
      ∀ q, q ∈ Δ '' closedBall 0 1 ↔ planeCoord A q ∈ sideSegment k e l := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  set H := 2 * rowHeight k l with hH
  obtain ⟨hH1, hH2⟩ := abs_le.1
    (by linarith [abs_rowHeight_le l, (rowGap_mem k).1] : |rowHeight k l| ≤ 1 / 8)
  set s := √(1 - H ^ 2) with hs
  have hs2 : s ^ 2 = 1 - H ^ 2 := Real.sq_sqrt (by rw [hH]; nlinarith)
  have hs4 : 1 / 4 < s := Real.lt_sqrt_of_sq_lt (by rw [hH]; nlinarith)
  have hspos : 0 < s := by linarith
  set τ := √((s - 1 / 4) / (s + 1 / 4)) with hτ
  have hτ2 : τ ^ 2 = (s - 1 / 4) / (s + 1 / 4) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
  have hτpos : 0 < τ := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  let N : ℂ → ℝ := fun z => τ ^ 2 * ‖z‖ ^ 2
  have hN : ∀ z, 0 < 1 + N z := fun z => by positivity
  let X : ℂ → ℝ := fun z => s * (1 - N z) / (1 + N z)
  have hX : ∀ z, s + X z = 2 * s / (1 + N z) := fun z => by
    have := (hN z).ne'
    simp only [X]
    field_simp
    ring
  let P : ℂ → E4 := fun z => join ((2 * s * τ / (1 + N z)) • z) ⟨e * X z, H⟩
  have hP1 : ∀ z, ‖A (P z)‖ = 1 := fun z => by
    rw [A.norm_map, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Kirby.Straightening.norm_sq_join, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm ⟨e * X z, H⟩, Complex.normSq_mk]
    have := (hN z).ne'
    simp only [X, N] at this ⊢
    field_simp
    linear_combination (1 + τ ^ 2 * ‖z‖ ^ 2) ^ 2 * hs2 +
      s ^ 2 * (1 - τ ^ 2 * ‖z‖ ^ 2) ^ 2 * hee
  have hNs : ContDiff ℝ ∞ N := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hXs : ContDiff ℝ ∞ X := (contDiff_const.mul (contDiff_const.sub hNs)).div
    (contDiff_const.add hNs) fun z => (hN z).ne'
  have hpair : ContDiff ℝ ∞ fun z => (⟨e * X z, H⟩ : ℂ) := by
    rw [show (fun z => (⟨e * X z, H⟩ : ℂ)) = fun z => (e * X z) • (1 : ℂ) + H • Complex.I from
      funext fun z => by apply Complex.ext <;> simp]
    exact ((contDiff_const.mul hXs).smul contDiff_const).add contDiff_const
  have hPs : ContDiff ℝ ∞ P :=
    Kirby.Straightening.contDiff_join.comp (((contDiff_const.div (contDiff_const.add hNs)
      fun z => (hN z).ne').smul contDiff_id).prodMk hpair)
  have hmem : ∀ z, A (P z) ∈ sphere (0 : E4) 1 := fun z => mem_sphere_zero_iff_norm.2 (hP1 z)
  let Δ : ℂ → S3 := fun z => ⟨A (P z), hmem z⟩
  have hΔ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ Δ :=
    (A.toContinuousLinearEquiv.contDiff.comp hPs).contMDiff.codRestrict_sphere hmem
  have hplane : ∀ z, planeCoord A (Δ z) = ⟨e * X z / 2, rowHeight k l⟩ := fun z => by
    show (1 / 2 : ℝ) • secondCoord (A.symm (A (P z))) = _
    rw [A.symm_apply_apply, Kirby.Straightening.secondCoord_join]
    apply Complex.ext <;> simp [hH]
    ring
  have hseg : ∀ z, planeCoord A (Δ z) ∈ sideSegment k e l ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [hplane, sideSegment, mem_ofPred_eq, and_iff_right rfl, mem_closedBall_zero_iff,
      show e * (e * X z / 2) = X z / 2 by linear_combination X z / 2 * hee,
      show 1 / 8 ≤ X z / 2 ↔ 1 / 4 ≤ X z by constructor <;> intro <;> linarith]
    simp only [X, N]
    rw [le_div_iff₀ (hN z), ← sq_le_one_iff₀ (norm_nonneg z)]
    have hτs : τ ^ 2 * (s + 1 / 4) = s - 1 / 4 := by rw [hτ2, div_mul_cancel₀ _ (by linarith)]
    constructor <;> intro h1
    · have : τ ^ 2 * (s + 1 / 4) * ‖z‖ ^ 2 ≤ s - 1 / 4 := by nlinarith
      rw [hτs] at this
      nlinarith
    · have : τ ^ 2 * (s + 1 / 4) * ‖z‖ ^ 2 ≤ s - 1 / 4 := by
        rw [hτs]
        nlinarith
      nlinarith
  let Q : E4 → ℂ := fun p => (τ * (s + e * (secondCoord p).re))⁻¹ • firstCoord p
  have hQ : ∀ z, Q (P z) = z := fun z => by
    simp only [Q, P, Kirby.Straightening.secondCoord_join, Kirby.Straightening.firstCoord_join,
      show e * (e * X z) = X z by rw [← mul_assoc, hee, one_mul], hX, smul_smul]
    have := (hN z).ne'
    convert one_smul ℝ z using 2
    field_simp
  refine ⟨Δ, ⟨hΔ, fun z _ z' _ e' => ?_, fun z _ => ?_, fun t => ?_⟩, fun q => ⟨?_, fun hq => ?_⟩⟩
  · rw [← hQ z, ← hQ z', A.injective (congrArg Subtype.val e' : A (P z) = A (P z'))]
  · let Qt : E4 → ℂ := fun x => Q (A.symm x)
    have hd : τ * (s + e * (secondCoord (P z)).re) ≠ 0 := by
      rw [Kirby.Straightening.secondCoord_join, ← mul_assoc e e, hee, one_mul, hX]
      exact (mul_pos hτpos (div_pos (by linarith) (hN z))).ne'
    have hQd : DifferentiableAt ℝ Qt (Δ z : E4) := by
      refine DifferentiableAt.comp (g := Q) _ ?_ A.symm.toContinuousLinearEquiv.differentiableAt
      rw [show A.symm (Δ z : E4) = P z from A.symm_apply_apply _]
      have hre : DifferentiableAt ℝ
          (fun p : E4 => τ * (s + e * (secondCoord p).re)) (P z) :=
        (((Complex.reCLM.differentiableAt.comp (P z)
          (Kirby.Straightening.contDiff_secondCoord.differentiable (by simp) (P z))).const_mul
            e).const_add s).const_mul τ
      exact (hre.inv hd).smul
        (Kirby.Straightening.contDiff_firstCoord.differentiable (by simp) (P z))
    have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (Δ z) :=
      (contMDiff_coe_sphere (m := 1) (Δ z)).mdifferentiableAt one_ne_zero
    have h1 := mfderiv_comp z (hQd.mdifferentiableAt.comp (Δ z) hcoe)
      (hΔ.mdifferentiableAt (by simp))
    rw [show (Qt ∘ Subtype.val) ∘ Δ = id from funext fun z => by
      show Q (A.symm (A (P z))) = z
      rw [A.symm_apply_apply, hQ], mfderiv_id] at h1
    intro u v huv
    exact (DFunLike.congr_fun h1 u).trans ((congrArg _ huv).trans (DFunLike.congr_fun h1 v).symm)
  · refine Subtype.ext ?_
    show A (P _) = (Knot.stereoInv (roundTube A (unitCentre c) _ i ((2 * Real.pi)⁻¹ * t, 0)) : E4)
    rw [← Knot.toSphereThree_eq_stereoInv, h.circles.toSphereThree_roundTube, Cerf.squash_zero,
      smul_zero, add_zero, unitPoint, mul_inv_cancel_left₀ Real.two_pi_pos.ne', Circle.coe_exp]
    have huc : unitCentre c i = ⟨e / 4, H⟩ := by
      rw [unitCentre, hi]
      apply Complex.ext <;> simp [hH]
      ring
    have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hne : s + 1 / 4 ≠ 0 := by linarith
    have h1 : 1 + N (Complex.exp (t * Complex.I)) = 2 * s / (s + 1 / 4) := by
      simp only [N, hn, one_pow, mul_one, hτ2]
      field_simp
      ring
    congr 1
    refine Kirby.Straightening.ext_coords ?_ ?_
    · rw [Kirby.Straightening.firstCoord_join, Kirby.firstCoord_overDisc, h1, huc,
        Complex.sq_norm ⟨e / 4, H⟩, Complex.normSq_mk]
      congr 1
      have h2 : (2 * s * τ / (2 * s / (s + 1 / 4))) ^ 2 = s ^ 2 - 1 / 16 := by
        rw [show 2 * s * τ / (2 * s / (s + 1 / 4)) = τ * (s + 1 / 4) by field_simp, mul_pow, hτ2]
        field_simp
        ring
      refine (Real.sqrt_eq_iff_eq_sq ?_ (by positivity)).2 ?_ |>.symm
      · nlinarith
      · rw [h2]
        linear_combination -hs2 - (1 / 16) * hee
    · rw [Kirby.Straightening.secondCoord_join, Kirby.secondCoord_overDisc, huc]
      refine Complex.ext ?_ rfl
      show e * (s * (1 - N _) / (1 + N _)) = e / 4
      rw [h1]
      simp only [N, hn, one_pow, mul_one, hτ2]
      field_simp
      ring
  · rintro ⟨z, hz, rfl⟩
    exact (hseg z).2 hz
  · obtain ⟨him, hre⟩ := hq
    set p := A.symm q.1
    have hn : ‖firstCoord p‖ ^ 2 + ‖secondCoord p‖ ^ 2 = 1 := by
      rw [← Kirby.Straightening.norm_sq_eq, A.symm.norm_map, mem_sphere_zero_iff_norm.1 q.2,
        one_pow]
    have him' : (secondCoord p).im = H := by
      simp only [planeCoord, Complex.smul_im, smul_eq_mul] at him
      rw [hH]
      linarith
    simp only [planeCoord, Complex.smul_re, smul_eq_mul] at hre
    set x := e * (secondCoord p).re with hx
    have hx4 : 1 / 4 ≤ x := by
      rw [hx]
      linarith
    have hsx : 0 < s + x := by linarith
    have hnu : ‖firstCoord p‖ ^ 2 = s ^ 2 - x ^ 2 := by
      rw [Complex.sq_norm (secondCoord p), Complex.normSq_apply, him'] at hn
      linear_combination hn - hs2 + (secondCoord p).re ^ 2 * hee
    set z := (τ * (s + x))⁻¹ • firstCoord p with hz
    have hNz : 1 + N z = 2 * s / (s + x) := by
      simp only [N, hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnu]
      field_simp
      ring
    have hzq : Δ z = q := by
      refine Subtype.ext ?_
      show A (P z) = q.1
      rw [← A.apply_symm_apply q.1]
      congr 1
      refine Kirby.Straightening.ext_coords ?_ ?_
      · rw [Kirby.Straightening.firstCoord_join, hNz, hz, smul_smul]
        convert one_smul ℝ (firstCoord p) using 2
        field_simp
      · rw [Kirby.Straightening.secondCoord_join]
        refine Complex.ext ?_ him'.symm
        show e * (s * (1 - N z) / (1 + N z)) = (secondCoord p).re
        rw [show 1 - N z = 2 - (1 + N z) by ring, hNz]
        field_simp
        rw [hx]
        linear_combination (secondCoord p).re * hee
    refine ⟨z, (hseg z).1 ?_, hzq⟩
    rw [hzq]
    exact ⟨him, by simp only [planeCoord, Complex.smul_re, smul_eq_mul]; linarith⟩

/-- **A curve that crosses the wall once crosses the disc once.** -/
theorem crossesOnce_of_crossesOnceAt (h : IsColumnLevel k c Y j A ψ σ α β m)
    (hc : ∀ i, ∃ a l', |a| = (1 / 8 : ℝ) ∧ c i = ⟨a, rowHeight k l'⟩) (he : e = 1 ∨ e = -1)
    (hi : c i = ⟨e / 8, rowHeight k l⟩) {Δ : ℂ → S3}
    (hdisc : IsSpanningDisc (spatialLink (roundFramedLink h.circles)).toLink i Δ)
    (hΔ : ∀ q, q ∈ Δ '' closedBall 0 1 ↔ planeCoord A q ∈ sideSegment k e l)
    {U : SpatialFramedLink} {b : Fin U.numComponents} {γ : ℝ → Y.carrier}
    (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ)
    (hγq : ∀ t, ψ ((spatialLink U).toLink b t) = γ t)
    (hoff : ∀ t, (spatialLink U).toLink b t ∉ (roundFramedLink h.circles).toLink.sphereImage)
    (hcross : CrossesOnceAt (planeHeight j) {y | secondCoord (j y) ∈ sideSegment k e l} γ) :
    CrossesOnce U b Δ := by
  obtain ⟨s, hs, huniq, hd⟩ := hcross
  set q := fun t => (spatialLink U).toLink b t
  have hq : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ q := (spatialLink U).toLink.contMDiff b
  have hiff : ∀ t, γ t ∈ {y | secondCoord (j y) ∈ sideSegment k e l} ↔ q t ∈ Δ '' closedBall 0 1 :=
    fun t => by
      rw [hΔ, ← h.mem_sideSegment_iff hc he hi (hoff t), mem_ofPred_eq, hγq]
  obtain ⟨z, hz, hzq⟩ := (hiff s).1 hs
  have hz1 : z ∈ ball (0 : ℂ) 1 := by
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h1 => ?_)
    have hexp : Complex.exp (z.arg * Complex.I) = z := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, h1, Complex.ofReal_one, one_mul]
    refine hoff s ?_
    show q s ∈ _
    rw [← hzq, ← hexp, hdisc.2.2.2 z.arg]
    exact ⟨_, mem_iUnion.2 ⟨i, _, rfl⟩,
      (congrFun Knot.toSphereThree_eq_stereoInv _).trans rfl⟩
  refine ⟨z, hz1, s, hzq.symm, fun w hw t ht => ?_, fun ⟨v, hv⟩ => ?_⟩
  · obtain ⟨a, rfl⟩ := huniq t ((hiff t).2 ⟨w, hw, ht.symm⟩)
    refine hdisc.2.1 hw hz ?_
    rw [hzq, ← ht]
    show (spatialLink U).toLink b (s + a * (2 * Real.pi)) = (spatialLink U).toLink b s
    exact ((spatialLink U).toLink.periodic b).int_mul a s
  · -- near the crossing the height is a multiple of that read in the sphere
    let G : S3 → ℝ := fun x => (planeCoord A x).im
    have hGs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ G :=
      ((Complex.imCLM.contDiff.comp ((Kirby.Straightening.contDiff_secondCoord.comp
        A.symm.toContinuousLinearEquiv.contDiff).const_smul (1 / 2 : ℝ))).contMDiff).comp
          contMDiff_coe_sphere
    have hseg : planeCoord A (q s) ∈ sideSegment k e l := (hΔ _).1 ((hiff s).1 hs)
    have hg0 : deriv (fun t => G (q t)) s = 0 := by
      have hGΔ : (G ∘ Δ) =ᶠ[𝓝 z] fun _ => rowHeight k l :=
        eventually_of_mem (isOpen_ball.mem_nhds hz1) fun u hu =>
          ((hΔ _).1 ⟨u, ball_subset_closedBall hu, rfl⟩).1
      have h1 := mfderiv_comp z (hGs.mdifferentiableAt (by simp))
        (hdisc.1.mdifferentiableAt (by simp))
      rw [hGΔ.mfderiv_eq, mfderiv_const] at h1
      have h2 := mfderiv_comp s (hGs.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      have h3 := DFunLike.congr_fun h2 (1 : ℝ)
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      refine h3.trans ?_
      show mfderiv (𝓡 3) 𝓘(ℝ) G (q s) (mfderiv 𝓘(ℝ) (𝓡 3) q s (1 : ℝ)) = 0
      rw [← hv, ← hzq]
      exact (DFunLike.congr_fun h1 v).symm
    have hw : ContDiff ℝ ∞ fun t => planeCoord A (q t) :=
      (((Kirby.Straightening.contDiff_secondCoord.comp
        A.symm.toContinuousLinearEquiv.contDiff).const_smul (1 / 2 : ℝ)).contMDiff.comp
          (contMDiff_coe_sphere.comp hq)).contDiff
    have hy : ContDiff ℝ ∞ fun t => secondCoord (j (γ t)) :=
      (Kirby.Straightening.contDiff_secondCoord.contMDiff.comp
        (h.isLevelCopy.1.comp hγ)).contDiff
    have hev : ∀ᶠ t in 𝓝 s, ∀ i', i' ≠ i → holeRadius k ≤ ‖planeCoord A (q t) - c i'‖ :=
      eventually_all.2 fun i' => eventually_imp_distrib_left.2 fun hne =>
        ((hw.continuous.sub continuous_const).norm.continuousAt.eventually
          (lt_mem_nhds (h.lt_norm_sub_of_mem_sideSegment hc he hi hseg hne))).mono fun _ => le_of_lt
    have hne : ∀ t, planeCoord A (q t) - c i ≠ 0 := fun t =>
      sub_ne_zero.2 (h.ne_centre (hoff t) i)
    set a : ℝ → ℝ := fun t => ‖secondCoord (j (γ t)) - c i‖ / ‖planeCoord A (q t) - c i‖
    have heq : ∀ᶠ t in 𝓝 s, planeHeight j (γ t) =
        rowHeight k l + a t * (G (q t) - rowHeight k l) := by
      filter_upwards [hev] with t ht
      obtain ⟨r, hr, hyw⟩ := h.exists_pos_smul_eq (hoff t) ht
      rw [hγq t] at hyw
      change secondCoord (j (γ t)) - c i = r • (planeCoord A (q t) - c i) at hyw
      have har : a t = r := by
        simp only [a, hyw, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_div_cancel_right₀ r (norm_ne_zero_iff.2 (hne t))
      have h1 := congrArg Complex.im hyw
      simp only [Complex.sub_im, Complex.smul_im, smul_eq_mul, hi] at h1
      rw [har]
      show (secondCoord (j (γ t))).im = _ + r * ((planeCoord A (q t)).im - _)
      linarith
    have had : DifferentiableAt ℝ a s := by
      refine ((((hy.differentiable (by simp) s).sub_const (c i)).norm ℝ ?_).div
        (((hw.differentiable (by simp) s).sub_const (c i)).norm ℝ (hne s))
        (norm_ne_zero_iff.2 (hne s)))
      intro h0
      have h1 : secondCoord (j (γ s)) ∈ sideSegment k e l := hs
      obtain ⟨r, hr, hyw⟩ := h.exists_pos_smul_eq (hoff s) hev.self_of_nhds
      rw [hγq s, h0] at hyw
      exact (smul_ne_zero hr.ne' (hne s)) hyw.symm
    have hgd : DifferentiableAt ℝ (fun t => G (q t)) s :=
      (hGs.comp hq).contDiff.differentiable (by simp) s
    apply hd
    rw [show planeHeight j ∘ γ = fun t => planeHeight j (γ t) from rfl,
      Filter.EventuallyEq.deriv_eq heq, deriv_const_add]
    rw [show (fun t => a t * (G (q t) - rowHeight k l)) = a * fun t => G (q t) - rowHeight k l
      from rfl, deriv_mul had (hgd.sub_const _), deriv_sub_const, hg0, mul_zero, add_zero]
    show deriv a s * (G (q s) - rowHeight k l) = 0
    rw [show G (q s) = rowHeight k l from hseg.1, sub_self, mul_zero]

end HandleCalculus.Calculus

end
