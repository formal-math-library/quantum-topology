/-
The fan of the upper half of a spun domain.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FramedIndexTwo
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.FanDisc

/-!
# The upper fan of a spun domain

Lines which fill a page cut along slits give a fan of the upper half of the closed 3-manifold to
which the page spins.  The lines come down from the highest point of the page, so a framing whose
first vector points down, except above the holes, does not point against the fan.

## Main results

* `FurtherProofs.KuperbergHennings.PageLines.isFan_fanMap`: the fan.
-/

open Set Filter Manifold Manifold.SpunDomain Kuperberg Kuperberg.IsPresentedFraming
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

namespace PageLines

variable {f : Plane → ℝ} {slit base top : Set Plane} {L : PageLines f slit base top}
  (h : IsDefining f) {x₀ : h.Carrier}

/-! ### Far from the origin -/

section Far

variable {v : Space} (hv : 0 ≤ v 2) (hfar : 2 ≤ ‖v‖)

/-- The height of the image of a point in stereographic coordinates. -/
def farHeight (v : Space) : ℝ :=
  ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 - 1) / ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1)

/-- The distance from the highest point. -/
theorem one_sub_farHeight (v : Space) :
    1 - farHeight v = 2 / ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1) := by
  have : (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1 ≠ 0 := by positivity
  rw [farHeight]
  field_simp
  ring

include hfar in
/-- Far from the origin the image is near the highest point. -/
theorem farHeight_mem : 0 ≤ farHeight v ∧ farHeight v < 1 ∧
    (v 1 + 1) * (1 - farHeight v) ≤ 2 * farHeight v - 1 := by
  have h1 : 2 ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ zero_le_two hfar 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 := one_sub_farHeight v
  rw [farHeight] at h2 ⊢
  set R := (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 with hR
  have h3 : 3 + 2 * (v 1 + 1) ≤ R := by linarith
  have hR1 : 1 ≤ R := by
    rcases le_or_gt (-1) (v 1 + 1) with h4 | h4
    · linarith
    · have : 1 < (v 1 + 1) ^ 2 := by nlinarith
      linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  have hR0 : 0 < R + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hR0.le, by rw [div_lt_one hR0]; linarith, ?_⟩
  rw [h2, mul_div_assoc', div_le_iff₀ hR0, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hR0.ne']
  linarith

include hv hfar h in
/-- Far from the origin the map is a stereographic projection. -/
theorem fanParam_snd_of_far : (L.fanParam v).2 = farHeight v := by
  obtain ⟨hy0, hy1, hr0⟩ := farHeight_mem hfar
  have e1 : (1 + farHeight v) / (1 - farHeight v) = (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 := by
    have : (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1 ≠ 0 := by positivity
    rw [one_sub_farHeight, farHeight]
    field_simp
    ring
  set y₀ := farHeight v
  set l := v 1 + 1
  have hr : ∀ y, y₀ ≤ y → y < 1 → l * (1 - y) ≤ 2 * y - 1 := fun y hy hy' => by
    rcases le_or_gt 0 (2 + l) with h2 | h2 <;> nlinarith
  have hz := isHeight (L := L) h
  have hZ : ∀ y, y₀ ≤ y → y < 1 → L.heights (l, -v 0) y =
      √((1 + y) / (1 - y) - l ^ 2 - (-v 0) ^ 2) := fun y hy hy' =>
    heights_of_round (hy0.trans hy) hy' (hr y hy hy')
  change heightInv 1 L.heights (l, -v 0) (v 2) = y₀
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (not_lt.1 fun hlt => ?_)
  · rcases lt_or_ge y 1 with hy' | hy'
    · refine ((hz.heightInv_lt_iff hv hy').2 ?_).le
      rw [hZ y hy.le hy']
      refine Real.lt_sqrt_of_sq_lt ?_
      have h4 : (1 + y₀) / (1 - y₀) < (1 + y) / (1 - y) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        linarith
      rw [e1] at h4
      linarith
    · exact (hz.heightInv_lt hv).le.trans hy'
  · have h4 := (hz.heightInv_lt_iff hv hy1).1 hlt
    rw [hZ y₀ le_rfl hy1, e1, show l ^ 2 + v 0 ^ 2 + v 2 ^ 2 - l ^ 2 - (-v 0) ^ 2 = v 2 ^ 2 by
      ring, Real.sqrt_sq hv] at h4
    exact lt_irrefl _ h4

include hv hfar in
/-- **Far from the origin the map is the given chart.** -/
theorem fanMap_of_far {e : Space → h.Carrier}
    (he : ∀ v : Space, 0 ≤ v 2 → 2 ≤ ‖v‖ → h.val (e (fanInversion v)) =
      (2 / ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1)) •
        ((!₂[v 1 + 1, ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 - 1) / 2], !₂[-v 0, v 2]) : Ambient)) :
    L.fanMap h x₀ v = e (fanInversion v) := by
  obtain ⟨hy0, hy1, hr0⟩ := farHeight_mem hfar
  obtain ⟨h1, h2, -, h4⟩ := L.round _ _ hy0 hy1 hr0
  have e2 : L.fanParam v = ((v 1 + 1, -v 0), farHeight v) :=
    Prod.ext rfl (fanParam_snd_of_far h hv hfar)
  have h5 : L.depthSq ((v 1 + 1, -v 0), farHeight v) = ((1 - farHeight v) * v 2) ^ 2 := by
    have : (v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1 ≠ 0 := by positivity
    rw [depthSq]
    dsimp only
    rw [h1, h2, h4, one_sub_farHeight, farHeight]
    field_simp
    ring
  refine h.val_injective ?_
  rw [val_fanMap h hv, he v hv hfar, e2, spunPoint, h5, Real.sqrt_sq (mul_nonneg (by linarith) hv)]
  dsimp only
  rw [h1, h2, ← one_sub_farHeight]
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
  · simp [mul_comm]
  · simp
    rw [one_sub_farHeight, farHeight]
    ring
  · simp [mul_comm]
  · simp

end Far

/-! ### The image -/

/-- The last coordinate of the image. -/
theorem height_fanMap {v : Space} (hv : 0 ≤ v 2) :
    height h (L.fanMap h x₀ v) = √(L.depthSq (L.fanParam v)) := by
  rw [height, val_fanMap h hv]
  rfl

/-- **The open half space is mapped onto the upper half of the spun domain** cut along the slits. -/
theorem image_fanMap : L.fanMap h x₀ '' {v | 0 < v 2} =
    {y | 0 < height h y ∧ (h.val y).1 ∉ slit} := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨v, hv : 0 < v 2, rfl⟩
    have H := onLine_fanParam (L := L) h hv.le
    have hd := depthSq_fanParam_pos (L := L) h hv
    refine ⟨by rw [height_fanMap h hv.le]; exact Real.sqrt_pos.2 hd, ?_⟩
    rw [val_fanMap h hv.le]
    exact L.notMem_slit _ H.lt (gap_fanParam_pos h hv)
      (apply_neg (q := ((L.fanParam v).1.1, (L.fanParam v).2)) H.lt (H.depthSq_pos_iff.1 hd))
  · obtain ⟨hy, hs⟩ := hy
    have h1 := h.spinFun_val y
    rw [spinFun, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    set p := (h.val y).1 with hp
    set u := (h.val y).2 0 with hu
    have hv : height h y = (h.val y).2 1 := rfl
    rw [← hv] at h1
    have hf : f p < 0 := by nlinarith [sq_nonneg u, pow_pos hy 2]
    obtain ⟨hp1, l, hg, hl⟩ := L.exists_pos_eq p hf hs
    have hpt : (!₂[L.pos (l, p 1), p 1] : Plane) = p := by
      ext i
      fin_cases i
      · exact hl
      · rfl
    have hs0 := L.spread_pos (l, p 1) hp1
    set S := u / L.spread (l, p 1) with hS
    have e1 : S * L.spread (l, p 1) = u := div_mul_cancel₀ _ hs0.ne'
    have e2 : L.depthSq ((l, S), p 1) = height h y ^ 2 := by
      rw [depthSq]
      dsimp only
      rw [hpt, e1]
      linarith
    have hr : S ^ 2 < L.rise (l, p 1) := by
      rw [rise, lt_div_iff₀ (pow_pos hs0 2), ← mul_pow, e1]
      dsimp only
      rw [hpt]
      nlinarith [pow_pos hy 2]
    have hZ : 0 < L.heights (l, S) (p 1) := heights_pos_iff.2 ⟨hg, hr⟩
    have hv0 : 0 < (!₂[-S, l - 1, L.heights (l, S) (p 1)] : Space) 2 := hZ
    refine ⟨_, hv0, h.val_injective ?_⟩
    have e3 : L.fanParam !₂[-S, l - 1, L.heights (l, S) (p 1)] = ((l, S), p 1) := by
      have e4 := (isHeight (L := L) h).heightInv_apply hp1 hZ
      simp [fanParam, e4]
    rw [val_fanMap h hv0.le, e3, spunPoint, e2, Real.sqrt_sq hy.le]
    dsimp only
    rw [hpt, e1]
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    fin_cases i <;> rfl

/-- The boundary plane is mapped into the surface and the part of the spun domain over the slits. -/
theorem fanMap_mem_of_eq_zero {v : Space} (hv : v 2 = 0) :
    height h (L.fanMap h x₀ v) = 0 ∨ (h.val (L.fanMap h x₀ v)).1 ∈ slit := by
  have H := onLine_fanParam (L := L) h hv.ge
  have e : L.fanParam v = ((v 1 + 1, -v 0), heightInv 1 L.heights (v 1 + 1, -v 0) 0) := by
    rw [fanParam, hv]
  rcases heightInv_eq_zero (L := L) h (v 1 + 1, -v 0) with h1 | h1
  · right
    rw [val_fanMap h hv.ge]
    exact L.mem_slit _ H.lt (by rw [e]; exact h1) H.apply_nonpos
  · left
    rw [height_fanMap h hv.ge, H.depthSq_eq, e]
    dsimp only
    rw [h1, sub_self, mul_zero, Real.sqrt_zero]

/-! ### The direction of the fan in the frame -/

/-- The points of the closed half space which do not go to a base point of the page. -/
def offBase (L : PageLines f slit base top) : Set Space :=
  {v | 0 ≤ v 2 ∧ !₂[L.pos ((L.fanParam v).1.1, (L.fanParam v).2), (L.fanParam v).2] ∉ base}

open Classical in
/-- The direction of the fan, times the last coordinate, as a tangent vector of the spun domain. -/
def fanVec (L : PageLines f slit base top) (h : IsDefining f) (x₀ : h.Carrier) (v : Space) :
    TangentSpace (𝓡 3) (L.fanMap h x₀ v) :=
  if hv : ∃ t, valDeriv h (L.fanMap h x₀ v) t = L.lineVec (L.fanParam v) then hv.choose else 0

/-- The direction of the fan in the ambient space. -/
theorem valDeriv_fanVec {v : Space} (hv : v ∈ L.offBase) :
    valDeriv h _ (L.fanVec h x₀ v) = L.lineVec (L.fanParam v) := by
  have h1 : ∃ t, valDeriv h (L.fanMap h x₀ v) t = L.lineVec (L.fanParam v) := by
    refine (mem_range_valDeriv_iff h _).2 ?_
    rw [val_fanMap h hv.1]
    exact (onLine_fanParam h hv.1).fderiv_spinFun_lineVec h hv.2
  rw [fanVec, dif_pos h1]
  exact h1.choose_spec

variable {F : (y : h.Carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) y}

/-- **The direction of the fan is continuous** in the frame, up to the boundary plane. -/
theorem continuousOn_fanVec (hF : IsFraming h.orientation F) :
    ContinuousOn (fun v => (F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v)) L.offBase := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun v : L.offBase => L.fanMap h x₀ v :=
    continuousOn_iff_continuous_domRestrict.1 ((continuousOn_fanMap h).mono fun v hv => hv.1)
  have h2 : Continuous fun v : L.offBase => valDeriv h _ (L.fanVec h x₀ v) := by
    have h3 : ContinuousOn (fun v => L.lineVec (L.fanParam v)) L.offBase := fun v hv =>
      ((onLine_fanParam h hv.1).continuousAt_lineVec h hv.2).comp_continuousWithinAt
        ((continuousOn_fanParam h v hv.1).mono fun v hv => hv.1)
    exact (continuousOn_iff_continuous_domRestrict.1 h3).congr fun v => (valDeriv_fanVec h v.2).symm
  exact hF.continuous_symm.comp (continuous_tangent_of_val h h1 h2)

include h in
/-- The open half space does not go to the base points. -/
theorem mem_offBase {v : Space} (hv : 0 < v 2) : v ∈ L.offBase :=
  ⟨hv.le, (onLine_fanParam h hv.le).notMem_base (depthSq_fanParam_pos h hv)⟩

/-- On the open half space the velocity of the vertical lines has the direction of the fan. -/
theorem exists_fanVelocity_eq {v : Space} (hv : 0 < v 2) : ∃ r : ℝ, 0 < r ∧
    fanVelocity F (L.fanMap h x₀) v = r • (F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v) := by
  obtain ⟨c, hc, hc'⟩ := exists_fderiv_fanParam (L := L) h hv
  have hd := depthSq_fanParam_pos (L := L) h hv
  have hs := Real.sqrt_pos.2 hd
  refine ⟨c / √(L.depthSq (L.fanParam v)), div_pos hc hs, ?_⟩
  rw [fanVelocity, ← map_smul]
  refine congrArg _ (injective_valDeriv h _ ?_)
  rw [map_smul, valDeriv_fanVec h (mem_offBase h hv),
    ← (onLine_fanParam h hv.le).sqrt_smul_fderiv_spunPoint h hd, smul_smul,
    div_mul_cancel₀ _ hs.ne']
  refine (valDeriv_mfderiv_fanMap h hv _).trans ?_
  rw [hc', map_smul]

/-- A vector which is not a non-negative multiple of the first coordinate vector. -/
theorem apply_zero_lt_norm {u : Space} (hu : ∀ r : ℝ, 0 ≤ r → u ≠ r • EuclideanSpace.single 0 1) :
    u 0 < ‖u‖ := by
  by_contra! hc
  have h0 : 0 ≤ u 0 := (norm_nonneg u).trans hc
  have h1 := pow_le_pow_left₀ (norm_nonneg u) hc 2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  refine hu (u 0) h0 (PiLp.ext fun i => ?_)
  fin_cases i
  · simp
  · simp
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp
    nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]

/-- **The first vector of the frame does not point against the fan.** -/
theorem fanVec_apply_zero_lt
    (hopp : ∀ y, 0 < height h y → (valDeriv h y (F y (EuclideanSpace.single 0 1))).1 1 ≤ 0 ∨
      (h.val y).1 ∈ top ∧ (valDeriv h y (F y (EuclideanSpace.single 0 1))).2 1 < 0)
    {v : Space} (hv : v ∈ L.offBase)
    (hopp₀ : height h (L.fanMap h x₀ v) = 0 → ∀ r > 0,
      valDeriv h _ (F (L.fanMap h x₀ v) (EuclideanSpace.single 0 1)) ≠ (0, !₂[0, r])) :
    (F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v) 0 <
      ‖(F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v)‖ := by
  have H := onLine_fanParam (L := L) h hv.1
  refine apply_zero_lt_norm fun r hr hu => ?_
  rw [LinearEquiv.symm_apply_eq, map_smul] at hu
  have h1 := valDeriv_fanVec (x₀ := x₀) h hv
  rw [hu, map_smul] at h1
  set b := valDeriv h _ (F (L.fanMap h x₀ v) (EuclideanSpace.single 0 1)) with hb
  rcases H.depthSq_nonneg.eq_or_lt with h0 | h0
  · obtain ⟨c, hc, hc'⟩ := H.lineVec_of_depthSq_eq_zero h hv.2 h0.symm
    rw [hc'] at h1
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at h1
      exact hc.ne (congrArg (fun p : Ambient => p.2 1) h1)
    refine hopp₀ (by rw [height_fanMap h hv.1, ← h0, Real.sqrt_zero]) (r⁻¹ * c)
      (mul_pos (inv_pos.2 (hr.lt_of_ne' hr0)) hc) ?_
    refine (inv_smul_smul₀ hr0 b).symm.trans ((congrArg (fun z => r⁻¹ • z) h1).trans ?_)
    refine Prod.ext (smul_zero _) (PiLp.ext fun i => ?_)
    fin_cases i <;> simp
  · have h2 : r * b.1 1 = √(L.depthSq (L.fanParam v)) := congrArg (fun p : Ambient => p.1 1) h1
    have h3 : r * b.2 1 = (L.lineVec (L.fanParam v)).2 1 := congrArg (fun p : Ambient => p.2 1) h1
    have h4 := Real.sqrt_pos.2 h0
    rcases hopp (L.fanMap h x₀ v) (by rw [height_fanMap h hv.1]; exact h4) with h5 | ⟨ht, h5⟩
    · nlinarith [mul_nonneg hr (neg_nonneg.2 h5)]
    · have h6 : 0 < r := hr.lt_of_ne' (by rintro rfl; rw [zero_mul] at h2; exact h4.ne h2)
      rw [val_fanMap h hv.1] at ht
      have h7 := H.lineVec_nonneg_of_mem_top h hv.2 h0 ht
      rw [← h3] at h7
      exact (mul_neg_of_pos_of_neg h6 h5).not_ge h7

/-- The velocity of a curve on the surface is orthogonal to the vectors over the last coordinate. -/
theorem inner_symm_mfderiv_eq_zero {c : h.Carrier → ℝ} (hc : ∀ y, 0 < c y)
    (hdot : ∀ y a b, dot (valDeriv h y (F y a)) (valDeriv h y (F y b)) = c y * inner ℝ a b)
    {y : h.Carrier} {u : Space} {r : ℝ} (hu : valDeriv h y (F y u) = (0, !₂[0, r]))
    {k : ℝ → h.Carrier} (hk : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ k) (hk0 : ∀ t, height h (k t) = 0)
    (hky : k 0 = y) : inner ℝ u ((F y).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) k 0 (1 : ℝ))) = 0 := by
  subst hky
  refine (mul_eq_zero.1 ((hdot _ u _).symm.trans ?_)).resolve_left (hc (k 0)).ne'
  rw [LinearEquiv.apply_symm_apply, hu]
  let l : Ambient →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ Plane Plane)
  have h1 := mfderiv_clm_comp_val h l (k 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) k 0 (1 : ℝ))
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => l (h.val (k t))) 0 = _ :=
    mfderiv_comp (g := fun y => l (h.val y)) (f := k) 0
      ((l.contMDiff.comp h.contMDiff_val).mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp))
  have h3 : (fun t => l (h.val (k t))) = fun _ => 0 := funext hk0
  rw [h3, mfderiv_const] at h2
  have h4 : (valDeriv h (k 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) k 0 (1 : ℝ))).2 1 = 0 :=
    h1.symm.trans (congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h2).symm
  simp [dot, h4]

/-- The fan arrives transversally at the discs. -/
theorem eq_zero_of_planeVelocity_eq {x : Space} (hx : x 2 = 0) (hx' : x ∈ L.offBase)
    (hd : 0 < L.depthSq (L.fanParam x)) {w : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hw : planeVelocity F (L.fanMap h x₀) x w =
      r • (F (L.fanMap h x₀ x)).symm (L.fanVec h x₀ x)) : w = 0 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, x = !₂[a, b, 0] := ⟨x 0, x 1, (eq_of_apply_two_eq_zero hx).symm⟩
  have h1 := valDeriv_fanVec (x₀ := x₀) h hx'
  rw [planeVelocity, ← map_smul] at hw
  refine eq_zero_of_mfderiv_fanMap_plane h hx hd (r := r) (x₀ := x₀) ?_
  rw [← h1, ← map_smul]
  exact congrArg (valDeriv h (L.fanMap h x₀ !₂[a, b, 0])) ((F _).symm.injective hw)

/-- **The lines of a page give a fan of the upper half of the spun domain.** -/
theorem isFan_fanMap {g : ℕ} {slit : Fin g → Set Plane} (L : PageLines f (⋃ j, slit j) base top)
    (hF : IsFraming h.orientation F) {c : h.Carrier → ℝ} (hc : ∀ y, 0 < c y)
    (hdot : ∀ y a b, dot (valDeriv h y (F y a)) (valDeriv h y (F y b)) = c y * inner ℝ a b)
    {γ : Fin g → Circle → h.Carrier} {d : Fin g → Metric.closedBall (0 : ℂ) 1 → h.Carrier}
    (hd : ∀ j, Topology.IsEmbedding (d j) ∧
      range (d j) = {y | (h.val y).1 ∈ slit j ∧ 0 ≤ height h y} ∧
      (∀ z, height h (d j z) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → d j z = γ j u)
    (hneat : ∀ j z, IsNeatAt (𝓡 3) {y | 0 ≤ height h y} {y | height h y ≤ 0} (range (d j)) (d j z))
    (hslit : Pairwise fun j j' => Disjoint (slit j) (slit j')) {e : Space → h.Carrier}
    (he : ∀ v : Space, 0 ≤ v 2 → 2 ≤ ‖v‖ → h.val (e (fanInversion v)) =
      (2 / ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 + 1)) •
        ((!₂[v 1 + 1, ((v 1 + 1) ^ 2 + v 0 ^ 2 + v 2 ^ 2 - 1) / 2], !₂[-v 0, v 2]) : Ambient))
    (hbase : ∀ y, (h.val y).1 ∈ base → ∃ j, y = γ j 1)
    (hopp : ∀ y, 0 < height h y → (valDeriv h y (F y (EuclideanSpace.single 0 1))).1 1 ≤ 0 ∨
      (h.val y).1 ∈ top ∧ (valDeriv h y (F y (EuclideanSpace.single 0 1))).2 1 < 0)
    (hopp₀ : ∀ y, height h y = 0 → (h.val y).1 1 < 1 → (∀ j, y ≠ γ j 1) → ∀ r > 0,
      valDeriv h y (F y (EuclideanSpace.single 0 1)) ≠ (0, !₂[0, r]))
    (hnear : ∀ j, IsFanNear F {y | 0 ≤ height h y} {y | height h y ≤ 0} 1 (L.fanMap h x₀) (γ j 1)) :
    IsFan F {y | 0 ≤ height h y} {y | height h y ≤ 0} γ 1 e (L.fanMap h x₀) := by
  have hbv : ∀ {v : Space}, 0 ≤ v 2 → (∀ j, L.fanMap h x₀ v ≠ γ j 1) → v ∈ L.offBase :=
    fun {v} hv hγ => ⟨hv, fun hb => by
      obtain ⟨j, hj⟩ := hbase (L.fanMap h x₀ v) (by rw [val_fanMap h hv]; exact hb)
      exact hγ j hj⟩
  have hγ0 : ∀ j, height h (γ j 1) = 0 := fun j => by
    let z : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    rw [← (hd j).2.2.2 z 1 (by simp [z])]
    exact ((hd j).2.2.1 z).2 (by simp [z])
  have hlt : ∀ {v : Space}, 0 ≤ v 2 → (∀ j, L.fanMap h x₀ v ≠ γ j 1) →
      (F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v) 0 <
        ‖(F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v)‖ := fun {v} hv hγ =>
    fanVec_apply_zero_lt h hopp (hbv hv hγ) fun h0 => hopp₀ _ h0
      (by rw [val_fanMap h hv]; exact (onLine_fanParam h hv).lt) hγ
  have hpos : ∀ {v : Space}, 0 < v 2 → 0 < height h (L.fanMap h x₀ v) := fun hv => by
    rw [height_fanMap h hv.le]
    exact Real.sqrt_pos.2 (depthSq_fanParam_pos h hv)
  have hnot : ∀ {v : Space}, 0 < v 2 → ∀ j, L.fanMap h x₀ v ≠ γ j 1 := fun hv j hj =>
    (hpos hv).ne' (hj ▸ hγ0 j)
  have hU : ⋃ j, range (d j) = {y | (h.val y).1 ∈ ⋃ j, slit j ∧ 0 ≤ height h y} := by
    ext y
    simp only [mem_iUnion, (hd _).2.1, mem_ofPred_eq, exists_and_right]
  have hopen : {v : Space | 0 < 1 * v 2} = {v | 0 < v 2} := by simp
  refine ⟨?_, fun v hv => ?_, ?_, fun v hv => ?_,
    ⟨d, fun j => ⟨(hd j).1, ?_, fun z => ?_, (hd j).2.2.2, hneat j⟩, fun j j' hj => ?_, ?_, ?_⟩,
    fun v hv hfar => ?_, fun v hv => ?_, fun x hx hγ => ?_, hnear⟩
  · simpa using continuousOn_fanMap (L := L) h (x₀ := x₀)
  · exact (contMDiffAt_fanMap h (by simpa using hv)).contMDiffWithinAt
  · rw [hopen]
    exact injOn_fanMap h
  · exact bijective_mfderiv_fanMap h (by simpa using hv)
  · rw [(hd j).2.1]
    exact fun y hy => hy.2
  · have h1 : d j z ∈ range (d j) := mem_range_self z
    rw [(hd j).2.1] at h1
    exact ⟨fun h2 => ((hd j).2.2.1 z).1 (le_antisymm h2 h1.2),
      fun h2 => (((hd j).2.2.1 z).2 h2).le⟩
  · change Disjoint (range (d j)) (range (d j'))
    rw [(hd j).2.1, (hd j').2.1]
    exact Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hslit hj) hy.1 hy'.1
  · rw [hopen, image_fanMap, hU]
    exact Set.ext fun y => ⟨fun hy => ⟨⟨hy.1.le, not_le.2 hy.1⟩, fun hy' => hy.2 hy'.1⟩,
      fun hy => ⟨not_le.1 hy.1.2, fun hs => hy.2 ⟨hs, hy.1.1⟩⟩⟩
  · rw [hU]
    rintro _ ⟨v, hv : v 2 = 0, rfl⟩
    have h0 : 0 ≤ height h (L.fanMap h x₀ v) := by
      rw [height_fanMap h hv.ge]
      exact Real.sqrt_nonneg _
    exact (fanMap_mem_of_eq_zero h hv).imp (fun h1 => ⟨h0, h1.le⟩) fun h1 => ⟨h1, h0⟩
  · exact fanMap_of_far h (by simpa using hv) hfar he
  · have hv' : 0 < v 2 := by simpa using hv
    obtain ⟨r, hr, hr'⟩ := exists_fanVelocity_eq (F := F) (L := L) (x₀ := x₀) h hv'
    rw [hr', one_mul, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_mul_of_pos_left (hlt hv'.le (hnot hv')) hr
  · have hx' := hbv hx.ge hγ
    have hlt' := hlt hx.ge hγ
    set U := fun v => (F (L.fanMap h x₀ v)).symm (L.fanVec h x₀ v) with hUdef
    have hU0 : U x ≠ 0 := fun h0 => by
      change U x 0 < ‖U x‖ at hlt'
      rw [h0] at hlt'
      simp at hlt'
    have hn := norm_pos_iff.2 hU0
    have hdisc : L.fanMap h x₀ x ∉ {y | height h y ≤ 0} → 0 < L.depthSq (L.fanParam x) := by
      intro hS
      have h1 : 0 < height h (L.fanMap h x₀ x) := not_le.1 hS
      rwa [height_fanMap h hx.ge, Real.sqrt_pos] at h1
    refine ⟨‖U x‖⁻¹ • U x, ?_, ?_, fun k hk hks hk0 => ?_, fun hS => ⟨?_, fun w r hw => ?_⟩⟩
    · have h1 : Tendsto (fun v => ‖U v‖⁻¹ • U v) (𝓝[{v | 0 < 1 * v 2}] x) (𝓝 (‖U x‖⁻¹ • U x)) := by
        have h2 : Tendsto U (𝓝[{v | 0 < 1 * v 2}] x) (𝓝 (U x)) :=
          ((continuousOn_fanVec h hF) x hx').mono fun v hv => mem_offBase h (by simpa using hv)
        exact (h2.norm.inv₀ hn.ne').smul h2
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      obtain ⟨r, hr, hr'⟩ := exists_fanVelocity_eq (F := F) (L := L) (x₀ := x₀) h
        (by simpa using hv : 0 < v 2)
      rw [hr', norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul, mul_right_comm,
        inv_mul_cancel₀ hr.ne', one_mul]
    · rw [one_mul, PiLp.smul_apply, smul_eq_mul, inv_mul_lt_iff₀ hn, mul_one]
      exact hlt'
    · have hk' : ∀ t, height h (k t) = 0 := fun t => le_antisymm (hks t).2 (hks t).1
      have hx0 : height h (L.fanMap h x₀ x) = 0 := hk0 ▸ hk' 0
      have H := onLine_fanParam (L := L) h hx.ge
      rw [height_fanMap h hx.ge, Real.sqrt_eq_zero H.depthSq_nonneg] at hx0
      obtain ⟨r, -, hr⟩ := H.lineVec_of_depthSq_eq_zero h hx'.2 hx0
      rw [inner_smul_left, inner_symm_mfderiv_eq_zero h hc hdot (u := U x) (r := r) ?_ hk hk' hk0,
        mul_zero]
      rw [hUdef, LinearEquiv.apply_symm_apply, valDeriv_fanVec h hx', hr]
    · exact contMDiffAt_fanMap_plane h hx (hdisc hS)
    · refine eq_zero_of_planeVelocity_eq h hx hx' (hdisc hS) (r := r * ‖U x‖⁻¹) (hw.trans ?_)
      rw [smul_smul]

end PageLines

end FurtherProofs.KuperbergHennings

end
