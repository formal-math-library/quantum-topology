/-
Framed tangles in the coordinates of the cube.
-/
import Canon.Lemmas.Analysis.RescalingAdjust
import Canon.Lemmas.RibbonGraph.Surface.PlaneSquare
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedXShear

/-!
# Framed tangles in the coordinates of the cube

Space is squeezed into a column of width `1` before a tangle is drawn in the cube.  The image of a
framed tangle is isotopic to it.

## Main definitions

* `FurtherNotions.KirbyValue.squeeze`: this map.

## Main results

* `FurtherNotions.KirbyValue.exists_freeEndIsotopic_squeeze`: the image of a framed tangle.
-/

open Set RibbonGraphB TangleB
open scoped ContDiff Real

noncomputable section

namespace FurtherNotions.KirbyValue

variable {a c : ℕ}

/-- Space is squeezed into the column over a unit square, and the heights up to `h` are carried to
those up to `1`. -/
def squeeze (h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (toUnitInterval p.1, toUnitInterval p.2.1 - 1 / 2, p.2.2 / h)

/-- The derivative of a map that changes each of the three coordinates by a function of its own. -/
theorem fderiv_prodMap_apply {f g k : ℝ → ℝ} {f' g' k' : ℝ} {p : ℝ × ℝ × ℝ}
    (hf : HasDerivAt f f' p.1) (hg : HasDerivAt g g' p.2.1) (hk : HasDerivAt k k' p.2.2)
    (v : ℝ × ℝ × ℝ) : fderiv ℝ (fun p : ℝ × ℝ × ℝ => (f p.1, g p.2.1, k p.2.2)) p v =
      (f' * v.1, g' * v.2.1, k' * v.2.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => f p.1) _ p :=
    hf.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => g p.2.1) _ p := hg.comp_hasFDerivAt p
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => k p.2.2) _ p := hk.comp_hasFDerivAt p
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [(h1.prodMk (h2.prodMk h3)).fderiv]
  simp

/-- The maps of the depth that lead from the identity to the squeezed depth. -/
def bend (u y : ℝ) : ℝ :=
  Real.exp (-(u * Real.log π)) * ((1 - u) * y + u * Real.arctan y)

/-- The derivative of the maps of the depth. -/
theorem hasDerivAt_bend (u y : ℝ) : HasDerivAt (bend u)
    (Real.exp (-(u * Real.log π)) * ((1 - u) + u * (1 / (1 + y ^ 2)))) y := by
  have h := (((hasDerivAt_id y).const_mul (1 - u)).add
    ((Real.hasDerivAt_arctan y).const_mul u)).const_mul (Real.exp (-(u * Real.log π)))
  rw [mul_one] at h
  exact h

/-- For `u` between `0` and `1` the second factor of the derivative of `bend u` is positive. -/
theorem bend_deriv_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    0 < (1 - u) + u * (1 / (1 + y ^ 2)) := by
  have h : 0 < 1 / (1 + y ^ 2) := by positivity
  rcases hu.2.lt_or_eq with h1 | rfl
  · have := mul_nonneg hu.1 h.le
    linarith
  · simpa using h

/-- For `u` between `0` and `1` depths of absolute value less than `1` stay less than `1`. -/
theorem abs_bend_lt {u y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hy : |y| < 1) : |bend u y| < 1 := by
  have hm : StrictMono (bend u) := strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_bend u y).deriv]
    exact mul_pos (Real.exp_pos _) (bend_deriv_pos hu y)
  have h1 : bend u 1 ≤ 1 := by
    have h2 : Real.exp (-(u * Real.log π)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2
      (mul_nonneg hu.1 (Real.log_nonneg (by linarith [Real.pi_gt_three]))))
    have h3 : (1 - u) * 1 + u * Real.arctan 1 ≤ 1 := by
      rw [Real.arctan_one]
      nlinarith [Real.pi_lt_four, hu.1]
    exact mul_le_one₀ h2 (by
      rw [Real.arctan_one]
      have := mul_nonneg hu.1 Real.pi_pos.le
      linarith [hu.2]) h3
  have h2 : bend u (-1) = -bend u 1 := by
    simp only [bend, Real.arctan_neg]
    ring
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  exact abs_lt.2 ⟨(neg_le_neg h1).trans_lt (h2 ▸ hm h3), (hm h4).trans_le h1⟩

/-- The maps of the depth are smooth in the parameter and the depth together. -/
theorem contDiff_bend : ContDiff ℝ ∞ fun q : ℝ × ℝ => bend q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.arctan q.2 := Real.contDiff_arctan.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp (-(q.1 * Real.log π)) :=
    Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const).neg
  exact h2.mul (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add (contDiff_fst.mul h1))

/-- The rule for the framing vectors when the depth is squeezed. -/
def bendFrame (u : ℝ) (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  (Real.exp (u * Real.log π) * q.2.1, ((1 - u) + u * (1 / (1 + q.1.2.1 ^ 2))) * q.2.2.1,
    Real.exp (u * Real.log π) * q.2.2.2)

/-- The rule for the framing vectors is smooth in the parameter, the point and the vector together.
-/
theorem contDiff_bendFrame : ContDiff ℝ ∞ fun x : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) =>
    bendFrame x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) => 1 / (1 + x.2.1.2.1 ^ 2) :=
    contDiff_const.div (by fun_prop) fun x => by positivity
  exact ContDiff.prodMk (by fun_prop) (ContDiff.prodMk (by fun_prop) (by fun_prop))

/-- The derivative of the map of space that changes the depth by `bend u`. -/
theorem fderiv_bend (u : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, bend u p.2.1, p.2.2)) p v = (v.1,
      Real.exp (-(u * Real.log π)) * ((1 - u) + u * (1 / (1 + p.2.1 ^ 2))) * v.2.1, v.2.2) := by
  refine (fderiv_prodMap_apply (hasDerivAt_id _) (hasDerivAt_bend u _) (hasDerivAt_id _) v).trans ?_
  rw [one_mul, one_mul]

/-- The depth of a framed tangle may be squeezed. -/
theorem isCarriedBy_bend (S : FramedTangleB a c) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S.IsCarriedBy (fun p => (p.1, bend u p.2.1, p.2.2)) (bendFrame u) := by
  have hpos (y : ℝ) : 0 < Real.exp (-(u * Real.log π)) * ((1 - u) + u * (1 / (1 + y ^ 2))) :=
    mul_pos (Real.exp_pos _) (bend_deriv_pos hu y)
  have hm : StrictMono (bend u) := strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_bend u y).deriv]
    exact hpos y
  have h0 : bend u 0 = 0 := by simp [bend]
  have hinj {p v w : ℝ × ℝ × ℝ}
      (h : fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, bend u p.2.1, p.2.2)) p v =
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, bend u p.2.1, p.2.2)) p w) : v = w := by
    rw [fderiv_bend, fderiv_bend] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (mul_left_cancel₀ (hpos _).ne' h.2.1) h.2.2)
  have hend {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines S.width S.height) :
      ((p.1, bend u p.2.1, p.2.2) : ℝ × ℝ × ℝ) = p ∧ bendFrame u (p, (0, -1, 0)) = (0, -1, 0) := by
    obtain ⟨-, -, h, -⟩ := hp
    rw [bendFrame]
    simp only [h, h0]
    exact ⟨by rw [← h], by simp⟩
  refine ⟨⟨?_, fun p _ q _ h => ?_, fun q hq h => ?_, fun p hp hb => ?_,
    fun i => (hend (S.arc_zero_mem i)).1, fun i => (hend (S.arc_one_mem i)).1⟩, ?_,
    fun p ν v hν hv r h => ?_, fun i => (hend (S.arc_zero_mem i)).2,
    fun i => (hend (S.arc_one_mem i)).2⟩
  · exact contDiff_fst.prodMk ((contDiff_bend.comp (contDiff_const.prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hm.injective h.2.1) h.2.2)
  · exact S.toTangleB.snd_ne_zero_of_mem_orientedCarrier hq (hinj (h.trans (map_zero _).symm))
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    obtain ⟨h7, h8⟩ := abs_lt.1 (abs_bend_lt hu (abs_lt.2 ⟨h3, h4⟩))
    exact ⟨h1, h2, h7, h8, h5, h6⟩
  · exact contDiff_bendFrame.comp (contDiff_const.prodMk contDiff_id)
  · have h1 : bendFrame u (p, ν) = Real.exp (u * Real.log π) •
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, bend u p.2.1, p.2.2)) p ν := by
      rw [fderiv_bend, bendFrame]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h1, ← eq_inv_smul_iff₀ (Real.exp_pos _).ne', smul_smul, ← map_smul] at h
    exact S.ne_smul_of_mem_framing hν hv _ (hinj h)

/-- There is a rescaling of the width which squeezes the points of a tangle. -/
theorem exists_isIncrDiffeo_toUnitInterval (S : TangleB a c) : ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧
    f 0 = 0 ∧ f S.width = 1 ∧ ∀ p ∈ S.carrier, f p.1 = toUnitInterval p.1 ∧
      deriv f p.1 = 1 / (1 + p.1 ^ 2) / π := by
  obtain ⟨K, hK⟩ : ∃ K : Set ℝ, K = insert (S.width / 2) (Prod.fst '' S.carrier) := ⟨_, rfl⟩
  have hKc : IsCompact K := hK ▸ (S.isCompact_carrier.image continuous_fst).insert _
  have hKn : K.Nonempty := hK ▸ insert_nonempty _ _
  have hKs : ∀ x ∈ K, 0 < x ∧ x < S.width := by
    rw [hK]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · constructor <;> linarith [S.width_pos]
    · rw [← S.image_fst_orientedCarrier] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact S.fst_mem_Ioo_of_mem_orientedCarrier hq
  have h0 := hKs _ (hKc.sInf_mem hKn)
  have h1 := hKs _ (hKc.sSup_mem hKn)
  have h2 : sInf K ≤ sSup K := csInf_le_csSup hKn hKc.bddBelow hKc.bddAbove
  have hr : ∀ x, toUnitInterval x ∈ Ioo (0 : ℝ) 1 := fun x => range_toUnitInterval.subset ⟨x, rfl⟩
  obtain ⟨f, hf, hf', hfe, hf0, hf1, hb, ht⟩ := RescalingAdjust.exists_adjust (f := toUnitInterval)
    contDiff_toUnitInterval (fun x => by
      rw [(hasDerivAt_toUnitInterval x).deriv]
      positivity) (a := sInf K / 2) (b := (sSup K + S.width) / 2) (w := S.width) (w' := 1)
    (by linarith) (Or.inr ⟨by linarith, (hr _).1⟩) (Or.inr ⟨by linarith, (hr _).2⟩)
  refine ⟨f, ⟨hf, hf', hf.continuous.surjective ht hb⟩, hf0, hf1, fun p hp => ?_⟩
  have hpK : p.1 ∈ K := hK ▸ mem_insert_of_mem _ (mem_image_of_mem _ hp)
  have h3 : sInf K / 2 < p.1 := by linarith [csInf_le hKc.bddBelow hpK]
  have h4 : p.1 < (sSup K + S.width) / 2 := by linarith [le_csSup hKc.bddAbove hpK]
  refine ⟨hfe ⟨h3.le, h4.le⟩, ?_⟩
  have h5 : f =ᶠ[nhds p.1] toUnitInterval := Filter.mem_of_superset (Icc_mem_nhds h3 h4) hfe
  rw [h5.deriv_eq, (hasDerivAt_toUnitInterval _).deriv]

/-- **A framed tangle in the coordinates of the cube** is isotopic to it. -/
theorem exists_freeEndIsotopic_squeeze (S : FramedTangleB a c) : ∃ S' : FramedTangleB a c,
    S.FreeEndIsotopic S' ∧ S'.width = 1 ∧ S'.height = 1 ∧
      S'.carrier = squeeze S.height '' S.carrier ∧
      ∀ q ∈ S'.framing, ∃ q₀ ∈ S.framing, ∃ r > (0 : ℝ),
        q = (squeeze S.height q₀.1, r • fderiv ℝ (squeeze S.height) q₀.1 q₀.2) := by
  have hh := S.height_pos
  obtain ⟨f, hf, hf0, hf1, hfS⟩ := exists_isIncrDiffeo_toUnitInterval S.toTangleB
  have hd (z : ℝ) : HasDerivAt (fun z => z / S.height) (1 / S.height) z :=
    (hasDerivAt_id z).div_const _
  have hg : IsIncrDiffeo fun z => z / S.height :=
    ⟨contDiff_id.div_const _, fun z => by
      rw [(hd z).deriv]
      positivity, fun z => ⟨z * S.height, mul_div_cancel_right₀ z hh.ne'⟩⟩
  have hg0 : (0 : ℝ) / S.height = 0 := zero_div _
  have hiso := FramedTangleB.fixedEndIsotopic_image (S.rescale f _ hf hg hf0 hg0)
    (H := fun u p => (p.1, bend u p.2.1, p.2.2)) (G := bendFrame)
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_bend.comp (contDiff_fst.prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))) contDiff_bendFrame
    (fun p _ => by simp [bend]) (fun q _ => by simp [bendFrame])
    fun u hu => isCarriedBy_bend _ hu
  set S' := (isCarriedBy_bend (S.rescale f _ hf hg hf0 hg0) ⟨zero_le_one, le_rfl⟩).image with hS'
  have hfr : S'.framing = (fun q => (squeeze S.height q.1,
      π • fderiv ℝ (squeeze S.height) q.1 q.2)) '' S.framing := by
    rw [hS', FramedTangleB.IsCarriedBy.framing_image, FramedTangleB.framing_rescale, image_image]
    refine image_congr fun q hq => ?_
    have hq' : q.1 ∈ S.carrier := by
      rw [← S.image_fst_pairs]
      exact mem_image_of_mem _ hq
    obtain ⟨h1, h2⟩ := hfS _ hq'
    have h3 := fderiv_prodMap_apply (hasDerivAt_toUnitInterval q.1.1)
      ((hasDerivAt_toUnitInterval q.1.2.1).sub_const (1 / 2)) (hd q.1.2.2) q.2
    have h4 : Real.exp (Real.log π) = π := Real.exp_log Real.pi_pos
    refine Prod.ext (Prod.ext h1 (Prod.ext ?_ rfl)) (Eq.trans ?_ (congrArg (π • ·) h3).symm)
    · simp only [bend, squeeze, toUnitInterval, one_mul, sub_self, zero_mul, zero_add,
        Real.exp_neg, h4]
      ring
    · simp only [bendFrame, one_mul, sub_self, zero_add, h4, h2, (hd _).deriv, Prod.smul_mk,
        smul_eq_mul, Prod.mk.injEq, true_and, and_true]
      field_simp
  refine ⟨S', FramedTangleB.IsotopicB.freeEndIsotopic ⟨_, S.isRescaling_rescale hf hg hf0 hg0,
    hiso⟩, hf1, div_self hh.ne', ?_, fun q hq => ?_⟩
  · rw [← S'.image_fst_pairs, ← S.image_fst_pairs]
    refine (congrArg (Prod.fst '' ·) hfr).trans ?_
    rw [image_image, image_image]
    rfl
  · rw [hfr] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    exact ⟨q₀, hq₀, π, Real.pi_pos, rfl⟩

end FurtherNotions.KirbyValue

end
