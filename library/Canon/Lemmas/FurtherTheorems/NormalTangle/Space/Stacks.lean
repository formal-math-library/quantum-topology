/-
The class of a stack of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Rescaling

/-!
# The class of a stack of framed tangles

It is the composite of the classes.

## Main results

* `FurtherTheorems.FramedCurves.HasClass.isStack`
-/

open Set HigherFusion.Ribbon
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b c : List Bool} {p q : ℝ}

/-- The heights from `p` to `q`, stretched. -/
def between (p q : ℝ) (z : ℝ × ℝ) : ℝ := p + (q - p) * z.1

/-- The stretching factor. -/
theorem fderiv_between (z : ℝ × ℝ) : fderiv ℝ (between p q) z (1, 0) = q - p := by
  have h : HasFDerivAt (between p q) ((q - p) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasFDerivAt_fst.const_mul (q - p)).const_add p
  rw [h.fderiv]
  simp

/-- A tangle that is vertical outside the heights from `p` to `q` is isotopic to the part between
them, stretched. -/
theorem exists_between {M : FramedCurves k a b} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (h0 : IsStandard M.carrier M.frameAt (Iic p) a)
    (h1 : IsStandard M.carrier M.frameAt (Ici q) b) :
    ∃ N : FramedCurves k a b, M.IsIsotopic N ∧ ∀ x,
      (x ∈ N.carrier ↔ raise (between p q) (x, 0) ∈ M.carrier) ∧ (x ∈ N.carrier → N.frameAt x =
        raiseFrame (between p q) (x, 0) (M.frameAt (raise (between p q) (x, 0)))) := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  let ψ : ℝ × ℝ → ℝ := fun z => (1 - s z.2) * z.1 + s z.2 * (p + (q - p) * z.1)
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  have hψd : ∀ z : ℝ × ℝ, fderiv ℝ ψ z (1, 0) = (1 - s z.2) + s z.2 * (q - p) := fun z => by
    have h2 := fderiv_lerp (contDiff_id : ContDiff ℝ ∞ fun h : ℝ => h)
      (by fun_prop : ContDiff ℝ ∞ fun h : ℝ => p + (q - p) * h) hs z
    have h3 : deriv (fun h : ℝ => p + (q - p) * h) z.1 = q - p := by simp
    rw [deriv_id, mul_one, h3] at h2
    exact h2
  have hT : IsFamily a b {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | raise ψ y ∈ M.carrier}
      fun y => raiseFrame ψ y (M.frameAt (raise ψ y)) := by
    refine ⟨M.isClosed_carrier.preimage (contDiff_raise hψ).continuous, fun y hy i => by
      simpa using M.mem_Ioo _ hy i, fun y hy => ?_, fun u => h0.raise fun t ht => ?_,
      fun u => h1.raise fun t ht => ?_⟩
    · refine isFramedAt_raise hψ contDiff_id (M.isFamily_still.framed (raise ψ y, y.2) hy)
        fun h => ?_
      rw [hψd] at h
      have := mul_nonneg (hs0 y.2) (sub_nonneg.2 hpq.le)
      have h2 : s y.2 = 1 := le_antisymm (hs1 _) (by linarith)
      simp only [h2] at h
      linarith
    · have h2 : t ≤ 0 := ht
      have h3 := mul_nonneg (sub_nonneg.2 (hs1 u)) (neg_nonneg.2 h2)
      have h4 := mul_nonneg (sub_nonneg.2 (hs1 u)) hp
      have h5 := mul_nonneg (hs0 u) (mul_nonneg (sub_nonneg.2 hpq.le) (neg_nonneg.2 h2))
      simp only [ψ, mem_Iic]
      linarith
    · have h2 : 1 ≤ t := ht
      have h3 := mul_nonneg (sub_nonneg.2 (hs1 u)) (sub_nonneg.2 (hq.trans h2))
      have h5 := mul_nonneg (hs0 u) (mul_nonneg (sub_nonneg.2 hpq.le) (sub_nonneg.2 h2))
      simp only [ψ, mem_Ici]
      linarith
  refine ⟨hT.curves 1, hT.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ (hT.has_curves 1), fun x => ?_⟩
  · change raise ψ (x, 0) ∈ M.carrier ↔ _
    rw [raise_eq_self (by simp [ψ, e0])]
  · change raiseFrame ψ (x, 0) (M.frameAt (raise ψ (x, 0))) = _
    rw [raise_eq_self (by simp [ψ, e0]), ← M.frameAt_eq hx]
    exact raiseFrame_eq_self (by simp [hψd, e0])
  · have h2 : raise ψ (x, 1) = raise (between p q) (x, 0) := raise_congr (by simp [ψ, e1, between])
    refine ⟨by rw [← h2]; rfl, fun hx => (hT.curves_frameAt hx).trans ?_⟩
    change raiseFrame ψ (x, 1) (M.frameAt (raise ψ (x, 1))) = _
    rw [h2]
    exact raiseFrame_congr (by rw [hψd, fderiv_between, e1]; ring)

/-- The normal vectors after stretching the heights, read in the box. -/
theorem boxVec_raiseFrame (x : EuclideanSpace ℝ (Fin (1 + 2)))
    (g : Fin (1 + 1) → EuclideanSpace ℝ (Fin (1 + 2))) (j : Fin (1 + 1)) :
    boxVec (raiseFrame (between p q) (x, 0) g j) = boxScale 1 (q - p) (boxVec (g j)) := by
  rw [raiseFrame, fderiv_between, boxScale_apply]
  ext i
  fin_cases i <;> simp [boxVec, up, FramedCurves.height]
  ring

/-- Stretching the heights, read in the box. -/
theorem raise_toCube (hpq : p < q) (x : Space) :
    raise (between p q) (toCube (boxScale 1 (q - p)⁻¹ x), 0) =
      toCube (x + toBox.symm (0, 0, p)) := by
  have h := (sub_pos.2 hpq).ne'
  refine ext_coords ?_ ?_ fun j => ?_
  · rw [raise_height, toCube_height, toCube_height, between]
    simp [boxScale_apply, toBox]
    field_simp
    ring
  · refine (raise_castSucc _ (Fin.last 1)).trans ?_
    change toCube _ row = _
    simp [boxScale_apply, toBox]
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    refine (raise_castSucc _ _).trans ?_
    change toCube _ (depth 0) = _
    simp [boxScale_apply, toBox]

variable {M : FramedCurves 1 a b} {g : TangleB.FramedHom a b}

/-- The class of a tangle is that of its part between two heights, if it is vertical elsewhere. -/
theorem HasClass.between (hM : M.HasClass g) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (h0 : IsStandard M.carrier M.frameAt (Iic p) a) (h1 : IsStandard M.carrier M.frameAt (Ici q) b)
    {C : Set Space} {A : Space → Fin 2 → Space}
    (hC : ∀ x, HigherFusion.Ribbon.height x ∈ Icc 0 (q - p) →
      (x ∈ C ↔ toCube (x + toBox.symm (0, 0, p)) ∈ M.carrier) ∧
      (x ∈ C → ∀ j, A x j = boxVec (M.frameAt (toCube (x + toBox.symm (0, 0, p))) j))) :
    IsCurveClass C 1 (q - p) (fun x => (-2 : ℝ) • cross (A x 0) (A x 1))
      (fun x => (2 : ℝ) • A x 0) g := by
  obtain ⟨N, hMN, hN⟩ := exists_between hp hpq hq h0 h1
  have h := sub_pos.2 hpq
  have key : ∀ x, HigherFusion.Ribbon.height x ∈ Icc 0 (q - p) →
      (x ∈ C ↔ toCube (boxScale 1⁻¹ (q - p)⁻¹ x) ∈ N.carrier) := fun x hx => by
    rw [inv_one, (hN _).1, raise_toCube hpq]
    exact (hC x hx).1
  have hA : ∀ x ∈ C, HigherFusion.Ribbon.height x ∈ Icc 0 (q - p) → ∀ j,
      A x j = boxScale 1⁻¹ (q - p)⁻¹ (boxVec (N.frameAt (toCube (boxScale 1⁻¹ (q - p)⁻¹ x)) j)) :=
    fun x hx hh j => by
      rw [(hN _).2 ((key x hh).1 hx), boxVec_raiseFrame, inv_one, raise_toCube hpq,
        boxScale_boxScale, one_mul, inv_mul_cancel₀ h.ne', boxScale_one_one]
      exact (hC x hh).2 hx j
  exact (hM.of_isIsotopic hMN).rescale one_pos h one_pos key fun x hx hh =>
    ⟨hA x hx hh 0, by rw [one_smul]; exact hA x hx hh 1⟩

/-- **The class of a stack of framed tangles.** -/
theorem HasClass.isStack {L : FramedCurves 1 a c} {N : FramedCurves 1 b c}
    {h : TangleB.FramedHom b c} (hM : M.HasClass g) (hN : N.HasClass h) (hL : L.IsStack M N) :
    L.HasClass (g.comp h) := by
  obtain ⟨t, ht, hMt, hNt, hLM, hLN⟩ := hL.exists_cut
  obtain ⟨e, he⟩ := exists_hasClass L
  have hK := L.isFamily_still
  have hC : ∀ {x : Space} {r : ℝ}, HigherFusion.Ribbon.height x ∈ Icc 0 r → r ≤ 1 →
      (x ∈ slice (boxPart L.still) 0 ↔ toCube x ∈ L.carrier) := fun {x r} hx hr =>
    and_iff_left ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : e = g.comp h := by
    refine IsCurveClass.eq_comp (H₁ := 1 - t) (H₂ := t) (W := 1) (C := slice (boxPart L.still) 0)
      (v := fun x => boxTangent (fun y => L.frameAt y.1) (x, 0))
      (ν := fun x => boxFraming (fun y => L.frameAt y.1) (x, 0)) ?_ (fun x hx hh => ?_) ?_ ?_ ?_
    · rw [sub_add_cancel]
      exact (isBoxFamily_box hK).isFramedCurve (isFibreField_box hK) (isFramingField_box hK) 0
    · obtain ⟨h2, h3⟩ := hLM (toCube x) hh.le
      have h4 := h2.1 hx.1
      obtain ⟨i, hi⟩ := ((hMt.sameRow (x := toCube x) (fun _ => rfl) hh.ge hh.ge).2 h4).2
      obtain ⟨h5, h6⟩ := box_of_signFrame (f := fun y => L.frameAt y.1) (y := (x, 0)) (s := i)
        ((h3 hx.1).trans hi)
      refine ⟨h6, ?_⟩
      rw [h5]
      change (bif i then -1 else 1 : ℝ) ≠ 0
      cases i <;> simp
    · rwa [sub_add_cancel]
    · have h2 := hM.between (C := slice (boxPart L.still) 0)
        (A := fun x j => boxFrame (fun y => L.frameAt y.1) (x, 0) j) le_rfl ht.1 ht.2.le
        (M.isFamily_still.bottom 0) hMt fun x hx => ?_
      · rwa [sub_zero] at h2
      · rw [sub_zero] at hx
        rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, add_zero, hC hx ht.2.le]
        obtain ⟨h3, h4⟩ := hLM (toCube x) hx.2
        refine ⟨h3, fun h5 j => ?_⟩
        rw [← h4 h5]
        rfl
    · refine hN.between
        (A := fun x j => boxFrame (fun y => L.frameAt y.1) (x + toBox.symm (0, 0, t), 0) j)
        ht.1.le ht.2 le_rfl hNt (N.isFamily_still.top 0) fun x hx => ?_
      have h2 : HigherFusion.Ribbon.height (x + toBox.symm (0, 0, t)) =
          HigherFusion.Ribbon.height x + t := by
        rw [map_add, ← toBox_snd_snd (toBox.symm _), toBox.apply_symm_apply]
      rw [mem_preimage, hC (r := 1) ⟨by linarith [hx.1, ht.1], by linarith [hx.2]⟩ le_rfl]
      obtain ⟨h3, h4⟩ := hLN (toCube (x + toBox.symm (0, 0, t))) (by
        rw [toCube_height]
        exact (le_add_of_nonneg_left hx.1).trans_eq h2.symm)
      refine ⟨h3, fun h5 j => ?_⟩
      rw [← h4 h5]
      rfl
  exact h1 ▸ he

end FurtherTheorems.FramedCurves
