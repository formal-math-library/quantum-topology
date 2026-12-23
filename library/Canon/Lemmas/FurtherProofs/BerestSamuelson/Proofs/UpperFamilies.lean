/-
Framed circles that move above the plane of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FramedCircle

/-!
# Framed circles that move above the plane of a plat

Above the plane and off the caps a framed circle may move beside a link. A loop of the plane acts
on a link above the collar by a circle in the collar. A small circle round a foot slides up the cap
to a cuff, and a circle round two feet may be lifted.

## Main definitions

* `Canon.PlatModel.tiltedCuff`: circles round a cap between horizontal and radial position.

## Main results

* `Canon.PlatModel.exists_markedAction_mk`: the action of a loop of the plane on a link.
* `Canon.PlatModel.exists_isIsotopic_of_family`: a framed circle may move off a link.
* `Canon.PlatModel.exists_isIsotopic_cuff`: a small circle round a foot becomes a cuff.
* `Canon.PlatModel.exists_isIsotopic_feetLoop`: a circle round two feet may be lifted.
-/

open scoped Manifold ContDiff
open Set Function Real MulOpposite

noncomputable section

namespace Canon.PlatModel

open Canon.Skein
open Canon.Skein.FourPuncturedSphere (markedPlane)

/-- The framed points in space of a link above the plane. -/
abbrev spacePoints (V : FramedLink (𝓡 3) upperHandlebody) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  tangentMap (𝓡 3) (𝓡 3) (Subtype.val : upperHandlebody → EuclideanSpace ℝ (Fin 3)) '' V.support

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A loop of the marked plane acts on a link above the collar by a circle in the collar. -/
theorem exists_markedAction_mk (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) markedPlane)
    {V : FramedLink (𝓡 3) upperHandlebody}
    (hV : ∀ p ∈ V.image, 1 / 16 < (p : EuclideanSpace ℝ (Fin 3)) 2) :
    ∃ N, markedAction R A (op (γ.skein _ R A)) (SkeinModule.mk upperOrientation R A V) =
        SkeinModule.mk upperOrientation R A N ∧
      spacePoints N = spacePoints V ∪ range fun t => spaceFramedPoint
        !₂[(γ t : ℝ × ℝ).1, (γ t : ℝ × ℝ).2, 1 / 32] ((1 / 16 : ℝ) • vertical) := by
  obtain ⟨δ, hδ⟩ := exists_markedCurve γ
  have hg : ∀ s, IsHeightMap fun z =>
      (1 - smoothTransition s) * pushHeight z + smoothTransition s * id z := fun s =>
    isHeightMap_pushHeight.combine isHeightMap_id (smoothTransition.nonneg s)
      (smoothTransition.le_one s)
  have hlow : ∀ s, Disjoint (layerMap isLayer_collar '' δ.flatLift.image)
      (heightMap (hg s) '' V.image) := fun s => by
    rw [disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, hy, e⟩
    have e' := congrArg (fun q : upperHandlebody => (q : EuclideanSpace ℝ (Fin 3)) 2) e
    simp only [heightMap_apply_two, layerMap_apply_two, id] at e'
    have h1 := (isLayer_collar.height_mem x.2).2
    have h2 := convex_Ioi (1 / 16 : ℝ) (sixteenth_lt_pushHeight y.2.1) (hV y hy)
      (sub_nonneg.2 (smoothTransition.le_one s)) (smoothTransition.nonneg s) (sub_add_cancel _ _)
    simp only [smul_eq_mul, mem_Ioi] at h2
    linarith
  have h0 : heightMap (hg 0) = heightMap isHeightMap_pushHeight := funext fun p =>
    Subtype.ext (PiLp.ext fun i => by
      fin_cases i <;> simp [heightMap, heightShift, smoothTransition.zero])
  have h1 : heightMap (hg 1) = id := funext fun p => Subtype.ext (PiLp.ext fun i => by
    fin_cases i <;> simp [heightMap, heightShift, smoothTransition.one])
  have hid : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (id : upperHandlebody → _) x) := fun x => by
    rw [mfderiv_id]; exact injective_id
  have hd : Disjoint (δ.flatLift.map (contMDiff_layerMap isLayer_collar) (injective_layerMap _)
      (isOrientationPreserving_layerMap _).injective_mfderiv).image
      (V.map contMDiff_id injective_id hid).image := by
    rw [FramedLink.image_map, FramedLink.image_map, ← h1]
    exact hlow 1
  refine ⟨FramedLink.union _ _ hd, ?_, ?_⟩
  · rw [markedAction_apply, inclusionHom_skein γ δ (congrArg range (funext fun t => (hδ t).symm)),
      SimpleClosedCurve.skein, collarUnion_mk]
    exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_union_families δ.flatLift V
      (g := fun _ => layerMap isLayer_collar) (g' := fun s => heightMap (hg s))
      ((contMDiff_layerMap _).comp contMDiff_snd)
      (contMDiff_heightMap_family (((contDiff_const.sub
        (smoothTransition.contDiff.comp contDiff_fst)).mul
          (isHeightMap_pushHeight.contDiff.comp contDiff_snd)).add
        ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_snd)) hg)
      (fun _ => injective_layerMap _) (fun s => injective_heightMap _)
      (fun _ => (isOrientationPreserving_layerMap _).injective_mfderiv)
      (fun s => (isOrientationPreserving_heightMap _).injective_mfderiv) hlow rfl rfl h0 h1 _ hd)
  · rw [spacePoints, FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
      image_union, union_comm, tangentMap_id, image_id]
    refine congrArg _ ?_
    rw [show δ.flatLift.support = range δ.flatBand from
      iUnion_const (ι := Fin 1) (range δ.flatBand), ← range_comp, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    rw [← hδ]
    exact tangentMap_val_layerMap_flatBand δ t

/-- A framed circle may move above the plane, off the caps and off a link. -/
theorem exists_isIsotopic_of_family {L N : FramedLink (𝓡 3) upperHandlebody}
    {P W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ ∞ P) (hW : ContDiff ℝ ∞ W)
    (hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, P (u, t) ∈ upperHandlebody)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image, (p : EuclideanSpace ℝ (Fin 3)) ≠ P (u, t))
    (hN : spacePoints N = spacePoints L ∪ range fun t => spaceFramedPoint (P (0, t)) (W (0, t))) :
    ∃ N' : FramedLink (𝓡 3) upperHandlebody, N.IsIsotopic N' ∧
      spacePoints N' = spacePoints L ∪ range fun t => spaceFramedPoint (P (1, t)) (W (1, t)) := by
  have hF := isSmoothFamily_spaceKnot P W hP hW hknot
  have hm : ∀ s t : ℝ, P (smoothTransition s, t) ∈ upperHandlebody := fun s =>
    hmem _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hinj : InjOn toUpper (upperHandlebody : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun a ha b hb e => by
    rw [toUpper_of_mem ha, toUpper_of_mem hb] at e
    exact congrArg Subtype.val e
  have hΦ : FramedLink.IsSmoothFamily fun (_ : Fin 1) (x : ℝ × ℝ) =>
      tangentMap (𝓡 3) (𝓡 3) toUpper (spaceFramedPoint (P (smoothTransition x.1, x.2))
        (W (smoothTransition x.1, x.2))) :=
    ⟨fun i x => (contMDiffAt_tangentMap upperHandlebody.isOpen contMDiffOn_toUpper
      (p := spaceFramedPoint _ _) (hm x.1 x.2)).comp x (hF.1 i x), fun s =>
      isFramedLinkBand_mapOn (hF.2 s) upperHandlebody.isOpen contMDiffOn_toUpper hinj
        (fun q hq => by rw [mfderiv_toUpper hq]; exact injective_id) fun _ t => hm s t⟩
  have hh := (FramedLink.isSmoothFamily_const L).append hΦ fun s => by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp'
    refine hd _ ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ t _ hp ?_
    exact congrArg Subtype.val (toUpper_of_mem (hm s t))
  have hval : ∀ {q w : EuclideanSpace ℝ (Fin 3)}, q ∈ upperHandlebody →
    tangentMap (𝓡 3) (𝓡 3) Subtype.val
      (tangentMap (𝓡 3) (𝓡 3) toUpper (spaceFramedPoint q w)) = spaceFramedPoint q w := by
    intro q w hq
    refine Bundle.TotalSpace.ext (congrArg Subtype.val (toUpper_of_mem hq)) (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) Subtype.val (toUpper q) (mfderiv (𝓡 3) (𝓡 3) toUpper q w) = w
    rw [mfderiv_toUpper hq, mfderiv_opens_val]
    rfl
  have hsupp : ∀ s, spacePoints (hh.member s) = spacePoints L ∪ range fun t =>
      spaceFramedPoint (P (smoothTransition s, t)) (W (smoothTransition s, t)) := by
    intro s
    have e : (hh.member s).support = L.support ∪ range fun t => tangentMap (𝓡 3) (𝓡 3) toUpper
        (spaceFramedPoint (P (smoothTransition s, t)) (W (smoothTransition s, t))) := by
      ext v
      simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, mem_union, mem_iUnion]
      rw [← finSumFinEquiv.exists_congr_right, Sum.exists]
      simp
    rw [spacePoints, e, image_union, ← range_comp]
    exact congrArg _ (congrArg range (funext fun t => hval (hm s t)))
  refine ⟨hh.member 1, .trans _ _ _ (FramedLink.isIsotopic_of_support_eq ?_) hh.isIsotopic, ?_⟩
  · refine (injective_tangentMap Subtype.val_injective fun x => ?_).image_injective
      (hN.trans ?_)
    · rw [mfderiv_opens_val]; exact injective_id
    · exact ((hsupp 0).trans (by rw [smoothTransition.zero])).symm
  · rw [hsupp, smoothTransition.one]

/-- An ellipse with a framing between the radial one and a transverse direction. -/
theorem isSpaceKnot_ellipse (c : EuclideanSpace ℝ (Fin 3)) {e : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (he : LinearIndependent ℝ e) {ρ a b : ℝ}
    (hρ : ρ ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0) :
    IsSpaceKnot (fun t => c + ρ • (cos (2 * π * t) • e 0 + sin (2 * π * t) • e 1))
      fun t => a • (cos (2 * π * t) • e 0 + sin (2 * π * t) • e 1) + b • e 2 where
  smooth := by fun_prop
  smooth_framing := by fun_prop
  periodic t := by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi, and_self]
  injective s t h := by
    have h' := smul_right_injective (EuclideanSpace ℝ (Fin 3)) hρ (add_left_cancel h)
    have := Fintype.linearIndependent_iff.1 he
      ![cos (2 * π * s) - cos (2 * π * t), sin (2 * π * s) - sin (2 * π * t), 0] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← sub_eq_zero] at h'
        rw [← h']
        module)
    exact FourPuncturedSphere.exists_int_of_cos_eq_sin_eq (sub_eq_zero.1 (this 0))
      (sub_eq_zero.1 (this 1))
  independent t := by
    have hd : HasDerivAt (fun t => c + ρ • (cos (2 * π * t) • e 0 + sin (2 * π * t) • e 1))
        (ρ • ((-sin (2 * π * t) * (2 * π)) • e 0 + (cos (2 * π * t) * (2 * π)) • e 1)) t := by
      have h2 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * π)
      exact (((h2.cos.smul_const _).add (h2.sin.smul_const _)).const_smul ρ).const_add c
    rw [hd.deriv, LinearIndependent.pair_iff]
    intro x y h
    have h' := Fintype.linearIndependent_iff.1 he
      ![-(x * ρ * (2 * π) * sin (2 * π * t)) + y * a * cos (2 * π * t),
        x * ρ * (2 * π) * cos (2 * π * t) + y * a * sin (2 * π * t), y * b] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [← h]
        module)
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hs := sin_sq_add_cos_sq (2 * π * t)
    have hy : y * a = 0 := by
      linear_combination cos (2 * π * t) * h0 + sin (2 * π * t) * h1 - y * a * hs
    have hx : x * (ρ * (2 * π)) = 0 := by
      linear_combination cos (2 * π * t) * h1 - sin (2 * π * t) * h0 - x * (ρ * (2 * π)) * hs
    refine ⟨(mul_eq_zero.1 hx).resolve_right (mul_ne_zero hρ two_pi_pos.ne'), ?_⟩
    rcases hab with h | h
    · exact (mul_eq_zero.1 hy).resolve_right h
    · exact (mul_eq_zero.1 h2).resolve_right h

/-- A circle round the cap in the plane `y = y₀` at the angle `φ`, in the coordinates in which the
caps are half circles; it is horizontal for `τ = 0` and radial for `τ = 1`. -/
def ringPoint (y₀ φ τ ρ t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos φ, y₀, sin φ] +
    ρ • (cos (2 * π * t) • !₂[cos φ, 0, τ * sin φ] + sin (2 * π * t) • !₂[0, 1, 0])

/-- The straightened circle round a cap, with the straightened radial framing. -/
def tiltedCuff (y₀ φ τ ρ : ℝ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint (straighten (ringPoint y₀ φ τ ρ t))
    (fderiv ℝ straighten (ringPoint y₀ φ τ ρ t)
      (cos (2 * π * t) • !₂[cos φ, 0, τ * sin φ] + sin (2 * π * t) • !₂[0, 1, 0]))

/-- The circles round a cap are above the plane and off the caps. -/
theorem ringPoint_mem {y₀ φ τ ρ : ℝ} (hy : y₀ ^ 2 = 1) (hφ : φ ∈ Ioo 0 (π / 2))
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    straighten (ringPoint y₀ φ τ ρ t) ∈ upperHandlebody := by
  have hs := sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, pi_pos])
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
  have h1 := neg_one_le_cos (2 * π * t)
  have h2 := sin_sq_add_cos_sq (2 * π * t)
  have hτρ : τ * ρ < 1 := by nlinarith [hτ.1, hτ.2, hρ.1, hρ.2]
  have hτρ0 : 0 ≤ τ * ρ := mul_nonneg hτ.1 hρ.1.le
  refine ⟨?_, fun ⟨q, hq, e⟩ => ?_⟩
  · show 0 < sin φ + ρ * (cos (2 * π * t) * (τ * sin φ) + sin (2 * π * t) * 0)
    have : 0 < 1 + τ * ρ * cos (2 * π * t) := by nlinarith
    nlinarith
  · obtain ⟨h3, h4⟩ : (cos φ + ρ * (cos (2 * π * t) * cos φ + sin (2 * π * t) * 0)) ^ 2 +
        (sin φ + ρ * (cos (2 * π * t) * (τ * sin φ) + sin (2 * π * t) * 0)) ^ 2 = 1 ∧
        (y₀ + ρ * (cos (2 * π * t) * 0 + sin (2 * π * t) * 1)) ^ 2 = 1 :=
      straighten.injective e ▸ hq
    have h5 : sin (2 * π * t) * (2 * y₀ + ρ * sin (2 * π * t)) = 0 :=
      (mul_eq_zero.1 (show ρ * (sin (2 * π * t) * (2 * y₀ + ρ * sin (2 * π * t))) = 0 by
        linear_combination h4 - hy)).resolve_left hρ.1.ne'
    have h6 : sin (2 * π * t) = 0 := (mul_eq_zero.1 h5).resolve_right fun h => by
      have h8 : ρ ^ 2 * sin (2 * π * t) ^ 2 = 4 := by
        linear_combination (ρ * sin (2 * π * t) - 2 * y₀) * h + 4 * hy
      nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.2 (sin_sq_le_one (2 * π * t))), hρ.1, hρ.2]
    have h7 := sin_sq_add_cos_sq φ
    rw [h6, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at h2
    rcases h2 with h | h <;> rw [h, h6] at h3
    · nlinarith [mul_pos hc hc, mul_pos hs hs, mul_pos hρ.1 (mul_pos hc hc),
        mul_nonneg hτρ0 (mul_pos hs hs).le, sq_nonneg (ρ * cos φ), sq_nonneg (τ * ρ * sin φ)]
    · nlinarith [mul_pos (mul_pos hρ.1 (by linarith [hρ.2] : (0 : ℝ) < 2 - ρ)) (mul_pos hc hc),
        mul_nonneg (mul_nonneg hτρ0 (by linarith : (0 : ℝ) ≤ 2 - τ * ρ)) (mul_pos hs hs).le]

/-- A circle round a cap may move off a link, between horizontal and radial position. -/
theorem exists_isIsotopic_tiltedCuff {L N : FramedLink (𝓡 3) upperHandlebody} {y₀ : ℝ}
    (hy : y₀ ^ 2 = 1) {φ τ ρ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hτ : ContDiff ℝ ∞ τ)
    (hρ : ContDiff ℝ ∞ ρ) (h : ∀ u ∈ Icc (0 : ℝ) 1,
      φ u ∈ Ioo 0 (π / 2) ∧ τ u ∈ Icc (0 : ℝ) 1 ∧ ρ u ∈ Ioo (0 : ℝ) 1)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ L.image,
      (p : EuclideanSpace ℝ (Fin 3)) ≠ straighten (ringPoint y₀ (φ u) (τ u) (ρ u) t))
    (hN : spacePoints N = spacePoints L ∪ tiltedCuff y₀ (φ 0) (τ 0) (ρ 0)) :
    ∃ N' : FramedLink (𝓡 3) upperHandlebody, N.IsIsotopic N' ∧
      spacePoints N' = spacePoints L ∪ tiltedCuff y₀ (φ 1) (τ 1) (ρ 1) := by
  have hR : ContDiff ℝ ∞ fun x : ℝ × ℝ => ringPoint y₀ (φ x.1) (τ x.1) (ρ x.1) x.2 :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [ringPoint] <;> fun_prop
  have hW : ContDiff ℝ ∞ fun x : ℝ × ℝ => (cos (2 * π * x.2) •
      !₂[cos (φ x.1), 0, τ x.1 * sin (φ x.1)] + sin (2 * π * x.2) • !₂[0, 1, 0] :
        EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  refine exists_isIsotopic_of_family
    (P := fun x => straighten (ringPoint y₀ (φ x.1) (τ x.1) (ρ x.1) x.2)) (W := fun x =>
      fderiv ℝ straighten (ringPoint y₀ (φ x.1) (τ x.1) (ρ x.1) x.2) _)
    (straighten.contDiff.comp hR)
    (((straighten.contDiff.fderiv_right (m := ∞) (by simp)).comp hR).clm_apply hW)
    (fun u hu => IsSpaceKnot.map ?_ straighten.injective fun _ => ⟨straighten, .rfl⟩)
    (fun u hu t => ringPoint_mem hy (h u hu).1 (h u hu).2.1 (h u hu).2.2 t) hd hN
  obtain ⟨h1, h2, h3⟩ := h u hu
  have hs := sin_pos_of_pos_of_lt_pi h1.1 (by linarith [h1.2, pi_pos])
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [h1.1, pi_pos], h1.2⟩
  have he : LinearIndependent ℝ ![(!₂[cos (φ u), 0, τ u * sin (φ u)] : EuclideanSpace ℝ (Fin 3)),
    !₂[0, 1, 0],
      !₂[-sin (φ u), 0, cos (φ u)]] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have g0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hg
    have g1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hg
    have g2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hg
    simp [Fin.sum_univ_three] at g0 g1 g2
    have h0 : g 0 = 0 := (mul_eq_zero.1 (show g 0 * (cos (φ u) ^ 2 + τ u * sin (φ u) ^ 2) = 0 by
      linear_combination cos (φ u) * g0 + sin (φ u) * g2)).resolve_right
        (by have := mul_nonneg h2.1 (sq_nonneg (sin (φ u))); positivity)
    rw [h0, zero_mul, zero_add, mul_eq_zero, or_iff_left hc.ne'] at g2
    intro i
    fin_cases i
    exacts [h0, g1, g2]
  simpa [ringPoint] using isSpaceKnot_ellipse !₂[cos (φ u), y₀, sin (φ u)] he h3.1.ne'
    (a := 1) (b := 0) (.inl one_ne_zero)

/-- The radial circles round a cap are the cuffs. -/
theorem tiltedCuff_one (y₀ φ ρ : ℝ) : tiltedCuff y₀ φ 1 ρ = cuff y₀ φ ρ := by
  refine congrArg range (funext fun t => ?_)
  have h1 : ringPoint y₀ φ 1 ρ t =
      axialPoint φ (1 + ρ * cos (2 * π * t)) (y₀ + ρ * sin (2 * π * t)) := by
    ext i
    fin_cases i <;> simp [ringPoint, axialPoint] <;> ring
  have h2 : (cos (2 * π * t) • !₂[cos φ, 0, 1 * sin φ] + sin
    (2 * π * t) • !₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
      axialPoint φ (cos (2 * π * t)) (sin (2 * π * t)) := by
    ext i
    fin_cases i <;> simp [axialPoint]
  rw [h1, h2, ← mfderiv_eq_fderiv]
  rfl

/-- The coordinate directions are independent. -/
theorem linearIndependent_vertical :
    LinearIndependent ℝ ![(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0], vertical] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have g0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) hg
  have g1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) hg
  have g2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) hg
  simp [Fin.sum_univ_three, vertical] at g0 g1 g2
  intro i
  fin_cases i
  exacts [g0, g1, g2]

/-- A small circle round a foot slides up the cap. -/
theorem exists_isIsotopic_cuff {V N : FramedLink (𝓡 3) upperHandlebody} {y₀ φ₁ : ℝ}
    (hy : y₀ ^ 2 = 1) (hφ₁ : φ₁ ∈ Ico (1 / 2) (π / 2))
    (hV : ∀ p ∈ V.image, 1 / 8 < (p : EuclideanSpace ℝ (Fin 3)) 2)
    (hd : ∀ φ ∈ Ioc 0 φ₁, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 10), ∀ t, ∀ p ∈ V.image,
      (p : EuclideanSpace ℝ (Fin 3)) ≠ straighten (ringPoint y₀ φ 1 ρ t))
    (hN : spacePoints N = spacePoints V ∪ range fun t => spaceFramedPoint
      !₂[1 + 1 / 10 * cos (2 * π * t), y₀ + 1 / 10 * sin (2 * π * t), 1 / 32]
      ((1 / 16 : ℝ) • vertical)) :
    ∃ N' : FramedLink (𝓡 3) upperHandlebody, N.IsIsotopic N' ∧
      spacePoints N' = spacePoints V ∪ cuff y₀ φ₁ (1 / 50) := by
  set φ₀ := arcsin 32⁻¹
  have hs : sin φ₀ = 32⁻¹ := sin_arcsin (by norm_num) (by norm_num)
  have h0 : φ₀ ∈ Ioo 0 (π / 2) :=
    ⟨arcsin_pos.2 (by norm_num), arcsin_lt_pi_div_two.2 (by norm_num)⟩
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [h0.1, pi_pos], h0.2⟩
  have hl : verticalStretch 32⁻¹ * cos φ₀ = 1 := by
    have h1 := verticalStretch_sq (z := 32⁻¹) (by rw [abs_of_pos] <;> norm_num)
    have h2 := sin_sq_add_cos_sq φ₀
    rw [hs] at h2
    refine (sq_eq_one_iff.1 ?_).resolve_right
      (by linarith [mul_pos (verticalStretch_pos 32⁻¹) hc])
    linear_combination h1 + verticalStretch 32⁻¹ ^ 2 * h2
  have hp : ∀ t, straighten (ringPoint y₀ φ₀ 0 (1 / 10) t) =
      !₂[1 + 1 / 10 * cos (2 * π * t), y₀ + 1 / 10 * sin (2 * π * t), 1 / 32] := fun t => by
    have h2 : ringPoint y₀ φ₀ 0 (1 / 10) t 2 = 32⁻¹ := by simp [ringPoint, hs]
    rw [straighten_apply, h2]
    ext i
    fin_cases i
    · simp [ringPoint]
      linear_combination (1 + 10⁻¹ * cos (2 * π * t)) * hl
    · simp [ringPoint]
    · simp
  have hw : ∀ t, fderiv ℝ straighten (ringPoint y₀ φ₀ 0 (1 / 10) t)
      (cos (2 * π * t) • !₂[cos φ₀, 0, 0 * sin φ₀] + sin (2 * π * t) • !₂[0, 1, 0]) =
      !₂[cos (2 * π * t), sin (2 * π * t), 0] := fun t => by
    have h2 : ringPoint y₀ φ₀ 0 (1 / 10) t 2 = 32⁻¹ := by simp [ringPoint, hs]
    rw [fderiv_straighten_apply, h2]
    ext i
    fin_cases i
    · simp
      linear_combination cos (2 * π * t) * hl
    · simp
    · simp
  have hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p ∈ V.image,
      (p : EuclideanSpace ℝ (Fin 3)) ≠ straighten (ringPoint y₀ φ₀ u (1 / 10) t) :=
      fun u hu t p hpV e => by
    have h := hV p hpV
    rw [e, straighten_apply_two] at h
    simp [ringPoint, hs] at h
    nlinarith [cos_le_one (2 * π * t), hu.1, hu.2]
  have hk : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot
      (fun t => !₂[1 + 1 / 10 * cos (2 * π * t), y₀ + 1 / 10 * sin (2 * π * t), 1 / 32])
      fun t => u • !₂[cos (2 * π * t), sin (2 * π * t), 0] + ((1 - u) / 16) • vertical := by
    intro u hu
    have hu' : u ≠ 0 ∨ (1 - u) / 16 ≠ 0 := by
      rcases eq_or_ne u 0 with h | h
      · exact .inr (by rw [h]; norm_num)
      · exact .inl h
    convert isSpaceKnot_ellipse !₂[1, y₀, 1 / 32] linearIndependent_vertical (ρ := 1 / 10)
      (by norm_num) hu' using 1 <;> funext t <;> ext i <;> fin_cases i <;> simp [vertical]
  obtain ⟨N₁, h₁, e₁⟩ := exists_isIsotopic_of_family (L := V) (N := N)
    (P := fun x => !₂[1 + 1 / 10 * cos (2 * π * x.2), y₀ + 1 / 10 * sin (2 * π * x.2), 1 / 32])
    (W := fun x => x.1 • !₂[cos (2 * π * x.2), sin (2 * π * x.2), 0] +
      ((1 - x.1) / 16) • vertical)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop) hk
    (fun u _ t => hp t ▸ ringPoint_mem hy h0 (by simp) (by norm_num) t)
    (fun u _ t => hp t ▸ hlow 0 (by simp) t) (by simpa using hN)
  replace e₁ : spacePoints N₁ = spacePoints V ∪ tiltedCuff y₀ φ₀ 0 (1 / 10) := by
    rw [e₁, tiltedCuff]
    simp only [hp, hw, one_smul, sub_self, zero_div, zero_smul, add_zero]
  obtain ⟨N₂, h₂, e₂⟩ := exists_isIsotopic_tiltedCuff hy (φ := fun _ => φ₀) (τ := fun u => u)
    (ρ := fun _ => 1 / 10) contDiff_const contDiff_id contDiff_const
    (fun u hu => ⟨h0, hu, by norm_num⟩) hlow e₁
  have hφ : φ₀ ≤ φ₁ := by
    have := mul_le_sin h0.1.le h0.2.le
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ pi_pos] at this
    linarith [pi_lt_four, hφ₁.1]
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, φ₀ + u * (φ₁ - φ₀) ∈ Ioc 0 φ₁ ∧
      (1 / 10 + u * (1 / 50 - 1 / 10) : ℝ) ∈ Ioc (0 : ℝ) (1 / 10) := fun u hu =>
    ⟨⟨by nlinarith [h0.1, hu.1], by nlinarith [hu.2]⟩, by linarith [hu.2], by linarith [hu.1]⟩
  obtain ⟨N₃, h₃, e₃⟩ := exists_isIsotopic_tiltedCuff hy (φ := fun u => φ₀ + u * (φ₁ - φ₀))
    (τ := fun _ => 1) (ρ := fun u => 1 / 10 + u * (1 / 50 - 1 / 10)) (by fun_prop) contDiff_const
    (by fun_prop) (fun u hu => ⟨⟨(hv u hu).1.1, (hv u hu).1.2.trans_lt hφ₁.2⟩, by simp,
      (hv u hu).2.1, (hv u hu).2.2.trans_lt (by norm_num)⟩)
    (fun u hu => hd _ (hv u hu).1 _ (hv u hu).2) (by simpa using e₂)
  refine ⟨N₃, .trans _ _ _ h₁ (.trans _ _ _ h₂ h₃), e₃.trans ?_⟩
  rw [← tiltedCuff_one]
  norm_num

/-- A circle round two feet moves up in the collar. -/
theorem exists_isIsotopic_feetLoop {V N : FramedLink (𝓡 3) upperHandlebody} {h : ℝ}
    (hh : h ∈ Ioc (1 / 8) (3 / 16)) (hV : ∀ p ∈ V.image, h < (p : EuclideanSpace ℝ (Fin 3)) 2)
    (hN : spacePoints N = spacePoints V ∪ range fun t => spaceFramedPoint
      !₂[1 + 8 / 5 * cos (2 * π * t), 8 / 5 * sin (2 * π * t), 1 / 32] ((1 / 16 : ℝ) • vertical)) :
    ∃ N' : FramedLink (𝓡 3) upperHandlebody, N.IsIsotopic N' ∧
      spacePoints N' = spacePoints V ∪ feetLoop h := by
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, 1 / 32 + u * (h - 1 / 32) ∈ Icc (1 / 32) h := fun u hu =>
    ⟨by nlinarith [hu.1, hh.1], by nlinarith [hu.2, hh.1]⟩
  obtain ⟨N₁, h₁, e₁⟩ := exists_isIsotopic_of_family (L := V) (N := N)
    (P := fun x => !₂[1 + 8 / 5 * cos (2 * π * x.2), 8 / 5 * sin (2 * π * x.2),
      1 / 32 + x.1 * (h - 1 / 32)])
    (W := fun x => (1 / 16 + x.1 * (15 / 16) : ℝ) • vertical)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)
    (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop) (fun u hu => by
      convert isSpaceKnot_ellipse !₂[1, 0, 1 / 32 + u * (h - 1 / 32)]
        linearIndependent_vertical (ρ := 8 / 5) (a := 0) (b := 1 / 16 + u * (15 / 16))
        (by norm_num) (.inr (by linarith [hu.1])) using 1 <;>
        funext t <;> ext i <;> fin_cases i <;> simp)
    (fun u hu t => mem_upperHandlebody_of_le (by simpa using by linarith [(hz u hu).1])
      (by simpa using by linarith [(hz u hu).2, hh.2]) fun ⟨h1, h2⟩ => by
        simp at h1 h2
        have h3 := sin_sq_add_cos_sq (2 * π * t)
        rcases h1 with h1 | h1
        · rw [h1] at h3
          rcases h2 with h2 | h2 <;> nlinarith
        · linarith [neg_one_le_cos (2 * π * t)])
    (fun u hu t p hp e => by
      have := hV p hp
      rw [e] at this
      simp at this
      linarith [(hz u hu).2]) (by simpa using hN)
  refine ⟨N₁, h₁, e₁.trans ?_⟩
  rw [feetLoop]
  norm_num

end Canon.PlatModel

end
