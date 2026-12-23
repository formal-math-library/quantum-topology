/-
The network of the round sphere with two bulk insertions is one of the prescription.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.Rules

/-!
# The place of the network of the sphere with two bulk insertions

Around each pole the plane, at the size of the rectangles, is the chart of the insertion: the
square of the field lies in it and the two columns stand over it.  So the network is made by the
prescription, and it comes with its drawing over the plane.

## Main definitions

* `FurtherTheory.FRSCorrelator.insertionChart`: the chart at a pole.
* `FurtherTheory.FRSCorrelator.pairDrawing`: the drawing over the plane.

## Main results

* `FurtherTheory.FRSCorrelator.isFRS_pairNetwork`: the network is made by the prescription.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB Real
open DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.SphereSketch DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets DefectTQFT.FRS.BulkPiece
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- The chart at a pole: the plane around it at the size of the rectangles. -/
def insertionChart (b : Bool) (q : ℝ × ℝ) : Sheet :=
  worldPt (scale * q.1, poleLevel b + scale * q.2)

theorem contMDiff_insertionChart (b : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (insertionChart b) :=
  contMDiff_worldPt.comp ((contDiff_const.mul contDiff_fst).prodMk
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff

theorem insertionChart_injective (b : Bool) : Function.Injective (insertionChart b) :=
  fun q q' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (worldPt_injective h)
    exact Prod.ext (mul_left_cancel₀ scale_pos.ne' h1)
      (mul_left_cancel₀ scale_pos.ne' (add_left_cancel h2))

/-- The differential of the chart at a pole. -/
theorem mfderiv_insertionChart (b : Bool) (q v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (insertionChart b) q v : EuclideanSpace ℝ (Fin 2)) =
      scale • (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (scale * q.1, poleLevel b + scale * q.2) v :
        EuclideanSpace ℝ (Fin 2)) := by
  have hg : HasFDerivAt (fun q : ℝ × ℝ => (scale * q.1, poleLevel b + scale * q.2))
      ((scale • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (scale • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (hasFDerivAt_fst.const_mul _).prodMk ((hasFDerivAt_snd.const_mul _).const_add _)
  have h := ((contMDiff_worldPt.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    hg.hasMFDerivAt).mfderiv
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (scale * q.1, poleLevel b + scale * q.2)
  refine (DFunLike.congr_fun h v).trans ?_
  show L (scale * v.1, scale * v.2) = scale • L v
  rw [← map_smul]
  rfl

/-- **The chart at a pole is positive.** -/
theorem isPositivePair_insertionChart (b : Bool) (q : ℝ × ℝ) :
    IsPositivePair sheetOrientation (insertionChart b q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (insertionChart b) q (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (insertionChart b) q (0, 1)) := by
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation (insertionChart b q)
  have h := (hσ _ _).1 (isPositivePair_worldPt (scale * q.1, poleLevel b + scale * q.2))
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (scale * q.1, poleLevel b + scale * q.2)
  refine (hσ _ _).2 ?_
  rw [mfderiv_insertionChart, mfderiv_insertionChart]
  show 0 < σ * area (scale • L _) (scale • L _)
  have h' : 0 < σ * area (L (1, 0)) (L (0, 1)) := h
  simp only [area, PiLp.smul_apply, smul_eq_mul] at h' ⊢
  nlinarith [mul_pos (mul_pos scale_pos scale_pos) h']

/-- The place over which a column stands, in the chart at its pole. -/
theorem column_place (b above : Bool) (g : ℝ) :
    (slot above * g, poleLevel b + scale * g) =
      (scale * ((if above then 1 else 3) * g), poleLevel b + scale * g) :=
  Prod.ext (by cases above <;> simp [slot]; ring) rfl

/-- The framing of a column in the chart at its pole, with differential `L`. -/
theorem laidNormal_column (b above : Bool) (s : ℝ)
    {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : L = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
      (insertionChart b) ((if above then 1 else 3) * progress s, progress s)) :
    (laidNormal (.column b above) s).1 =
      ((if above then 1 else -1) * ((1 - smoothTransition (2 * s - 1)) / 2 / scale)) • L (1, 0) +
        ((1 - smoothTransition (6 * s - 1)) * (markDir above).2 / scale) • L (0, 1) := by
  have hε := scale_pos
  let M : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt
    (scale * ((if above then 1 else 3) * progress s), poleLevel b + scale * progress s)
  have hM : ∀ v, L v = M (scale • v) := fun v => by
    rw [map_smul, hL]
    exact mfderiv_insertionChart b _ v
  have h1 : (laidNormal (.column b above) s).1 =
      M ((1 - smoothTransition (2 * s - 1)) * (markDir above).1,
        (1 - smoothTransition (6 * s - 1)) * (markDir above).2) := by
    rw [laidNormal, mfderiv_lay]
    exact congrArg (fun z => (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt z
      ((1 - smoothTransition (2 * s - 1)) * (markDir above).1,
        (1 - smoothTransition (6 * s - 1)) * (markDir above).2) :
          EuclideanSpace ℝ (Fin 2))) (column_place b above (progress s))
  rw [h1, hM, hM, ← map_smul, ← map_smul, ← map_add]
  refine congrArg M (Prod.ext ?_ ?_)
  · simp only [markDir, side, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring

/-- **The columns stand over the charts at the poles.** -/
theorem isColumn_ribbonCurve (b above : Bool) :
    IsColumn (fun _ => 1) (toSheet (polePt b)) (insertionChart b) above
      (lay ∘ ribbonCurve (.column b above)) (laidNormal (.column b above)) := by
  have hε := scale_pos
  have hσ : (if above then (1 : ℝ) else -1) = side above := rfl
  refine ⟨progress, monotoneOn_progress, progress_of_le (by norm_num), progress_one,
    fun s _ => congrArg worldPt (column_place b above (progress s)), ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show side above * (1 - 0) ^ 2 = _ * √1
    rw [hσ]
    simp
  · show 0 < _ * (side above * (1 - s) ^ 2) ∧ (side above * (1 - s) ^ 2) ^ 2 < 1
    have h1 : 0 < (1 - s) ^ 2 := by nlinarith [hs.2]
    have h2 : (1 - s) ^ 2 < 1 := by nlinarith [hs.1, hs.2]
    refine ⟨?_, ?_⟩
    · rw [hσ, ← _root_.mul_assoc, side_mul_self, _root_.one_mul]
      exact h1
    · rw [mul_pow, sq (side above), side_mul_self, _root_.one_mul]
      nlinarith
  · have hb : smoothTransition (2 * s - 1) < 1 :=
      smoothTransition.lt_one_of_lt_one (by linarith [hs.2])
    refine ⟨(1 - smoothTransition (6 * s - 1)) * (markDir above).2 / scale,
      (1 - smoothTransition (2 * s - 1)) / 2 / scale, ?_, by positivity, fun h => ?_, fun h => ?_⟩
    · exact laidNormal_column b above s rfl
    · exact absurd h (by positivity)
    · have : 1 / 3 < s := not_le.1 fun h' => h (progress_of_le h')
      rw [smoothTransition.one_of_one_le (by linarith)]
      simp

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- **The network is placed in the region of the double.** -/
theorem isPlacedIn_pairNetwork : (pairNetwork φ hφ).IsPlacedIn (sphereDouble φ hφ).height := by
  refine ⟨fun n hn => ⟨fun s _ => ?_, fun s _ =>
      BoundarylessManifold.isInteriorPoint (M := Sheet) (I := 𝓡∂ 2)⟩,
    fun n hn _ s _ => ?_, fun b => b.elim,
    insertionChart, fun _ => Ioo (-(1 / 2) : ℝ) (9 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (5 / 2),
    fun p p' hne => ?_, fun p => ⟨isOpen_Ioo.prod isOpen_Ioo, ?_,
      (insertionChart_injective p).injOn, (contMDiff_insertionChart p).contMDiffOn,
      fun q _ => BoundarylessManifold.isInteriorPoint (M := Sheet) (I := 𝓡∂ 2),
      fun q _ => isPositivePair_insertionChart p q,
      ?_, ?_, fun m hm q _ => ?_, fun above n hn => ?_⟩⟩
  · exact congrArg Prod.fst (ribbonCurve_slice ((isPlanar_iff φ hφ).1 hn) s)
  · show laidNormal (ribbonNo.symm n) s = _
    rw [laidNormal, ribbonNormal_slice ((isPlanar_iff φ hφ).1 hn), mfderiv_lay]
    exact Prod.ext (map_zero _) rfl
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    obtain ⟨-, h2⟩ := Prod.mk.inj (worldPt_injective he)
    obtain ⟨-, hx1, hx2⟩ := hx
    obtain ⟨-, hy1, hy2⟩ := hy
    cases p <;> cases p' <;> first
      | exact hne rfl
      | (simp only [poleLevel, scale, Bool.false_eq_true, if_false, if_true] at h2; linarith)
  · exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
      (Icc_subset_Ioo (by norm_num) (by norm_num))
  · show worldPt (scale * 0, poleLevel p + scale * 0) = toSheet (polePt p)
    simpa using worldPt_pole p
  · obtain ⟨e, he, hvec⟩ := mfderiv_worldPt_germ p
    refine ⟨scale * e, mul_pos scale_pos he, (mfderiv_insertionChart p _ _).trans ?_⟩
    rw [show (scale * (0, 0).1, poleLevel p + scale * (0, 0).2) = (0, poleLevel p) by simp, hvec]
    exact smul_smul _ _ _
  · show worldPt (rectSquare (plateNo.symm m).1 q) = _
    rw [(kind_eq_bulkField_iff φ hφ).1 hm]
    refine congrArg worldPt (Prod.ext ?_ ?_) <;> simp only [rectSquare, Rect.sides] <;> ring
  · show IsColumn _ _ _ above (lay ∘ ribbonCurve (ribbonNo.symm n)) (laidNormal (ribbonNo.symm n))
    rw [(isVertical_iff φ hφ).1 hn]
    exact isColumn_ribbonCurve p above

/-- **The network is made by the prescription.** -/
theorem isFRS_pairNetwork : (pairNetwork φ hφ).IsFRS (sphereDouble φ hφ) :=
  ⟨isAssembled_pairNetwork φ hφ, isPlacedIn_pairNetwork φ hφ,
    hasCellDecomposition_pairNetwork φ hφ⟩

/-- **The network is drawn over the plane.** -/
def pairDrawing : PlaneDrawing (pairNetwork φ hφ) where
  core n := ribbonCurve (ribbonNo.symm n)
  normal n := ribbonNormal (ribbonNo.symm n)
  square m := rectSquare (plateNo.symm m).1
  contDiff_core n := contDiff_ribbonCurve _
  contDiff_normal n := contDiff_ribbonNormal _
  contDiff_square m := contDiff_rectSquare _
  strand_eq _ := rfl
  framing_eq _ _ := rfl
  plaque_eq _ := rfl
  square_upward m q _ := by
    rw [fderiv_rectSquare]
    simpa using (plateNo.symm m).1.sides_mem.2.2.2
  core_mem n _ hs := ribbonCurve_mem (ribbonNo.symm n) hs
  square_mem m _ hq := rectSquare_near (plateNo.symm m).1 hq
  column b above n hn := by
    rw [(isVertical_iff φ hφ).1 hn]
    filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 6 by norm_num)] with s hs
    refine ⟨?_, ?_⟩
    · simp [ribbonCurve, progress_of_le (show s ≤ 1 / 3 by linarith)]
    · simp only [ribbonNormal, smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith),
        smoothTransition.zero_of_nonpos (show 6 * s - 1 ≤ 0 by linarith)]
      simp

end FurtherTheory.FRSCorrelator

end
