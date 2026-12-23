/-
The surgered manifold of a dual tube as the filling along the parallel of the mirrored tube.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTube
import Canon.Lemmas.FloerAnalysis.SURG.FillingSplitting
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# The filling of a dual tube

A dual tube identifies the surgered manifold with that of the knot off the two cores.  With the
opposite orientations this is the filling of the mirrored tube in which its parallels are meridians,
whatever the radius of the tube.

## Main results

* `FurtherProofs.ContactClass.toBase_symm_at`: the identification backwards.
* `FurtherProofs.ContactClass.exists_dualFilling`: the filling.
-/

open Set Filter Function Topology FloerAnalysis FloerAnalysis.Surgery Knot.Tube
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T T' : Knot.Tube K}

/-- Off the knot the identification backwards is smooth and preserves orientation. -/
theorem toBase_symm_at (E : DualTube X X₀ T) {y : X.carrier} (hy : y ∉ range (K 0)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ E.toBase.symm y ∧
      X.orientation.PreservesAt X₀.orientation E.toBase.symm y := by
  have hx : E.toBase.symm y ∉ range (E.knot 0) := by
    rwa [← E.toBase_mem_core_iff, E.toBase.apply_symm_apply]
  have hl := E.isLocalDiffeomorphAt_toBase hx
  have hs := DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt hl
  have hd := hl.mdifferentiableAt (by simp)
  have hds := hs.mdifferentiableAt (by simp)
  exact ⟨hs, Manifold.Orientation.PreservesAt.of_comp_left (E.preservesAt_toBase _ hx)
    ((Manifold.Orientation.preservesAt_id X.orientation y).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (E.toBase.apply_symm_apply z).symm)) hd hds⟩

/-- The coordinates of the new solid torus in those of the dual tube. -/
private def dualCoord (v : ℂ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (-v.arg - p.1, starRingEnd ℂ v * p.2)

/-- They reverse the orientation. -/
private theorem preservesAt_dualCoord {v : ℂ} (hv : v ≠ 0) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (dualCoord v) p := by
  refine Manifold.Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
  have h : HasFDerivAt (dualCoord v) ((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((starRingEnd ℂ v • (1 : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    (hasFDerivAt_fst.const_sub _).prodMk
      ((starRingEnd ℂ v • (1 : ℂ →L[ℝ] ℂ)).hasFDerivAt.comp p hasFDerivAt_snd)
  have h' : 0 < Complex.normSq v := Complex.normSq_pos.2 hv
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  rw [Complex.normSq_apply] at h'
  nlinarith

/-- **The surgered manifold is the filling along the parallel** of the mirrored tube of any radius,
for the opposite orientations; off the knot the inclusion is the identification backwards. -/
theorem exists_dualFilling (E : DualTube X X₀ T) {v : ℂ} (hv : v ≠ 0)
    (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w)) :
    ∃ Fl : Filling (-X.orientation) T' 0 1 (-1) 1 X₀.carrier (-X₀.orientation),
      ∀ y ∈ K.complement, Fl.extend y = E.toBase.symm y := by
  have hK : ∀ y : K.complement, (y : X.carrier) ∉ range (K 0) := fun y ⟨b, hb⟩ =>
    (K.mem_complement _).1 y.2 0 b hb
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : K.complement => E.toBase.symm y := fun y =>
    (toBase_symm_at E (hK y)).1.comp y contMDiff_subtype_val.contMDiffAt
  have hor : ((-X.orientation).restrictOpens K.complement).Preserves (-X₀.orientation)
      fun y : K.complement => E.toBase.symm y := fun y =>
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (toBase_symm_at E (hK y)).2)
      ((-X.orientation).restrictOpens_preserves K.complement y)
      ((toBase_symm_at E (hK y)).1.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
  have hcs : ContDiff ℝ ∞ (dualCoord v) :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  let Fl : Filling (-X.orientation) T' 0 1 (-1) 1 X₀.carrier (-X₀.orientation) :=
    { e := fun y => E.toBase.symm y
      h := fun p => E.tube 0 (dualCoord v p)
      isOpenEmbedding := IsLocalHomeomorph.isOpenEmbedding_of_injective
        (IsLocalDiffeomorph.isLocalHomeomorph (I := 𝓡 3) (J := 𝓡 3) (n := ∞) fun y =>
          (hor y).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
            (Eventually.of_forall fun z => hsm z))
        fun y y' h => Subtype.ext (E.toBase.symm.injective h)
      contMDiff_e := hsm
      orientation := ⟨_, (-X.orientation).restrictOpens_preserves _, hor⟩
      contMDiff_h := (E.tube.contMDiff_self 0).comp hcs.contMDiff
      preserves_h := fun p => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (E.preservesOrientation 0 _))
        (preservesAt_dualCoord hv p) ((E.tube.contMDiff_self 0).mdifferentiableAt (by simp))
        (hcs.contMDiff.mdifferentiableAt (by simp))
      cover := by
        refine eq_univ_of_forall fun x => ?_
        by_cases hx : E.toBase x ∈ range (K 0)
        · obtain ⟨b, hb⟩ := (E.toBase_mem_core_iff x).1 hx
          refine Or.inr ⟨(-v.arg - b, 0), ?_⟩
          simp only [dualCoord, mul_zero, sub_sub_cancel]
          exact (E.tube.core 0 b).trans hb
        · refine Or.inl ⟨⟨E.toBase x, (K.mem_complement _).2 fun i b hb => hx ⟨b, ?_⟩⟩,
            E.toBase.symm_apply_apply x⟩
          rwa [Subsingleton.elim i 0] at hb
      det := by norm_num
      glue := fun y t u θ hy => by
        have h1 : (y : X.carrier) =
            T 0 (dualPolarMap (θ + t, Complex.log v + (u + t * Complex.I))) := by
          rw [hy, hT, ← Complex.exp_conj, dualPolarMap]
          dsimp only
          rw [Complex.exp_add (Complex.log v), Complex.exp_log hv]
          simp
        have h2 : dualPolarMap (dualTurn.symm (θ + t, Complex.log v + (u + t * Complex.I))) =
            dualCoord v (t, Complex.exp (u + θ * Complex.I)) := by
          have h3 : starRingEnd ℂ v = Complex.exp (starRingEnd ℂ (Complex.log v)) := by
            rw [Complex.exp_conj, Complex.exp_log hv]
          rw [dualTurn_symm_apply, dualTurn_apply, dualTurn_apply, dualPolarMap, dualCoord, h3,
            ← Complex.exp_add]
          refine Prod.ext ?_ (congrArg Complex.exp (Complex.ext ?_ ?_)) <;> simp [Complex.log_im]
          all_goals ring
        show E.toBase.symm y = _
        rw [h1, E.toBase_symm_dualPolarMap, h2] }
  exact ⟨Fl, fun y hy => Fl.extend_apply ⟨y, hy⟩⟩

end FurtherProofs.ContactClass

end
