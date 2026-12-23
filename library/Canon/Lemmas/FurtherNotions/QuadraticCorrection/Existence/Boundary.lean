/-
Complex structures along the boundary of a four-manifold with a given positive normal.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.StructurePaths
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Existence.Extension
import Canon.Lemmas.FurtherNotions.SpinSurface.OutwardFrames

/-!
# Complex structures along a boundary

Let `M` be the compact boundary of an oriented four-manifold `W`.  A frame of `M` for the reversed
boundary orientation, followed by outward vectors, is a positive frame of `W` along `M`.  So every
field without zeros of `M` is the positive normal of the complex tangencies of a complex structure
of `W` along `M`.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_isEndFrame`: the frame;
* `FurtherNotions.QuadraticCorrection.exists_isPositiveNormal`: the structure of a field.
-/

open Set Module Function Manifold
open FloerAnalysis FloerAnalysis.LoopSurgery
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {j : M → W} {e : ∀ y : M, Vec3 →L[ℝ] TangentSpace (𝓡 3) y}

/-- **The frame of the boundary**: a frame of the boundary with the reversed orientation, followed
by a given outward vector. -/
theorem exists_isEndFrame_of_isOutwardPointing (h : o.IsBoundary j oW) (he : IsPositiveFrame (-o) e)
    {ν : ∀ y, TangentSpace (𝓡∂ 4) (j y)}
    (hν : Continuous fun y => (⟨j y, ν y⟩ : TangentBundle (𝓡∂ 4) W))
    (hout : ∀ y, IsOutwardPointing (𝓡∂ 4) (j y) (ν y)) :
    ∃ A : ∀ y : M, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y),
      IsEndFrame oW (-o) j e A ∧ ∀ y, A y (0, 1) = ν y := by
  obtain ⟨hj, -, -, hinj, hd, hor⟩ := h
  let A : ∀ y : M, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y) := fun y =>
    ((mfderiv (𝓡 3) (𝓡∂ 4) j y).comp (e y)).comp (ContinuousLinearMap.fst ℝ Vec3 ℝ) +
      (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight (ν y)
  have hA : ∀ y v, A y v = (1 : ℝ) • mfderiv (𝓡 3) (𝓡∂ 4) j y (e y v.1) + v.2 • ν y := fun y v => by
    simp [A]
  have hbij : ∀ y, Bijective (A y) := fun y => by
    have hi : Injective (A y) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hA, one_smul] at hv
      have h2 : v.2 = 0 := by
        by_contra h2
        refine (hout y).notMem_range_mfderiv BoundarylessManifold.isInteriorPoint
          (hj.mdifferentiableAt one_ne_zero) ⟨-(v.2⁻¹ • e y v.1), ?_⟩
        rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_neg,
          inv_smul_smul₀ h2]
      rw [h2, zero_smul, add_zero] at hv
      refine Prod.ext ((he.bijective y).1 (hinj y ?_)) h2
      rw [hv]
      simp
    have hf : finrank ℝ TubeVector = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A y : TubeVector →L[ℝ] EuclideanSpace ℝ (Fin 4)).toLinearMap) hf).1 hi⟩
  refine ⟨A, ⟨⟨?_, hbij, fun y B hB => ?_⟩, he.continuous, he.bijective, he.positive,
    fun y x => by simp [hA]⟩, fun y => by simp [hA]⟩
  · simp only [hA]
    exact Manifold.continuous_tangent_smul_add_smul
      (σ := fun p : M × TubeVector => mfderiv (𝓡 3) (𝓡∂ 4) j p.1 (e p.1 p.2.1))
      (τ := fun p : M × TubeVector => ν p.1)
      ((hj.continuous_tangentMap (by simp)).comp (he.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
      (hν.comp continuous_fst) continuous_const (by fun_prop)
  · let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
        (LinearEquiv.ofBijective (e y).toLinearMap (he.bijective y))
    have hb := he.positive y b fun i => rfl
    let c : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (j y)) := B.reindex (finRotate 4)
    have hcB : ∀ k, c (finRotate 4 k) = B k := fun k => by simp [c]
    have htb : ∀ i, tubeBasis i = ![(EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : ℝ)),
        (EuclideanSpace.single 1 1, 0), (EuclideanSpace.single 2 1, 0), (0, 1)] i := fun i => by
      obtain ⟨k, rfl⟩ := (finSumFinEquiv (m := 3) (n := 1)).surjective i
      rw [tubeBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
      rcases k with k | k <;> fin_cases k <;> simp <;> rfl
    have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    have hc := (hor y (b.reindex (finCongr h3.symm)) (c.reindex (finCongr h4.symm)) ?_
      fun i => ?_).not.1 ?_
    · refine ((Basis.orientation_ne_iff_eq_neg _ _).1 ?_).trans
        ((Basis.orientation_ne_iff_eq_neg _ _).1 (Ne.symm hc)).symm
      rw [Ne, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
      have h1 : ⇑(B.reindex (finCongr h4.symm)) ∘ finCongr h4.symm = c ∘ finRotate 4 := by
        funext i
        simp [c]
      rw [h1, AlternatingMap.map_perm, Basis.det_self, sign_finRotate,
        show (-1 : ℤˣ) ^ 3 = -1 by decide, Units.neg_smul, one_smul]
      norm_num
    · have h0 : c 0 = ν y := by
        rw [show (0 : Fin 4) = finRotate 4 3 by decide, hcB, hB, hA, htb]
        simp
      have h1 : (c.reindex (finCongr h4.symm)) (Fin.cast hd 0) = ν y := by
        rw [← h0, Basis.reindex_apply]
        exact congrArg c (Fin.ext rfl)
      rw [h1]
      exact hout y
    · have h1 : (c.reindex (finCongr h4.symm)) (Fin.cast hd i.succ) = c (Fin.cast h3 i).succ := by
        rw [Basis.reindex_apply]
        exact congrArg c (Fin.ext rfl)
      have h2 : (b.reindex (finCongr h3.symm)) i = b (Fin.cast h3 i) := by
        rw [Basis.reindex_apply]
        exact congrArg b (Fin.ext rfl)
      rw [h1, h2]
      generalize Fin.cast h3 i = k
      rw [show k.succ = finRotate 4 k.castSucc by fin_cases k <;> decide, hcB, hB, hA, htb]
      fin_cases k <;> simp [b]
    · rw [hb]
      exact (Module.Ray.ne_neg_self _).symm

/-- Frames of the boundary with an outward vector exist. -/
theorem exists_isEndFrame [CompactSpace M] [T2Space M] (h : o.IsBoundary j oW)
    (he : IsPositiveFrame (-o) e) :
    ∃ A : ∀ y : M, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y), IsEndFrame oW (-o) j e A := by
  obtain ⟨ν, hν, hout⟩ := SpinSurface.exists_continuous_outward (J := 𝓡∂ 4) h.1.continuous fun x =>
    show j x ∈ (𝓡∂ 4).boundary W from h.2.2.1 ▸ mem_range_self x
  obtain ⟨A, hA, -⟩ := exists_isEndFrame_of_isOutwardPointing h he hν hout
  exact ⟨A, hA⟩

/-- The standard structures are positive. -/
theorem isPositiveTubeMap_standardStructure {e : Vec3} (he : ‖e‖ = 1) :
    IsPositiveTubeMap (standardStructure e) := by
  obtain ⟨q, hq, hq2⟩ := exists_slice_complexLine (standardStructure e)
  replace hq2 : ⟪e, q⟫ = 0 := by simpa [standardStructure_apply] using hq2
  refine (isPositiveTubeMap_iff_exists_pos (standardStructure_sq he)).2 ⟨(0, 1), (q, 0), ?_⟩
  have h1 : standardStructure e (0, 1) = (-e, 0) := by simp [standardStructure_apply]
  have h2 : standardStructure e (q, 0) = (-crossBilin q e, 0) := by
    have h3 : crossBilin e q = -crossBilin q e := by
      ext i
      exact congrFun (cross_anticomm q.ofLp e.ofLp).symm i
    simp [standardStructure_apply, hq2, h3]
  have h4 : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h5 : ⟪q, e⟫ = 0 := (real_inner_comm _ _).trans hq2
  rw [h1, h2, tubeBasis_det_upright, map_neg, crossBilin_crossBilin, h5, zero_smul, zero_sub,
    neg_neg, inner_neg_left, neg_neg, real_inner_smul_right, h4, mul_one]
  exact real_inner_self_pos.2 hq

/-- **Structures with a given positive normal**: every field without zeros of the boundary is the
positive normal of the complex tangencies of a complex structure along the boundary. -/
theorem exists_isPositiveNormal [CompactSpace M] [T2Space M] (h : o.IsBoundary j oW)
    (he : IsPositiveFrame (-o) e) {v : ∀ y : M, TangentSpace (𝓡 3) y}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) :
    ∃ J : ∀ x : W, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oW (range j) (fun _ => J) ∧ IsPositiveNormal (-o) j J v := by
  obtain ⟨A, hA⟩ := exists_isEndFrame h he
  choose x hx using fun y => (hA.bijective y).2 (v y)
  have hx0 : ∀ y, x y ≠ 0 := fun y h0 => hv.2.1 y (by rw [← hx, h0, map_zero])
  have hje : Topology.IsEmbedding j := h.2.1
  have hxc : Continuous x := by
    have h1 : ∀ y, (A y).inverse (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y)) = (x y, 0) := fun y => by
      rw [← hx, ← hA.tangent, hA.reading.inverse_apply]
    have h2 : Continuous fun y => (A y).inverse (mfderiv (𝓡 3) (𝓡∂ 4) j y (v y)) :=
      continuous_iff_continuousAt.2 fun y => (continuousWithinAt_univ _ _).1
        (hA.reading.continuousWithinAt_inverse
          ((h.1.continuous_tangentMap (by simp)).comp hv.1).continuousWithinAt)
    exact h2.fst.congr fun y => congrArg Prod.fst (h1 y)
  let d : M → Vec3 := fun y => ‖x y‖⁻¹ • x y
  have hd : Continuous d := (hxc.norm.inv₀ fun y => norm_ne_zero_iff.2 (hx0 y)).smul hxc
  have hd1 : ∀ y, ‖d y‖ = 1 := fun y => norm_smul_inv_norm (𝕜 := ℝ) (hx0 y)
  let F : M → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun y =>
    tubeWrite (A y) (standardStructure (d y))
  let J : ∀ x : W, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x => extend j F 0 x
  have hJ : ∀ y, J (j y) = tubeWrite (A y) (standardStructure (d y)) := fun y =>
    hje.injective.extend_apply F 0 y
  have hJs := isAlmostComplexFamilyOn_image hje hA.reading (J := J) (s := univ)
    (continuous_standardStructure.comp hd).continuousOn (fun y _ => standardStructure_sq (hd1 y))
    (fun y _ => isPositiveTubeMap_standardStructure (hd1 y)) fun y _ => hJ y
  rw [image_univ] at hJs
  have hJ' := fun y => hJs.2 0 ⟨le_rfl, zero_le_one⟩ (j y) (mem_range_self y)
  refine ⟨J, hJs, (hA.isPositiveNormal_iff (fun y => (hJ' y).1) (fun y => (hJ' y).2) v).2
    fun y => ?_⟩
  rw [← hx, hA.normalHeight_apply, hJ, hA.reading.tubeRead_tubeWrite, standardStructure_apply]
  simp only [d, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 (hx0 y)
  positivity

end FurtherNotions.QuadraticCorrection

end
