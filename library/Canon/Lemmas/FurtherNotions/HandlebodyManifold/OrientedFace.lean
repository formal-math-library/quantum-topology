/-
The front boundary as the oriented boundary of the 4-manifold of the 1-handles.
-/
import Canon.Lemmas.Manifold.Integral.HalfSpaceBoundaryTerm
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyFace

/-!
# The oriented boundary of the 4-manifold of the 1-handles

The orientation of the front boundary that is given by the standard orientation of space is the
boundary orientation, outward normal first.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.isClosedEmbedding_frontFace`: the front boundary is a closed
  subspace of the 4-manifold.
* `FurtherNotions.RelativeHandlebody.Region.isBoundary_frontFace`: it is its oriented boundary.
-/

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Bases with an outward vector in front -/

/-- The determinant of vectors of the wall of the half-space with another vector in front. -/
theorem det_cons_wallInclusion {n : ℕ} (ν : EuclideanSpace ℝ (Fin (n + 1)))
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons ν fun i => Manifold.wallInclusion n (v i)) =
      ν 0 * (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v := by
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · have h : ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.toMatrix
        (Fin.cons ν fun i => Manifold.wallInclusion n (v i))).submatrix Fin.succ
          (Fin.succAbove 0) = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix v := by
      ext i j
      simp [Basis.toMatrix_apply]
    rw [h]
    simp [Basis.toMatrix_apply]
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    simp [Basis.toMatrix_apply]
  · simp

/-- A positive basis of the wall of the half-space gives a negative basis of the half-space, with an
outward vector in front. -/
theorem orientation_eq_neg_of_wall {n N N' : ℕ} (hN : n = N) (hN' : n + 1 = N')
    {b : Basis (Fin N) ℝ (EuclideanSpace ℝ (Fin n))}
    (hb : b.orientation = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n)) (finCongr hN)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)
    {c : Basis (Fin N') ℝ (EuclideanSpace ℝ (Fin (n + 1)))} (h : N + 1 = N')
    (h0 : c (Fin.cast h 0) 0 < 0)
    (hi : ∀ i, c (Fin.cast h i.succ) = Manifold.wallInclusion n (b i)) :
    c.orientation = -_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (finCongr hN') (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := by
  subst hN hN'
  simp only [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at hb ⊢
  have hb' := (Basis.orientation_eq_iff_det_pos _ _).1 hb.symm
  have hc : (c : Fin (n + 1) → _) = Fin.cons (c 0) fun i => Manifold.wallInclusion n (b i) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hi i
  refine (Basis.orientation_ne_iff_eq_neg _ _).1 fun h1 => ?_
  have h2 := (Basis.orientation_eq_iff_det_pos _ _).1 h1.symm
  rw [hc, det_cons_wallInclusion] at h2
  exact absurd h2 (mul_neg_of_neg_of_pos h0 hb').not_gt

namespace Region

variable {R : Region}

/-- Outside the feet, a point behind the region at the depth zero is a point of the region. -/
theorem face_mem_outside {x : EuclideanHalfSpace 4} (hx : x ∈ R.back) (h0 : x.1 0 = 0) :
    face x ∈ R.outside := by
  refine ⟨hx.1, fun h => hx.2 ?_⟩
  simp only [mem_iUnion] at h ⊢
  obtain ⟨φ, hφ, b, v, hv, e⟩ := h
  refine ⟨φ, hφ, b, behind v 0, ?_, ?_⟩
  · rw [mem_ofPred_eq, norm_behind_zero]
    exact mem_closedBall_zero_iff.1 hv
  · rw [thicken_behind_zero, e, ← h0, behind_face]

/-- The points of the 4-manifold at the depth zero lie in the front boundary. -/
theorem toBody_eq_frontFace {x : R.back} (h0 : x.1.1 0 = 0) :
    R.toBody x = R.frontFace (R.toFront ⟨face x.1, face_mem_outside x.2 h0⟩) :=
  congrArg R.toBody (Subtype.ext (ext_face (by simp) (by simp [h0])))

/-- The front boundary is a closed subspace of the 4-manifold. -/
theorem isClosedEmbedding_frontFace : IsClosedEmbedding R.frontFace := by
  refine .of_continuous_injective_isClosedMap R.contMDiff_frontFace.continuous
    R.injective_frontFace fun C hC => ?_
  rw [← isOpenQuotientMap_toBody.isQuotientMap.isClosed_preimage]
  let Z : Set R.back := {x | x.1.1 0 = 0}
  have hZ : IsClosed Z := isClosed_eq (by fun_prop) continuous_const
  let g : Z → R.Front := fun x => R.toFront ⟨face x.1.1, face_mem_outside x.1.2 x.2⟩
  have hg : Continuous g := isOpenQuotientMap_toFront.continuous.comp <|
    (continuous_face.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  convert hZ.isClosedMap_subtype_val _ (hC.preimage hg) using 1
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    have h0 : x.1.1 0 = 0 := by
      have h : R.toBody x ∈ (𝓡∂ 4).boundary R.Body := R.boundary_body.symm ▸ ⟨y, e⟩
      exact Manifold.HalfSpace.mem_boundary_iff.1
        (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
          (((R.isLocalDiffeomorph_toBody x).isBoundaryPoint_iff (by simp)).2 h))
    rw [toBody_eq_frontFace h0] at e
    exact ⟨⟨x, h0⟩, (congrArg (· ∈ C) (R.injective_frontFace e)).mp hy, rfl⟩
  · rintro ⟨⟨x, h0⟩, hx, rfl⟩
    exact ⟨_, hx, (toBody_eq_frontFace h0).symm⟩

/-- The differential of the map of the region to the depth zero behind it. -/
theorem mfderiv_faceBack (p : R.outside) :
    mfderiv (𝓡 3) (𝓡∂ 4) R.faceBack p = Manifold.wallInclusion 3 := by
  have hb : MDifferentiableAt (𝓡 3) (𝓡∂ 4) R.faceBack p :=
    (R.contMDiff_faceBack p).mdifferentiableAt (by simp)
  have hv : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (Subtype.val : R.back → _) (R.faceBack p) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt (𝓡 3) (𝓡 3) (Subtype.val : R.outside → _) p :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have e : (fun x : EuclideanHalfSpace 4 => x.1) ∘ Subtype.val ∘ R.faceBack =
      Manifold.wallInclusion 3 ∘ (Subtype.val : R.outside → Space) := by
    funext q
    ext i
    fin_cases i
    · exact abs_zero
    all_goals rfl
  have h : @Eq (Space →L[ℝ] EuclideanSpace ℝ (Fin 4))
      (mfderiv (𝓡 3) (𝓡 4) ((fun x : EuclideanHalfSpace 4 => x.1) ∘ Subtype.val ∘ R.faceBack) p)
      (mfderiv (𝓡 3) (𝓡 4) (Manifold.wallInclusion 3 ∘ (Subtype.val : R.outside → Space)) p) := by
    rw [e]
  rw [mfderiv_comp p ((contMDiff_val_halfSpace (k := ∞) _).mdifferentiableAt (by simp))
    (hv.comp p hb), mfderiv_comp p hv hb, mfderiv_comp p
    (Manifold.wallInclusion 3).mdifferentiableAt hp, mfderiv_val_halfSpace,
    Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val,
    ContinuousLinearMap.mfderiv_eq] at h
  exact h

/-- **The oriented boundary of the 4-manifold.** The front boundary, oriented like space, is the
boundary with the outward normal first. -/
theorem isBoundary_frontFace {o : Manifold.Orientation (𝓡 3) R.Front}
    (ho : ((Manifold.Orientation.euclidean 3).restrictOpens R.outside).Preserves o R.toFront) :
    o.IsBoundary R.frontFace R.bodyOrientation := by
  have hfr : finrank ℝ Space + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  refine Manifold.Orientation.IsBoundary.of_forall_exists_basis
    (R.contMDiff_frontFace.of_le (by simp)) isClosedEmbedding_frontFace.isEmbedding
    R.boundary_body.symm hfr (fun x b hb => ?_) fun h => absurd h (by simp)
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  obtain ⟨A, hA, hAo⟩ := ho p
  obtain ⟨B, hB, hBo⟩ := preserves_toBody (R.faceBack p)
  let A' : Space ≃ₗ[ℝ] Space := A
  let B' : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := B
  let b' : Basis (Fin (finrank ℝ Space)) ℝ Space := b
  let b₀ : Basis (Fin (finrank ℝ Space)) ℝ Space := b'.map A'.symm
  have hb₀ : b₀.orientation = (Manifold.Orientation.euclidean 3).toFun (p : Space) := by
    refine (_root_.Orientation.map (Fin (finrank ℝ Space)) A').injective ?_
    rw [← Basis.orientation_map, show b₀.map A' = b' from by ext i; simp [b₀]]
    exact hb.trans (hAo.symm.trans (Manifold.Orientation.reindex_finCongr_self _ _))
  have hbd : (𝓡∂ 4).IsBoundaryPoint (R.toBody (R.faceBack p)) := by
    change _ ∈ (𝓡∂ 4).boundary R.Body
    rw [boundary_body]
    exact ⟨R.toFront p, rfl⟩
  have hd : MDifferentiableAt (𝓡 3) (𝓡∂ 4) R.faceBack p :=
    (R.contMDiff_faceBack p).mdifferentiableAt (by simp)
  obtain ⟨c₀, h0, hi⟩ := Manifold.exists_basis_isOutwardPointing hd
    BoundarylessManifold.isInteriorPoint
    (((R.isLocalDiffeomorph_toBody _).isBoundaryPoint_iff (by simp)).2 hbd)
    (R.injective_mfderiv_faceBack p) hfr b₀
  rw [mfderiv_faceBack] at hi
  have hc₀ : c₀.orientation = -(Manifold.Orientation.euclidean 4).toFun 0 :=
    orientation_eq_neg_of_wall _ _ hb₀ hfr
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h0).2 hi
  have hbody : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) R.toBody (R.faceBack p) :=
    (R.isLocalDiffeomorph_toBody.contMDiff _).mdifferentiableAt (by simp)
  refine ⟨c₀.map B', ?_, ?_, fun i => ?_⟩
  · refine (Basis.orientation_map _ _).trans ((congrArg _ hc₀).trans ?_)
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hBo
  · have h := h0.map_mfderiv hbody ((funext hB : ⇑B = _) ▸ B.bijective) hbd
    rw [← hB] at h
    exact h
  · have h1 : @Eq (Space →L[ℝ] EuclideanSpace ℝ (Fin 4))
        (mfderiv (𝓡 3) (𝓡∂ 4) (R.toBody ∘ R.faceBack) p)
        (mfderiv (𝓡 3) (𝓡∂ 4) (R.frontFace ∘ R.toFront) p) := rfl
    rw [mfderiv_comp p hbody hd, mfderiv_comp p
      ((R.contMDiff_frontFace _).mdifferentiableAt (by simp))
      ((R.isLocalDiffeomorph_toFront.contMDiff p).mdifferentiableAt (by simp)),
      mfderiv_faceBack] at h1
    have h2 : mfderiv (𝓡 3) (𝓡 3) R.toFront p (b₀ i) = b i :=
      (hA _).symm.trans (A.apply_symm_apply (b i))
    refine (Basis.map_apply _ _ _).trans ((congrArg B' (hi i)).trans ((hB _).trans ?_))
    rw [← h2]
    exact DFunLike.congr_fun h1 (b₀ i)

end Region

end FurtherNotions.RelativeHandlebody

end
