/-
Manifolds whose charts are pieces of a moduli space of trajectories have the coherent orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ManifoldIntegral

/-!
# The orientation of a moduli space

Let the charts of a manifold be parametrised pieces of a moduli space of trajectories, with bases of
the tangent spaces that all have one sign for the coherent orientations.  Then the manifold has an
orientation which gives these signs.

## Main results

* `FurtherProofs.InstantonKnot.Official.isParametrisation_congr`: pieces with the same values.
* `FurtherProofs.InstantonKnot.Official.exists_orientation`: **the orientation**.
-/

open scoped Manifold ContDiff
open Set Module Manifold InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} {d : OrientationData a}
  {x y : a.CriticalClass} {k : ℕ}

/-- Maps that agree on the domain parametrise the same piece. -/
theorem isParametrisation_congr {V : Set (EuclideanSpace ℝ (Fin k))}
    {φ φ' : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas}
    {v v' : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas}
    {σ : EuclideanSpace ℝ (Fin k) → ℤ} (h : d.IsParametrisation x y V φ v σ) (hφ : EqOn φ' φ V)
    (hv : EqOn v' v V) : d.IsParametrisation x y V φ' v' σ := by
  refine ⟨h.1, h.2.1.congr hφ.symm, fun i μ => (h.2.2.1 i μ).congr fun q hq => ?_, fun s hs => ?_⟩
  · exact congrFun (congrFun (congrFun (congrFun (hφ hq.1) _) _) _) _
  · obtain ⟨h1, h2, h3⟩ := h.2.2.2 s hs
    rw [hφ hs, hv hs]
    refine ⟨h1, h2, fun j => ?_⟩
    obtain ⟨ξ, h4, h5, h6⟩ := h3 j
    refine ⟨ξ, h4, h5, fun t i r hr => ⟨(h6 t i r hr).1, fun μ => ((h6 t i r hr).2 μ).trans ?_⟩⟩
    refine congrArg (_ + ·) (congrArg (fun L : _ →L[ℝ] End3 => L _)
      (Filter.EventuallyEq.fderiv_eq ?_))
    filter_upwards [h.1.mem_nhds hs] with u hu
    rw [hφ hu]

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Q]
  [IsManifold (𝓡 k) ∞ Q] [I.Boundaryless] {F : Q → ℝ → FrameOneForm a.atlas}
  {v : Q → EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas} {ε : ℤ}

/-- The change of the bases between two charts. -/
private theorem eq_sum_tangentCoordChange
    (hp : ∀ q, d.IsParametrisation x y (extChartAt (𝓡 k) q).target
      (F ∘ (extChartAt (𝓡 k) q).symm) (v q) fun _ => ε) {p q q' : Q}
    (hq : p ∈ (extChartAt (𝓡 k) q).source) (hq' : p ∈ (extChartAt (𝓡 k) q').source) (j : Fin k) :
    v q (extChartAt (𝓡 k) q p) j = ∑ i, tangentCoordChange (𝓡 k) q q' p
      (EuclideanSpace.single j 1) i • v q' (extChartAt (𝓡 k) q' p) i := by
  have := a.t2Space
  have := a.compactSpace
  refine eq_sum_of_fderiv_evaluation (hp q) (hp q') ((extChartAt (𝓡 k) q).map_source hq)
    ((extChartAt (𝓡 k) q').map_source hq') ?_ (fun i => ?_) j
  · simp only [Function.comp_apply]
    rw [(extChartAt (𝓡 k) q).left_inv hq, (extChartAt (𝓡 k) q').left_inv hq']
  · have h1 := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 k) (x := q) (y := q') (z := p) ⟨hq, hq'⟩
    rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
    have h2 := contDiffAt_evaluation (hp q') ((extChartAt (𝓡 k) q').map_source hq') i
    have h3 : ((extChartAt (𝓡 k) q') ∘ (extChartAt (𝓡 k) q).symm) (extChartAt (𝓡 k) q p) =
        extChartAt (𝓡 k) q' p := congrArg _ ((extChartAt (𝓡 k) q).left_inv hq)
    have h4 := (h3.symm ▸ (h2.differentiableAt (by simp)).hasFDerivAt).comp _ h1
    rw [h3] at h4
    refine (h4.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [(continuousAt_extChartAt_symm'' (I := 𝓡 k)
      ((extChartAt (𝓡 k) q).map_source hq)).preimage_mem_nhds
        (by rw [(extChartAt (𝓡 k) q).left_inv hq]; exact extChartAt_source_mem_nhds' hq')] with u hu
    simp only [Function.comp_apply]
    rw [(extChartAt (𝓡 k) q').left_inv hu]

/-- The determinant of a linear map as that of its matrix. -/
private theorem det_eq_det_of (L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) :
    LinearMap.det L = (Matrix.of fun i j => L (EuclideanSpace.single j 1) i).det := by
  refine (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis _).symm.trans
    (congrArg _ (Matrix.ext fun i j => ?_))
  simp [LinearMap.toMatrix_apply]

/-- **An oriented manifold whose charts are pieces.** Let `F` be a bijection from the manifold `Q`
to a moduli space of trajectories, and let its charts be parametrised pieces with bases of one sign.
Then `Q` has the coherent orientation, and there are derivatives of `F` in the gauge slices. -/
theorem exists_orientation
    (hp : ∀ q, d.IsParametrisation x y (extChartAt (𝓡 k) q).target
      (F ∘ (extChartAt (𝓡 k) q).symm) (v q) fun _ => ε) :
    ∃ (oQ : Manifold.Orientation (𝓡 k) Q)
      (D : (p : Q) → TangentSpace (𝓡 k) p →ₗ[ℝ] FramePairPath a.atlas),
      (∀ q, d.IsParametrisation x y (extChartAt (𝓡 k) q).target (F ∘ (extChartAt (𝓡 k) q).symm)
        (fun s j => D _ (mfderiv (𝓡 k) (𝓡 k) (extChartAt (𝓡 k) q).symm s
          (EuclideanSpace.single j 1))) fun _ => ε) ∧
      ∀ p u (σ : ℤ), d.IsFrameSign x y (F p) (fun j => D p (u j)) σ →
        σ = Manifold.frameSign (oQ.toFun p) (u ∘ Fin.cast finrank_euclideanSpace_fin) := by
  have hs (p : Q) := mem_extChartAt_target (I := 𝓡 k) p
  have hsign {p q : Q} (h : p ∈ (extChartAt (𝓡 k) q).source) :
      d.IsFrameSign x y (F p) (v q (extChartAt (𝓡 k) q p)) ε := by
    have h1 := ((hp q).2.2.2 _ ((extChartAt (𝓡 k) q).map_source h)).2.1
    rwa [Function.comp_apply, (extChartAt (𝓡 k) q).left_inv h] at h1
  have hε (p : Q) : IsUnit ε := by
    obtain ⟨-, -, h, -⟩ := hsign (mem_extChartAt_source p)
    exact h
  have hdet (p q : Q) (h : p ∈ (extChartAt (𝓡 k) q).source) :
      0 < (tangentCoordChange (𝓡 k) p q p).det := by
    have h1 := isFrameSign_eq_mul (L := Matrix.of fun i j => tangentCoordChange (𝓡 k) p q p
      (EuclideanSpace.single j 1) i) (eq_sum_tangentCoordChange hp (mem_extChartAt_source p) h)
      (hsign (mem_extChartAt_source p)) (hsign h)
    have h2 : (tangentCoordChange (𝓡 k) p q p).det = _ := det_eq_det_of _
    have h3 : ((SignType.sign (tangentCoordChange (𝓡 k) p q p).det : SignType) : ℤ) = 1 := by
      rw [h2]
      exact mul_right_cancel₀ (hε p).ne_zero (h1.symm.trans (one_mul ε).symm)
    refine sign_eq_one_iff.1 ?_
    generalize SignType.sign (tangentCoordChange (𝓡 k) p q p).det = s at h3
    revert h3
    cases s <;> decide
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k)))) ℝ (EuclideanSpace ℝ (Fin k)) :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  obtain ⟨oQ, ho⟩ := Manifold.Orientation.exists_of_sign (I := 𝓡 k) (M := Q)
    (if 0 < ε then b.orientation else -b.orientation) (fun _ => 1) fun q => by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 k) q] with p h
      simpa using hdet p q h
  let D (p : Q) : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] FramePairPath a.atlas :=
    ∑ j, ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) : _ →ₗ[ℝ] ℝ).smulRight
      (v p (extChartAt (𝓡 k) p p) j)
  have hD p u : D p u = ∑ j, u j • v p (extChartAt (𝓡 k) p p) j := by simp [D]
  refine ⟨oQ, D, fun q => ?_, fun p u σ h => ?_⟩
  · refine isParametrisation_congr (hp q) (fun _ _ => rfl) fun s hs => funext fun j => ?_
    have h1 := (extChartAt (𝓡 k) q).map_target hs
    have h2 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 k)
      (by rwa [extChartAt_source] at h1)
    rw [(extChartAt (𝓡 k) q).right_inv hs, modelWithCornersSelf_coe, range_id,
      mfderivWithin_univ] at h2
    have h3 := eq_sum_tangentCoordChange hp h1 (mem_extChartAt_source _) j
    rw [(extChartAt (𝓡 k) q).right_inv hs] at h3
    rw [h3]
    exact (hD _ _).trans (by rw [h2]; rfl)
  · let u' : Fin k → EuclideanSpace ℝ (Fin k) := u
    have h1 := isFrameSign_eq_mul (L := Matrix.of fun i j => u' j i) (fun j => hD p (u' j)) h
      (hsign (mem_extChartAt_source p))
    let B := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
    have hB (j : Fin k) : B j = EuclideanSpace.single j 1 := by simp [B]
    let T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := B.constr ℝ u'
    have hT (j : Fin k) : T (EuclideanSpace.single j 1) = u' j := by
      rw [← hB]
      exact B.constr_basis ℝ u' j
    have h2 : LinearMap.det T = (Matrix.of fun i j => u' j i).det := by
      simp only [det_eq_det_of, hT]
    have h3 : LinearMap.det T ≠ 0 := fun h3 => by
      refine (LinearMap.bot_lt_ker_of_det_eq_zero h3).ne'
        ((Submodule.eq_bot_iff _).2 fun w hw => ?_)
      refine PiLp.ext (Fintype.linearIndependent_iff.1
        ((linearIndependent_of_isFrameSign h).of_comp (D p)) w (Eq.trans ?_ hw))
      exact (Finset.sum_congr rfl fun i _ => by simp [B]; rfl).trans
        (B.constr_apply_fintype ℝ u' w).symm
    have h4 : u' ∘ Fin.cast finrank_euclideanSpace_fin = ⇑T ∘ ⇑b := by
      funext i
      exact (hT _).symm.trans (congrArg T (by simp [b]))
    have key (e : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin k))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k)))))
        (he : e = if 0 < ε then b.orientation else -b.orientation) :
        σ = Manifold.frameSign e (u' ∘ Fin.cast finrank_euclideanSpace_fin) := by
      rw [h4, Manifold.frameSign_comp_basis e b T h3, h1, h2]
      push_cast
      congr 1
      rcases Int.isUnit_iff.1 (hε p) with rfl | rfl
      · rw [Manifold.frameSign_basis_of_eq (by simpa using he.symm)]
        simp
      · rw [Manifold.frameSign_basis_of_ne]
        · simp
        · rw [he]
          simpa using Ray.ne_neg_self _
    exact key _ ((ho p).trans (if_pos one_pos))

end FurtherProofs.InstantonKnot.Official
