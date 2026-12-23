/-
Frames of three-dimensional sheets from a frame of a three-manifold.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Checks.Heegaard.ComplexOrientation
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.FrameChange
import Canon.Lemmas.FloerAnalysis.OrientedArea
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceSign
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Basic
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Sheet

/-!
# Frames of sheets

A frame of an oriented three-manifold gives frames of its images in a four-manifold.  In a positive
frame the positive normals of the complex tangencies are those read from the orientation, and the
gradient-like fields of a Heegaard diagram are positive on the surface.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.IsRightHanded o he`: the frame is positive.
* `FloerAnalysis.TriangleSpinClass.sheetFrame e j q`: the image of the frame under `j`.

## Main results

* `FloerAnalysis.TriangleSpinClass.surfaceTriple_pos`: the sign of a gradient-like field.
* `FloerAnalysis.TriangleSpinClass.isNormal_of_isPositiveNormalAt`: positive normals.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Filter HeegaardFloer HeegaardFloer.IsGeneratorSpinClass
open FloerAnalysis.SpinClass FloerTheory.NegativeDefinite

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The frame is *positive*: the positive bases are those whose coordinates have a positive
determinant. -/
def IsRightHanded (o : Manifold.Orientation (𝓡 3) M)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) : Prop :=
  ∀ (q : M) (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) q)),
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun q ↔
      0 < triple (frameMap he q (b 0)) (frameMap he q (b 1)) (frameMap he q (b 2))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A vector along which a function increases is the velocity of a curve along which the function
increases. -/
private theorem exists_curve {f : M → ℝ} {q : M} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f q)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hv : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q v)) :
    ∃ γ : ℝ → M, ContinuousAt γ 0 ∧ γ 0 = q ∧
      HasDerivAt (fun t => chartAt (EuclideanSpace ℝ (Fin 3)) q (γ t)) v 0 ∧
        ∀ᶠ t in 𝓝[>] 0, f q < f (γ t) := by
  set ψ := chartAt (EuclideanSpace ℝ (Fin 3)) q
  have hq : q ∈ ψ.source := mem_chart_source _ q
  have hl : HasDerivAt (fun t : ℝ => ψ q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ψ q)
  have h0 : ψ q + (0 : ℝ) • v = ψ q := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt (f ∘ ψ.symm) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q : _ →L[ℝ] ℝ) (ψ q) := by
    have h1 := hf.hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h1
    exact hasFDerivWithinAt_univ.1 h1
  have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) hl h0.symm
  refine ⟨fun t => ψ.symm (ψ q + t • v), ?_, (congrArg ψ.symm h0).trans (ψ.left_inv hq), ?_, ?_⟩
  · exact ContinuousAt.comp' (h0.symm ▸ ψ.continuousAt_symm (ψ.map_source hq)) hl.continuousAt
  · refine hl.congr_of_eventuallyEq ?_
    filter_upwards [hl.continuousAt.eventually_mem (ψ.open_target.mem_nhds
      (h0.symm ▸ ψ.map_source hq))] with t ht using ψ.right_inv ht
  · have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (lt_mem_nhds hv)
    filter_upwards [nhdsWithin_mono _ (fun t ht => ne_of_gt ht) h3, self_mem_nhdsWithin]
      with t ht ht0
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right ht0, sub_pos] at ht
    rwa [comp_apply, comp_apply, h0, comp_apply, ψ.left_inv hq] at ht

/-- **The sign of a gradient-like field.**  In a positive frame a field that crosses the Heegaard
surface from the lower to the upper side is positive on it. -/
theorem surfaceTriple_pos [T2Space M] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g d : ℕ} {H₁ H₂ : Set M} {ι : S → M} {α β : Fin d → Circle → M}
    {w : ∀ q : M, TangentSpace (𝓡 3) q} (h : IsSurfaceComplexStructure o g H₁ H₂ ι)
    (hw : IsCompatibleField H₁ H₂ α β w)
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (ho : IsRightHanded o he)
    (p₀ : S) {u : ℂ} (hu : u ∈ (chartAt ℂ p₀).target) :
    0 < surfaceTriple ι (frameMap he) w (chartAt ℂ p₀) u := by
  obtain ⟨-, a₀, b₀, a, b, f, c, ha, hb, -, -, -, -, h0, -, hf, hfw, ⟨hc, hlt, -⟩, -⟩ := hw
  have hι : ∀ p, ι p ∈ H₁ ∩ H₂ := fun p => h.range_eq ▸ mem_range_self p
  have hfp : ∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (w (ι p))) := fun p =>
    hfw _ fun e => ((h0 _).1 e).elim (fun e => (ha e).2 (hι p).2) fun e => (hb e).2 (hι p).1
  set φ := chartAt ℂ p₀
  set q := ι (φ.symm u)
  -- the images of `1` and `i`
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm u
  let D : ℂ →L[ℝ] TangentSpace (𝓡 3) q := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (φ.symm u)
  have hA : 0 < ((starRingEnd ℂ) (A 1) * A Complex.I).im :=
    (det_eq_im_conj_mul A).symm ▸ det_mfderiv_chartAt_symm_pos hu
  have hD : ∀ v, chartVel ι (frameMap he) φ u v = frameMap he q (D (A v)) := fun v =>
    congrArg (frameMap he q) (mfderiv_comp_apply (f := φ.symm) (g := ι) u
      ((h.contMDiff _).mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p₀) hu) v)
  have ht : surfaceTriple ι (frameMap he) w φ u =
      triple (frameMap he q (w q)) (frameMap he q (D (A 1))) (frameMap he q (D (A Complex.I))) := by
    rw [← hD, ← hD]
    rfl
  have hli : LinearIndependent ℝ ![w q, D (A 1), D (A Complex.I)] := by
    refine LinearIndependent.of_comp (frameMap he q) (stdBasis.is_basis_iff_det.2 ?_).1
    have e : frameMap he q ∘ ![w q, D (A 1), D (A Complex.I)] =
        ![frameMap he q (w q), frameMap he q (D (A 1)), frameMap he q (D (A Complex.I))] :=
      funext fun i => by fin_cases i <;> rfl
    rw [e, det_stdBasis, ← ht, isUnit_iff_ne_zero]
    exact surfaceTriple_ne_zero h.contMDiff h.injective_mfderiv (injective_frameMap he) hf
      (fun p => hc _ (hι p)) (fun p => (hfp p).ne') p₀ hu
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm)
  have hb : ⇑b = ![w q, D (A 1), D (A Complex.I)] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  -- a curve of velocity `w` goes to the upper side
  obtain ⟨γ, hγc, hγ0, hγ, hγ2⟩ :=
    exists_curve (hf.mdifferentiable (by simp) q) (hfp (φ.symm u))
  have hup : ∀ᶠ t in 𝓝[>] 0, γ t ∈ H₂ := hγ2.mono fun t ht => by
    rw [hc q (hι _)] at ht
    by_contra h2
    exact ht.not_gt (hlt _ ⟨(h.isHeegaardSplitting.union_eq_univ.symm ▸ mem_univ (γ t) :
      γ t ∈ H₁ ∪ H₂).resolve_right h2, h2⟩)
  have := (ho q b).1 ((Checks.Heegaard.isSurfaceComplexStructure_iff.1 h).2.2.2 (φ.symm u) _ _ γ b
    hA hγc hγ0 hup (by rw [hb]; exact hγ) (by rw [hb]; rfl) (by rw [hb]; rfl))
  rw [hb] at this
  exact ht ▸ this

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The images of the vectors of the frame `e` under the differential of `j` at `q`. -/
def sheetFrame (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (j : M → X) (q : M) :
    ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (j q) :=
  (mfderiv (𝓡 3) (𝓡∂ 4) j q).comp (LinearMap.toContinuousLinearMap (frameVectorLinear e q))

/-- The image of the coordinates of a vector. -/
theorem sheetFrame_frameMap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (j : M → X) (q : M) (v : TangentSpace (𝓡 3) q) :
    sheetFrame e j q (frameMap he q v) = mfderiv (𝓡 3) (𝓡∂ 4) j q v := by
  show mfderiv (𝓡 3) (𝓡∂ 4) j q (frameVectorLinear e q (frameMap he q v)) = _
  rw [frameVectorLinear_apply, frameMap_apply, frameVector_frameCoord]

/-- The vectors are independent where the differential is injective. -/
theorem injective_sheetFrame (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {j : M → X} {q : M} (hj : Injective (mfderiv (𝓡 3) (𝓡∂ 4) j q)) :
    Injective (sheetFrame e j q) := by
  refine hj.comp (LeftInverse.injective (g := frameMap he q) fun y => ?_)
  show frameMap he q (frameVectorLinear e q y) = y
  rw [frameVectorLinear_apply, frameMap_apply, frameCoord_frameVector]

/-- **Positive normals** are read from a positive frame. -/
theorem isNormal_of_isPositiveNormalAt
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (ho : IsRightHanded o he)
    {j : M → X} {q : M} (hj : Injective (mfderiv (𝓡 3) (𝓡∂ 4) j q))
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : ∀ v, J (j q) (J (j q) v) = -v) {v : TangentSpace (𝓡 3) q}
    (hv : IsPositiveNormalAt o j J q v) :
    IsNormal (J (j q)) (sheetFrame e j q) (frameMap he q v) := by
  set D := mfderiv (𝓡 3) (𝓡∂ 4) j q
  have hy : ∀ y, ∃ u, frameMap he q u = y ∧ sheetFrame e j q y = D u := fun y =>
    ⟨frameVector e q y, (frameMap_apply he q _).trans (frameCoord_frameVector he q y),
      congrArg D (frameVectorLinear_apply q y)⟩
  rw [IsNormal, sheetFrame_frameMap]
  refine ⟨fun y => ?_, fun y y' h hy0 => ?_⟩
  · obtain ⟨u, -, hu⟩ := hy y
    rw [hu]
    exact hv.1 u
  · obtain ⟨u, rfl, hu⟩ := hy y
    obtain ⟨u', rfl, hu'⟩ := hy y'
    rw [hu, hu'] at h
    have h' : J (j q) (D u') = -D u := by rw [← h, hJ]
    have hli : LinearIndependent ℝ ![v, u, u'] := by
      refine Fintype.linearIndependent_iff.2 fun c hc => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
      have hD : c 0 • D v = -(c 1 • D u + c 2 • D u') := by
        have := congrArg D hc
        simp only [map_add, map_smul, map_zero] at this
        rw [eq_neg_iff_add_eq_zero, ← add_assoc, this]
      have h0 : c 0 = 0 := by
        by_contra h0
        refine hv.1 ((c 0)⁻¹ • -(c 1 • u' - c 2 • u)) ?_
        have hDv : D v = (c 0)⁻¹ • -(c 1 • D u + c 2 • D u') := by rw [← hD, inv_smul_smul₀ h0]
        show J (j q) (D v) = D _
        rw [hDv]
        simp only [map_smul, map_neg, map_add, map_sub, h, h', smul_neg, ← sub_eq_add_neg]
      have e1 : c 1 • D u + c 2 • D u' = 0 := by
        rw [h0, zero_smul] at hD
        exact neg_eq_zero.1 hD.symm
      have e2 : c 1 • D u' - c 2 • D u = 0 := by
        have := congrArg (J (j q)) e1
        simpa only [map_add, map_smul, h, h', smul_neg, ← sub_eq_add_neg, map_zero] using this
      have hDu : D u ≠ 0 := fun e => hy0 (by
        rw [hj (e.trans (map_zero D).symm), map_zero])
      have hsq : c 1 ^ 2 + c 2 ^ 2 = 0 := by
        refine (smul_eq_zero.1 ?_).resolve_right hDu
        have : (c 1 ^ 2 + c 2 ^ 2) • D u =
            c 1 • (c 1 • D u + c 2 • D u') - c 2 • (c 1 • D u' - c 2 • D u) := by module
        rw [this, e1, e2, smul_zero, smul_zero, sub_zero]
      have h1 : c 1 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
      have h2 : c 2 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
      exact Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by
      rw [Fintype.card_fin]
      exact finrank_euclideanSpace_fin.symm)
    have hb : ⇑b = ![v, u, u'] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    have := (ho q b).1 (hv.2 b (by rw [hb]; rfl) (by rw [hb]; exact h))
    rw [hb] at this
    exact this

end FloerAnalysis.TriangleSpinClass

end
