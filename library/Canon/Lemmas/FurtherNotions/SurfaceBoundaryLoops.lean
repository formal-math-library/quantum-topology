/-
The oriented boundary loops of a compact oriented surface.
-/
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# Boundary loops of a compact oriented surface

The boundary of a compact oriented smooth surface is a union of finitely many disjoint smooth
loops, each running once round a component in the direction for which an inward vector followed by
the velocity is a positive basis.

* `FurtherNotions.LasagnaBalls.exists_boundary_loops`
-/

open Set Module Function
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.LasagnaBalls

/-- The coordinate of the velocity of an oriented parametrisation of a component of an oriented
curve is not zero, and it is positive exactly where the curve has the standard orientation. -/
theorem velocity_pos_iff {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    [IsManifold (𝓡 1) ∞ M] (o : Manifold.Orientation (𝓡 1) M) (U : TopologicalSpace.Opens M)
    (φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ U) (hφ : Surface.circleOrientation.Preserves (o.restrictOpens U) φ)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin 1))
    (hv : v = mfderiv 𝓘(ℝ) (𝓡 1) (fun t => (φ (Circle.exp t)).1) t (1 : ℝ)) :
    v 0 ≠ 0 ∧ (0 < v 0 ↔ @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) (o.toFun (φ (Circle.exp t)).1)
      ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation) := by
  obtain ⟨A, hA, hAo⟩ := hφ (Circle.exp t)
  set A' : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := A with hA'
  have hvA : v = A' (Surface.circleTangent (Circle.exp t)) := by
    have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp t := contMDiff_circleExp
    have h1 := mfderiv_comp t (φ.contMDiff.mdifferentiableAt (x := Circle.exp t) (by simp))
      (hexp.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
        (fun t : ℝ => Circle.exp t) t)
    have h2 := mfderiv_comp t
      ((contMDiff_subtype_val (n := ∞) (U := U)).mdifferentiableAt (by simp))
      ((φ.contMDiff.comp hexp).mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
        (φ ∘ fun t : ℝ => Circle.exp t) t)
    have h4 : (Surface.circleTangent (Circle.exp t) : EuclideanSpace ℝ (Fin 1)) =
        Manifold.circleExpVelocity t := (Surface.circleTangent_exp _).trans (one_smul _ _)
    rw [hv, show (fun t : ℝ => (φ (Circle.exp t)).1) =
      Subtype.val ∘ (φ ∘ fun t : ℝ => Circle.exp t) from rfl, h2, h1,
      Manifold.mfderiv_opens_subtype_val, h4]
    exact (hA _).symm
  have hb : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) (o.toFun (φ (Circle.exp t)).1)
      (((Surface.circleFrame (Circle.exp t)).map A').reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation := by
    refine hAo.symm.trans ?_
    simp [Surface.circleOrientation, hA']
    rfl
  refine ⟨fun h0 => ?_, ?_⟩
  · have h : v = 0 := by ext i; fin_cases i; simpa using h0
    rw [hvA] at h
    exact Surface.circleTangent_ne_zero _ (A'.map_eq_zero_iff.1 h)
  · rw [hb, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex, Basis.coe_reindex,
      comp_assoc, hvA]
    simp [Basis.det_apply, Basis.toMatrix_apply]
    rw [show ((Surface.circleFrame (Circle.exp t)).map A') 0 =
      A' (Surface.circleTangent (Circle.exp t)) from
        congrArg A' (Surface.circleFrame_apply (Circle.exp t) 0)]

/-- **The boundary of a compact oriented surface** is a union of disjoint smooth loops, along which
an inward vector followed by the velocity is a positive basis. -/
theorem exists_boundary_loops {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → S),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ i)) ∧
      (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
      (⋃ i, range (γ i)) = (𝓡∂ 2).boundary S ∧
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ i t, ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (γ i t)),
        0 < (show EuclideanSpace ℝ (Fin 2) from b 0) 0 ∧
          b 1 = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) t (1 : ℝ) ∧
          b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (γ i t))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun (γ i t)) := by
  classical
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary S) := Manifold.BoundaryChart.isManifold_boundary 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  set w' := ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation with hw'
  set w := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation with hw
  obtain ⟨oM, hoM⟩ := Manifold.exists_orientation_boundary_of_sign hcs o w (-w')
  -- the components
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents ((𝓡∂ 2).boundary S))
  choose p hp using fun i : Fin n => ConnectedComponents.surjective_coe (q.symm i)
  let U : Fin n → TopologicalSpace.Opens ((𝓡∂ 2).boundary S) := fun i =>
    ⟨connectedComponent (p i), isOpen_connectedComponent⟩
  have : ∀ i, CompactSpace (U i) := fun i =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ∀ i, ConnectedSpace (U i) := fun i =>
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  choose φ hφ using fun i => Manifold.exists_diffeomorph_circle_preserves
    (M := U i) finrank_euclideanSpace_fin (oM.restrictOpens (U i))
  have hcomp : ∀ (x : (𝓡∂ 2).boundary S) (i : Fin n), x ∈ U i ↔ q (x : ConnectedComponents _) = i :=
    fun x i => by
      show x ∈ connectedComponent (p i) ↔ _
      rw [← ConnectedComponents.coe_eq_coe', hp, ← Equiv.eq_symm_apply]
  let f : Fin n → ℝ → (𝓡∂ 2).boundary S := fun i t => (φ i (Circle.exp t)).1
  have hfs : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 1) ∞ (f i) := fun i =>
    contMDiff_subtype_val.comp ((φ i).contMDiff.comp contMDiff_circleExp)
  have hval : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2) cs hcs
  refine ⟨n, fun i t => (f i t : S), fun i => hval.comp (hfs i), fun i t => ?_, ?_,
    fun i j s t h => ?_, fun i t => ?_⟩
  · show ((φ i (Circle.exp (t + 2 * π))).1 : S) = _
    rw [Circle.exp_add_two_pi]
  · refine Subset.antisymm (iUnion_subset fun i => range_subset_iff.2 fun t => (f i t).2)
      fun x hx => ?_
    set x' : (𝓡∂ 2).boundary S := ⟨x, hx⟩
    have hi : x' ∈ U (q x') := (hcomp _ _).2 rfl
    obtain ⟨s, hs⟩ := Circle.exp_surjective ((φ (q x')).symm ⟨x', hi⟩)
    refine mem_iUnion.2 ⟨q x', s, ?_⟩
    show ((φ (q x') (Circle.exp s)).1 : S) = x
    rw [hs, (φ (q x')).apply_symm_apply]
  · have h' : f i s = f j t := Subtype.ext h
    have hij : i = j := ((hcomp _ _).1 (φ i (Circle.exp s)).2).symm.trans
      ((hcomp _ _).1 (h' ▸ (φ j (Circle.exp t)).2 : f i s ∈ U j))
    subst hij
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((φ i).injective (Subtype.ext h'))
    exact ⟨rfl, k, by rw [hk, add_sub_cancel_left]⟩
  · set v : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ) (𝓡 1) (f i) t (1 : ℝ) with hv
    obtain ⟨hne, hpos⟩ := velocity_pos_iff oM (U i) (φ i) (hφ i) t v hv
    have hvel : (mfderiv 𝓘(ℝ) (𝓡∂ 2) (Subtype.val ∘ f i) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
        v 0 • EuclideanSpace.single 1 1 := by
      rw [mfderiv_comp t (hval.mdifferentiableAt (by simp))
        ((hfs i).mdifferentiableAt (by simp))]
      refine (Manifold.BoundaryChart.mfderiv_subtypeVal cs hcs (f i t) v).trans ?_
      refine PiLp.ext fun k => ?_
      show (Manifold.BoundaryStatement.insertZero 2 v : EuclideanSpace ℝ (Fin 2)) k =
        (v 0 • EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) k
      fin_cases k <;> simp [Manifold.BoundaryStatement.insertZero]
    set e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    set b := e.unitsSMul ![1, Units.mk0 (v 0) hne]
    have hb : e.orientation = b.orientation ↔ 0 < v 0 := by
      rw [Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul_self]
      simp
    have hb1 : b 1 = v 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      rw [Basis.unitsSMul_apply]
      simp [e, Units.smul_def]
    refine ⟨b, ?_, hb1.trans hvel.symm, ?_⟩
    · show 0 < (b 0) 0
      simp [b, e, Basis.unitsSMul_apply]
    · have hr : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) w = e.orientation := by
        rw [hw, ← Basis.orientation_reindex]
        rfl
      have key : ∀ τ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))), (τ = w → 0 < v 0) → (¬τ = w → ¬0 < v 0) →
          b.orientation = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) τ := fun τ h h' => by
        by_cases hτ : τ = w
        · rw [hτ, hr]
          exact (hb.2 (h hτ)).symm
        · rw [(_root_.Orientation.eq_or_eq_neg τ w (Fintype.card_fin _)).resolve_left hτ,
            _root_.Orientation.reindex_neg, hr]
          exact (e.orientation_ne_iff_eq_neg _).1 fun h'' => h' hτ (hb.1 h''.symm)
      exact key _ (fun h => hpos.2 (((hoM (f i t)).1 h).trans (neg_neg w'))) fun h h0 =>
        Module.Ray.ne_neg_self w' ((hpos.1 h0).symm.trans ((hoM (f i t)).2 h))

end FurtherNotions.LasagnaBalls
