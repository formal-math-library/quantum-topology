/-
A positive bidisc in a tube round a surface.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.FurtherNotions.TransverseCount.PositiveBidisc
import Canon.Lemmas.FurtherNotions.TransverseCount.Tube
import Canon.Lemmas.TopManifold.ModelWithCorners

/-!
# Bidiscs in a tube

A tube round a surface `g` in an oriented manifold of dimension four contains a thin bidisc whose
second disc is a disc of the surface.  It is positive, and misses a given closed set near the rim of
the second disc.

## Main result

* `TransverseCount.exists_tubeBidisc`
-/

open FloerTheory.NegativeDefinite.TraceSquare Function Filter Metric Module Set
open TopManifold (manifoldInterior)
open AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace TransverseCount

/-- The coordinates of the bidisc in those of a tube: the planes are exchanged. -/
def turnedPlanes (δ : ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] Plane × Plane :=
  ((ContinuousLinearMap.snd ℝ Plane Plane).prod (δ • ContinuousLinearMap.fst ℝ Plane Plane)).comp
    (planes : EuclideanSpace ℝ (Fin 4) →L[ℝ] Plane × Plane)

theorem preservesAt_turnedPlanes {δ : ℝ} (hδ : δ ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) :
    (Manifold.Orientation.euclidean 4).PreservesAt
      ((Manifold.Orientation.euclidean 2).prod (Manifold.Orientation.euclidean 2))
      (turnedPlanes δ) x := by
  let e : Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e' : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h4 : finrank ℝ (Plane × Plane) = 4 := by simp
  have hm : HasMFDerivAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) (turnedPlanes δ) x (turnedPlanes δ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (turnedPlanes δ).hasFDerivAt.hasMFDerivAt
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 4) finrank_euclideanSpace_fin h4
    e' ((e.prod e).reindex finSumFinEquiv) (Basis.orientation_reindex _ _).symm ?_ ?_
  · refine Eq.trans ?_ (Orientation.prod_reindex_orientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      e e h4.symm)
    rw [Manifold.Orientation.prod_toFun]
    exact congrArg₂ _ (Basis.orientation_reindex _ _).symm (Basis.orientation_reindex _ _).symm
  · rw [hm.mfderiv]
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let c : Fin 4 → ℝ := ![δ, δ, 1, 1]
    have hfam : (fun i => turnedPlanes δ (e' i)) =
        fun i => c i • (⇑((e.prod e).reindex finSumFinEquiv) ∘ σ) i := by
      funext i
      fin_cases i <;> refine Prod.ext ?_ ?_ <;> ext j <;> fin_cases j <;>
        simp [turnedPlanes, e, e', c, σ, finSumFinEquiv, Basis.prod_apply, Fin.addCases,
          planes_apply, Equiv.swap_apply_def]
    have hσ : Equiv.Perm.sign σ = 1 := by decide
    have hdet : ((e.prod e).reindex finSumFinEquiv).det (fun i => turnedPlanes δ (e' i)) =
        δ * δ := by
      rw [hfam, AlternatingMap.map_smul_univ, AlternatingMap.map_perm, hσ, Basis.det_self]
      simp [c, Fin.prod_univ_four]
    exact hdet ▸ mul_self_pos.2 hδ

variable {G : Type} [TopologicalSpace G] [ChartedSpace Plane G] [IsManifold (𝓡 2) ∞ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oG : Manifold.Orientation (𝓡 2) G} {oM : Manifold.Orientation I M}
  {o : TopManifold.Orientation (2 + 2) M}
  {O : singularChain ↥(manifoldInterior (2 + 2) M) (2 + 2) → ↥(manifoldInterior (2 + 2) M) → Prop}

/-- **Bidiscs in a tube.** -/
theorem exists_tubeBidisc (hM : TopManifold.IsTopologicalManifold (2 + 2) M)
    (ho : Published3.IsTopologicalOrientation oM o)
    (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (2 + 2) z ∈
        singularChainsIn ↥(manifoldInterior (2 + 2) M) {p}ᶜ (2 + 2 - 1) ∧
      relChainClass {p}ᶜ (2 + 2) z = (o.toFun p).val)
    {T : PartialDiffeomorph ((𝓡 2).prod (𝓡 2)) I (G × Plane) M ∞} {b : G} (hT : (b, 0) ∈ T.source)
    (hTo : (oG.prod (Manifold.Orientation.euclidean 2)).PreservesAt oM T (b, 0)) {V : Set G}
    (hV : V ∈ 𝓝 b) {C : Set M} (hC : IsClosed C) (hVC : ∀ y ∈ V, T (y, 0) ∈ C → y = b) :
    ∃ (d : Plane → G) (δ : ℝ) (e : C(↥fullHandle, ↥(manifoldInterior (2 + 2) M))),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧ d 0 = b ∧
      (Manifold.Orientation.euclidean 2).Preserves oG d ∧ MapsTo d (closedBall 0 1) V ∧ 0 < δ ∧
      (∀ q : ↥fullHandle, (d (q : Plane × Plane).2, δ • (q : Plane × Plane).1) ∈ T.source ∧
        (e q : M) = T (d (q : Plane × Plane).2, δ • (q : Plane × Plane).1)) ∧
      (∀ q : ↥fullHandle, 13 / 16 ≤ ‖(q : Plane × Plane).2‖ → (e q : M) ∉ C) ∧
      IsPositiveBidisc O e := by
  have hsrc : ∀ᶠ y in 𝓝 b, (y, (0 : Plane)) ∈ T.source :=
    (Continuous.prodMk_left (0 : Plane)).continuousAt.eventually (T.open_source.mem_nhds hT)
  obtain ⟨d, hd, hdi, rfl, hdo, hdV⟩ := exists_positiveDisc_mapsTo oG (inter_mem hV hsrc)
  have hdc : Continuous d := hd.contMDiff.continuous
  have hTc : ContinuousOn T T.source := T.contMDiffOn_toFun.continuousOn
  have hφ : Continuous fun p : ℝ × (Plane × Plane) => (d p.2.2, p.1 • p.2.1) := by fun_prop
  -- the thickness of the bidisc
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ closedBall (0 : Plane) 1,
      (d q.2, δ • q.1) ∈ T.source :=
    IsCompact.eventually_forall_of_forall_eventually
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) fun q hq =>
        hφ.continuousAt.eventually (T.open_source.mem_nhds (by simpa using (hdV hq.2).2))
  have h2 : ∀ᶠ δ : ℝ in 𝓝 0, ∀ q ∈ closedBall (0 : Plane) 1 ×ˢ
      (closedBall (0 : Plane) 1 ∩ {v | 13 / 16 ≤ ‖v‖}), T (d q.2, δ • q.1) ∉ C := by
    refine ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have h0 : (d q.2, (0 : ℝ) • q.1) ∈ T.source := by simpa using (hdV hq.2.1).2
    have h3 : T (d q.2, (0 : ℝ) • q.1) ∉ C := fun h => by
      rw [zero_smul] at h
      have := hdi (hVC _ (hdV hq.2.1).1 h)
      have h4 : 13 / 16 ≤ ‖q.2‖ := hq.2.2
      rw [this, norm_zero] at h4
      norm_num at h4
    have h5 : ContinuousAt (fun p : ℝ × (Plane × Plane) => T (d p.2.2, p.1 • p.2.1)) (0, q) :=
      ContinuousAt.comp (g := T) (hTc.continuousAt (T.open_source.mem_nhds h0)) hφ.continuousAt
    exact h5.eventually (hC.isOpen_compl.mem_nhds h3)
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hδ0 : δ ≠ 0 := (mem_Ioi.1 hδ).ne'
  -- the images are interior points
  have hi : ∀ p ∈ T.source, I.IsInteriorPoint (T p) := fun p hp =>
    ((T.isLocalDiffeomorphAt _ _ _ hp).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have hin : ∀ p ∈ T.source, T p ∈ manifoldInterior (2 + 2) M := fun p hp {_} =>
    (TopManifold.notMem_boundary_iff_isInteriorPoint I finrank_euclideanSpace_fin _).2 (hi p hp)
  let e : C(↥fullHandle, ↥(manifoldInterior (2 + 2) M)) :=
    ⟨fun q => ⟨T (d (q : Plane × Plane).2, δ • (q : Plane × Plane).1), hin _ (hδ1 _ q.2)⟩,
      Continuous.subtype_mk (hTc.comp_continuous (by fun_prop) fun q : ↥fullHandle => hδ1 _ q.2) _⟩
  refine ⟨d, δ, e, hd, hdi, rfl, hdo, fun v hv => (hdV hv).1, hδ, fun q => ⟨hδ1 q q.2, rfl⟩,
    fun q hq => hδ2 q ⟨q.2.1, q.2.2, hq⟩, ?_⟩
  let φ : Plane × Plane → G × Plane := fun p => (d p.2, δ • p.1)
  have hφi : Injective φ := fun p p' h => Prod.ext
    (smul_right_injective Plane hδ0 (congrArg Prod.snd h)) (hdi (congrArg Prod.fst h))
  have hφo : IsOpenMap φ := (hd.isOpenMap.prodMap (isOpenMap_smul₀ hδ0)).comp
    (Homeomorph.prodComm Plane Plane).isOpenMap
  have hTi : InjOn (T ∘ φ) fullHandle := fun p hp p' hp' h =>
    hφi (T.injOn (hδ1 p hp) (hδ1 p' hp') h)
  have hball : ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 ⊆ fullHandle :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  let E : EuclideanSpace ℝ (Fin 4) → M := fun x => T (Prod.map d id (turnedPlanes δ x))
  let U : Set (EuclideanSpace ℝ (Fin 4)) := planes ⁻¹' (ball 0 1 ×ˢ ball 0 1)
  have hEφ : ∀ x, E x = T (φ (planes x)) := fun x => rfl
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage planes.continuous
  have hUc : IsPreconnected U := (((convex_ball (0 : Plane) 1).prod
    (convex_ball (0 : Plane) 1)).is_linear_preimage planes.toLinearMap.isLinear).isPreconnected
  have hEc : ContinuousOn E U := hTc.comp (by fun_prop) fun x hx => hδ1 _ (hball hx)
  have hEi : InjOn E U := fun x hx y hy h => planes.injective (hTi (hball hx) (hball hy) h)
  have hs0 : oM.HasLocalSign E 0 1 := by
    have h0 : turnedPlanes δ 0 = (0, 0) := map_zero _
    have hm : MDifferentiableAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) (turnedPlanes δ) 0 := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (turnedPlanes δ).differentiableAt.mdifferentiableAt
    have hdm : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) (Prod.map d id)
        (turnedPlanes δ 0) := ((hd _).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id
    have hTm : MDifferentiableAt ((𝓡 2).prod (𝓡 2)) I T (Prod.map d id (turnedPlanes δ 0)) := by
      rw [h0]
      exact T.mdifferentiableAt (by simp) hT
    have hdp : ((Manifold.Orientation.euclidean 2).prod
        (Manifold.Orientation.euclidean 2)).PreservesAt (oG.prod (Manifold.Orientation.euclidean 2))
          (Prod.map d id) (turnedPlanes δ 0) :=
      (hdo _).prodMap (Manifold.Orientation.preservesAt_id _ _) ((hd _).mdifferentiableAt (by simp))
        mdifferentiableAt_id
    have hTp : (oG.prod (Manifold.Orientation.euclidean 2)).PreservesAt oM T
        (Prod.map d id (turnedPlanes δ 0)) := by
      rw [h0]
      exact hTo
    have hdt : MDifferentiableAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) (Prod.map d id ∘ turnedPlanes δ) 0 :=
      hdm.comp (0 : EuclideanSpace ℝ (Fin 4)) hm
    have hdq : (Manifold.Orientation.euclidean 4).PreservesAt
        (oG.prod (Manifold.Orientation.euclidean 2)) (Prod.map d id ∘ turnedPlanes δ) 0 :=
      hdp.comp (preservesAt_turnedPlanes hδ0 0) hdm hm
    have hE : (Manifold.Orientation.euclidean 4).PreservesAt oM
        (T ∘ (Prod.map d id ∘ turnedPlanes δ)) 0 :=
      Manifold.Orientation.PreservesAt.comp (f := Prod.map d id ∘ turnedPlanes δ) hTp hdq hTm hdt
    refine Manifold.Orientation.hasLocalSign_of_preservesAt hE
      (MDifferentiableAt.comp (0 : EuclideanSpace ℝ (Fin 4)) hTm hdt) ?_
    exact eventually_of_mem (hU.mem_nhds (by simp [U])) fun x hx =>
      hEc.continuousAt (hU.mem_nhds hx)
  refine isPositiveBidisc_of_hasLocalSign hM ho hOo (E := E) (fun p p' h => Subtype.ext
    (hTi p.2 p'.2 (congrArg Subtype.val h))) (fun W hW hWb => ?_) (fun q => ?_) (fun x hx => ?_)
    fun q hq => hi _ (hδ1 _ q.2)
  · have h : (fun q : ↥fullHandle => (e q : M)) '' (Subtype.val ⁻¹' W) = T '' (φ '' W) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟨p, hball (hWb hp)⟩, hp, rfl⟩
    rw [h]
    refine T.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hφo W hW) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hδ1 p (hball (hWb hp))
  · rw [hEφ, planes.apply_symm_apply]
    rfl
  · exact hs0.of_isPreconnected (by norm_num) hU hEc hEi hUc subset_rfl
      (by simp [U]) hx

end TransverseCount
