/-
The bidisc at an intersection of two transverse surfaces.
-/
import Canon.Lemmas.FurtherNotions.TransverseCount.TubeBidisc
import Canon.Lemmas.FurtherNotions.TransverseCount.TubeValue

/-!
# The bidisc at an intersection

Let `f` and `g` be transverse surfaces in an oriented manifold of dimension four, and let `b` be a
point of the second surface that `g` sends to the first.  There is a positive bidisc round `g b`
whose second disc is a disc of `g`.  The signs of the intersections at `g b` are read off from its
first coordinate.

## Main result

* `TransverseCount.exists_crossingBidisc`
-/

open FloerTheory.NegativeDefinite.TraceSquare Function Filter Metric Module Set
open TopManifold (manifoldInterior)
open AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace TransverseCount

variable {F : Type} [TopologicalSpace F] [CompactSpace F] [ChartedSpace Plane F]
  [IsManifold (𝓡 2) ∞ F] {G : Type} [TopologicalSpace G] [ChartedSpace Plane G]
  [IsManifold (𝓡 2) ∞ G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oF : Manifold.Orientation (𝓡 2) F} {oG : Manifold.Orientation (𝓡 2) G}
  {oM : Manifold.Orientation I M} {o : TopManifold.Orientation (2 + 2) M}
  {O : singularChain ↥(manifoldInterior (2 + 2) M) (2 + 2) → ↥(manifoldInterior (2 + 2) M) → Prop}

/-- **The bidisc at an intersection.** -/
theorem exists_crossingBidisc (hM : TopManifold.IsTopologicalManifold (2 + 2) M)
    (ho : Published3.IsTopologicalOrientation oM o)
    (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (2 + 2) z ∈
        singularChainsIn ↥(manifoldInterior (2 + 2) M) {p}ᶜ (2 + 2 - 1) ∧
      relChainClass {p}ᶜ (2 + 2) z = (o.toFun p).val)
    {f : C(F, ↥(manifoldInterior (2 + 2) M))} {g : C(G, ↥(manifoldInterior (2 + 2) M))}
    (hf : ContMDiff (𝓡 2) I ∞ fun x => (f x : M)) (hg : ContMDiff (𝓡 2) I ∞ fun y => (g y : M))
    (hfg : Manifold.Transverse (𝓡 2) (𝓡 2) I (fun x => (f x : M)) fun y => (g y : M)) {b : G}
    (hb : g b ∈ range f) {V : Set G} (hV : V ∈ 𝓝 b) (hVf : ∀ y ∈ V, g y ∈ range f → y = b) :
    ∃ (d : Plane → G) (e : C(↥fullHandle, ↥(manifoldInterior (2 + 2) M))),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧ d 0 = b ∧
      (Manifold.Orientation.euclidean 2).Preserves oG d ∧ MapsTo d (closedBall 0 1) V ∧
      IsPositiveBidisc O e ∧
      (∀ q : ↥fullHandle, (q : Plane × Plane).1 = 0 → e q = g (d (q : Plane × Plane).2)) ∧
      (∀ q : ↥fullHandle, 13 / 16 ≤ ‖(q : Plane × Plane).2‖ → e q ∉ range f) ∧
      ∀ a, f a = g b → MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => normalPart e (f y)) a ∧
        (Manifold.intersectionSign oF oG oM (fun x => (f x : M)) (fun y => (g y : M)) a b = 1 ∧
            oF.PreservesAt (Manifold.Orientation.euclidean 2) (fun y => normalPart e (f y)) a ∨
          Manifold.intersectionSign oF oG oM (fun x => (f x : M)) (fun y => (g y : M)) a b = -1 ∧
            oF.PreservesAt (-Manifold.Orientation.euclidean 2)
              (fun y => normalPart e (f y)) a) := by
  have := hM.2.1
  obtain ⟨a₀, ha₀⟩ := hb
  have hgi : I.IsInteriorPoint (g b : M) :=
    (TopManifold.notMem_boundary_iff_isInteriorPoint I finrank_euclideanSpace_fin _).1 (g b).2
  have hA : Surjective (ContinuousLinearMap.coprod
      (show Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 2) I (fun y => (g y : M)) b)
      (show Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 2) I (fun x => (f x : M)) a₀)) :=
    fun w => by
      obtain ⟨u, hu⟩ := hfg a₀ b (congrArg Subtype.val ha₀) w
      exact ⟨u.swap, (add_comm _ _).trans hu⟩
  obtain ⟨T, hT, hTg, hTo⟩ := exists_tube oG oM hg hgi hA
  have hrange : ∀ {y}, (g y : M) ∈ range (fun x => (f x : M)) → g y ∈ range f := fun ⟨x, hx⟩ =>
    ⟨x, Subtype.ext hx⟩
  obtain ⟨d, δ, e, hd, hdi, hd0, hdo, hdV, hδ, heT, heC, he⟩ := exists_tubeBidisc hM ho hOo hT hTo
    (inter_mem hV hTg) (isCompact_range hf.continuous).isClosed fun y hy hyC =>
      hVf y hy.1 (hrange (hy.2 ▸ hyC))
  refine ⟨d, e, hd, hdi, hd0, hdo, fun v hv => (hdV hv).1, he, fun q hq => Subtype.ext ?_,
    fun q hq ⟨x, hx⟩ => heC q hq ⟨x, congrArg Subtype.val hx⟩, fun a ha => ?_⟩
  · rw [(heT q).2, hq, smul_zero]
    exact (hdV q.2.2).2
  -- the first coordinate of the bidisc is the fibre coordinate of the tube
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hTb : T (b, 0) = (f a : M) := hTg.self_of_nhds.trans (congrArg Subtype.val ha.symm)
  have hft : (f a : M) ∈ T.target := hTb ▸ T.map_source hT
  have hs : T.symm (f a : M) = (b, 0) := by
    rw [← hTb]
    exact T.left_inv hT
  have hfa : MDifferentiableAt (𝓡 2) I (fun x => (f x : M)) a := hf.mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt I ((𝓡 2).prod (𝓡 2)) T.symm (f a : M) :=
    T.symm.mdifferentiableAt (by simp) hft
  have hN : (fun y => δ⁻¹ • (T.symm (f y : M)).2) =ᶠ[𝓝 a] fun y => normalPart e (f y) := by
    have h0 : f a ∈ e '' (Subtype.val ⁻¹' (ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1)) := by
      refine ⟨⟨(0, 0), by simp [fullHandle]⟩, by simp, Subtype.ext ?_⟩
      rw [(heT _).2, smul_zero, hd0, hTb]
    filter_upwards [f.continuous.continuousAt.eventually
      ((he.isOpen_image _ (isOpen_ball.prod isOpen_ball) subset_rfl).mem_nhds h0)] with y hy
    obtain ⟨q, -, hq⟩ := hy
    rw [← hq, normalPart_apply he.injective, (heT q).2]
    refine (congrArg (fun p : G × Plane => δ⁻¹ • p.2) (T.left_inv (heT q).1)).trans ?_
    exact inv_smul_smul₀ hδ0 _
  have h1 := preservesAt_fibre oF (congrArg Subtype.val ha) (hfg a b (congrArg Subtype.val ha)) hfa
    (hTg.mono fun y hy => hy.symm) hs
    (eventually_of_mem (T.open_target.mem_nhds hft) fun y hy => T.right_inv hy)
    (T.mdifferentiableAt (by simp) hT) hsd hTo
  have hfib : MDifferentiableAt (𝓡 2) (𝓡 2) (fun y => (T.symm (f y : M)).2) a :=
    mdifferentiableAt_snd.comp a (hsd.comp a hfa)
  have hsc : MDifferentiableAt (𝓡 2) (𝓡 2) (fun v : Plane => δ⁻¹ • v) (T.symm (f a : M)).2 :=
    (differentiableAt_id.const_smul δ⁻¹).mdifferentiableAt
  have hp := preserves_smul (inv_ne_zero hδ0) (T.symm (f a : M)).2
  refine ⟨(hsc.comp a hfib).congr_of_eventuallyEq hN.symm, h1.imp (fun h => ⟨h.1, ?_⟩)
    fun h => ⟨h.1, ?_⟩⟩
  · exact (hp.comp (f := fun y => (T.symm (f y : M)).2) h.2 hsc hfib).congr_of_eventuallyEq hN
  · exact (hp.neg.comp (f := fun y => (T.symm (f y : M)).2) h.2 hsc hfib).congr_of_eventuallyEq hN

end TransverseCount
