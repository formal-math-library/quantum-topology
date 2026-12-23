/-
The boundary and the intersection form of a knot trace with framing one or minus one.
-/
import Canon.Lemmas.Kirby.ExoticTrace.TraceTopology.Basic
import Canon.Lemmas.Kirby.ExoticTrace.TraceTopology.Collapse
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.TraceBoundarySurgery
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.SimplyConnectedFour.Proofs.Forms.Unimodular
import Canon.Lemmas.TopManifold.BoundaryCharts
import Canon.Lemmas.TopManifold.CollarInterior

/-!
# The form of a knot trace with framing one or minus one

The boundary of such a trace is an integral homology sphere.  The collapse onto the trace of the
great circle carries fundamental cycles to fundamental cycles, so it is onto on second homology,
both groups being infinite cyclic, and it carries the intersection form to the intersection form.
Hence all traces with this framing have isometric forms.

## Main results

* `Kirby.IsKnotTrace.exists_isBoundary_homologySphere`.
* `Kirby.ExoticTrace.exists_linearEquiv_form`.
-/

open AlgebraicTopology Set Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

open SimplyConnectedFour.Forms (H₂)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) X}

/-- The boundary of a knot trace with framing one or minus one is the surgery on the knot and is
an integral homology sphere. -/
theorem IsKnotTrace.exists_isBoundary_homologySphere (h : IsKnotTrace K n X o)
    (hn : n.natAbs = 1) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (j : N → X),
      oN.IsBoundary j o ∧ IsSurgery ⟨K, fun _ => n⟩ N oN ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  have := h.1
  have := h.t2Space
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary X) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 X
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary X) := Manifold.BoundaryChart.isManifold_boundary 4 X
  obtain ⟨oN, hN, hs⟩ := IsTwoHandlebody.exists_isBoundary_isSurgery
    (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 X) h
  refine ⟨_, inferInstance, inferInstance, inferInstance, oN, Subtype.val, hN, hs,
    finrank_euclideanSpace_fin, inferInstance, hs.compactSpace, inferInstance, hs.connectedSpace,
    ?_⟩
  obtain ⟨-, T, hT, e, -⟩ := hs
  obtain ⟨E⟩ := Trace.nonempty_homologyOne_addEquiv_zmod_of_homeomorph T e
  rw [show (T.corePair 0).sphereLinkingNumber 0 1 = n from hT 0, hn] at E
  exact E.toEquiv.subsingleton

namespace ExoticTrace

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanHalfSpace 4) U]
  [IsManifold (𝓡∂ 4) ∞ U] [IsManifold (𝓡∂ 4) 1 U] {oU : Manifold.Orientation (𝓡∂ 4) U}

/-- A map between compact connected manifolds which carries boundary into boundary, and at some
interior point preserves orientation and is one to one, carries fundamental cycles to fundamental
cycles. -/
theorem isFundamentalCycle_push [CompactSpace U] [T2Space U] [ConnectedSpace U] (f : C(X, U))
    (hb : ∀ x ∈ (𝓡∂ 4).boundary X, f x ∈ (𝓡∂ 4).boundary U) {x : X}
    (hx : (𝓡∂ 4).IsInteriorPoint x) (hfx : (𝓡∂ 4).IsInteriorPoint (f x))
    (hd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f x) (ho : o.PreservesAt oU f x)
    (hinj : ∀ y, f y = f x → y = x) {μ : singularChain X (2 + 2)}
    (hμ : Manifold.IsFundamentalCycle o μ) :
    Manifold.IsFundamentalCycle oU (singularChainPush (2 + 2) f μ) := by
  obtain ⟨hn, hbd, hloc⟩ := Manifold.isFundamentalCycle_iff.1 hμ
  have hb' : singularChainBoundary U (2 + 2) (singularChainPush (2 + 2) f μ) ∈
      singularChainsIn U ((𝓡∂ 4).boundary U) 3 := by
    rw [show singularChainBoundary U (2 + 2) (singularChainPush (2 + 2) f μ) =
      singularChainPush 3 f (singularChainBoundary X (2 + 2) μ) from
        singularChainBoundary_singularChainPush (2 + 2) f μ]
    exact singularChainPush_mem_singularChainsIn 3 f hb hbd
  refine Manifold.isFundamentalCycle_iff.2 ⟨hn, hb', fun y hy => ?_⟩
  have hU := TopManifold.isTopologicalManifold_of_compactSpace (n := 4)
    fun z : U => ⟨chartAt _ z, mem_chart_source _ z⟩
  have hΩ : ((𝓡∂ 4).boundary U)ᶜ = (𝓡∂ 4).interior U := ModelWithCorners.compl_boundary
  refine Manifold.IsLocalCycleAt.of_isPreconnected hn
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)) ?_ (fun _ hz => hz)
    (by rw [← hΩ, compl_compl]; exact hb') hfx hy
    (Manifold.IsLocalCycleAt.push hn f hx hfx hd ho hinj (hloc x hx))
  rw [← hΩ, ← TopManifold.Charts.boundary_eq_modelBoundary]
  exact TopManifold.isPreconnected_compl_boundary hU

/-- A trace with framing one or minus one has the form of the trace of the great circle. -/
theorem exists_linearEquiv_form_tube (h : IsKnotTrace K n X o) (hn : n.natAbs = 1)
    (hU : IsKnotTrace Knot.SphereTube.greatCircle n U oU)
    (H : TraceGluing (Knot.SphereTube.tube n) U)
    (hH : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.Orientation.euclidean 4).PreservesAt oU H.ball p) :
    ∃ e : H₂ X ≃ₗ[ℤ] H₂ U, ∀ P Q, Manifold.IsHomologyIntersectionForm o P →
      Manifold.IsHomologyIntersectionForm oU Q → ∀ x y, Q (e x) (e y) = P x y := by
  have := h.1
  have := h.t2Space
  have := h.compactSpace
  have := h.simplyConnectedSpace
  have := hU.t2Space
  have := hU.compactSpace
  have := hU.simplyConnectedSpace
  obtain ⟨N, _, _, _, oN, j, hj, -, hN⟩ := h.exists_isBoundary_homologySphere hn
  obtain ⟨P₀, hP₀, huniq, -⟩ :=
    SimplyConnectedFour.Forms.exists_unimodular_form_of_homologySphere hj hN
  obtain ⟨M, _, _, _, oM, i, ⟨hism, hiemb, hir, -⟩, -, hM⟩ :=
    hU.exists_isBoundary_homologySphere hn
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have h1 : Subsingleton ((singularChainsOver ℤ M).homology 1) := hM.2.2.2.2.2
  have h2 : Subsingleton (H₂ M) := by
    obtain ⟨e⟩ := hM.hasHomologyOfSphere oM 2
    have : Subsingleton (singularHomology ℤ 2 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      subsingleton_singularHomology_sphere two_ne_zero (by norm_num)
    exact e.toEquiv.subsingleton
  let i' : C(M, U) := ⟨i, hism.continuous⟩
  obtain ⟨f, hfb, x₀, hx₀, hfx₀, hd, ho, hinj⟩ := exists_collapse h H hH
  have hpush : ∀ {μ : singularChain X (2 + 2)}, Manifold.IsFundamentalCycle o μ →
      Manifold.IsFundamentalCycle oU (singularChainPush (2 + 2) f μ) := fun hμ =>
    isFundamentalCycle_push f hfb hx₀ hfx₀ hd ho hinj hμ
  let F : H₂ X →ₗ[ℤ] H₂ U := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom
  -- a class of the target is the image of the cap class of the pulled back cocycle
  have key : ∀ {μ : singularChain X (2 + 2)}, Manifold.IsFundamentalCycle o μ → ∀ z : H₂ U,
      ∃ (β : relativeCocycles ℤ U ℤ ((𝓡∂ 4).boundary U) 2)
        (hβ : singularCochainMap ℤ ℤ 2 f β.1 ∈ relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2)
        (x : H₂ X),
        Manifold.IsHomologyIntersectionForm.IsCapClass (singularChainPush (2 + 2) f μ) β.1 z ∧
        Manifold.IsHomologyIntersectionForm.IsCapClass μ
          (⟨_, hβ⟩ : relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2).1 x ∧ F x = z := by
    intro μ hμ z
    obtain ⟨β, hβz⟩ := SimplyConnectedFour.Forms.exists_isCapClass (i := i') hiemb hir h1 h2
      (hpush hμ) z
    have hβ : singularCochainMap ℤ ℤ 2 f β.1 ∈
        relativeCocycles ℤ X ℤ ((𝓡∂ 4).boundary X) 2 := by
      refine ⟨?_, ?_⟩
      · let g : C((𝓡∂ 4).boundary X, (𝓡∂ 4).boundary U) :=
          ⟨fun z => ⟨f z, hfb z z.2⟩, by fun_prop⟩
        show singularCochainMap ℤ ℤ 2 ((ContinuousMap.id X).restrict ((𝓡∂ 4).boundary X))
          (singularCochainMap ℤ ℤ 2 f β.1) = 0
        rw [← LinearMap.comp_apply, ← singularCochainMap_comp,
          show f.comp ((ContinuousMap.id X).restrict ((𝓡∂ 4).boundary X)) =
            ((ContinuousMap.id U).restrict ((𝓡∂ 4).boundary U)).comp g from rfl,
          singularCochainMap_comp, LinearMap.comp_apply, show singularCochainMap ℤ ℤ 2
            ((ContinuousMap.id U).restrict ((𝓡∂ 4).boundary U)) β.1 = 0 from β.2.1, map_zero]
      · show singularCoboundary ℤ X ℤ 2 _ = 0
        rw [← singularCochainMap_singularCoboundary,
          show singularCoboundary ℤ U ℤ 2 β.1 = 0 from β.2.2, map_zero]
    obtain ⟨x, hx⟩ := Manifold.IsHomologyIntersectionForm.exists_isCapClass (p := 2) hβ hμ.2.1
    exact ⟨β, hβ, x, hβz, hx, (hx.map f).eq hβz⟩
  obtain ⟨μ, hμ, -⟩ := hP₀.1
  have hsurj : Function.Surjective F := fun z => by
    obtain ⟨-, -, x, -, -, hx⟩ := key hμ z
    exact ⟨x, hx⟩
  have hinjF : Function.Injective F := by
    obtain ⟨eX⟩ := h.nonempty_homologyTwo_linearEquiv
    obtain ⟨eU⟩ := hU.nonempty_homologyTwo_linearEquiv
    let a : H₂ X ≃ₗ[ℤ] ℤ := eX
    let b : H₂ U ≃ₗ[ℤ] ℤ := eU
    have hg := OrzechProperty.injective_of_surjective_endomorphism
      (b.toLinearMap ∘ₗ F ∘ₗ a.symm.toLinearMap)
      (b.surjective.comp (hsurj.comp a.symm.surjective))
    intro x y hxy
    refine a.injective (hg ?_)
    simp [hxy]
  refine ⟨LinearEquiv.ofBijective F ⟨hinjF, hsurj⟩, fun P Q hP hQ x y => ?_⟩
  obtain ⟨α, hα, x', hα₁, hα₂, hxx⟩ := key hμ (F x)
  obtain rfl := hinjF hxx
  obtain ⟨β, hβ, y', hβ₁, hβ₂, hyy⟩ := key hμ (F y)
  obtain rfl := hinjF hyy
  show Q (F x') (F y') = P x' y'
  rw [hP.2 μ ⟨_, hα⟩ ⟨_, hβ⟩ x' y' hμ hα₂ hβ₂, hQ.2 _ α β _ _ (hpush hμ) hα₁ hβ₁,
    linearCombination_singularChainPush]
  congr 2

/-- **Traces with framing one or minus one have isometric forms.** -/
theorem exists_linearEquiv_form
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
    [IsManifold (𝓡∂ 4) 1 Y] {o' : Manifold.Orientation (𝓡∂ 4) Y}
    (h : IsKnotTrace K n X o) (h' : IsKnotTrace K' n Y o') (hn : n.natAbs = 1) :
    ∃ φ : H₂ X ≃ₗ[ℤ] H₂ Y, ∀ P Q, Manifold.IsHomologyIntersectionForm o P →
      Manifold.IsHomologyIntersectionForm o' Q → ∀ x y, Q (φ x) (φ y) = P x y := by
  let T := Knot.SphereTube.tube n
  have := isManifold_roundedGluing T
  have : IsManifold (𝓡∂ 4) 1 (roundedGluing T).Space := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨oU, hoU⟩ := exists_orientation_roundedBall T
  let H : TraceGluing T (roundedGluing T).Space :=
    ⟨roundedTraceHomeomorph T, roundedBall T, roundedHandle T 0, fun p => rfl, fun q => rfl,
      fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1
        (by simpa [Set.mem_iUnion, Fin.exists_fin_one] using hp.2),
      fun q hq => isLocalDiffeomorphWithinAt_roundedHandle T 0 hq.1 fun h => hq.2
        ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩⟩
  have hU : IsKnotTrace Knot.SphereTube.greatCircle n (roundedGluing T).Space oU :=
    isKnotTrace_iff.2 ⟨inferInstance, T, Knot.SphereTube.sphereLinkingNumber_corePair_tube n,
      H.toHomeomorph, H.ball, H.handle, H.ball_eq, H.handle_eq, H.ball_diffeo, H.handle_diffeo,
      hoU⟩
  have := hU.t2Space
  have := hU.compactSpace
  have := hU.simplyConnectedSpace
  obtain ⟨N, _, _, _, oN, j, hj, -, hN⟩ := hU.exists_isBoundary_homologySphere hn
  obtain ⟨R, hR, -⟩ := SimplyConnectedFour.Forms.exists_unimodular_form_of_homologySphere hj hN
  obtain ⟨e, he⟩ := exists_linearEquiv_form_tube h hn hU H hoU
  obtain ⟨e', he'⟩ := exists_linearEquiv_form_tube h' hn hU H hoU
  refine ⟨e.trans e'.symm, fun P Q hP hQ x y => ?_⟩
  rw [← he' Q R hQ hR, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, he P R hP hR]

end ExoticTrace

end Kirby

end
