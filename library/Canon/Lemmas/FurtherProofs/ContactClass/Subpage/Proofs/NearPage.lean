/-
Diagrams that agree near a page have it both.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.SurfaceSplitting
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Transfer

/-!
# Pages and changes away from them

A page of a diagram of a based manifold depends only on what the handlebodies, the circles and the
basepoint are near it.  So it is kept when the surface and the circles change elsewhere.

## Main definitions

* `FurtherProofs.ContactClass.AgreeNear K D D'`: the diagrams agree near `K`.

## Main results

* `FurtherProofs.ContactClass.HasPage.of_agreeNear`: pages are kept.
-/

open Set Filter Function FloerAnalysis FloerAnalysis.Contact HeegaardFloer Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

section Strips

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*} {D : AnalyticDiagram o} {Q : Set M}
  {G : κ → ℂ → M}

/-- The strips lie in the closure of the page. -/
theorem HasPage.mem_closure (h : HasPage D Q G) (k : κ) {w : ℂ} (hw : w ∈ closedStrip) :
    G k w ∈ closure Q := by
  obtain ⟨a, b, j, F, -, -, -, hF, hP⟩ := h.exists_isPage
  have hmem : w ∈ closure {u ∈ closedStrip | u.re ∈ Ioo (0 : ℝ) 1} := by
    refine mem_closure_of_tendsto (f := fun t : ℝ => w + t • (1 / 2 - w)) (b := 𝓝[>] 0) ?_ ?_
    · exact ((show Continuous fun t : ℝ => w + t • (1 / 2 - w) by fun_prop).tendsto' 0 w
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
      obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hw
      have hre : (w + t • (1 / 2 - w)).re = w.re + t * (1 / 2 - w.re) := by simp
      have him : (w + t • (1 / 2 - w)).im = w.im - t * w.im := by simp; exact rfl
      have hre' : (w + t • (1 / 2 - w)).re ∈ Ioo (0 : ℝ) 1 := by
        rw [hre]
        constructor <;> nlinarith [ht.1, ht.2]
      refine ⟨⟨Ioo_subset_Icc_self hre', ?_⟩, hre'⟩
      rw [mem_preimage, him]
      constructor <;> nlinarith [ht.1, ht.2]
  rw [← hF k w hw]
  have hc : ContinuousOn (D.inclusion ∘ F (j k)) closedStrip :=
    D.isDiagram.complexStructure.contMDiff.continuous.comp_continuousOn
      (hP.continuousOn _ (mem_range_self k))
  refine ((hc w hw).mono fun u hu => hu.1).mem_closure hmem fun u hu => ?_
  exact (hP.mem_iff _ (mem_range_self k) u hu.1).2 hu.2

end Strips

/-- Near `K` the diagrams have the same handlebodies, on `K` their circles have the same traces, and
they have one basepoint. -/
structure AgreeNear {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (K : Set M) (D D' : AnalyticDiagram o) : Prop where
  upperBody : ∀ᶠ x in 𝓝ˢ K, x ∈ D'.upperBody ↔ x ∈ D.upperBody
  lower : HasTracesOf K (fun i => D.inclusion ∘ D.lower i) fun i => D'.inclusion ∘ D'.lower i
  upper : HasTracesOf K (fun i => D.inclusion ∘ D.upper i) fun i => D'.inclusion ∘ D'.upper i
  basepoint : D'.inclusion D'.basepoint = D.inclusion D.basepoint

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {K Q : Set X.carrier}
  {κ : Type*} {G : κ → ℂ → X.carrier}

/-- **Pages are kept** when diagrams agree near them. -/
theorem HasPage.of_agreeNear (hd : 0 < D.genus) (hd' : 0 < D'.genus) (h : HasPage D Q G)
    (hD : AgreeNear (closure Q) D D') : HasPage D' Q G := by
  classical
  obtain ⟨O, hO, hQO, hOD⟩ := eventually_nhdsSet_iff_exists.1 hD.upperBody
  have hH := D.isDiagram.complexStructure.isHeegaardSplitting
  have hH' := D'.isDiagram.complexStructure.isHeegaardSplitting
  -- the surfaces agree there
  have hrange : ∀ x ∈ O, x ∈ range D'.inclusion ↔ x ∈ range D.inclusion := fun x hx => by
    have hlow : x ∈ D'.lowerBody ↔ x ∈ D.lowerBody := by
      rw [← Grid.closure_compl_snd hH, ← Grid.closure_compl_snd hH',
        mem_closure_iff_frequently, mem_closure_iff_frequently]
      exact frequently_congr (eventually_of_mem (hO.mem_nhds hx) fun y hy =>
        not_congr (hOD y hy))
    rw [D.isDiagram.complexStructure.range_eq, D'.isDiagram.complexStructure.range_eq]
    exact and_congr hlow (hOD x hx)
  have hex : ∀ x : D.Surface, ∃ y : D'.Surface,
      D.inclusion x ∈ O → D'.inclusion y = D.inclusion x := fun x => by
    by_cases hx : D.inclusion x ∈ O
    · obtain ⟨y, hy⟩ := (hrange _ hx).2 (mem_range_self x)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨D'.basepoint, fun h' => absurd h' hx⟩
  choose e he using hex
  have hpl := (MOV.Stage.ofDiagram (M := X.toClosed)
    (D := AnalyticBridge.pointed D (by omega)) rfl D.isDiagram).placed
  have hpl' := (MOV.Stage.ofDiagram (M := X.toClosed)
    (D := AnalyticBridge.pointed D' (by omega)) rfl D'.isDiagram).placed
  set W : Set D.Surface := D.inclusion ⁻¹' O
  have hWo : IsOpen W := hO.preimage D.isDiagram.complexStructure.contMDiff.continuous
  have hes : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e W :=
    MOV.contMDiffOn_of_comp_embedding (M := X.toClosed) hpl'.isSmoothEmbedding hWo
      (hpl.contMDiff.contMDiffOn.congr fun x hx => he x hx)
  obtain ⟨N, hN⟩ : MOV.IsSide (M := X.toClosed) (interior D.lowerBody) := by
    have hc := D.isDiagram.complexStructure
    exact BP.isSide_interior_fst hc.isHeegaardSplitting hc.contMDiff hc.isEmbedding
      hc.injective_mfderiv hc.range_eq
  have hflat : Bridge.Stable.IsFlatSide (interior D.lowerBody) :=
    (Bridge.Stable.isFlatSide_lowSide N).of_isFlowMovable hN
  refine h.transfer hWo (hes.mdifferentiableOn (by simp)) (fun x hx => ?_) he
    (preimage_mono (subset_closure.trans hQO)) (fun k w hw x hx => hQO (hx ▸ h.mem_closure k hw))
    hD.lower hD.upper hD.basepoint
  refine MOV.det_mfderiv_pos_of_eventuallyEq (M := X.toClosed) (U := interior D.lowerBody)
    (V := interior D'.lowerBody) hpl'.contMDiff
    ((hes.contMDiffAt (hWo.mem_nhds hx)).mdifferentiableAt (by simp))
    (eventually_of_mem (hWo.mem_nhds hx) he) ?_ (hpl.oriented x) (hpl'.oriented (e x))
    (MOV.exists_outward (M := X.toClosed) hflat (hpl.range_eq ▸ mem_range_self x))
  refine eventually_of_mem (hO.mem_nhds hx) fun y hy => ?_
  rw [MOV.interior_fst_eq hH, MOV.interior_fst_eq hH']
  exact not_congr (hOD y hy)

end FurtherProofs.ContactClass
