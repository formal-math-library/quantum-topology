/-
Discs with a sign are regular.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.ContinuationPoints
import Canon.Lemmas.FloerApplications.Based.CONT.PositiveOrder
import Canon.Lemmas.FloerTheory.GenericPaths.SurjectiveRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularTranslate
import Canon.Lemmas.FurtherNotions.SuturedPaths.Weights

/-!
# Regularity from signs

A disc to which some coherent system of orientations gives a sign has a linearised equation that is
onto, so it is regular.  On an admissible diagram the discs that avoid the basepoints and are not
constant lower a weight of the generators.

## Main results

* `FurtherNotions.SuturedPaths.isRegularDisc_of_diskSign_ne_zero`: a disc with a sign.
* `FurtherNotions.SuturedPaths.exists_weight_lt_of_disc`: the weight.
* `FurtherNotions.SuturedPaths.exists_disc_of_capped`: the discs of a capping come from the diagram.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

section Based

variable {D : BasedDiagram} (A : Based.AnalyticData D)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : A.IsPath J)

include hJ

/-- **A disc with a sign is regular.** -/
theorem isRegularDisc_of_diskSign_ne_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D)) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : o.diskSign (x := x) (y := y) J φ {v | IsTranslate u v} ≠ 0) :
    FloerAnalysis.TR.IsRegularDisc p J (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1
      u := by
  obtain ⟨ε, -, hO, v, hv, r, b, hr, hrm, hl, hm, -, hb, -, -⟩ :
      ∃ ε, o.HasDiskSign (x := x) (y := y) J φ {v | IsTranslate u v} ε := by
    by_contra hne
    push Not at hne
    exact h (by simp [CoherentOrientation.diskSign, hne])
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq hv
  refine (FloerAnalysis.TR.isRegularDisc_translate_iff τ).1 ?_
  obtain ⟨hdisc, rfl⟩ := (Based.TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1
    (GLUB.eq_setOf_isTranslate hO hv).2
  obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y ⟨J, hJ⟩ _ hdisc
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ :=
    Based.GLUA.exists_sectionChart_diagram A p ⟨J, hJ⟩ x y hdisc.1 hsm hends
  refine FloerTheory.GenericPaths.isRegularDisc_of_surjOn hp hp' hJ.1 hdisc.1 hdisc.2 hsm hends hc
    (Based.TR.isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) ⟨J, hJ⟩) hξ
    (hasDiscIndex A hp hp' ⟨J, hJ⟩ x y _ hdisc Φ Ψ V W ρ R hc ξ hξ).1 hr.1 hrm hl fun f hf => ?_
  obtain ⟨⟨ζ, c⟩, ⟨hζ, he⟩, -⟩ := hb.2.2.2.2 f hf 0
  refine ⟨ζ, hζ, ?_⟩
  have : IsEmpty (Fin b.m) := hm ▸ Fin.isEmpty
  simpa [SingularInstanton.Border.extend] using congrArg Prod.fst he

/-- **Discs lead downwards.**  In a weight of the generators of an admissible diagram the discs
that avoid the basepoints and are not constant lead from a generator to one below it. -/
theorem exists_weight_lt_of_disc (hD : D.IsAdmissible) : ∃ w : D.Generator → Set D.Generator,
    ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, (∃ z, u z ≠ x.1) → w y < w x := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨w, hw⟩ := BasedDiagram.exists_weight_lt_of_nonneg_domain hD
    fun x φ f hφ hf => ⟨f, by
      simpa using D.isPeriodicDomain_sub_const hf (c := 0) fun m =>
        ((hf _ (D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm, fun p _ => rfl⟩
  refine ⟨w, fun x y φ hφ u hu ⟨z, hz⟩ => ?_⟩
  have hu' : u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) (fun s _ => J s) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ := by
    obtain ⟨⟨h1, h2⟩, hW, hcl, hsm, heq⟩ := hu
    exact ⟨⟨fun s hs _ => h1 s hs, h2.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn (f := fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) => (a.1.1, a.2))) fun a ha => ⟨ha.1.1, mem_univ _⟩⟩,
      hW, hcl, hsm, heq⟩
  obtain ⟨f, hf, hf0⟩ :=
    exists_nonneg_isDomain_continuation A.toNearlySymmetricData (fun _ => hJ) hu'
  refine hw x y φ f hφ hf hf0 ?_
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hs := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hu.2.1 hu.2.2.2
  exact hz ((eq_const_of_continuation A.toNearlySymmetricData G (fun _ => hJ) (fun _ _ => rfl) hu'
    (EN.energy_ball_ne_top hs.1 hs.2) hf h).1 z)

end Based

/-- **The discs of a capping that avoid the basepoint come from the diagram**, where their classes
avoid the outer regions. -/
theorem exists_disc_of_capped {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {D : BalancedDiagram γ}
    [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (hK : IsCompact K)
    (hV : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal) (J : T.Path)
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) (C.generatorEquiv x).1
      (C.generatorEquiv y).1}
    (hfree : IsWFree (range ∘ C.lower) (range ∘ C.upper) ![C.base] φ)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (C.pushPath J.1) (torus (range ∘ C.lower))
      (torus (range ∘ C.upper)) (C.generatorEquiv x).1 (C.generatorEquiv y).1 φ) :
    ∃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∃ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) J.1 (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ,
        Stab.pushDisk C.map (C.generatorEquiv x).1 u = v ∧ ∀ p ∈ D.outerRegions, ∀ n,
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p ψ n ↔
            n = 0 := by
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  set e := Stab.mapPoints D.size C.map
  obtain ⟨⟨-, hla', hls, -⟩, ⟨-, hua', -, -⟩⟩ := C.torus_facts
  obtain ⟨-, hv, rfl, hol⟩ := hv
  have hvt : ∀ z, v z ∈ e.target := C.forall_mem_target hK hV J hv hol
    (((Matrix.cons_val_fin_one C.base _ (0 : Fin 1)) ▸ hfree 0 0).2 rfl)
  let u : C(closedBall (0 : ℂ) 1, D.SymProduct) :=
    ⟨fun z => e.symm (v z), e.continuousOn_symm.comp_continuous v.continuous hvt⟩
  have hus : ∀ z, u z ∈ e.source := fun z => e.map_target (hvt z)
  have hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u := by
    obtain ⟨h1, h2, h3, h4⟩ := hv
    exact ⟨fun z hz => (congrArg e.symm (h1 z hz)).trans (e.left_inv (hls x.2.1)),
      fun z hz => (congrArg e.symm (h2 z hz)).trans (e.left_inv (hls y.2.1)),
      fun z hz hre => hla' (h3 z hz hre), fun z hz hre => hua' (h4 z hz hre)⟩
  refine ⟨Quot.mk _ ⟨u, hu⟩, u, ⟨J.2.1.1.1, hu, rfl, ?_⟩, ContinuousMap.ext fun z =>
    (Stab.pushDisk_apply hus z).trans (e.right_inv (hvt z)),
    fun p hp n => C.hasClassMultiplicity_outer_iff hu hus hp n⟩
  refine Stab.isHolomorphicDisk_of_intertwinesOn (Φ := e.symm)
    (Stab.contMDiffOn_mapPoints_symm_real he hes) (fun s q hq w => ?_) hvt (fun z => rfl) hol
  refine (Stab.mfderiv_apply_pushPath (Φ := e.symm) (c := complexStructurePath _)
    C.mapPoints_smooth.1.symm s hq w).trans ?_
  exact ContinuousLinearMap.ext_iff.1
    (Stab.pushPath_symm_pushPath C.mapPoints_smooth.1 _ s (e.map_target hq)) _

end FurtherNotions.SuturedPaths
