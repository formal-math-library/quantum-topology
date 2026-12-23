/-
A late level of a broken twisted curve, as a curve on a part of its deformed source.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenCurveLevel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedCurve

/-!
# Late levels

A late term of a family of perturbations that solves the equation of its story only on a part of its
deformed source has, moved along the strip, all properties of an embedded twisted curve there, for
every twist that agrees over that part with the one of the story: those that are not differential
hold everywhere, and inside that part what the twist makes of it is holomorphic and immersed.

## Main definitions

* `BorderedFloer.Isotopy.IsLateLevel`: these properties.

## Main results

* `BorderedFloer.Isotopy.eventually_exists_lateLevel`: late terms have them.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Isotopy

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {X : Type} [TopologicalSpace X]

section Def

variable [ChartedSpace (EuclideanHalfSpace 2) X] {H : AnalyticBorderedDiagram Z}

/-- The map `U` and the projection `d` are an embedded curve for the twist `T` with punctures `E` at
east infinity, without conditions at the ends and on chords, the equation and the immersion being
asked on `O`. -/
structure IsLateLevel (T : Twist H) (J : H.StructureFamily) (Pm Pp E : Set X) (U : X → H.Surface)
    (d : X → ℂ) (O : Set X) : Prop where
  /-- The source is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- The projection is a map to the strip. -/
  isStripMap : IsStripMap d Pm Pp
  /-- The punctures at east infinity are on the boundary. -/
  subset_boundary : E ⊆ (𝓡∂ 2).boundary X
  /-- They are none of those at the ends. -/
  disjoint : Disjoint (Pm ∪ Pp) E
  /-- The map is continuous. -/
  continuous : Continuous U
  /-- The boundary conditions. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((d q).re = 1 ∧ U q ∈ H.alphaSet) ∨ ((d q).re = 0 ∧ U q ∈ H.betaSet)
  /-- Along the boundary the map meets only the curves. -/
  mem_curves : ∀ q ∈ (𝓡∂ 2).boundary X, U q ∈ H.alphaSet ∪ H.betaSet
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, U q = H.puncture ↔ q ∈ E
  /-- The middle of the ray of the basepoint is missed. -/
  ne_middle : ∀ q, U q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)
  /-- The two projections separate the points. -/
  embedded : InjOn (fun q => (U q, d q)) (Pm ∪ Pp ∪ E)ᶜ
  /-- Strong boundary monotonicity. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ d q = t * Complex.I ∧ U q ∈ range (H.beta j)) ∧
    (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ d q = 1 + t * Complex.I ∧ U q ∈ range (H.alpha i)) ∧
    ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ d q = 1 + t * Complex.I ∧
      U q ∈ range (H.arc i)}.Subsingleton
  /-- The part is open. -/
  isOpen : IsOpen O
  /-- Inside the part what the twist makes of the curve is holomorphic and immersed. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im →
    ofComplex z ∈ e.target → param e z ∈ O →
      let W := fun q => T (d q) (U q)
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (W ∘ param e) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (W ∘ param e) z Complex.I =
          J (d (param e z)).re (W (param e z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (W ∘ param e) z (1 : ℂ)) ∧
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (W ∘ param e) z (1 : ℂ) : ℂ) ≠ 0 ∨
          deriv (fun a => d (param e a)) z ≠ 0)

/-- On the part what the twist makes of a level is a curve in each chart. -/
theorem IsLateLevel.isSurfaceCurveOn [BorderedRiemannSurface X] {T : Twist H}
    {J : H.StructureFamily} {Pm Pp E : Set X} {U : X → H.Surface} {d : X → ℂ} {O : Set X}
    (h : IsLateLevel T J Pm Pp E U d O) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    CauchyTransform.IsSurfaceCurveOn J ((fun q => T (d q) (U q)) ∘ param e)
      (fun a => d (param e a)) {z | (0 < z.im ∧ ofComplex z ∈ e.target) ∧ param e z ∈ O} := by
  have := h.source.1
  have hopen : IsOpen {z : ℂ | (0 < z.im ∧ ofComplex z ∈ e.target) ∧ param e z ∈ O} :=
    ((continuousOn_param e).mono fun z hz => hz.2).isOpen_inter_preimage
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e))
      h.isOpen
  exact {
    path := hJ.1
    positive := fun t ht a w hw => (hJ.2 t ht).1 a w hw
    isOpen := hopen
    smooth := fun z hz => (h.holomorphic e he z hz.1.1 hz.1.2 hz.2).1.contMDiffWithinAt
    holomorphic := (h.isStripMap.holomorphic e he).mono fun z hz => hz.1
    strip := fun z hz => h.isStripMap.re_mem_Ioo fun hb => hz.1.1.ne' (by
      have h1 := (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.1.1.le, hz.1.2⟩)).2 hb
      rwa [coord_param e ⟨hz.1.1.le, hz.1.2⟩] at h1)
    equation := fun z hz => (h.holomorphic e he z hz.1.1 hz.1.2 hz.2).2.1 }

end Def

variable {H : TwistedDiagram Z} {C : ChartedSpace (EuclideanHalfSpace 2) X}
  [cs : ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ}
  {V : Set H.Surface} {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface}
  {Pm Pp E : Set X} {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter}
  {U : ℕ → X → H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {r : ℕ → ℝ} {O : ℕ → Set X}
  {T : ℕ → Twist H.toAnalyticBorderedDiagram}

/-- The facts on one term that make it a late level. -/
theorem isLateLevel_of_facts
    (hU : IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp (fun _ => E) P b U)
    (hR : IsEmbeddedReference H D x y ρs Pm Pp E u) {n : ℕ} (hreg : D.IsRegular (b n))
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp)
    (hsoln : IsOpen (O n) ∧ ∀ p ∈ O n, SolvesAt H D (P n) (b n) (U n) p)
    (hT : ∀ p ∈ O n, T n (@DeformationData.deform X _ cs v ι κ _ D (b n) p + r n * Complex.I) =
      H.twist (@DeformationData.deform X _ cs v ι κ _ D (b n) p))
    (hinj : InjOn (fun q => (U n q, D.deform (b n) q)) (Pm ∪ Pp ∪ E)ᶜ)
    (hmn : ∀ t : ℝ,
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ D.deform (b n) q = t * Complex.I ∧
        U n q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ D.deform (b n) q = 1 + t * Complex.I ∧
        U n q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ D.deform (b n) q = 1 + t * Complex.I ∧
        U n q ∈ range (H.arc i)}.Subsingleton)
    (himm : ∀ e' ∈ C.atlas, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e'.target →
      SolvesAt H D (P n) (b n) (U n) (param e' z) →
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (H.over (@DeformationData.deform X _ cs v ι κ _ D (b n)) (U n) ∘
        param e') z (1 : ℂ) : ℂ) ≠ 0 ∨
        deriv (fun a => @DeformationData.deform X _ cs v ι κ _ D (b n) (param e' a)) z ≠ 0)
    (hmid : ∀ q, U n q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) :
    @IsLateLevel k Z X _ C H.toAnalyticBorderedDiagram (T n) (P n) Pm Pp E (U n)
      (fun q => @DeformationData.deform X _ cs v ι κ _ D (b n) q + r n * Complex.I) (O n) := by
  have := hR.source.1
  have hiff := fun p => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC p
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hC
  have hdis : Disjoint (Pm ∪ Pp) E := hR.punctures.2.2.2
  refine @IsLateLevel.mk k Z X _ C H.toAnalyticBorderedDiagram (T n) (P n) Pm Pp E (U n) _ (O n)
    ⟨inferInstance, hsurf⟩
    (@IsStripMap.add_height X _ C _ _ _ hvC (r n))
    (fun q hq => (hiff q).2 (hR.punctures.2.1 (.inr hq))) hdis (hU.continuous n) (fun q hq => ?_)
    (fun q hq => hR.mem_curves_of_mem_boundary hU ((hiff q).1 hq)) (hU.eq_puncture_iff n) hmid
    (fun a ha a' ha' h => hinj ha ha' ?_) (fun t => ?_) hsoln.1 fun e' he' z hz ht hmem => ?_
  · have hb := (hiff q).1 hq.1
    have h := hU.boundary n q ⟨hb, hq.2⟩
    rw [← re_heightShift (ψ := D.bump) (b n).2 (v q), ← D.deform_of_mem_boundary (b n) hb] at h
    simpa using h
  · simpa using h
  · have h := hmn (t - r n)
    push_cast at h
    have he : ∀ (q : X) (a : ℂ), D.deform (b n) q = a + (t - r n) * Complex.I ↔
        D.deform (b n) q + r n * Complex.I = a + t * Complex.I := fun q a =>
      ⟨fun h2 => by rw [h2]; ring, fun h2 => by linear_combination h2⟩
    refine ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩
    · refine (existsUnique_congr fun q => ?_).1 (h.1 j)
      have h0 := he q 0
      simp only [zero_add] at h0
      rw [h0]
    · refine (existsUnique_congr fun q => ?_).1 (h.2.1 i)
      rw [he q 1]
    · refine (h.2.2 i).anti ?_
      rintro q ⟨h1, h2, h3⟩
      exact ⟨h1, (he q 1).2 h2, h3⟩
  · have hsq := hsoln.2 _ hmem
    intro W
    have hev : W ∘ param e' =ᶠ[𝓝 z]
        H.over (@DeformationData.deform X _ cs v ι κ _ D (b n)) (U n) ∘ param e' := by
      filter_upwards [((continuousOn_param e').continuousAt
        ((isOpen_preimage_target e').mem_nhds ht)).eventually (hsoln.1.mem_nhds hmem)] with a ha
      exact congrFun (hT _ ha) _
    have hev0 : W (param e' z) =
        H.over (@DeformationData.deform X _ cs v ι κ _ D (b n)) (U n) (param e' z) :=
      hev.self_of_nhds
    refine ⟨(hsq.contMDiffAt_adapted hC he' hz ht).congr_of_eventuallyEq hev, ?_, ?_⟩
    · have h := hsq.equation_adapted hR.isStripMap hreg hC he' hz ht
      rw [hev.mfderiv_eq, hev0, show (D.deform (b n) (param e' z) + r n * Complex.I).re =
        (D.deform (b n) (param e' z)).re by simp]
      exact h
    · rw [hev.mfderiv_eq]
      exact (himm e' he' z hz ht hsq).imp id fun h => by rwa [deriv_add_const]

/-- **Late terms are late levels.**  A late term of a family moved by `r`, that solves the equation
on parts `O` which hold all points of bounded height, separates the points near two punctures at
east infinity of one height and meets no arc twice at one height there, is a late level in adapted
structures of its deformed source, for twists that agree over `O` with that of the story. -/
theorem eventually_exists_lateLevel
    (hU : IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp (fun _ => E) P b U)
    (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
    (hsol : ∀ᶠ n in atTop, IsOpen (O n) ∧ ∀ p ∈ O n, SolvesAt H D (P n) (b n) (U n) p)
    (hT : ∀ᶠ n in atTop, ∀ p ∈ O n,
      T n (D.deform (b n) p + r n * Complex.I) = H.twist (D.deform (b n) p))
    (hO : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ p ∉ Pm ∪ Pp, |(v p).im| ≤ M → p ∈ O n)
    (hsep : ∀ q ∈ E, ∀ q' ∈ E, q ≠ q' → v q = v q' →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E →
        D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 → U a.1 a.2.1 ≠ U a.1 a.2.2)
    (hmono : ∀ i, ∀ q ∈ E, ∀ q', q' ∉ Pm ∪ Pp → q ≠ q' → v q = v q' →
      ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E →
        (v a.2.1).re = 1 → D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 →
          U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i)) :
    ∀ᶠ n in atTop, ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)) ∧
      @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp ∧
      @IsLateLevel k Z X _ C H.toAnalyticBorderedDiagram (T n) (P n) Pm Pp E (U n)
        (fun q => @DeformationData.deform X _ cs v ι κ _ D (b n) q + r n * Complex.I) (O n) := by
  have := hR.source.1
  have hd : ∀ᶠ n in atTop, ∀ q ∈ D.inner, SolvesAt H D (P n) (b n) (U n) q := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun i =>
      |(D.value i).im| + (D.cut i).rIn ^ D.order i).bddAbove
    filter_upwards [hsol, hO M] with n hn hnO q hq
    obtain ⟨i, hi, hball⟩ := mem_iUnion.1 hq
    refine hn.2 q (hnO q (fun h => D.inside i q hi (hR.isStripMap.subset_boundary h)) ?_)
    rw [D.eq_pow i q hi, Complex.add_im]
    have h1 := (Complex.abs_im_le_norm (D.disc i q ^ D.order i)).trans_eq (norm_pow _ _)
    have h2 : ‖D.disc i q‖ ^ D.order i ≤ (D.cut i).rIn ^ D.order i :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hball).le _
    linarith [hM (mem_range_self i), abs_add_le (D.value i).im (D.disc i q ^ D.order i).im]
  filter_upwards [hU.tendsto_param.eventually (D.eventually_exists_adapted hR.isStripMap),
    hU.tendsto_param.eventually D.eventually_regular, hsol, hT, hR.eventually_injOn hU hd hsep,
    hR.eventually_monotone hU hd hmono, hR.eventually_immersed hU hd, hR.eventually_ne_middle hU]
    with n hn hreg hsoln hTn hinj hmn himm hmid
  obtain ⟨C, hC, hvC⟩ := hn
  exact ⟨C, hC, hvC, @isLateLevel_of_facts k Z X _ H C cs _ v ι κ _ _ D V P₀ u Pm Pp E P b U x y
    ρs r O T hU hR n hreg hC hvC hsoln hTn hinj hmn
    (fun e' he' z hz ht hq => himm C hC hvC e' he' z hz ht hq) hmid⟩

end BorderedFloer.Isotopy
