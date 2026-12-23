/-
The glued map of two merging sheets of a twisted curve is strongly boundary monotone.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleGlueLabels
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleSheetLog
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZeroDisc

/-!
# Boundary monotonicity at two merging sheets of a twisted curve

The glued maps near a twisted curve are those of the model underneath, which are strongly boundary
monotone once, for composable chords, no other point of the curve over their height is on the arc
of their common end.

## Main results

* `BorderedFloer.Isotopy.East.DoublePair.notMem_arc_of_right_eq_zero`: the common end.
* `BorderedFloer.Isotopy.East.DoublePair.eventually_monotone_gluedCurve`: monotonicity near a
  curve.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy.East.DoublePair

open Strips Strips.East Linear
open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {σ τ : Finset (Fin (4 * k) × Fin (4 * k))}
  {cs : Bool → Fin (4 * k) × Fin (4 * k)}

/-- **Composable chords**: over their height no other point of the curve is on the arc of their
common end. -/
theorem notMem_arc_of_right_eq_zero [BorderedRiemannSurface X] {Js : H.StructureFamily}
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hD : D.HasChords σ τ cs)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p} (hu : M.curve η₀ = u)
    (hη₀ : ∀ l, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w : ℂ | 0 ≤ w.im},
      ‖D.sectionValue η₀ l w‖ < M.radius)
    (hright : D.right = 0) {a : X} (ha : a ∉ Pm ∪ Pp ∪ E) (hva : v a = eastPoint t₀ 0) :
    u a ∉ range (H.arc (Z.matching (cs false).2)) := by
  intro harc
  have := h.source.1
  have : T2Space X := h.source.2.toT2Space
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨R, hR, hRD, hfull⟩ := exists_full_halfDisc h t₀ (D.spec true).radius.1
    (D.spec true).radius.2
  obtain ⟨S, hS, -, hall⟩ := exists_sheets h.toIsCurveData hR (hRD.trans (D.spec true).radius.2)
    hfull
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  obtain ⟨m, hm⟩ := hall 0 h0 a (fun e => ha (.inl e)) hva
  have hD0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have hsmall : ∀ᶠ e : ℝ in 𝓝[<] 0, |e| < R := nhdsWithin_le_nhds
    (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simpa using hR))
  have hlim : ∀ r : ℝ, R ≤ r → Tendsto (fun e : ℝ => (e : ℂ)) (𝓝[<] 0)
      (𝓝[ball (0 : ℂ) r ∩ {w | 0 ≤ w.im}] 0) := fun r hr => by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0
      Complex.ofReal_zero).mono_left nhdsWithin_le_nhds, hsmall.mono fun e he => ?_⟩
    exact ⟨by simpa using he.trans_le hr, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
  have h1 : Tendsto (fun e : ℝ => S m e) (𝓝[<] 0) (𝓝 a) :=
    hm ▸ ((hS m).continuousOn 0 h0).tendsto.comp (hlim R le_rfl)
  have h2 : Tendsto (fun e : ℝ => D.sheet true e) (𝓝[<] 0) (𝓝 (D.sheet true 0)) :=
    ((D.continuousOn_sheet true) 0 hD0).tendsto.comp (hlim _ hRD)
  have hne : a ≠ D.sheet true 0 := fun e => ha (.inr (e ▸ (D.sheet_mem_east_iff true hD0).2 rfl))
  have hua : u a ≠ H.puncture := fun e => ha (.inr ((h.eq_puncture_iff a).1 e))
  have hcu : Tendsto (fun e : ℝ => (u (S m e), u a)) (𝓝[<] 0) (𝓝 (u a, u a)) :=
    ((h.continuous.1.tendsto a).comp h1).prodMk_nhds tendsto_const_nhds
  obtain ⟨e, ⟨heR, he0⟩, hapart, hlab, hune⟩ := ((hsmall.and self_mem_nhdsWithin).and
    (((h1.prodMk_nhds h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (a, D.sheet true 0) ∈ (diagonal X)ᶜ from hne))).and
    ((hcu.eventually (eventually_mem_iff_of_isClosed
      (K := fun s => range (DomainFiniteness.alphaCurve H.1 s))
      (fun s => (isCompact_range (DomainFiniteness.alphaCurve_spec H.1 s).1.continuous).isClosed)
      fun _ _ => DomainFiniteness.eq_of_mem_range_alphaCurve H.1 hua)).and
    (((h.continuous.1.tendsto a).comp h1).eventually_ne hua)))).exists
  replace he0 : e < 0 := he0
  have heD : |e| < D.radius := heR.trans_le hRD
  have heR' : (e : ℂ) ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} :=
    ⟨by simpa using heR, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
  have heD' : (e : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨by simpa using heD, show (0 : ℝ) ≤ (e : ℂ).im by simp⟩
  obtain ⟨hSP, hSv⟩ := (hS m).lifts e heR'
  have hline : eastPoint t₀ (e : ℂ) = 1 + ((t₀ + e : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  have hSE : S m e ∉ E := fun hE => hune ((h.eq_puncture_iff _).2 hE)
  have hb : S m e ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    have := (h.isStripMap.re_mem_Ioo hb).2
    rw [hSv, hline] at this
    simp at this
  obtain ⟨-, hα⟩ : (v (S m e)).re = 1 ∧ u (S m e) ∈ H.alphaSet := by
    rcases h.boundary _ ⟨hb, fun hh => hh.elim hSP hSE⟩ with h' | h'
    · exact h'
    · exact absurd h'.1 (by simp [hSv, hline])
  have hSarc : u (S m e) ∈ range (H.arc (Z.matching (cs false).2)) :=
    (hlab (DomainFiniteness.exists_alphaCurve H.1 hα hune)
      (DomainFiniteness.exists_alphaCurve H.1 (.inr (mem_iUnion.2 ⟨_, harc⟩)) hua) (.inr _)).2 harc
  have hσ : MeetsOnlyArc H.1 (u (D.sheet true e)) (Z.matching (cs false).2) := by
    have := D.meetsOnlyArc_curve_sheet hD true he0.ne heD (hη₀ true _ heD')
    rwa [hu, if_neg he0.not_gt, hD.right_eq_zero_iff.1 hright] at this
  refine hapart ((h.monotone (t₀ + e)).2.2 _
    ⟨fun hh => hh.elim hSP hSE, hSv.trans hline, hSarc⟩
    ⟨fun hh => hh.elim (D.sheet_notMem true heD') fun hE => he0.ne (by
      exact_mod_cast (D.sheet_mem_east_iff true heD').1 hE),
      (D.sheet_spec true heD').2.2.trans hline, (hσ.1 _).2 rfl⟩)

variable [BorderedRiemannSurface X] [CompactSpace X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- **The glued maps near a curve are strongly boundary monotone**, where the values on the piece
are small. -/
theorem eventually_monotone_gluedCurve (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hD : D.HasChords σ τ cs) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), (M.base, η₀)),
        D.IsMatchedZero hv hbd a.1 a.2 →
        (∀ z ∈ D.piece a.1, ‖D.innerValue a.1 a.2.2 z‖ < M.size * Real.exp M.radius) →
        ∀ (β : ℝ) (X' : Type) [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
          (f : X' → ℂ) (i : X → X') (j : ℂ → X'), D.IsGlued a.2.1.2 β a.1 f i j →
          let U := D.gluedCurve a.1 a.2.2 i j
          ∀ t : ℝ,
            (∀ j', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = t * Complex.I ∧
              U q ∈ range (H.beta j')) ∧
            (∀ i', ∃! q, q ∉ i '' Pm ∪ i '' Pp ∧ gluedProj f q = 1 + t * Complex.I ∧
              U q ∈ range (H.alpha i')) ∧
            ∀ i', {q | q ∉ i '' Pm ∪ i '' Pp ∪ D.gluedEast a.1 i j ∧
              gluedProj f q = 1 + t * Complex.I ∧ U q ∈ range (H.arc i')}.Subsingleton := by
  have hcρ : c < M.radius := hc.trans_le hδ.le_radius
  have hpair : Tendsto (fun a : (ℝ × ℝ) × ((P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) => (a.2.1.2, a.2.2))
      (𝓝 (0, (M.base, η₀))) (𝓝 (0, η₀)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    simp [CurveModel.base]
  have hsη : Tendsto (fun a : (ℝ × ℝ) × ((P × M.data.Parameter) ×
      (Fin M.cover.size → TR.StripSections 1 p)) => (a.1, a.2.2))
      (𝓝 (0, (M.base, η₀))) (𝓝 (0, η₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hsη.eventually (D.eventually_meetsSame_outerCurve hv hbd hD hp hp' hcρ hη₀),
    hpair.eventually (M.eventually_monotone hv hbd h.punctures.2.2.2 h.continuous.1
      h.eq_puncture_iff hp hp' h.monotone hδ hc hη₀ hu),
    ((continuous_snd.tendsto _).comp hpair).eventually (M.eventually_meetsSame hv hbd
      h.punctures.2.2.2 h.continuous.1 h.eq_puncture_iff hp hp' hδ hc hη₀ hu),
    ((continuous_fst.tendsto _).comp hpair).eventually (M.data.eventually_exists_height hv)]
    with a hout hmod hlab hht hz hsmall β X' _ _ f i j hg
  refine hg.monotone_gluedCurve hD hz.matched (hz.differentiableOn_reading hp hp') hsmall
    hout.1 hout.2 (fun hr0 q hq hd => ?_) hmod
  obtain ⟨t', ht'⟩ := hht 1 (.inr rfl) (t₀ + β)
  simp only [Complex.ofReal_one] at ht'
  have hline : ∀ r : ℝ, eastPoint r 0 = 1 + r * Complex.I := fun r => by simp [eastPoint]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_self (D.spec true).radius.1, le_refl (0 : ℝ)⟩
  have ht : v (D.sheet true 0) = 1 + t' * Complex.I :=
    (ht' _ (D.sheet_notMem true h0)).1 ((hg.shift true 0 h0).trans (hline _))
  have hvq : v q = eastPoint t₀ 0 := by
    rw [(ht' q fun e => hq (.inl e)).1 (hd.trans (hline _)), ← ht, (D.sheet_spec true h0).2.2]
  intro hmem
  refine D.notMem_arc_of_right_eq_zero h hD hu (fun l w hw => ?_) hr0 hq hvq
    ((((hlab q fun e => hq (.inl e)).2 (by simp [hvq])).2 _).1 hmem)
  exact (D.norm_sectionValue_le hv hbd hp' hη₀ l hw).trans_lt hcρ

end BorderedFloer.Isotopy.East.DoublePair
