/-
Perturbations of twisted curves that near east infinity are the limit times the exponential of
something small.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedEast
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedCurve

/-!
# Perturbations of twisted curves keeping the punctures at east infinity

Near the punctures at east infinity the twist does nothing.  So a perturbation of a twisted curve
with the punctures of its limit, that near them is the limit times the exponential of something
small, carries the chords of the limit, and its late terms are twisted curves with these chords.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedReference.eventually_chords`: families solving the equation near
  their punctures carry the chords.
* `BorderedFloer.Isotopy.IsPerturbation.eventually_isCurve_of_isExpNear`: the curves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Isotopy

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]

namespace IsEmbeddedReference

section Near

variable {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {E' : ℕ → Set X} {E₁ : Set X} (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
  (hU : IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp E' P b U)
include hR hU

omit [BorderedRiemannSurface X] [Fintype ι] [Fintype κ] in
/-- Near a puncture of the limit the two maps take values in the chart. -/
theorem eventually_mem_source {q : X} (hq : q ∈ E) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, U a.1 a.2 ∈ H.endChart.source ∧ u a.2 ∈ H.endChart.source :=
  (hR.tendsto_pair hU q).eventually (prod_mem_nhds
    (H.endChart.open_source.mem_nhds ((hR.eq_puncture_iff q).2 hq ▸ H.endChart_spec.1))
    (H.endChart.open_source.mem_nhds ((hR.eq_puncture_iff q).2 hq ▸ H.endChart_spec.1)))

omit [BorderedRiemannSurface X] [Fintype ι] [Fintype κ] in
/-- Along the line at one late maps and the limit meet the same arcs. -/
theorem eventually_arcs_eq (hexp : IsExpNear H.toAnalyticBorderedDiagram E₁ u U) {q : X}
    (hq : q ∉ Pm ∪ Pp) (hq₁ : q ∈ E → q ∈ E₁) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, a.2 ∈ (𝓡∂ 2).boundary X → a.2 ∉ E → (v a.2).re = 1 →
      ∀ i, U a.1 a.2 ∈ range (H.arc i) ↔ u a.2 ∈ range (H.arc i) := by
  have := hR.source.2
  have hP : ∀ᶠ r in 𝓝 q, r ∉ Pm ∪ Pp := hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hq
  by_cases hqE : q ∈ E
  swap
  · filter_upwards [hR.eventually_label hU fun h => hqE ((hR.eq_puncture_iff q).1 h),
      tendsto_snd.eventually hP] with a ha hP hb _ hre i
    exact (ha hb hP hre).2.2.2 i
  obtain ⟨δ, hδ, -, hray⟩ := exists_ray_of_exp H.toAnalyticBorderedDiagram
  filter_upwards [hexp q (hq₁ hqE) δ hδ, hR.eventually_mem_source hU hqE, tendsto_snd.eventually hP]
    with a ⟨w, hw, _, he⟩ ⟨hs, hs'⟩ hP hb hE hre i
  have hE' : a.2 ∉ E' a.1 := fun h => by
    rw [(hU.eq_puncture_iff a.1 a.2).2 h, H.endChart_spec.2.1, eq_comm, mul_eq_zero,
      or_iff_left (Complex.exp_ne_zero _), ← H.endChart_spec.2.1] at he
    exact hE ((hR.eq_puncture_iff _).1 (H.endChart.injOn hs' H.endChart_spec.1 he))
  exact (hray _ _ w hw hs' hs (fun h => hE ((hR.eq_puncture_iff _).1 h))
    (by rcases hR.boundary a.2 ⟨hb, fun h => h.elim hP hE⟩ with h | h
        exacts [.inl h.2, .inr h.2])
    (by rcases hU.boundary a.1 a.2 ⟨hb, fun h => h.elim hP hE'⟩ with h | h
        exacts [.inl h.2, .inr h.2]) he).2 i

omit [BorderedRiemannSurface X] in
/-- Near two punctures of one height late terms separate the points. -/
theorem separates_of_isExpNear (hexp : IsExpNear H.toAnalyticBorderedDiagram E₁ u U) {q q' : X}
    (hq : q ∈ E) (hq' : q' ∈ E) (hq₁ : q ∈ E₁) (hq₁' : q' ∈ E₁) (hne : q ≠ q') (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E →
      D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 → U a.1 a.2.1 ≠ U a.1 a.2.2 := by
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  have := hR.source.2
  obtain ⟨c, hc, hapart⟩ := hR.apart q hq q' hq' hne hvv
  have hcore : ∀ {p}, p ∈ E → ∀ᶠ r in 𝓝 p, ∀ i, r ∉ D.core i := fun {p} hp => by
    filter_upwards [D.isClosed_iUnion_core.isOpen_compl.mem_nhds
      (show p ∈ (⋃ i, D.core i)ᶜ from fun h => let ⟨i, hi⟩ := mem_iUnion.1 h
        D.inside i p (D.core_subset i hi) (hR.punctures.2.1 (.inr hp)))] with r hr i hi
    exact hr (mem_iUnion.2 ⟨i, hi⟩)
  filter_upwards [hfst.eventually (hexp q hq₁ (c / 2) (half_pos hc)),
    hsnd.eventually (hexp q' hq₁' (c / 2) (half_pos hc)),
    tendsto_snd.eventually hapart,
    tendsto_fst.eventually (hU.tendsto_param.eventually
      (((continuous_snd).tendsto' (0 : D.Parameter) 0 rfl).eventually
        (eventually_isHomeomorph_heightShift D.bump))),
    tendsto_snd.eventually (((hcore hq).prod_inl_nhds q').and
      ((hcore hq').prod_inr_nhds q))] with a ⟨w, hw, _, he⟩ ⟨w', hw', _, he'⟩ hap hhom hcores
      h1 h2 hd hUU
  rw [D.deform_of_notMem_core _ hcores.1, D.deform_of_notMem_core _ hcores.2] at hd
  refine hap h1 h2 (hhom.injective hd) (w - w')
    ((norm_sub_le _ _).trans_lt (by linarith)) ?_
  rw [hUU, he'] at he
  rw [Complex.exp_sub, mul_div_assoc', ← he, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

omit [BorderedRiemannSurface X] in
/-- Near a puncture and another point of its height no arc is met twice at one height. -/
theorem arcs_of_isExpNear (hexp : IsExpNear H.toAnalyticBorderedDiagram E₁ u U)
    (i : Fin (2 * k)) {q q' : X} (hq : q ∈ E) (hq' : q' ∉ Pm ∪ Pp)
    (hq₁ : q ∈ E₁) (hq₁' : q' ∈ E → q' ∈ E₁) (hne : q ≠ q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E → (v a.2.1).re = 1 →
      D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 →
        U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i) := by
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  have := hR.source.2
  have hqP : q ∉ Pm ∪ Pp := fun h => disjoint_left.1 hR.punctures.2.2.2 h hq
  have hcompl : ∀ {p}, p ∉ Pm ∪ Pp → ∀ᶠ r in 𝓝 p, r ∉ Pm ∪ Pp := fun hp =>
    hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hp
  filter_upwards [hfst.eventually (hR.eventually_arcs_eq hU hexp hqP fun _ => hq₁),
    hsnd.eventually (hR.eventually_arcs_eq hU hexp hq' hq₁'),
    tendsto_snd.eventually (((hcompl hqP).prod_inl_nhds q').and ((hcompl hq').prod_inr_nhds q)),
    tendsto_fst.eventually (hU.tendsto_param.eventually (D.eventually_exists_height hR.isStripMap)),
    tendsto_snd.eventually (show ∀ᶠ p : X × X in 𝓝 (q, q'), p.1 ≠ p.2 from
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)]
    with a h1 h2 ⟨hP1, hP2⟩ hht hne' hE1 hE2 hre hd hi hi'
  have hb : ∀ {r : X}, (v r).re = 1 → r ∈ (𝓡∂ 2).boundary X := fun {r} h => by
    by_contra hr
    exact (hR.isStripMap.re_mem_Ioo hr).2.ne h
  have hd1 : D.deform (b a.1) a.2.1 = 1 + (D.deform (b a.1) a.2.1).im * Complex.I :=
    Complex.ext (by simp [D.deform_of_mem_boundary _ (hb hre), hre]) (by simp)
  obtain ⟨t', ht'⟩ := hht 1 (.inr rfl) (D.deform (b a.1) a.2.1).im
  simp only [Complex.ofReal_one] at ht'
  have hv1 := (ht' _ hP1).1 hd1
  have hv2 := (ht' _ hP2).1 (hd ▸ hd1)
  exact hne' ((hR.monotone t').2.2 i
    ⟨fun h => h.elim hP1 hE1, hv1, (h1 (hb hre) hE1 hre i).1 hi⟩
    ⟨fun h => h.elim hP2 hE2, hv2,
      (h2 (hb (by simp [hv2])) hE2 (by simp [hv2]) i).1 hi'⟩)

/-- A late term carries near a puncture the chord of the limit. -/
theorem hasChord_adapted {n : ℕ} (hreg : D.IsRegular (b n))
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp)
    {δ : ℝ} (hδ : δ ≤ 1) (hray : ∀ (a a' : H.Surface) (w : ℂ), ‖w‖ < δ →
      a ∈ H.endChart.source → a' ∈ H.endChart.source → a ≠ H.puncture →
      a ∈ H.alphaSet ∪ H.betaSet → a' ∈ H.alphaSet ∪ H.betaSet →
      H.endChart a' = H.endChart a * Complex.exp w →
        w.im = 0 ∧ ∀ i, a' ∈ range (H.arc i) ↔ a ∈ range (H.arc i))
    {q : X} (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hu : H.HasChord u q c)
    {N : Set X} (hN : N ∈ 𝓝 q)
    (hrel : ∀ r ∈ N, (r ≠ q → r ∉ Pm ∪ Pp ∪ E) ∧ u r ∈ H.endChart.source ∧ U n r ∈ V ∧
      ∃ w : ℂ, ‖w‖ < δ ∧ U n r ∈ H.endChart.source ∧
        H.endChart (U n r) = H.endChart (u r) * Complex.exp w)
    (hsol : ∀ r ∈ N, SolvesAt H D (P n) (b n) (U n) r) :
    H.HasChord (U n) q c := by
  have hiff := fun r => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hC
  have hqb : q ∈ (𝓡∂ 2).boundary X := hR.punctures.2.1 (.inr hq)
  have hzero : ∀ r ∈ N, U n r = H.puncture ↔ u r = H.puncture := fun r hr => by
    obtain ⟨-, hs, -, w, -, hs', he⟩ := hrel r hr
    refine ⟨fun h => H.endChart.injOn hs H.endChart_spec.1 ?_,
      fun h => H.endChart.injOn hs' H.endChart_spec.1 ?_⟩
    · rw [h] at he
      simpa [H.endChart_spec.2.1, Complex.exp_ne_zero, eq_comm] using he
    · rw [he, h, H.endChart_spec.2.1, zero_mul]
  have hbd : ∀ r ∈ N, r ≠ q → r ∈ (𝓡∂ 2).boundary X →
      u r ∈ H.alphaSet ∪ H.betaSet ∧ U n r ∈ H.alphaSet ∪ H.betaSet := fun r hr hrq hb => by
    have hn := (hrel r hr).1 hrq
    refine ⟨?_, ?_⟩
    · rcases hR.boundary r ⟨hb, hn⟩ with h | h
      exacts [.inl h.2, .inr h.2]
    · rcases hU.boundary n r ⟨hb, fun h => h.elim (fun h => hn (.inl h)) fun h => hn (.inr
        ((hR.eq_puncture_iff r).1 ((hzero r hr).1 ((hU.eq_puncture_iff n r).2 h))))⟩ with h | h
      exacts [.inl h.2, .inr h.2]
  refine hasChord_congr hiff (@hasChord_of_exp k Z H X _ C hsurf u (U n) q c ((hiff q).2 hqb)
    (hasChord_congr (fun r => (hiff r).symm) hu) (hU.continuous n)
    ((hzero q (mem_of_mem_nhds hN)).2 ((hR.eq_puncture_iff q).2 hq)) δ hδ hray N hN
    hR.continuous.continuousOn
    (fun r hr => ⟨(hrel r hr).2.1, fun hrq h => (hrel r hr).1 hrq
      (.inr ((hR.eq_puncture_iff r).1 h)), (hrel r hr).2.2.2⟩)
    (fun r hr hrq hb => hbd r hr hrq ((hiff r).1 hb))
    fun e' he' z hz ht hzN => ?_)
  obtain ⟨-, -, hV, w, -, hs, -⟩ := hrel _ hzN
  have hnP : param e' z ∉ Pm ∪ Pp := fun h => hz.ne' (by
    have h1 := (@coord_im_eq_zero_iff X _ C _ _ he' _
      (param_mem_source e' ⟨hz.le, ht⟩)).2 (@IsStripMap.subset_boundary X _ C _ _ _ hvC _ h)
    rwa [coord_param e' ⟨hz.le, ht⟩] at h1)
  have hold := (solvesAt_iff (hU.continuous n).continuousAt
    fun h => disjoint_left.1 H.twist.disjoint_support h hs).1 (hsol _ hzN)
  exact EastInfinity.differentiableAt_endChart_comp_of_eq (J := P n) (U := U n ∘ param e')
    (hold.contMDiffAt_adapted hC he' hz ht)
    (((hU.split.2.2 n).2 _ (@IsStripMap.strip X _ C _ _ _ hvC _ hnP)).2 _ hV)
    (hold.equation_adapted hR.isStripMap hreg hC he' hz ht) hs

omit [BorderedRiemannSurface X] in
/-- Late terms carry at a puncture the chord of the limit, if they are exponentially near it and
solve the equation near it. -/
theorem eventually_hasChord (hexp : IsExpNear H.toAnalyticBorderedDiagram E₁ u U) {q : X}
    (hq : q ∈ E) (hq₁ : q ∈ E₁)
    (hsol : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, SolvesAt H D (P a.1) (b a.1) (U a.1) a.2) :
    ∀ᶠ n in atTop, ∀ c, H.HasChord u q c → H.HasChord (U n) q c := by
  obtain ⟨δ, hδ, hδ1, hray⟩ := exists_ray_of_exp H.toAnalyticBorderedDiagram
  have := hR.source.2
  have hV : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, U a.1 a.2 ∈ V :=
    (hU.tendsto q).eventually ((hR.eq_puncture_iff q).2 hq ▸ hU.split.1)
  have hiso : ∀ᶠ r : X in 𝓝 q, r ≠ q → r ∉ Pm ∪ Pp ∪ E := by
    filter_upwards [((hR.punctures.1.subset (sdiff_subset :
      (Pm ∪ Pp ∪ E) \ {q} ⊆ _)).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl]
      with r hr hne h using hr ⟨h, hne⟩
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1
    ((hexp q hq₁ δ hδ).and (hV.and ((hR.eventually_mem_source hU hq).and
      (((tendsto_snd : Tendsto Prod.snd (atTop ×ˢ 𝓝 q) _).eventually hiso).and hsol))))
  filter_upwards [hpa, hU.tendsto_param.eventually (D.eventually_exists_adapted hR.isStripMap),
    hU.tendsto_param.eventually D.eventually_regular] with n hn hC hreg c hc
  have hrel : ∀ r ∈ {r | pb r}, (r ≠ q → r ∉ Pm ∪ Pp ∪ E) ∧ u r ∈ H.endChart.source ∧ U n r ∈ V ∧
      ∃ w : ℂ, ‖w‖ < δ ∧ U n r ∈ H.endChart.source ∧
        H.endChart (U n r) = H.endChart (u r) * Complex.exp w := fun r hr => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hP hn hr
    exact ⟨h4, h3.2, h2, h1⟩
  exact hC.elim fun C₁ h => @hasChord_adapted k Z H X _ C₁ cs _ v ι κ _ _ D V P₀ u Pm Pp E P b U
    x y ρs E' hR hU n hreg h.1 h.2 δ hδ1 hray q hq c hc _ hpb hrel
    fun r hr => (hP hn hr).2.2.2.2

end Near

section Terms

variable {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
  (hU : IsPerturbationFamily H.toAnalyticBorderedDiagram D V P₀ u Pm Pp (fun _ => E) P b U)
include hR hU

omit [BorderedRiemannSurface X] in
/-- Late terms carry the chords of the limit, if they solve the equation near their punctures. -/
theorem eventually_chords (hexp : IsExpNear H.toAnalyticBorderedDiagram E u U) (hsol : ∀ q ∈ E,
      ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, SolvesAt H D (P a.1) (b a.1) (U a.1) a.2) :
    ∀ᶠ n in atTop, ∃ (t : Fin ρs.length → ℝ)
      (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : E, D.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U n) q (lab q).2 := by
  obtain ⟨t, lab, ht, hlab, hch⟩ := hR.chords
  have hfin : E.Finite := hR.punctures.1.subset subset_union_right
  have := hfin.to_subtype
  filter_upwards [eventually_all.2 fun q : E => hR.eventually_hasChord hU hexp q.2 q.2 (hsol q q.2),
    hU.eventually_strictMono_height] with n hn hmono
  refine ⟨fun l => (heightShift D.bump (b n).2 (1 + t l * Complex.I)).im, lab,
    hmono.comp ht, hlab, fun q => ⟨?_, hn q _ (hch q).2⟩⟩
  rw [D.deform_of_mem_boundary (b n) (hR.punctures.2.1 (.inr q.2)), (hch q).1]
  exact Complex.ext (by simp) (by simp)

end Terms

end IsEmbeddedReference

namespace IsPerturbation

variable {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbation H D V P₀ u Pm Pp (fun _ => E) P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

/-- **Late terms are curves with the chords of the limit**, if the punctures are those of the limit
and near them the maps are the limit times the exponential of something small. -/
theorem eventually_isCurve_of_isExpNear (hexp : IsExpNear H.toAnalyticBorderedDiagram E u U) :
    ∀ᶠ n in atTop, ∀ C : ChartedSpace (EuclideanHalfSpace 2) X,
      IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)) →
      @TwistedDiagram.IsCurve k Z H X _ C (P n) x y ρs Pm Pp E (U n)
        (@DeformationData.deform X _ cs v ι κ _ D (b n)) :=
  have hF := hU.toIsPerturbationFamily
  hU.eventually_isCurve hR
    (fun _ hq _ hq' hne hvv => hR.separates_of_isExpNear hF hexp hq hq' hq hq' hne hvv)
    (fun i _ hq _ hq' hne _ => hR.arcs_of_isExpNear hF hexp i hq hq' hq id hne) hR.nonempty_chords
    (hR.eventually_chords hF hexp fun _ _ => .of_forall fun a => hU.solvesAt a.1 a.2)

end IsPerturbation

end BorderedFloer.Isotopy
