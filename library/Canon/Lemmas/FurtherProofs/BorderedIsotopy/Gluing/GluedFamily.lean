/-
The normalised maps near a broken twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.PairClock
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.GluedModels
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.GluedPerturbation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.NeckData

/-!
# The normalised maps near a broken twisted curve

Two regular zeros of models at the stories of a broken curve glue for every long neck to a zero
whose increments have vanishing normalisations.  Late glued zeros are curves for the glued twist
with the values of the two levels, near the translates of the stories, and as the clock of a level
is the increment of its normalisation, their clocks vanish.  A static story has a clock with real
values, a moving one none: its clock has values in a trivial space.

## Main results

* `BorderedFloer.Isotopy.CurveModel.clock_shift_eq`: the clock of a level near a pair.
* `BorderedFloer.Isotopy.eventually_exists_normalised_near_pair`: **the normalised maps**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear CurveModel
open FloerAnalysis.Orbits (arcForm shiftForm IsNearPair)

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace CurveModel

variable {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The clock.**  If `w`, moved by `c₀`, has over the window the values of the small family
`η` on the source deformed by `β`, its clock is the increment of the functional. -/
theorem clock_shift_eq (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ) (hcδ : c < δ)
    {η : Fin M.cover.size → TR.StripSections 1 p}
    (hη : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x‖ ≤ c)
    {F : Type*} {G : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → F} {s₀ : I} {a b : ℝ}
    {r₀ : F} (hs₀ : (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1)
    {W : Set (H.Surface × H.Surface)} {β : M.data.Parameter}
    (hid : ∀ f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus),
        (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
          ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
            M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
        (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
          (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
          (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
          SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
        G f = r₀)
    (hW : ∀ r, (u r, M.curve η r) ∈ W)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {c₀ : ℝ}
    {B : Set (ℝ × ℝ)} (hB : B.Finite)
    (hfib : ∀ q ∉ B, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 + c₀ ∈ Ioo a b →
      ∃ S : Finset X, (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧
          M.data.deform β r = q.1 + (q.2 + c₀ : ℝ) * Complex.I) ∧
        SymmetricProductSpace.points (stripForm w q) = S.val.map (M.curve η)) :
    G (shiftForm (-c₀) (arcForm w)) = r₀ := by
  refine hid _ (fun i q hq hψ => ?_) ⟨(fun q => q.2 + c₀) '' B, hB.image _, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := M.curve_eq_of_rep hv hbd hp' hδ hcδ hη i hq
    exact ⟨(h2 hψ).trans_le hδ.le_radius, h1⟩
  obtain ⟨S, hS, hpts⟩ := hfib ((s₀ : ℝ), t - c₀)
    (fun h => ht.2 ⟨_, h, sub_add_cancel t c₀⟩) hs₀ (by simpa using ht.1)
  refine ⟨S, fun r => ?_, fun r _ => hW r, ?_⟩
  · simpa [windowPoint] using hS r
  · rw [← hpts, FloerAnalysis.Orbits.shiftForm_apply, ← sub_eq_add_neg]
    exact congrArg _ (GLUB.apply_stripPointIn w s₀ (t - c₀))

end CurveModel

variable {S : TwoStories Z}
  {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] [FiniteDimensional ℝ P₁] [FiniteDimensional ℝ P₂]
  {V : Set S.Surface} {J : S.structuresSplitOver V} {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁}
  {p₂ : P₂} {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂] {x y z : S.Generator}
  {ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n₁ n₂ n : S.Surface → ℤ}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 1600000 in
/-- **The normalised maps.**  Two regular levels at the stories of a broken curve, in models with
one system and readings below both radii, give for every large half length a map of the class
near the pair both of whose clocks vanish. -/
theorem eventually_exists_normalised_near_pair
    (M₁ : CurveModel S.first V (fun _ : P₁ => J.1) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel S.second V (fun _ : P₂ => J.1) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    (hV : V ∈ 𝓝 S.puncture)
    (hcur₁ : S.first.IsCurve (J.1 : S.StructureFamily) x z ρ₁ Pm₁ Pp₁ E₁ u₁ v₁)
    (hcur₂ : S.second.IsCurve (J.1 : S.StructureFamily) z y ρ₂ Pm₂ Pp₂ E₂ u₂ v₂)
    (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
    (hn₁ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₁ (n₁ a))
    (hn₂ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₂ (n₂ a))
    (hn : ∀ a ∉ S.alphaSet ∪ S.betaSet, n₁ a + n₂ a = n a)
    (hw₁ : IsTautological S.1 Pm₁ Pp₁ u₁ v₁ w₁) (hw₂ : IsTautological S.1 Pm₂ Pp₂ u₂ v₂ w₂)
    (hsys : M₁.system = M₂.system)
    (hread₁ : ∀ i, ∀ q ∈ Pp₁ ∩ M₁.cover.nbhd i,
      M₁.cover.readingChart i = flatChartAt S.1 (u₁ q))
    (hread₂ : ∀ i, ∀ q ∈ Pm₂ ∩ M₂.cover.nbhd i,
      M₂.cover.readingChart i = flatChartAt S.1 (u₂ q))
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ₁ c₁ δ₂ c₂ : ℝ} (hδ₁ : M₁.IsChangeRadius δ₁) (hc₁ : c₁ < δ₁)
    (hc₁' : c₁ < M₂.radius) (hδ₂ : M₂.IsChangeRadius δ₂) (hc₂ : c₂ < δ₂) (hc₂' : c₂ < M₁.radius)
    (ξ₁ : (M₁.cover.system hv₁ (M₁.isFrame hcur₁.boundary hv₁)).sections p)
    (ξ₂ : (M₂.cover.system hv₂ (M₂.isFrame hcur₂.boundary hv₂)).sections p)
    (hξ₁ : ∀ i a,
      ‖CR.rep (combine (M₁.cover.reading hv₁ (M₁.isFrame hcur₁.boundary hv₁)) p ξ₁.1 i) a‖ ≤ c₁)
    (hξ₂ : ∀ i a,
      ‖CR.rep (combine (M₂.cover.reading hv₂ (M₂.isFrame hcur₂.boundary hv₂)) p ξ₂.1 i) a‖ ≤ c₂)
    (hu₁ : M₁.curve ξ₁.1 = u₁) (hu₂ : M₂.curve ξ₂.1 = u₂)
    {K₁ : Fin M₁.cover.size → X₁ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK₁ : M₁.cover.IsFibreStructure (M₁.cover.frameChange M₁.centre) K₁)
    (hKeq₁ : ∀ i, ∀ q ∈ (M₁.cover.chart i).source, q ∈ tsupport (M₁.cover.psi i) → q ∉ E₁ →
      M₁.lead i (Complex.equivRealProdCLM ((M₁.cover.chart i).toFun q))
        (M₁.base, M₁.cover.patch (M₁.cover.frameChange M₁.centre) ξ₁.1 i q) = K₁ i q)
    {K₂ : Fin M₂.cover.size → X₂ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK₂ : M₂.cover.IsFibreStructure (M₂.cover.frameChange M₂.centre) K₂)
    (hKeq₂ : ∀ i, ∀ q ∈ (M₂.cover.chart i).source, q ∈ tsupport (M₂.cover.psi i) → q ∉ E₂ →
      M₂.lead i (Complex.equivRealProdCLM ((M₂.cover.chart i).toFun q))
        (M₂.base, M₂.cover.patch (M₂.cover.frameChange M₂.centre) ξ₂.1 i q) = K₂ i q)
    (h0₁ : M₁.structureEquation hv₁ (M₁.isFrame hcur₁.boundary hv₁)
      (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hcur₁.boundary hv₁) hK₁) hp'
      (ContinuousLinearMap.id ℝ M₁.data.Parameter) J (0, ξ₁) = 0)
    (h0₂ : M₂.structureEquation hv₂ (M₂.isFrame hcur₂.boundary hv₂)
      (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hcur₂.boundary hv₂) hK₂) hp'
      (ContinuousLinearMap.id ℝ M₂.data.Parameter) J (0, ξ₂) = 0)
    {l₁ : (Fin M₁.cover.size → TR.StripSections 1 p) →L[ℝ] F₁}
    {l₂ : (Fin M₂.cover.size → TR.StripSections 1 p) →L[ℝ] F₂}
    (e₁ : (M₁.data.Parameter ×
        (M₁.cover.system hv₁ (M₁.isFrame hcur₁.boundary hv₁)).sections p) ≃L[ℝ]
      (M₁.cover.system hv₁ (SourceCover.isFrame_valueFrame hv₁
        (M₁.isFrame hcur₁.boundary hv₁) hK₁)).values p × F₁)
    (he₁ : ∀ a, e₁ a = (M₁.structureDeriv hv₁ (M₁.isFrame hcur₁.boundary hv₁)
      (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hcur₁.boundary hv₁) hK₁) hp'
      (ContinuousLinearMap.id ℝ M₁.data.Parameter) J (0, ξ₁) a, l₁ a.2.1))
    (e₂ : (M₂.data.Parameter ×
        (M₂.cover.system hv₂ (M₂.isFrame hcur₂.boundary hv₂)).sections p) ≃L[ℝ]
      (M₂.cover.system hv₂ (SourceCover.isFrame_valueFrame hv₂
        (M₂.isFrame hcur₂.boundary hv₂) hK₂)).values p × F₂)
    (he₂ : ∀ a, e₂ a = (M₂.structureDeriv hv₂ (M₂.isFrame hcur₂.boundary hv₂)
      (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hcur₂.boundary hv₂) hK₂) hp'
      (ContinuousLinearMap.id ℝ M₂.data.Parameter) J (0, ξ₂) a, l₂ a.2.1))
    (hl₁ : ∃ R : ℝ, ∀ η : Fin M₁.cover.size → TR.StripSections 1 p,
      (∀ j, η j = 0 ∨ ((M₁.cover.nbhd j ∩ (Pm₁ ∪ Pp₁)).Nonempty ∧
        ∀ a ∈ strip, |a.2| ≤ R → CR.rep (η j) a = 0)) → l₁ η = 0)
    (hl₂ : ∃ R : ℝ, ∀ η : Fin M₂.cover.size → TR.StripSections 1 p,
      (∀ j, η j = 0 ∨ ((M₂.cover.nbhd j ∩ (Pm₂ ∪ Pp₂)).Nonempty ∧
        ∀ a ∈ strip, |a.2| ≤ R → CR.rep (η j) a = 0)) → l₂ η = 0)
    {G₁ : C(ℝ × I, SymmetricProductSpace S.Surface S.genus) → F₁}
    {G₂ : C(ℝ × I, SymmetricProductSpace S.Surface S.genus) → F₂} {s₁ s₂ : I}
    {a₁ b₁ a₂ b₂ : ℝ} {W₁ W₂ : Set (S.Surface × S.Surface)}
    (hs₁ : (s₁ : ℝ) ∈ Ioo (0 : ℝ) 1) (hs₂ : (s₂ : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hW₁ : IsOpen W₁) (hW₁' : ∀ c, (c, c) ∈ W₁) (hW₂ : IsOpen W₂) (hW₂' : ∀ c, (c, c) ∈ W₂)
    (hid₁ : ∀ᶠ β in 𝓝 (0 : M₁.data.Parameter), ∀ (η : Fin M₁.cover.size → TR.StripSections 1 p)
      (f : C(ℝ × I, SymmetricProductSpace S.Surface S.genus)),
      (∀ i, ∀ q ∈ (M₁.cover.chart i).source, M₁.cover.psi i q ≠ 0 →
        ‖M₁.cover.patch (M₁.cover.frameChange M₁.centre) η i q‖ < M₁.radius ∧
          M₁.curve η q = M₁.point i q (M₁.cover.patch (M₁.cover.frameChange M₁.centre) η i q)) →
      (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a₁ b₁ \ N, ∃ S : Finset X₁,
        (∀ r, r ∈ S ↔ r ∉ Pm₁ ∪ Pp₁ ∧ M₁.data.deform β r = windowPoint s₁ t) ∧
        (∀ r ∈ S, (u₁ r, M₁.curve η r) ∈ W₁) ∧
        SymmetricProductSpace.points (f (t, s₁)) = S.val.map (M₁.curve η)) →
      G₁ f = l₁ η - l₁ ξ₁.1)
    (hid₂ : ∀ᶠ β in 𝓝 (0 : M₂.data.Parameter), ∀ (η : Fin M₂.cover.size → TR.StripSections 1 p)
      (f : C(ℝ × I, SymmetricProductSpace S.Surface S.genus)),
      (∀ i, ∀ q ∈ (M₂.cover.chart i).source, M₂.cover.psi i q ≠ 0 →
        ‖M₂.cover.patch (M₂.cover.frameChange M₂.centre) η i q‖ < M₂.radius ∧
          M₂.curve η q = M₂.point i q (M₂.cover.patch (M₂.cover.frameChange M₂.centre) η i q)) →
      (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a₂ b₂ \ N, ∃ S : Finset X₂,
        (∀ r, r ∈ S ↔ r ∉ Pm₂ ∪ Pp₂ ∧ M₂.data.deform β r = windowPoint s₂ t) ∧
        (∀ r ∈ S, (u₂ r, M₂.curve η r) ∈ W₂) ∧
        SymmetricProductSpace.points (f (t, s₂)) = S.val.map (M₂.curve η)) →
      G₂ f = l₂ η - l₂ ξ₂.1)
    {G : Type*} [MetricSpace G] {e : SymmetricProductSpace S.Surface S.genus → G}
    (h : Topology.IsEmbedding e) :
    let _ := h.comapMetricSpace
    ∀ ε > 0, ∀ᶠ a in atTop, ∃ w : tautMaps (S.glued a) (J.1 : S.StructureFamily) x y n (ρ₁ ++ ρ₂),
      IsNearPair w₁ w₂ (-a) a ε w.1 ∧
        G₁ (shiftForm (-a) (arcForm w.1)) = 0 ∧ G₂ (shiftForm a (arcForm w.1)) = 0 := by
  intro _ ε hε
  classical
  have hbd₁ := hcur₁.boundary
  have hbd₂ := hcur₂.boundary
  have hd₁ := hcur₁.punctures.2.2.2
  have hd₂ := hcur₂.punctures.2.2.2
  have hne : ∀ q ∈ Pp₁, u₁ q ≠ S.puncture := fun q hq hu =>
    disjoint_left.1 hd₁ (.inr hq) ((hcur₁.eq_puncture_iff q).1 hu)
  have : Finite Pp₁ := (hv₁.finite.subset subset_union_right).to_subtype
  have hfin : Fintype Pp₁ := Fintype.ofFinite _
  obtain ⟨K, hJet⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin 1 → ℂ) hp hp'
    (CR.realSubspace 1) (CR.realSubspace 1)
  -- the neck
  obtain ⟨ch, ch', a₀, b₀, hch, hch', h₀, hstat, hev⟩ := exists_neckData M₁ M₂ hv₁ hv₂ hd₁ hd₂
    hcur₁.asymptotic.2 hcur₂.asymptotic.1 hne hsys hread₁ hread₂ (M₁.isFrame hbd₁ hv₁)
    (M₂.isFrame hbd₂ hv₂) (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hbd₁ hv₁) hK₁)
    (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hbd₂ hv₂) hK₂)
  obtain ⟨Rl, hlR⟩ := hl₁
  obtain ⟨Rl', hlR'⟩ := hl₂
  obtain ⟨r₀, hr₀, hS, hS', hr, hG, hend, hT, hT', hr', hG', hend'⟩ :=
    ((eventually_gt_atTop (max Rl Rl')).and hev).exists
  have hz₁ := mem_gluedDomain_of_bound (z := ((0 : M₁.data.Parameter), ξ₁.1))
    M₁.isOpen_params.2.2.2 (fun _ => hc₁.trans_le hδ₁.le_radius) hξ₁
  have hz₂ := mem_gluedDomain_of_bound (z := ((0 : M₂.data.Parameter), ξ₂.1))
    M₂.isOpen_params.2.2.2 (fun _ => hc₂.trans_le hδ₂.le_radius) hξ₂
  have hc₁n : (fun m => ξ₁.1 (ch m)) ∈
      Gluing.neckDomain (univ : Set NeckParam) fun _ : Pp₁ => min M₁.radius M₂.radius :=
    fun m => ⟨trivial, c₁, lt_min (hc₁.trans_le hδ₁.le_radius) hc₁',
      M₁.cover.norm_rep_le_of_reading hv₁ (M₁.isFrame hbd₁ hv₁) hp hp' ξ₁ (hξ₁ (ch m))⟩
  have hc₂n : (fun m => ξ₂.1 (ch' m)) ∈
      Gluing.neckDomain (univ : Set NeckParam) fun _ : Pp₁ => min M₁.radius M₂.radius :=
    fun m => ⟨trivial, c₂, lt_min hc₂' (hc₂.trans_le hδ₂.le_radius),
      M₂.cover.norm_rep_le_of_reading hv₂ (M₂.isFrame hbd₂ hv₂) hp hp' ξ₂ (hξ₂ (ch' m))⟩
  obtain ⟨m₀, -, hglue⟩ := exists_glued_models (H₁ := S.first) (H₂ := S.second) (F₁ := F₁)
    (F₂ := F₂) (ξ₁ := ξ₁) (ξ₂ := ξ₂) (l₁ := l₁) (l₂ := l₂) hp hp' hJet J J M₁ M₂ h₀ hstat hS hS' hr
    hG hend hT hT' hr' hG' hend' hz₁ hz₂ hc₁n hc₂n
    ((congrArg (M₁.structureEquation hv₁ _ _ hp' _ J) (add_zero _)).trans h0₁)
    ((congrArg (M₂.structureEquation hv₂ _ _ hp' _ J) (add_zero _)).trans h0₂)
    e₁ he₁ e₂ he₂ hr₀
    (fun η hη => hlR η fun j => (hη j).imp id fun ⟨⟨m, hm⟩, hz⟩ =>
      ⟨hm ▸ ⟨m, hch m, .inr m.2⟩, fun a ha hR => hz a ha (hR.trans (le_max_left _ _))⟩)
    (fun η hη => hlR' η fun j => (hη j).imp id fun ⟨⟨m, hm⟩, hz⟩ =>
      ⟨hm ▸ let ⟨q, hq, _⟩ := hch' m; ⟨q, hq.2, .inl hq.1⟩,
        fun a ha hR => hz a ha (hR.trans (le_max_right _ _))⟩)
  let P : ℝ → _ := fun t => if ht : 2 * r₀ ≤ t then
    Gluing.pregluing (Gluing.neckLeft t) (Gluing.neckRight t)
      ((Gluing.isNeck_neckMul hJet).leftEnd
        ((Gluing.sectionEnd hp' hp hJet hS.1).withParam M₁.data.Parameter) ht)
      ((Gluing.isNeck_neckMul hJet).rightEnd
        ((Gluing.sectionEnd hp' hp hJet hT.1).withParam M₂.data.Parameter) ht)
      (Gluing.piIsometry Pp₁ (hJet.shiftEquiv t) fun m => ξ₁.1 (ch m))
      (Gluing.piIsometry Pp₁ (hJet.shiftEquiv (-t)) fun m => ξ₂.1 (ch' m))
    else 0
  -- a sequence of necks without such maps
  by_contra hno
  rw [not_eventually] at hno
  choose s₀ hs₀ using fun j : ℕ => hglue (1 / (j + 1)) (by positivity)
  choose s hbad hsgt using fun j : ℕ =>
    (hno.and_eventually (eventually_gt_atTop (max (s₀ j) (max (j : ℝ) (2 * r₀))))).exists
  have hsj : ∀ j, s₀ j < s j ∧ (j : ℝ) < s j ∧ 2 * r₀ < s j := fun j =>
    ⟨(le_max_left _ _).trans_lt (hsgt j), lt_of_le_of_lt
      ((le_max_left _ _).trans (le_max_right _ _)) (hsgt j), lt_of_le_of_lt
      ((le_max_right _ _).trans (le_max_right _ _)) (hsgt j)⟩
  have hs : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => (hsj j).2.1.le) tendsto_natCast_atTop_atTop
  choose η hmem hsmall hzero hl0 hl0' _ using fun j => hs₀ j (s j) (hsj j).1 (hsj j).2.2.le
    ((Nat.cast_nonneg j).trans_lt (hsj j).2.1)
  have hP : ∀ t (ht : 2 * r₀ ≤ t), P t = _ := fun t ht => dif_pos ht
  have hPj := fun j => hP (s j) (hsj j).2.2.le
  have ha : Tendsto (fun j => P (s j) + η j) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => by rw [hPj j]; exact hsmall j)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa using ha.sub ((Gluing.tendsto_pregluing hJet hp' _ _ _ _ hP).comp hs)
  -- the glued zeros are curves
  let W : Set (SymmetricProductSpace S.Surface S.genus × SymmetricProductSpace S.Surface S.genus) :=
    {c | dist c.1 c.2 < ε}
  have hWo : IsOpen W := isOpen_lt continuous_dist continuous_const
  have hres := eventually_exists_gluedZero_curve (n := n) (W := W)
    (N := M₁.levelEquation hv₁ _ _ hp' J ξ₁) (N' := M₂.levelEquation hv₂ _ _ hp' J ξ₂)
    (l := M₁.levelFunctional hv₁ _ l₁) (l' := M₂.levelFunctional hv₂ _ l₂)
    M₁ M₂ hv₁ hv₂ hbd₁ hbd₂ ch ch' hV
    (isEmbeddedReference_of_isCurve M₁.data hcur₁ hV J.2 rfl)
    (isEmbeddedReference_of_isCurve M₂.data hcur₂ hV J.2 rfl)
    (isSimpleCurve_of_isCurve hcur₁) (isSimpleCurve_of_isCurve hcur₂) hn₁ hn₂ hn hw₁ hw₂ hsys
    hread₁ hread₂ hch hch' hp hp' hδ₁ hc₁ hδ₂ hc₂ ξ₁ ξ₂ hξ₁ hξ₂ hu₁ hu₂ hK₁ hKeq₁ hK₂ hKeq₂
    hJet hS hT hS' hT'
    (fun a => (M₁.coe_structureEquation J _).trans (congrArg _ (by simp [sectionIncl_apply])))
    (fun a => (M₂.coe_structureEquation J _).trans (congrArg _ (by simp [sectionIncl_apply])))
    hP hs (fun j => (hsj j).2.2.le) hmem hη (fun j => (hPj j).symm ▸ hzero j) hWo
    (fun c => by simpa [W] using hε)
  -- late levels are small
  obtain ⟨d₁, hd₁', hd₁δ⟩ := exists_between (max_lt hc₁ hδ₁.pos)
  obtain ⟨d₂, hd₂', hd₂δ⟩ := exists_between (max_lt hc₂ hδ₂.pos)
  have hnear₁ := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := ξ₁.1) (K := univ)
    (P := fun η r => (u₁ r, M₁.curve η r) ∈ W₁) fun r _ =>
      ((hcur₁.continuous.1.continuousAt.comp continuousAt_snd).prodMk
        (M₁.continuousAt_curve hv₁ hbd₁ hp hp' hδ₁ hc₁ hξ₁ r)).eventually_mem
          (hW₁.mem_nhds (by simpa [hu₁] using hW₁' (u₁ r)))
  have hnear₂ := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := ξ₂.1) (K := univ)
    (P := fun η r => (u₂ r, M₂.curve η r) ∈ W₂) fun r _ =>
      ((hcur₂.continuous.1.continuousAt.comp continuousAt_snd).prodMk
        (M₂.continuousAt_curve hv₂ hbd₂ hp hp' hδ₂ hc₂ hξ₂ r)).eventually_mem
          (hW₂.mem_nhds (by simpa [hu₂] using hW₂' (u₂ r)))
  have hβ₁ : Tendsto (fun j => (P (s j) + η j).1.1) atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_fst).tendsto' 0 0 rfl).comp ha
  have hβ₂ : Tendsto (fun j => (P (s j) + η j).2.1) atTop (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto' 0 0 rfl).comp ha
  have hη₁ : Tendsto (fun j => (ξ₁ + (P (s j) + η j).1.2).1) atTop (𝓝 ξ₁.1) :=
    ((continuous_subtype_val.comp (continuous_const.add
      (continuous_snd.comp continuous_fst))).tendsto' 0 _ (by simp)).comp ha
  have hη₂ : Tendsto (fun j => (ξ₂ + (P (s j) + η j).2.2).1) atTop (𝓝 ξ₂.1) :=
    ((continuous_subtype_val.comp (continuous_const.add
      (continuous_snd.comp continuous_snd))).tendsto' 0 _ (by simp)).comp ha
  have hev₁ := (hβ₁.eventually hid₁).and ((hη₁.eventually (M₁.eventually_rep_le hv₁ hbd₁ hp hp'
    (le_max_right c₁ 0) hd₁' fun i a => (hξ₁ i a).trans (le_max_left _ _))).and
      ((hη₁.eventually hnear₁).and (hs.eventually (eventually_gt_atTop b₁))))
  have hev₂ := (hβ₂.eventually hid₂).and ((hη₂.eventually (M₂.eventually_rep_le hv₂ hbd₂ hp hp'
    (le_max_right c₂ 0) hd₂' fun i a => (hξ₂ i a).trans (le_max_left _ _))).and
      ((hη₂.eventually hnear₂).and (hs.eventually (eventually_gt_atTop (-a₂)))))
  obtain ⟨j, ⟨hb₁, hle₁, hclose₁, hsb⟩, ⟨hb₂, hle₂, hclose₂, hsa⟩, w, hw, ⟨B, hB, hfib⟩, hdist⟩ :=
    (hev₁.and (hev₂.and hres)).exists
  have hl₁j : l₁ (ξ₁ + (P (s j) + η j).1.2).1 - l₁ ξ₁.1 = 0 := by
    have h := hl0 j
    rw [CurveModel.levelFunctional_apply, ← hPj j] at h
    rw [Submodule.coe_add, map_add, add_sub_cancel_left]
    exact h
  have hl₂j : l₂ (ξ₂ + (P (s j) + η j).2.2).1 - l₂ ξ₂.1 = 0 := by
    have h := hl0' j
    rw [CurveModel.levelFunctional_apply, ← hPj j] at h
    rw [Submodule.coe_add, map_add, add_sub_cancel_left]
    exact h
  have hfib₂ : ∀ q ∉ B, q.1 ∈ Ioo (0 : ℝ) 1 → q.2 + -s j ∈ Ioo a₂ b₂ →
      ∃ S : Finset X₂, (∀ r, r ∈ S ↔ r ∉ Pm₂ ∪ Pp₂ ∧
          M₂.data.deform (P (s j) + η j).2.1 r = q.1 + (q.2 + -s j : ℝ) * Complex.I) ∧
        SymmetricProductSpace.points (stripForm w q) =
          S.val.map (M₂.curve (ξ₂ + (P (s j) + η j).2.2).1) := fun q hq hq₁ hq₂ => by
    rw [← sub_eq_add_neg]
    exact (hfib q hq hq₁).2 (by linarith [hq₂.1])
  have hclock₁ := M₁.clock_shift_eq (c₀ := s j) (w := w) hv₁ hbd₁ hp' hδ₁ hd₁δ hle₁ hs₁ (hb₁ _)
    (fun r => hclose₁ r (mem_univ r)) hB fun q hq hq₁ hq₂ =>
      (hfib q hq hq₁).1 (by linarith [hq₂.2])
  have hclock₂ := M₂.clock_shift_eq (c₀ := -s j) (w := w) hv₂ hbd₂ hp' hδ₂ hd₂δ hle₂ hs₂ (hb₂ _)
    (fun r => hclose₂ r (mem_univ r)) hB hfib₂
  rw [neg_neg] at hclock₂
  exact hbad j ⟨⟨w, hw⟩, FloerAnalysis.Orbits.isNearPair_of_stripForm fun r hr' t =>
    ⟨fun ht => ((hdist r hr' t).1 (ht.trans zero_le_one)).le,
      fun ht => ((hdist r hr' t).2 (neg_one_lt_zero.le.trans ht)).le⟩,
    hclock₁.trans hl₁j, hclock₂.trans hl₂j⟩

end BorderedFloer.Isotopy
