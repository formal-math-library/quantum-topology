/-
Late twisted maps near a broken curve from the weighted parts of their sections.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenRecover
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenMatched

/-!
# Late twisted maps from weighted parts

The tuples of a late twisted map near a broken curve are those of the sections of the two levels up
to the middle of the neck and beyond it.  So late maps whose sections have equal weighted parts are
equal: gluing is injective on maps.

## Main results

* `BorderedFloer.Isotopy.CurveModel.eventually_stripForm_eq`: one level.
* `BorderedFloer.Isotopy.eventually_eq_of_mul_eq`: **late maps from weighted parts**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace CurveModel

variable {H : TwistedDiagram Z} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set H.Surface}
  {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι κ) {γ : Type*} (ch : γ ↪ Fin M.cover.size)
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hc : IsSimpleCurve H J x y ρs Pm Pp E u v} {δ : ℝ} {b b' : ℕ → M.data.Parameter}
  {c : ℕ → ℝ} {G G' : ℕ → Set X} {I : ℕ → Set ℝ}
  {w w' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {ξ : (M.cover.system hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)).sections p}
  {η η' : ℕ → (M.cover.system hc.isStripMap (M.isFrame hc.boundary hc.isStripMap)).sections p}

/-- **One level.**  Sections with one parameter, equal outside the charts `ch` and in them at the
times in `T n`, have late maps that agree over the heights in `T n`. -/
theorem eventually_stripForm_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsec : M.IsPartSections hc δ b c G I w ξ η) (hsec' : M.IsPartSections hc δ b' c G' I w' ξ η')
    (hb : Tendsto b atTop (𝓝 0))
    (hch : ∀ m, (M.cover.nbhd (ch m) ∩ (Pm ∪ Pp)).Nonempty)
    {T : ℕ → Set ℝ} (hT : ∀ n, IsOpen (T n)) (hTI : ∀ᶠ n in atTop, T n ⊆ I n)
    (hT0 : ∀ R : ℝ, ∀ᶠ n in atTop, Icc (-R) R ⊆ T n) :
    ∀ᶠ n in atTop, b n = b' n → (∀ i ∉ range ch, (η n).1 i = (η' n).1 i) →
      (∀ m, ∀ a ∈ strip, a.2 ∈ T n → CR.rep ((η n).1 (ch m)) a = CR.rep ((η' n).1 (ch m)) a) →
      ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ T n,
        stripForm (w n) (σ, t + c n) = stripForm (w' n) (σ, t + c n) := by
  have hv := hc.isStripMap
  obtain ⟨C, hC⟩ := M.data.exists_deform_bound hv
  filter_upwards [hsec.small, hsec'.small, hsec.tuples, hsec'.tuples, hb.eventually hC, hTI,
    hT0 C] with n hsm hsm' ⟨B, hB, htup⟩ ⟨B', hB', htup'⟩ hCn hTIn hTC heq hout hin σ hσ t ht
  have hcurve : ∀ r ∉ Pm ∪ Pp, (M.data.deform (b n) r).im ∈ T n →
      M.curve (η n).1 r = M.curve (η' n).1 r := fun r hr hrT => by
    obtain ⟨i, hi, hψ⟩ := M.exists_psi_ne_zero hr
    have hrep : CR.rep ((η n).1 i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun r)) =
        CR.rep ((η' n).1 i) (Complex.equivRealProdCLM ((M.cover.chart i).toFun r)) := by
      by_cases hir : i ∈ range ch
      · obtain ⟨m, rfl⟩ := hir
        obtain ⟨q, hq, hqP⟩ := hch m
        have hcv : (M.cover.chart (ch m)).toFun r = v r :=
          M.cover.coord_eq (ch m) ⟨q, hq, hv.subset_boundary hqP⟩ hi
        refine hin m _ ⟨?_, mem_univ _⟩ ?_
        · exact (congrArg (fun z : ℂ => z.re ∈ Icc (0 : ℝ) 1) hcv).mpr (hv.strip r hr)
        · refine (congrArg (fun z : ℂ => z.im ∈ T n) hcv).mpr ?_
          rcases hCn r hr with e | ⟨-, e⟩
          · exact (congrArg (fun z : ℂ => z.im ∈ T n) e).mp hrT
          · exact hTC (abs_le.1 e)
      · exact congrArg (CR.rep · _) (hout i hir)
    have hpatch := (M.cover.rep_section hv (M.isFrame hc.boundary hv) hp hp' (η n) i hi).symm.trans
      (hrep.trans (M.cover.rep_section hv (M.isFrame hc.boundary hv) hp hp' (η' n) i hi))
    exact (hsm i r hi).2.1.trans
      ((congrArg (M.point i r) (smul_right_injective _ hψ hpatch)).trans (hsm' i r hi).2.1.symm)
  let g : ℝ × ℝ → ℝ × ℝ := fun a => (a.1, a.2 + c n)
  have key : ∀ a ∉ g '' (B ∪ B'), a.1 ∈ Ioo (0 : ℝ) 1 → a.2 ∈ (fun τ => τ - c n) ⁻¹' T n →
      stripForm (w n) a = stripForm (w' n) (a.1, a.2 + 0) := fun a haB ha hat => by
    have ha0 : g (a.1, a.2 - c n) = a := by simp [g]
    obtain ⟨S, hS, hval⟩ := htup (a.1, a.2 - c n)
      (fun h => haB ⟨_, .inl h, ha0⟩) ha (hTIn hat)
    obtain ⟨S', hS', hval'⟩ := htup' (a.1, a.2 - c n)
      (fun h => haB ⟨_, .inr h, ha0⟩) ha (hTIn hat)
    obtain rfl : S = S' := Finset.ext fun r => (hS r).trans (Iff.trans
      (Eq.to_iff (congrArg (fun β => r ∉ Pm ∪ Pp ∧ M.data.deform β r =
        (a.1 : ℂ) + ((a.2 - c n : ℝ) : ℂ) * Complex.I) heq)) (hS' r).symm)
    simp only [sub_add_cancel, Prod.mk.eta] at hval hval'
    refine Eq.trans ?_ (congrArg (fun t => stripForm (w' n) (a.1, t)) (add_zero a.2).symm)
    refine Sym.coe_injective (hval.trans (Eq.trans ?_ hval'.symm))
    refine Multiset.map_congr rfl fun r hr => ?_
    obtain ⟨hrP, hd⟩ := (hS r).1 hr
    exact hcurve r hrP ((congrArg (fun z : ℂ => z.im ∈ T n) hd).mpr (by simpa using hat))
  simpa only [add_zero] using eq_stripForm_of_eq_off_finite
    ((hT n).preimage (continuous_id.sub continuous_const)) ((hB.union hB').image g) key hσ
    (t := t + c n) (by simpa using ht)

end CurveModel

section Pair

variable {S : TwoStories Z} {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {V : Set S.Surface} {Jp₁ : P₁ → EndomorphismPath 𝓘(ℝ, ℂ) S.Surface}
  {Jp₂ : P₂ → EndomorphismPath 𝓘(ℝ, ℂ) S.Surface} {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂]
  {J : S.StructureFamily} {x z y : S.Generator}
  {ρs₁ ρs₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Gluing in
set_option maxSynthPendingDepth 3 in
/-- **Late maps from weighted parts.**  Late maps whose sections over one neck have, on both
levels, equal weighted parts are equal. -/
theorem eventually_eq_of_mul_eq {γ : Type*} [Fintype γ]
    (M₁ : CurveModel S.first V Jp₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
    (M₂ : CurveModel S.second V Jp₂ U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
    {h₁ : IsSimpleCurve S.first J x z ρs₁ Pm₁ Pp₁ E₁ u₁ v₁}
    {h₂ : IsSimpleCurve S.second J z y ρs₂ Pm₂ Pp₂ E₂ u₂ v₂}
    {δ₁ δ₂ : ℝ} {b₁ b₁' : ℕ → M₁.data.Parameter} {b₂ b₂' : ℕ → M₂.data.Parameter}
    {c₁ c₂ s : ℕ → ℝ} {G₁ G₁' : ℕ → Set X₁} {G₂ G₂' : ℕ → Set X₂}
    {w w' : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
    {ξ₁ : (M₁.cover.system h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p}
    {η₁ η₁' :
      ℕ → (M₁.cover.system h₁.isStripMap (M₁.isFrame h₁.boundary h₁.isStripMap)).sections p}
    {ξ₂ : (M₂.cover.system h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p}
    {η₂ η₂' :
      ℕ → (M₂.cover.system h₂.isStripMap (M₂.isFrame h₂.boundary h₂.isStripMap)).sections p}
    (hsec₁ : M₁.IsPartSections h₁ δ₁ b₁ c₁ G₁ (fun n => Iio (5 / 4 * s n)) w ξ₁ η₁)
    (hsec₁' : M₁.IsPartSections h₁ δ₁ b₁' c₁ G₁' (fun n => Iio (5 / 4 * s n)) w' ξ₁ η₁')
    (hsec₂ : M₂.IsPartSections h₂ δ₂ b₂ c₂ G₂ (fun n => Ioi (-(5 / 4 * s n))) w ξ₂ η₂)
    (hsec₂' : M₂.IsPartSections h₂ δ₂ b₂' c₂ G₂' (fun n => Ioi (-(5 / 4 * s n))) w' ξ₂ η₂')
    (hb₁ : Tendsto b₁ atTop (𝓝 0)) (hb₂ : Tendsto b₂ atTop (𝓝 0))
    (hs : Tendsto s atTop atTop) (hgap : ∀ n, c₂ n - c₁ n = 2 * s n)
    (ch : γ ↪ Fin M₁.cover.size) (ch' : γ ↪ Fin M₂.cover.size)
    (hch : ∀ m, (M₁.cover.nbhd (ch m) ∩ (Pm₁ ∪ Pp₁)).Nonempty)
    (hch' : ∀ m, (M₂.cover.nbhd (ch' m) ∩ (Pm₂ ∪ Pp₂)).Nonempty)
    (hp : 2 < p) (hp' : p ≠ ⊤) {K : ℝ}
    (hW : GLUA.IsJetSpace (TR.StripSections 1 p) GLUA.isTimeInvariant_strip K) {r₀ : ℝ}
    (hS : IsIsolatedCharts (M₁.cover.system h₁.isStripMap
      (M₁.isFrame h₁.boundary h₁.isStripMap)).glue ch (Ici r₀))
    (hT : IsIsolatedCharts (M₂.cover.system h₂.isStripMap
      (M₂.isFrame h₂.boundary h₂.isStripMap)).glue ch' (Iic (-r₀))) :
    ∀ᶠ n in atTop, ∀ hR : 2 * r₀ ≤ s n,
      ((isNeck_neckMul hW).leftEnd
          ((sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) hR).mul (neckWeight (s n))
        (b₁ n, η₁ n - ξ₁) =
      ((isNeck_neckMul hW).leftEnd
          ((sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) hR).mul (neckWeight (s n))
        (b₁' n, η₁' n - ξ₁) →
      ((isNeck_neckMul hW).rightEnd
          ((sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) hR).mul (1 - neckWeight (s n))
        (b₂ n, η₂ n - ξ₂) =
      ((isNeck_neckMul hW).rightEnd
          ((sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) hR).mul (1 - neckWeight (s n))
        (b₂' n, η₂' n - ξ₂) →
      w n = w' n := by
  filter_upwards [M₁.eventually_stripForm_eq ch hp hp' hsec₁ hsec₁' hb₁ hch
      (T := fun n => Iio (s n + 1)) (fun n => isOpen_Iio)
      ((hs.eventually (eventually_ge_atTop 4)).mono fun n hn =>
        Iio_subset_Iio (by linarith))
      (fun R => (hs.eventually (eventually_ge_atTop R)).mono fun n hn a ha => mem_Iio.2
        (by linarith [ha.2])),
    M₂.eventually_stripForm_eq ch' hp hp' hsec₂ hsec₂' hb₂ hch'
      (T := fun n => Ioi (-(s n + 1))) (fun n => isOpen_Ioi)
      ((hs.eventually (eventually_ge_atTop 4)).mono fun n hn =>
        Ioi_subset_Ioi (by linarith))
      (fun R => (hs.eventually (eventually_ge_atTop R)).mono fun n hn a ha => mem_Ioi.2
        (by linarith [ha.1])),
    hs.eventually (eventually_gt_atTop 8)] with n hlo hhi hn hR he₁ he₂
  have hpos : 0 < s n := by linarith
  obtain ⟨hb₁e, hout₁, hin₁⟩ :=
    eq_of_mul_leftEnd_eq hp hp' hW hS hR hpos ξ₁ (η₁ n) (η₁' n) he₁
  obtain ⟨hb₂e, hout₂, hin₂⟩ :=
    eq_of_mul_rightEnd_eq hp hp' hW hT hR hpos ξ₂ (η₂ n) (η₂' n) he₂
  have hl := hlo hb₁e hout₁ fun m a ha hat => hin₁ m a ha (by linarith [mem_Iio.1 hat])
  have hh := hhi hb₂e hout₂ fun m a ha hat => hin₂ m a ha (by linarith [mem_Ioi.1 hat])
  refine ContinuousMap.ext (congrFun (StripPath.denseRange_stripPoint.equalizer
    (w n).continuous (w' n).continuous (funext fun a => ?_)))
  obtain ⟨t, σ⟩ := a
  show w n (StripPath.stripPoint (t, σ)) = w' n (StripPath.stripPoint (t, σ))
  rw [show w n (StripPath.stripPoint (t, σ)) = stripForm (w n) ((σ : ℝ), t) from
      GLUB.apply_stripPointIn _ σ t,
    show w' n (StripPath.stripPoint (t, σ)) = stripForm (w' n) ((σ : ℝ), t) from
      GLUB.apply_stripPointIn _ σ t]
  rcases le_total t (c₁ n + s n) with h | h
  · simpa using hl σ σ.2 (t - c₁ n) (mem_Iio.2 (by linarith))
  · simpa using hh σ σ.2 (t - c₂ n) (mem_Ioi.2 (by linarith [hgap n]))

end Pair

end BorderedFloer.Isotopy
