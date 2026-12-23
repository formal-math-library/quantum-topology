/-
Glued zeros of two stories give twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedPerturbation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenCurve
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.GluedLevelCurve

/-!
# Glued zeros are twisted curves

As for curves, the maps of the two levels of a glued zero agree over the neck.  With the facts of
each level this makes the maps of late glued zeros of two stories glue to embedded curves for the
glued twist, of the sum of the domains, near the broken curve.

## Main results

* `BorderedFloer.Isotopy.eventually_exists_gluedZero_curve`: **glued zeros are curves**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear EuclideanHalfSpace DiscBranchedCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {S : TwoStories Z} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {V : Set S.Surface} {J : EndomorphismPath 𝓘(ℝ, ℂ) S.Surface}
  {P₁ P₂ : Type} [NormedAddCommGroup P₁] [NormedSpace ℝ P₁] [NormedAddCommGroup P₂]
  [NormedSpace ℝ P₂] {U₁ : Set P₁} {U₂ : Set P₂} {p₁ : P₁} {p₂ : P₂}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂} {ι₁ κ₁ ι₂ κ₂ : Type} [Fintype ι₁] [Fintype κ₁]
  [Fintype ι₂] [Fintype κ₂] {z : S.Generator}
  (M₁ : CurveModel S.first V (fun _ : P₁ => J) U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁)
  (M₂ : CurveModel S.second V (fun _ : P₂ => J) U₂ p₂ u₂ v₂ Pm₂ Pp₂ E₂ ι₂ κ₂)
  (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
  (hbd₁ : ∀ q ∈ (𝓡∂ 2).boundary X₁ \ (Pm₁ ∪ Pp₁ ∪ E₁),
    ((v₁ q).re = 1 ∧ u₁ q ∈ S.alphaSet) ∨ ((v₁ q).re = 0 ∧ u₁ q ∈ S.betaSet))
  (hbd₂ : ∀ q ∈ (𝓡∂ 2).boundary X₂ \ (Pm₂ ∪ Pp₂ ∪ E₂),
    ((v₂ q).re = 1 ∧ u₂ q ∈ S.alphaSet) ∨ ((v₂ q).re = 0 ∧ u₂ q ∈ S.betaSet))
  (ch : Pp₁ ↪ Fin M₁.cover.size) (ch' : Pp₁ ↪ Fin M₂.cover.size)

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **Glued zeros are curves.**  Glued zeros of two models at curves that meet at a generator,
with increments tending to zero and necks tending to infinity, give late embedded curves of the
sum of the domains with the concatenated chords, whose tautological maps have the values of the
two levels and are near the translates of those of the two curves. -/
theorem eventually_exists_gluedZero_curve [FiniteDimensional ℝ P₁] [FiniteDimensional ℝ P₂]
    [Fintype Pp₁] {x y : S.Generator} {ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {n₁ n₂ n : S.Surface → ℤ}
    {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
    (hV : V ∈ 𝓝 S.puncture)
    (hR₁ : IsEmbeddedReference S.first M₁.data x z ρ₁ Pm₁ Pp₁ E₁ u₁)
    (hR₂ : IsEmbeddedReference S.second M₂.data z y ρ₂ Pm₂ Pp₂ E₂ u₂)
    (hcur₁ : IsSimpleCurve S.first (J : S.StructureFamily) x z ρ₁ Pm₁ Pp₁ E₁ u₁ v₁)
    (hcur₂ : IsSimpleCurve S.second (J : S.StructureFamily) z y ρ₂ Pm₂ Pp₂ E₂ u₂ v₂)
    (hn₁ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₁ (n₁ a))
    (hn₂ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₂ (n₂ a))
    (hn : ∀ a ∉ S.alphaSet ∪ S.betaSet, n₁ a + n₂ a = n a)
    (hw₁ : IsTautological S.1 Pm₁ Pp₁ u₁ v₁ w₁) (hw₂ : IsTautological S.1 Pm₂ Pp₂ u₂ v₂ w₂)
    (hsys : M₁.system = M₂.system)
    (hread₁ : ∀ i, ∀ q ∈ Pp₁ ∩ M₁.cover.nbhd i,
      M₁.cover.readingChart i = flatChartAt S.1 (u₁ q))
    (hread₂ : ∀ i, ∀ q ∈ Pm₂ ∩ M₂.cover.nbhd i,
      M₂.cover.readingChart i = flatChartAt S.1 (u₂ q))
    (hch : ∀ m, (m : X₁) ∈ M₁.cover.nbhd (ch m))
    (hch' : ∀ m, ∃ q ∈ Pm₂ ∩ M₂.cover.nbhd (ch' m), u₂ q = u₁ m)
    (hp : 2 < p) (hp' : p ≠ ⊤) {δ₁ c₁ δ₂ c₂ : ℝ} (hδ₁ : M₁.IsChangeRadius δ₁) (hc₁ : c₁ < δ₁)
    (hδ₂ : M₂.IsChangeRadius δ₂) (hc₂ : c₂ < δ₂)
    (ξ₁ : (M₁.cover.system hv₁ (M₁.isFrame hbd₁ hv₁)).sections p)
    (ξ₂ : (M₂.cover.system hv₂ (M₂.isFrame hbd₂ hv₂)).sections p)
    (hξ₁ : ∀ i a, ‖CR.rep (combine (M₁.cover.reading hv₁ (M₁.isFrame hbd₁ hv₁)) p ξ₁.1 i) a‖ ≤ c₁)
    (hξ₂ : ∀ i a, ‖CR.rep (combine (M₂.cover.reading hv₂ (M₂.isFrame hbd₂ hv₂)) p ξ₂.1 i) a‖ ≤ c₂)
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
    {K : ℝ} (hW : GLUA.IsJetSpace (TR.StripSections 1 p) GLUA.isTimeInvariant_strip K) {r₀ : ℝ}
    (hS : Gluing.IsIsolatedCharts (M₁.cover.system hv₁ (M₁.isFrame hbd₁ hv₁)).glue ch (Ici r₀))
    (hT : Gluing.IsIsolatedCharts (M₂.cover.system hv₂ (M₂.isFrame hbd₂ hv₂)).glue ch'
      (Iic (-r₀)))
    {S' : GluingSystem (Fin M₁.cover.size) 1} {T' : GluingSystem (Fin M₂.cover.size) 1}
    (hS' : Gluing.IsIsolatedCharts S'.glue ch (Ici r₀))
    (hT' : Gluing.IsIsolatedCharts T'.glue ch' (Iic (-r₀)))
    {N : M₁.data.Parameter × (M₁.cover.system hv₁ (M₁.isFrame hbd₁ hv₁)).sections p →
      S'.values p}
    (hN : ∀ a, (N a : Fin M₁.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      gluedMap (M₁.cover.reading hv₁ (M₁.isFrame hbd₁ hv₁))
        (M₁.cover.gluing hv₁ (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hbd₁ hv₁) hK₁))
        (M₁.pathLead J) (M₁.pathZero J) ((0, ξ₁.1) + (a.1, a.2.1)))
    {N' : M₂.data.Parameter × (M₂.cover.system hv₂ (M₂.isFrame hbd₂ hv₂)).sections p →
      T'.values p}
    (hN' : ∀ a, (N' a : Fin M₂.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      gluedMap (M₂.cover.reading hv₂ (M₂.isFrame hbd₂ hv₂))
        (M₂.cover.gluing hv₂ (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hbd₂ hv₂) hK₂))
        (M₂.pathLead J) (M₂.pathZero J) ((0, ξ₂.1) + (a.1, a.2.1)))
    {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F']
    {l : M₁.data.Parameter × (M₁.cover.system hv₁ (M₁.isFrame hbd₁ hv₁)).sections p →L[ℝ] F}
    {l' : M₂.data.Parameter ×
      (M₂.cover.system hv₂ (M₂.isFrame hbd₂ hv₂)).sections p →L[ℝ] F'}
    {P : ℝ → (M₁.data.Parameter × (M₁.cover.system hv₁ (M₁.isFrame hbd₁ hv₁)).sections p) ×
      (M₂.data.Parameter × (M₂.cover.system hv₂ (M₂.isFrame hbd₂ hv₂)).sections p)}
    (hP : ∀ t (ht : 2 * r₀ ≤ t), P t = Gluing.pregluing (Gluing.neckLeft t) (Gluing.neckRight t)
      ((Gluing.isNeck_neckMul hW).leftEnd
        ((Gluing.sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) ht)
      ((Gluing.isNeck_neckMul hW).rightEnd
        ((Gluing.sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) ht)
      (Gluing.piIsometry Pp₁ (hW.shiftEquiv t) fun m => ξ₁.1 (ch m))
      (Gluing.piIsometry Pp₁ (hW.shiftEquiv (-t)) fun m => ξ₂.1 (ch' m)))
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hs₀ : ∀ j, 2 * r₀ ≤ s j)
    {η : ℕ → (M₁.data.Parameter × (M₁.cover.system hv₁ (M₁.isFrame hbd₁ hv₁)).sections p) ×
      (M₂.data.Parameter × (M₂.cover.system hv₂ (M₂.isFrame hbd₂ hv₂)).sections p)}
    (hmem : ∀ j, η j ∈ Gluing.gluedSpace (Gluing.neckWeight (s j)) (Gluing.neckLeft (s j))
      (Gluing.neckRight (s j))
      ((Gluing.isNeck_neckMul hW).leftEnd
        ((Gluing.sectionEnd hp' hp hW hS.1).withParam M₁.data.Parameter) (hs₀ j))
      ((Gluing.isNeck_neckMul hW).rightEnd
        ((Gluing.sectionEnd hp' hp hW hT.1).withParam M₂.data.Parameter) (hs₀ j)))
    (hη : Tendsto η atTop (𝓝 0))
    (hzero : ∀ j, Gluing.IsGluedZero (Gluing.neckWeight (s j))
      (Gluing.isNeck_neckValueMul.leftEnd (Gluing.valueEnd hp' hS'.1) (hs₀ j))
      (Gluing.isNeck_neckValueMul.rightEnd (Gluing.valueEnd hp' hT'.1) (hs₀ j))
      N N' l l' (P (s j)) (η j))
    {W : Set (SymmetricProductSpace S.Surface S.genus × SymmetricProductSpace S.Surface S.genus)}
    (hWo : IsOpen W) (hdiag : ∀ c, (c, c) ∈ W) :
    ∀ᶠ j in atTop,
      let a := P (s j) + η j
      let b₁ := a.1.1
      let b₂ := a.2.1
      ∃ w ∈ tautMaps (S.glued (s j)) J x y n (ρ₁ ++ ρ₂),
        (∃ B : Set (ℝ × ℝ), B.Finite ∧ ∀ c ∉ B, c.1 ∈ Ioo (0 : ℝ) 1 →
          (c.2 < 1 → ∃ S : Finset X₁, (∀ r, r ∈ S ↔ r ∉ Pm₁ ∪ Pp₁ ∧
              M₁.data.deform b₁ r = c.1 + (c.2 + s j : ℝ) * Complex.I) ∧
            SymmetricProductSpace.points (stripForm w c) =
              S.val.map (M₁.curve (ξ₁ + a.1.2).1)) ∧
          (-1 < c.2 → ∃ S : Finset X₂, (∀ r, r ∈ S ↔ r ∉ Pm₂ ∪ Pp₂ ∧
              M₂.data.deform b₂ r = c.1 + (c.2 - s j : ℝ) * Complex.I) ∧
            SymmetricProductSpace.points (stripForm w c) =
              S.val.map (M₂.curve (ξ₂ + a.2.2).1))) ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
          (t ≤ 1 → (stripForm w (σ, t), stripForm w₁ (σ, t + s j)) ∈ W) ∧
          (-1 ≤ t → (stripForm w (σ, t), stripForm w₂ (σ, t - s j)) ∈ W) := by
  -- the levels tend to the references
  have hPlim : Tendsto P atTop (𝓝 0) := Gluing.tendsto_pregluing hW hp' _ _ _ _ hP
  let a := fun j => P (s j) + η j
  have ha : Tendsto a atTop (𝓝 0) := by simpa using (hPlim.comp hs).add hη
  let z₁ := fun j => (((p₁, (a j).1.1), (ξ₁ + (a j).1.2).1) :
    (P₁ × M₁.data.Parameter) × (Fin M₁.cover.size → TR.StripSections 1 p))
  let z₂ := fun j => (((p₂, (a j).2.1), (ξ₂ + (a j).2.2).1) :
    (P₂ × M₂.data.Parameter) × (Fin M₂.cover.size → TR.StripSections 1 p))
  have hz₁ : Tendsto z₁ atTop (𝓝 (M₁.base, ξ₁.1)) :=
    (((continuous_const.prodMk (continuous_fst.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_const.add
        (continuous_snd.comp continuous_fst)))).tendsto' 0 _ (by simp [CurveModel.base])).comp ha
  have hz₂ : Tendsto z₂ atTop (𝓝 (M₂.base, ξ₂.1)) :=
    (((continuous_const.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp (continuous_const.add
        (continuous_snd.comp continuous_snd)))).tendsto' 0 _ (by simp [CurveModel.base])).comp ha
  -- late levels solve the equations below the neck
  have hd₁ := left_lt_add_div_two.2 (max_lt hc₁ hδ₁.pos)
  have hd₂ := left_lt_add_div_two.2 (max_lt hc₂ hδ₂.pos)
  have hd₁δ := add_div_two_lt_right.2 (max_lt hc₁ hδ₁.pos)
  have hd₂δ := add_div_two_lt_right.2 (max_lt hc₂ hδ₂.pos)
  have hne₁ : ∀ m, (M₁.cover.nbhd (ch m) ∩ Pp₁).Nonempty := fun m => ⟨m, hch m, m.2⟩
  have hne₂ : ∀ m, (M₂.cover.nbhd (ch' m) ∩ Pm₂).Nonempty := fun m =>
    let ⟨q, hq, _⟩ := hch' m; ⟨q, hq.2, hq.1⟩
  obtain ⟨R, ⟨hI₁, hfar₁⟩, hI₂, hfar₂⟩ := (((M₁.cover.eventually_isIsolatedCharts_top hv₁
    (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hbd₁ hv₁) hK₁) M₁.cover.isWeight_psi
    M₁.cover.isWeight_psi ch hne₁).and
      (M₁.cover.eventually_weight_eq_zero_top hv₁ M₁.cover.isWeight_psi ch hne₁)).and
    ((M₂.cover.eventually_isIsolatedCharts_bot hv₂
      (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hbd₂ hv₂) hK₂) M₂.cover.isWeight_psi
      M₂.cover.isWeight_psi ch' hne₂).and
        (M₂.cover.eventually_weight_eq_zero_bot hv₂ M₂.cover.isWeight_psi ch' hne₂))).exists
  have hkey : ∀ᶠ j in atTop, 0 < s j := hs.eventually (eventually_gt_atTop 0)
  -- the glued equations are those of the family
  have e₁ : ∀ j, (N ((P (s j)).1 + (η j).1) :
      Fin M₁.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      gluedMap (M₁.cover.reading hv₁ (M₁.isFrame hbd₁ hv₁))
        (M₁.cover.gluing hv₁ (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hbd₁ hv₁) hK₁))
        M₁.lead M₁.zero (z₁ j) := fun j =>
    (hN _).trans <| (congrArg _ ((Prod.ext (zero_add _) rfl :
      (0, ξ₁.1) + ((a j).1.1, (a j).1.2.1) =
        ((a j).1.1, (ξ₁ + (a j).1.2).1)))).trans (M₁.gluedMap_lead_eq_path _ _ p₁ _ _).symm
  have e₂ : ∀ j, (N' ((P (s j)).2 + (η j).2) :
      Fin M₂.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      gluedMap (M₂.cover.reading hv₂ (M₂.isFrame hbd₂ hv₂))
        (M₂.cover.gluing hv₂ (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hbd₂ hv₂) hK₂))
        M₂.lead M₂.zero (z₂ j) := fun j =>
    (hN' _).trans <| (congrArg _ ((Prod.ext (zero_add _) rfl :
      (0, ξ₂.1) + ((a j).2.1, (a j).2.2.1) =
        ((a j).2.1, (ξ₂ + (a j).2.2).1)))).trans (M₂.gluedMap_lead_eq_path _ _ p₂ _ _).symm
  obtain ⟨J₀, hlev₁, hlev₂, hJ₀⟩ := ((M₁.eventually_levelFamily hv₁ hbd₁ ch hV hR₁
    (fun m => ⟨m, hch m, .inr m.2⟩) hp hp' hδ₁ hd₁ hd₁δ hξ₁ hu₁ hK₁ hKeq₁ hI₁ hfar₁ hz₁
    tendsto_const_nhds (W := fun j => {t | (Gluing.neckWeight (s j) : ℝ → ℝ) (t - s j) ≠ 0})
    (T := fun j => Iio (s j + 2))
    (fun j => isOpen_ne_fun
      ((Gluing.neckWeight _).2.1.continuous.comp (continuous_id.sub continuous_const))
      continuous_const)
    ((hs.eventually ((eventually_gt_atTop 40).and (eventually_gt_atTop R))).mono fun j hj =>
      ⟨fun t ht => mem_Ici.2 (by_contra fun h => ht (Gluing.neckWeight_ne_zero
          (by linarith [hj.1]) (by linarith [hj.1, hj.2]))),
        fun t ht t' ht' => Gluing.neckWeight_ne_zero (by linarith [hj.1]) (by
          rw [mem_closedBall, Real.dist_eq] at ht'
          linarith [hj.1, mem_Iio.1 ht, le_abs_self (t' - t)])⟩)
    (fun r => (hs.eventually (eventually_gt_atTop r)).mono fun j hj t ht => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
      exact mem_Iio.2 (by linarith [le_abs_self t]))
    (hkey.mono fun j hj => by
      have h := (Gluing.IsGluedZero.ae_eq_zero hp' hS' hT' (hs₀ j) hj (hzero j)).1
      rw [e₁ j] at h
      exact h)).and ((M₂.eventually_levelFamily hv₂ hbd₂ ch' hV hR₂
    (fun m => let ⟨q, hq, _⟩ := hch' m; ⟨q, hq.2, .inl hq.1⟩) hp hp' hδ₂ hd₂ hd₂δ hξ₂ hu₂ hK₂
    hKeq₂ hI₂ hfar₂ hz₂ tendsto_const_nhds
    (W := fun j => {t | (Gluing.neckWeight (s j) : ℝ → ℝ) (t + s j) ≠ 1})
    (T := fun j => Ioi (-(s j + 2)))
    (fun j => isOpen_ne_fun
      ((Gluing.neckWeight _).2.1.continuous.comp (continuous_id.add continuous_const))
      continuous_const)
    ((hs.eventually ((eventually_gt_atTop 40).and (eventually_gt_atTop R))).mono fun j hj =>
      ⟨fun t ht => mem_Iic.2 (by_contra fun h => ht (Gluing.neckWeight_ne_one
          (by linarith [hj.1]) (by linarith [hj.1, hj.2]))),
        fun t ht t' ht' => Gluing.neckWeight_ne_one (by linarith [hj.1]) (by
          rw [mem_closedBall, Real.dist_eq] at ht'
          linarith [hj.1, mem_Ioi.1 ht, neg_abs_le (t' - t)])⟩)
    (fun r => (hs.eventually (eventually_gt_atTop r)).mono fun j hj t ht => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht
      exact mem_Ioi.2 (by linarith [neg_abs_le t]))
    (hkey.mono fun j hj => by
      have h := (Gluing.IsGluedZero.ae_eq_zero hp' hS' hT' (hs₀ j) hj (hzero j)).2
      rw [e₂ j] at h
      exact h)).and (eventually_forall_ge_atTop.2 (hs.eventually (eventually_gt_atTop 40))))).exists
  replace hJ₀ := fun j => hJ₀ (j + J₀) (Nat.le_add_left J₀ j)
  obtain ⟨hle₁, hU₁, hsol₁, hsep₁, hmono₁, hchords₁⟩ := hlev₁
  obtain ⟨hle₂, hU₂, hsol₂, hsep₂, hmono₂, hchords₂⟩ := hlev₂
  have hshift : Tendsto (fun j => j + J₀) atTop atTop := tendsto_add_atTop_nat J₀
  -- over the neck they agree
  have hover : ∀ᶠ j in atTop, ∀ m, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| < 2 →
      CR.rep ((ξ₁ + (a (j + J₀)).1.2).1 (ch m)) (σ, t + s (j + J₀)) =
        CR.rep ((ξ₂ + (a (j + J₀)).2.2).1 (ch' m)) (σ, t - s (j + J₀)) := by
    refine .of_forall fun j m σ hσ t ht => ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have hpos : 0 < s (j + J₀) := by linarith [hJ₀ j]
    exact Gluing.rep_eq_on_overlap hW _ _ (hs₀ _) hpos _ _ (hmem _) (hP _ (hs₀ _)) m
      (x := (σ, t)) ⟨hσ, trivial⟩
      (Gluing.neckWeight_ne_zero hpos (by linarith [hJ₀ j]))
      (Gluing.neckWeight_ne_one hpos (by linarith [hJ₀ j]))
  have hnep : ∀ q ∈ Pp₁, u₁ q ≠ S.puncture := fun q hq h =>
    disjoint_left.1 hR₁.punctures.2.2.2 (.inr hq) ((hR₁.eq_puncture_iff q).1 h)
  have hagree := fun q (hq : q ∈ Pp₁) q' (hq' : q' ∈ Pm₂) (huq : u₁ q = u₂ q') =>
    eventually_curve_eq_on_neck (H := S.1) (q := q) (q' := q') (s := fun j => s (j + J₀))
      M₁.toCurveModel M₂.toCurveModel hv₁ hv₂ hbd₁ hbd₂ ch ch' hR₁.punctures.2.2.2
      hR₂.punctures.2.2.2 hR₁.asymptotic.2.2 hR₂.asymptotic.1.1 hnep hsys hread₁ hread₂ hch hch'
      hp hp' hδ₁ hd₁δ hδ₂ hd₂δ (fun j => (z₁ (j + J₀)).1.2)
      (fun j => (z₂ (j + J₀)).1.2) (η₁ := fun j => ξ₁ + (a (j + J₀)).1.2)
      (η₂ := fun j => ξ₂ + (a (j + J₀)).2.2)
      hle₁ hle₂ hover hq hq' huq
  have hres := eventually_exists_brokenCurve (s := fun j => s (j + J₀)) (hs.comp hshift) hU₁ hU₂
    (.of_forall fun j q hq => hsol₁ j q hq) (.of_forall fun j q hq => hsol₂ j q hq) hR₁ hR₂ hcur₁
    hcur₂ hagree
    hsep₁ hsep₂ hmono₁ hmono₂ hchords₁ hchords₂ hn₁ hn₂ hn hw₁ hw₂ hWo hdiag
  exact (map_add_atTop_eq_nat J₀).ge (eventually_map.2 hres)

end BorderedFloer.Isotopy
