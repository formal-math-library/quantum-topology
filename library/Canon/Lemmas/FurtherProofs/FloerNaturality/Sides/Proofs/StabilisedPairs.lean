/-
The pair of handlebodies of a stabilised diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.StabilisedLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiagramPairs

/-!
# The pair of a stabilised diagram

A stabilisation adds a circle to each of the two systems of a diagram, and the new circles cross
once. So the pair of handlebodies of the new diagram is that of the old one with one more handle,
over which the new lower circle and the new upper circle bound.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsReadBy.placed`: complete systems on the new surface.
* `FurtherProofs.FloerNaturality.IsDiagramPair.bend`: the pair of the new diagram.
-/

noncomputable section

open Set Metric Canon FloerAnalysis HeegaardFloer Bruschlinsky
open FloerTheory.NaturalityStabilisation
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- The circle of a cut does not wind for lifted classes. -/
theorem Cut.LiftsClass.degree_eq_zero {L : Cut F} {κ : H1 L.base} {κ' : H1 F}
    (h : L.LiftsClass κ κ') : degree (BDC.curveMap L.curve) κ' = 0 := by
  obtain ⟨L₀, h₀, hL⟩ := Cut.mem_windings_addCut.1 (Cut.bounds_addCut (⊥ : Body L.base)).degree_mem
  obtain ⟨x, hx, rfl⟩ := Body.mem_windings.1 h₀
  obtain rfl := Subgroup.mem_bot.1 hx
  rw [hL.apply_eq subset_rfl h, winding_one, LinearMap.zero_apply]

/-- The circles of a complete system, in any order, read on a surface. -/
theorem Body.IsCompleteSystem.isReadBy {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {V : Body F} {n m : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F} (h : V.IsCompleteSystem a)
    {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {γ : Fin m → Circle → S} (σ : Fin m ≃ Fin n)
    (hr : ∀ i, (a (σ i)).range = d '' range (γ i)) : V.IsReadBy d γ := by
  obtain rfl : m = n := by simpa using Fintype.card_congr σ
  exact ⟨a ∘ σ, ⟨h.pos, h.isOfType, h.isOfSystem.comp_equiv σ⟩, hr⟩

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {J : D.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : D'.StructurePath} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
  {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}

/-- **Complete systems on a placed stabilisation**: the old circles and the rim of the new
handle. -/
theorem Body.IsReadBy.placed {V : Body F} {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hV : V.IsReadBy d γ) {L : Cut F'} {β : Diffeo F L.base}
    (hL : L.curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)))
    (hβ : ∀ x ∉ K.chart.symm '' closedBall 0 1, β (d x) = L.cap.toFun (d' (h (K.oldPart ε x))))
    (b : Option L.Dual)
    (hγ : ∀ k, range (γ k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))
    {c : Circle → K.Torus} (hc : range c ⊆ range K.lowerCircle ∪ range K.upperCircle)
    (hb : (L.rim b).range = d' '' (h '' (K.newPart ε '' range c)))
    {γ' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface}
    (hγ' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ' i))
    {σ : Fin (D'.genus + 1 - 1) ≃ Option (Fin (D.genus + 1 - 1))}
    (hσ : ∀ i, range (γ' i) = placedCircle h c γ (σ i)) :
    Body.IsReadBy (Cut.add b (V.map β.loops)) d' γ' := by
  have : CompactSpace D'.Surface := INV.compactSpace_surface D'.isDiagram
  obtain ⟨a, ha, hr⟩ := hV
  choose α hα using fun k => exists_range_eq_image d' (hγ' (σ.symm (some k)))
  have hα' : ∀ k, (α k).range = d' '' (h '' (K.oldPart ε '' range (γ k))) := fun k => by
    rw [hα, hσ, σ.apply_symm_apply, ← image_comp h]
    rfl
  have ha' := ha.map β (a' := fun i => (a i).mapDiffeomorph β.toDiffeomorph)
    fun i => ((a i).range_mapDiffeomorph _).symm
  have hoff : ∀ {c : Circle → K.Torus}, range c ⊆ range K.lowerCircle ∪ range K.upperCircle →
      ∀ k, Disjoint (α k).range (d' '' (h '' (K.newPart ε '' range c))) := fun hc k => by
    rw [hα']
    refine disjoint_image_of_injective d'.injective (disjoint_image_of_injective h.injective
      (disjoint_left.2 ?_))
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht, hte⟩
    exact oldPart_ne_newPart (hγ k hx) (hc ht) hte.symm
  refine Body.IsCompleteSystem.isReadBy (a := (Fin.cons (L.rim b) α : Fin (_ + 1) → _))
    ⟨Nat.succ_pos _, L.isOfType_succ ha'.isOfType, L.isOfSystem_add b ha'.isOfSystem (a' := α)
      (fun k => ?_) fun k => ?_⟩ (σ.trans (finSuccEquiv _).symm) fun i => ?_
  · rw [hL, hb]
    exact disjoint_union_right.2 ⟨hoff subset_union_left k, hoff hc k⟩
  · rw [SimpleClosedCurve.range_mapDiffeomorph, hr, hα', ← image_comp, ← image_comp, ← image_comp,
      ← image_comp]
    exact image_congr fun x hx => (hβ x (notMem_disc (hγ k hx))).symm
  · rw [Equiv.trans_apply, hσ]
    cases σ i
    · exact hb.trans (congrArg (d' '' ·) (image_comp _ _ _).symm)
    · exact (hα' _).trans (congrArg (d' '' ·) (image_comp _ _ _).symm)

/-- **The pair of a stabilised diagram** has one more handle. -/
theorem IsDiagramPair.bend {P : BodyPair F} (hP : IsDiagramPair s D d P)
    (hp : K.IsPlacedBy ε D' J' h) (hd' : F'.IsReadOn D'.basepoint d') {L : Cut F'} {e : L.Dual}
    {β : Diffeo F L.base} (hL : L.curve.range = d' '' (h '' (K.newPart ε '' range K.lowerCircle)))
    (he : e.curve.range = d' '' (h '' (K.newPart ε '' range K.upperCircle)))
    (hβ : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      β (d x) = L.cap.toFun (d' (h (K.oldPart ε x)))) :
    IsDiagramPair s D' d' (BodyPair.bend L e (BodyPair.move β P)) := by
  obtain ⟨σ, ρ, hσ, hρ⟩ := CrossingClass.exists_numbering hp
  let E := AnalyticBridge.pointed D' (σ.symm none).pos
  refine ⟨hd', ?_, ?_, ?_⟩
  · have h₁ := hP.lower.placed hL hβ none (fun k => subset_union_of_subset_left
      (subset_iUnion (fun i => range (D.lower i)) k) _) subset_union_left hL
      E.lower_isSmoothEmbedding hσ
    rwa [← Cut.addCut_eq_add] at h₁
  · exact hP.upper.placed hL hβ (some e) (fun k => subset_union_of_subset_right
      (subset_iUnion (fun i => range (D.upper i)) k) _) subset_union_right he
      E.upper_isSmoothEmbedding hρ
  obtain ⟨κ, hκ, hx⟩ := hP.exists_label
  obtain ⟨κ, rfl⟩ := β.pullback_surjective κ
  obtain ⟨κ', hκ'⟩ := L.exists_liftsClass κ
  refine ⟨κ', ?_, fun x' hx' => ?_⟩
  · show L.label _ (β.label P.label) = _
    rw [hκ, β.label_chernLabel]
    exact Cut.label_chernLabel_dual hκ'
  -- the generators are those of the old diagram with the crossing added
  obtain ⟨T, hT⟩ := exists_generatorEquiv hp
  obtain ⟨x, rfl⟩ := T.surjective x'
  have happ := (hT x (T x)).2 rfl
  have h₀ := hx x ((CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s happ).2 hx')
  have hdeg := hκ'.degree_eq_zero
  obtain ⟨u, u', rfl, rfl, hu⟩ := hκ'
  rw [Diffeo.pullback, pullback_cls, pullback_cls] at h₀
  rw [pullback_cls]
  refine h₀.appendsCrossing hp hP.genus_pos (fun k t => ?_) (fun γ hγ hr => ?_) happ
  · have hk : D.lower k t ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
      .inl (mem_iUnion.2 ⟨k, t, rfl⟩)
    refine (hu _ fun hm => ?_).trans (congrArg u (hβ _ (notMem_disc hk)).symm)
    rw [hL] at hm
    obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, hm⟩ := hm
    exact oldPart_ne_newPart hk (.inl hy) (h.injective (d'.injective hm)).symm
  · let δ : C(Circle, F') := (d'.toHomeomorph : C(D'.Surface, F')).comp γ
    obtain ⟨n, hn⟩ := exists_degree_eq_smul (γ := δ) (d'.toHomeomorph.isEmbedding.comp hγ)
      (isEmbedding_curveMap L.curve) (by
        rw [range_curveMap, hL, ← hr]
        exact range_comp d' γ)
    have h₁ := LinearMap.congr_fun hn (cls u')
    rwa [LinearMap.smul_apply, hdeg, smul_zero, degree_cls] at h₁

end FurtherProofs.FloerNaturality

end
