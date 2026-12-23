/-
Charts of the spaces of embedded twisted curves for a generic structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedGenericity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Nonconstant
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StoryModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StratumModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.CurveBelowRadius
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelSurjectivity

/-!
# Generic charts at embedded twisted curves

At an embedded twisted curve the piece of the model at the curve has index that of the class, by the
adjunction.  So for the structures of a dense `G_δ` set every space of tautological maps of the
embedded curves of a class of index `m` is a manifold of dimension `m`.  At those of index zero the
kernels of all models centred at a curve vanish, and at those of index one they move by translation
if the twist does not depend on the height.

## Main results

* `BorderedFloer.Isotopy.IsGoodMap`: the property of the generic maps.
* `BorderedFloer.Isotopy.exists_goodPiece`: pieces for it.
* `BorderedFloer.Isotopy.exists_isGδ_dense_goodMaps`: genericity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}

/-- A map in a set with a chart to a point is alone there. -/
theorem eventually_eq_of_chart {M : Type*} [TopologicalSpace M] {S : Set M} {w : M} (hw : w ∈ S)
    (hchart : ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 0)), ⟨w, hw⟩ ∈ e.source) :
    ∀ᶠ a in 𝓝 w, a ∈ S → w = a := by
  obtain ⟨e, he⟩ := hchart
  have h := e.open_source.mem_nhds he
  rw [nhds_subtype_eq_comap, mem_comap] at h
  obtain ⟨U, hU, hsub⟩ := h
  filter_upwards [hU] with a ha haS
  exact congrArg Subtype.val (e.injOn he (hsub (show (⟨a, haS⟩ : S) ∈ _ from ha))
    (Subsingleton.elim _ _))

/-- **Nearby maps are translates.**  Where the tautological maps of a class of index zero have a
chart to a point, or for a twist that is the same at all heights those of a class of index one have
a chart to the line, the maps of the class near a map are its translates by little. -/
theorem eventually_translate_eq {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {m : ℕ} (hn : H.embeddedIndex x y n ρs = m)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H J x y n ρs)
    (hchart : ∃ e : OpenPartialHomeomorph (tautMaps H J x y n ρs) (EuclideanSpace ℝ (Fin m)),
      ⟨w, hw⟩ ∈ e.source) {R : Set ℝ}
    (hR : m = 0 ∧ R = {0} ∨
      m = 1 ∧ R = univ ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 w, a ∈ tautMaps H J x y n ρs → ∃ τ : ℝ, |τ| < ε ∧ τ ∈ R ∧ translate τ w = a := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl, hH⟩ := hR
  · filter_upwards [eventually_eq_of_chart hw hchart] with a ha haS
    refine ⟨0, by simpa using hε, rfl, ?_⟩
    rw [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id, ha haS]
  · have htrans := translate_mem_tautMaps (x := x) (y := y) (n := n) (ρs := ρs) (J := J) hH
    have hne := fun a (ha : a ∈ tautMaps H J x y n ρs) =>
      exists_ne_of_mem_tautMaps (by rw [hn]; norm_num) ha
    obtain ⟨N, hN, hsmall⟩ := Orbits.exists_nhds_abs_lt htrans hne ⟨w, hw⟩ hε
    have hnear := (Orbits.eventually_translate htrans hne finrank_euclideanSpace_fin hchart).and hN
    rw [nhds_subtype_eq_comap, eventually_comap] at hnear
    filter_upwards [hnear] with a ha haS
    obtain ⟨⟨τ, hτ⟩, haN⟩ := ha ⟨a, haS⟩ rfl
    exact ⟨τ, hsmall _ (mem_of_mem_nhds hN) _ haN τ hτ, mem_univ τ, hτ⟩

/-- **Classes with a common map agree nearby.**  Near a map of two classes the maps of either are
those of the other, for all structures. -/
theorem eventually_mem_tautMaps_iff {J J' : H.StructureFamily} {x y : H.Generator}
    {n n' : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H J x y n ρs) (hw' : w ∈ tautMaps H J' x y n' ρs) :
    ∀ᶠ z in 𝓝 w, ∀ K : H.structuresSplitOver V,
      z ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n' ρs ↔
        z ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs := by
  filter_upwards [eventually_mem_tautMaps hw, eventually_mem_tautMaps hw'] with z h h' K
  exact ⟨h _ n' ρs, h' _ n ρs⟩

/-- **A good map** of a generic structure: in every class of index `m` containing it the space of
tautological maps has a chart in `ℝ^m` there, for `m = 0` the kernels of the models centred at a
curve of the map do not move, and for `m = 1` and a twist that is the same at all heights they move
by translation. -/
def IsGoodMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ) (K : H.structuresSplitOver V)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∀ n : H.Surface → ℤ, H.embeddedIndex x y n ρs = m →
    ∀ hw : w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs,
      (∃ e : OpenPartialHomeomorph (tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs)
        (EuclideanSpace ℝ (Fin m)), ⟨w, hw⟩ ∈ e.source) ∧
      ∀ R : Set ℝ, m = 0 ∧ R = {0} ∨
          m = 1 ∧ R = univ ∧ (∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a) →
        MovesByTranslation
          (fun K' : H.structuresSplitOver V =>
            tautMaps H (K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) R p K w

open Linear in
/-- **The pieces.**  At the tautological map of an embedded curve of index `m` some piece of zeros
makes, wherever all of it is regular, the nearby maps good. -/
theorem exists_goodPiece {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) {W : H.Surface → ℂ}
    (hW : IsAngularField H W) (hg : 0 < H.genus)
    (K₀ : H.structuresSplitOver V) {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {m : ℕ}
    (hm : H.embeddedIndex x y n ρs = m)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H (K₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H.1 V), ∃ N₀ ∈ 𝓝 η,
        ∀ {l : ℕ} (Y : Fin l → DirectionOf H.1 V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N₀,
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K₀, w),
        (∃ n', H.embeddedIndex x y n' ρs = m ∧
          q.2 ∈ tautMaps H (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n' ρs) →
          (∀ η ∈ piece q.1, Reg q.1 η) → IsGoodMap p x y ρs m q.1 q.2 := by
  have hwS := hw
  obtain ⟨hnw, X, tX, cX, Pm, Pp, E, u, v, hc, hT⟩ := hw
  have hn : H.IsDomain Pm Pp u v n := ⟨w, hT, hnw⟩
  have hs := isSimpleCurve_of_isCurve hc
  have := hs.source.1
  have := hs.source.2
  obtain ⟨ι, _, M, s, hsm, hcentre, hsep, hE, hord, -, hfield, δ, η₀, hδ, hη₀, hclose⟩ :=
    hs.exists_branchModel K₀ hV hW
  obtain ⟨ξ, hcurve, hdec, hξ, hread, hdom, hdom'⟩ :=
    M.exists_section_below_radius (p := p) hs K₀.2 hδ hη₀ hclose hp hp'
  have hv := hs.isStripMap
  have hbd := hc.boundary
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hfib := M.isFibreStructure_valueStructure hv hbd hδ (fun i => (hdec i).smooth)
    fun i q hq => (hξ i q hq).2.trans_lt hδ2
  have hL' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hfib
  refine (M.exists_branchedSystem hv hbd hord hs.ncard_bot hp hp').elim fun hL₀ _ => ?_
  -- the index
  have hindex := M.index_operator_add_finrank_eq_levelWeight hv hbd hs hV K₀.2 hn hW hg hord
    (by simp) hfield hp hp' hδ hdec hδ2 (fun i q hq => (hξ i q hq).2) hdom' hL'
  rw [← embeddedIndex_eq_levelWeight hc hn hV K₀.2 hW, hm,
    M.index_operator_eq_centre hv hbd hp hp' hδ hdec hδ2 (fun i q hq => (hξ i q hq).2) hdom' hL'
      hL₀] at hindex
  -- the directions
  obtain ⟨m₀, Y₀, hsurj⟩ := M.exists_directions_surjective
    (ContinuousLinearMap.id ℝ M.data.Parameter) hs rfl hVc hp hp' hδ ξ hcurve hdec
    (fun i q hq => (hξ i q hq).2) hread hdom' hL'
  refine Exists.elim (M.exists_embeddedPiece hc hn hT hV hW hord hsm hcentre hsep hE hδ hη₀ hclose
    hp hp' ξ hcurve hdec hξ hread hdom hdom' hL₀ hL' (m := m) (by exact_mod_cast hindex) Y₀ hsurj
    (Good := IsGoodMap p x y ρs m) ?_) fun W' h => ?_
  rotate_left
  · obtain ⟨i₁, i₂, i₃, i₄, piece, Reg, h1, h2, h3, h4⟩ := h
    refine ⟨W', i₁, i₂, i₃, i₄, piece, Reg, h1, h2, h3, ?_⟩
    filter_upwards [h4, (continuous_snd.tendsto _).eventually (eventually_mem_tautMaps hwS)]
      with q hq hcl ⟨n', _, hq'⟩ hreg using hq (hcl _ n' ρs hq') hreg
  intro O Φ hO hO₀ hΦc hfacts F D Λ Sol K η hη h0 hsurj' hfin hmem hlift hS hchart n' hn' hw'
  have hiff := eventually_mem_tautMaps_iff (V := V) hS hw'
  have hcont : ContinuousAt (fun z => Φ (Λ z)) η :=
    (hΦc.continuousAt (hO.mem_nhds hη)).comp Λ.continuous.continuousAt
  have hchart' := exists_chart_of_eventually_mem_iff hS hw' (hiff.mono fun z hz => hz K) hchart
  refine ⟨hchart', fun R hR => ?_⟩
  have hPm : Pm.ncard = H.genus := hs.ncard_bot
  have h34 : (0 : ℝ) ≤ 3 * δ / 4 := by linarith [hδ.pos]
  have h34' : 3 * δ / 4 < δ := by linarith [hδ.pos]
  intro X₁ _ _ _ _ P₁ _ _ J₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁ _ _ M₁ x₁ y₁ ρs₁
    hc₁
  refine M.movesByTranslation_of_regular (Φ := fun z => Φ (Λ z))
    (Sol := fun K' : H.structuresSplitOver V =>
      tautMaps H (K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n' ρs) hp hp' hv hbd hPm
    (fun q hq => hc.punctures.2.1 (.inr hq)) hL' hδ h34 h34'
    (hfacts _ hη).2.1 (hfacts _ hη).2.2.2 (hfacts _ hη).2.2.1 h0 hsurj'
    ?_ hcont ?_ ?_ ?_ (fun ε hε => eventually_translate_eq hn' hw' hchart' hR hε) M₁ hc₁
  · filter_upwards [Λ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hη)] with z hz
    exact (hfacts _ hz).1
  · filter_upwards [hmem, (hcont.tendsto.comp (continuous_snd.tendsto (K, η))).eventually hiff]
      with a ha hi h0'
    exact (hi a.1).2 (ha h0')
  · intro ε hε
    filter_upwards [hlift ε hε, (continuous_snd.tendsto (K, Φ (Λ η))).eventually hiff]
      with q hq hi hq'
    exact hq ((hi q.1).1 hq')
  · obtain ⟨-, rfl⟩ | ⟨-, rfl, -⟩ := hR
    · rfl
    · exact mem_univ _

/-- **Genericity.**  For a dense `G_δ` set of the structures split over `V` all tautological maps
of embedded twisted curves are good. -/
theorem exists_isGδ_dense_goodMaps {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) {W : H.Surface → ℂ}
    (hW : IsAngularField H W) (hg : 0 < H.genus) :
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧
      ∀ K ∈ G, ∀ (x y : H.Generator) (n : H.Surface → ℤ)
        (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ),
        H.embeddedIndex x y n ρs = m →
          ∀ w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs,
            IsGoodMap p x y ρs m K w := by
  have := finite_generators (H := H.1)
  have := secondCountableTopology_symmetricProduct (H := H.1)
  obtain ⟨G, hG, hGd, hgood⟩ := exists_isGδ_dense_of_pieces (V := V)
    (fun (i : H.Generator × H.Generator × List (Finset (Fin (4 * k) × Fin (4 * k))) × ℕ)
        (K : H.structuresSplitOver V) =>
      {w | ∃ n', H.embeddedIndex i.1 i.2.1 n' i.2.2.1 = i.2.2.2 ∧
        w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) i.1 i.2.1 n' i.2.2.1})
    (fun i K w => IsGoodMap p i.1 i.2.1 i.2.2.1 i.2.2.2 K w)
    fun i K w ⟨n, hm, hw⟩ => exists_goodPiece hp hp' hV hVc hW hg K hm hw
  exact ⟨G, hG, hGd, fun K hK x y n ρs m hm w hw => hgood K hK (x, y, ρs, m) w ⟨n, hm, hw⟩⟩

end BorderedFloer.Isotopy
