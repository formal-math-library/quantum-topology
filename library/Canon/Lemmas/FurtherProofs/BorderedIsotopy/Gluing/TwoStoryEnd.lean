/-
The two-story ends of a generic structure for twisted curves.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.EndMaps
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Genericity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.TimedEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenUnique
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.RegularStory

/-!
# The two-story ends of a generic structure

A one-dimensional space of twisted curves ends in two stories, of which one is static of index one
and the other moves and has index zero.  At a generic structure both have regular models in one flat
system, each of a change radius below the radius of the other, and clocks that complete their
derivatives: the static one a clock of its tautological map, the moving one the trivial one.  So for
every long neck there is a normalised curve near the pair and only one, and the neighbourhoods of
the pair are one end of the space.

## Main definitions

* `BorderedFloer.Isotopy.shiftEquiv`: the maps of a twist and those of the twist moved up.

## Main results

* `BorderedFloer.Isotopy.RegularStory.exists_near_pair`: one normalised curve near a pair.
* `BorderedFloer.Isotopy.TwistedDiagram.IsRegularStructure.exists_isEnd_of_isLowerPair`,
  `BorderedFloer.Isotopy.TwistedDiagram.IsRegularStructure.exists_isEnd_of_isUpperPair`: **the
  ends**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function
open FloerAnalysis.Orbits (arcForm shiftForm IsNearPair)

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

section Pair

variable {S : TwoStories Z} {V : Set S.Surface} {K : S.structuresSplitOver V} {es : FlatSystem S.1}
  {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  [Nonempty X₁] [Nonempty X₂] {x y z : S.Generator} {n n₁ n₂ : S.Surface → ℤ}
  {ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {u₁ : X₁ → S.Surface} {v₁ : X₁ → ℂ} {Pm₁ Pp₁ E₁ : Set X₁} {u₂ : X₂ → S.Surface}
  {v₂ : X₂ → ℂ} {Pm₂ Pp₂ E₂ : Set X₂}
  {w₁ w₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S.Surface S.genus)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp' : p ≠ ⊤}
  {hc₁ : S.first.IsCurve (K.1 : S.StructureFamily) x z ρ₁ Pm₁ Pp₁ E₁ u₁ v₁}
  {hc₂ : S.second.IsCurve (K.1 : S.StructureFamily) z y ρ₂ Pm₂ Pp₂ E₂ u₂ v₂}
  {hv₁ : IsStripMap v₁ Pm₁ Pp₁} {hv₂ : IsStripMap v₂ Pm₂ Pp₂} {d₁ d₂ : ℕ}
  {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  {D₁ : RegularStory (H := S.first) K es hc₁ hv₁ p hp' d₁}
  {D₂ : RegularStory (H := S.second) K es hc₂ hv₂ p hp' d₂}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace S.Surface S.genus → G}

-- unifying the two models with the glued statements is slow
set_option maxHeartbeats 800000 in
/-- **One normalised curve.**  Two stories with clocks, each of a change radius below the radius of
the other, have for every long neck one map of the glued class near the pair on which both clocks
vanish, and only one. -/
theorem RegularStory.exists_near_pair (C₁ : D₁.Clock F₁) (C₂ : D₂.Clock F₂) (hp : 2 < p)
    (hV : V ∈ 𝓝 S.puncture) (hδ₁ : D₁.δ ≤ D₂.M.radius) (hδ₂ : D₂.δ ≤ D₁.M.radius)
    (hw₁ : IsTautological S.1 Pm₁ Pp₁ u₁ v₁ w₁) (hw₂ : IsTautological S.1 Pm₂ Pp₂ u₂ v₂ w₂)
    (hn₁ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₁ (n₁ a))
    (hn₂ : ∀ a ∉ S.alphaSet ∪ S.betaSet, HasWindingAt a w₂ (n₂ a))
    (hn : ∀ a ∉ S.alphaSet ∪ S.betaSet, n₁ a + n₂ a = n a)
    {W : S.Surface → ℂ} (hW₁ : IsAngularField S.first W) (hW₂ : IsAngularField S.second W)
    (hW : ∀ r, IsAngularField (S.glued r) W) (he : Topology.IsEmbedding e) :
    let _ := he.comapMetricSpace
    (∀ ε > 0, ∀ᶠ a in atTop,
      ∃ w : tautMaps (S.glued a) (K.1 : S.StructureFamily) x y n (ρ₁ ++ ρ₂),
        IsNearPair w₁ w₂ (-a) a ε w.1 ∧ C₁.G (shiftForm (-a) (arcForm w.1)) = 0 ∧
          C₂.G (shiftForm a (arcForm w.1)) = 0) ∧
    ∃ ε > 0, ∀ᶠ a in atTop,
      ∀ w w' : tautMaps (S.glued a) (K.1 : S.StructureFamily) x y n (ρ₁ ++ ρ₂),
        IsNearPair w₁ w₂ (-a) a ε w.1 → IsNearPair w₁ w₂ (-a) a ε w'.1 →
        C₁.G (shiftForm (-a) (arcForm w.1)) = 0 → C₂.G (shiftForm a (arcForm w.1)) = 0 →
        C₁.G (shiftForm (-a) (arcForm w'.1)) = 0 → C₂.G (shiftForm a (arcForm w'.1)) = 0 →
          w = w' := by
  have hcross₁ : D₁.δ / 2 < D₂.M.radius := (half_lt_self D₁.isChangeRadius.pos).trans_le hδ₁
  have hcross₂ : D₂.δ / 2 < D₁.M.radius := (half_lt_self D₂.isChangeRadius.pos).trans_le hδ₂
  have hsys : D₁.M.system = D₂.M.system := D₁.system_eq.trans D₂.system_eq.symm
  have hflat₁ : ∀ i, ∀ q ∈ Pp₁ ∩ D₁.M.cover.nbhd i,
      D₁.M.cover.readingChart i = flatChartAt S.1 (u₁ q) :=
    fun i q hq => D₁.readingChart_eq i q ⟨.inr hq.1, hq.2⟩
  have hflat₂ : ∀ i, ∀ q ∈ Pm₂ ∩ D₂.M.cover.nbhd i,
      D₂.M.cover.readingChart i = flatChartAt S.1 (u₂ q) :=
    fun i q hq => D₂.readingChart_eq i q ⟨.inl hq.1, hq.2⟩
  refine ⟨eventually_exists_normalised_near_pair (J := K) D₁.M D₂.M hV hc₁ hc₂ hv₁ hv₂ hn₁ hn₂ hn
    hw₁ hw₂ hsys hflat₁ hflat₂ hp hp' D₁.isChangeRadius (half_lt_self D₁.isChangeRadius.pos) hcross₁
    D₂.isChangeRadius (half_lt_self D₂.isChangeRadius.pos) hcross₂ D₁.ξ D₂.ξ D₁.norm_rep_le
    D₂.norm_rep_le D₁.curve_eq D₂.curve_eq D₁.isFibreStructure D₁.lead_eq D₂.isFibreStructure
    D₂.lead_eq D₁.equation_eq_zero D₂.equation_eq_zero C₁.equiv C₁.equiv_apply C₂.equiv
    C₂.equiv_apply C₁.exists_height C₂.exists_height C₁.mem_Ioo C₂.mem_Ioo C₁.isOpen C₁.diag_mem
    C₂.isOpen C₂.diag_mem C₁.eventually_eq C₂.eventually_eq he, ?_⟩
  refine D₁.exists_close.elim fun η₁ hη₁ => D₂.exists_close.elim fun η₂ hη₂ => ?_
  refine C₁.exists_height.elim fun R₁ hR₁ => C₂.exists_height.elim fun R₂ hR₂ => ?_
  exact exists_unique_near_pair K D₁.M D₂.M hc₁ hc₂ hv₁ hv₂ hV hw₁ hw₂ hn₁ hn₂ hn hW₁ hW₂ hW he
    D₁.two_le_order D₁.strictMono D₁.centre_eq D₁.disjoint
    (fun q hq => (D₁.exists_centre_eq q hq).imp fun _ h => h.symm) D₂.two_le_order D₂.strictMono
    D₂.centre_eq D₂.disjoint (fun q hq => (D₂.exists_centre_eq q hq).imp fun _ h => h.symm) hsys
    hflat₁ hflat₂ hp hp' D₁.isChangeRadius D₂.isChangeRadius (lt_min hη₁.1 hη₂.1)
    (fun i hi q hq => ((hη₁.2 i hi q hq).imp_right <| And.imp_right fun h a ha =>
      let ⟨h1, h2, h3, h4⟩ := h a (ha.trans_le (min_le_left _ _))
      ⟨h1, h2, h3.trans (half_lt_self D₁.isChangeRadius.pos), h4⟩))
    (fun i hi q hq => ((hη₂.2 i hi q hq).imp_right <| And.imp_right fun h a ha =>
      let ⟨h1, h2, h3, h4⟩ := h a (ha.trans_le (min_le_right _ _))
      ⟨h1, h2, h3.trans (half_lt_self D₂.isChangeRadius.pos), h4⟩))
    D₁.ξ D₂.ξ D₁.patch_eq D₂.patch_eq _ _ D₁.norm_rep_le D₂.norm_rep_le hcross₁ hcross₂
    D₁.equation_eq_zero D₂.equation_eq_zero C₁.mem_Ioo C₂.mem_Ioo C₁.isOpen C₁.diag_mem C₂.isOpen
    C₂.diag_mem C₁.eventually_eq C₂.eventually_eq hR₁ hR₂ C₁.equiv C₁.equiv_apply C₂.equiv
    C₂.equiv_apply

end Pair

variable {H : TwistedDiagram Z} {V : Set H.Surface}

/-- Nearness to a pair of a moved map. -/
theorem isNearPair_translate_iff {Y : Type*} [MetricSpace Y]
    {v₁ v₂ u : C(closedBall (0 : ℂ) 1, Y)} {c₁ c₂ b₁ b₂ ε τ : ℝ} (h₁ : b₁ + τ = c₁)
    (h₂ : b₂ + τ = c₂) :
    IsNearPair v₁ v₂ b₁ b₂ ε (translate τ u) ↔ IsNearPair v₁ v₂ c₁ c₂ ε u := by
  subst h₁ h₂
  exact ⟨fun h => by simpa [Orbits.translate_translate, Orbits.translate_zero] using
    Orbits.IsNearPair.translate h (-τ), fun h => by simpa using Orbits.IsNearPair.translate h τ⟩

/-- The tautological maps of a twist, moved up, are those of the twist moved up. -/
def shiftEquiv (H : TwistedDiagram Z) (J : H.StructureFamily) (x y : H.Generator)
    (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (r : ℝ) :
    tautMaps H J x y n ρs ≃ tautMaps (H.shift r) J x y n ρs where
  toFun w := ⟨translate (-r) w.1, translate_mem_tautMaps_of_eq (T' := H.twist.shift r)
    (fun z => congrArg H.twist (add_sub_cancel_right z _)) w.2⟩
  invFun w := ⟨translate r w.1, by
    have h := translate_mem_tautMaps_of_eq (r := -r) (T := H.twist.shift r) (T' := H.twist)
      (c' := H.connected_support) (f' := H.free_below)
      (fun z => congrArg H.twist (by push_cast; ring)) w.2
    rwa [neg_neg] at h⟩
  left_inv w := Subtype.ext (by simp [Orbits.translate_translate, Orbits.translate_zero])
  right_inv w := Subtype.ext (by simp [Orbits.translate_translate, Orbits.translate_zero])

section

variable {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- A curve whose tautological map is not constant leaves the generator at `-∞`. -/
theorem IsSimpleCurve.exists_notMem_bottom
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hw : IsTautological H.1 Pm Pp u v w)
    (hne : ∃ z z', w z ≠ w z') : ∃ q, u q ∉ x.1 := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨q₀, hq₀, hnc⟩ := h.exists_not_eventually_const hJ hw hne
  have hfin : Pm.Finite := h.isStripMap.finite.subset subset_union_left
  by_contra! hall
  refine hnc ?_
  have hx : (x.1 \ {u q₀}).Finite := by
    rw [← h.asymptotic.1.2]
    exact (hfin.image u).sdiff
  filter_upwards [h.continuous.1.continuousAt.preimage_mem_nhds
    (hx.isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl)] with r hr
  by_contra hne'
  exact hr ⟨hall r, hne'⟩

end

namespace TwistedDiagram.IsRegularStructure

variable {K : H.structuresSplitOver V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : H.Generator}
  {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {d : ℕ} {R : Set ℝ}
  {W : H.Surface → ℂ}

/-- **The stories of a generic structure.** -/
theorem exists_regularStory (hK : H.IsRegularStructure p K d R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) (hW : IsAngularField H W)
    (hd : d = 0 ∧ R = {0} ∨ d = 1 ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hg : 0 < H.genus) (hindex : H.embeddedIndex x y n ρs = d) (es : FlatSystem H.1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H (K.1 : H.StructureFamily) x y n ρs) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (_ : BorderedRiemannSurface X) (_ : CompactSpace X) (_ : Nonempty X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ) (hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v)
      (hv : IsStripMap v Pm Pp), IsTautological H.1 Pm Pp u v w ∧
      ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ D : RegularStory K es hc hv p hp' d,
        D.M.radius = ρ ∧ D.δ ≤ ε := by
  have hm := hw
  obtain ⟨hn, X, _, _, Pm, Pp, E, u, v, hc, hw⟩ := hw
  have := hc.source.1
  have := hc.source.2
  have hs := isSimpleCurve_of_isCurve hc
  have hX : Nonempty X := by
    have h := hs.ncard_bot
    obtain ⟨q, -⟩ := (ncard_pos (hs.isStripMap.finite.subset subset_union_left)).1 (h ▸ hg)
    exact ⟨q⟩
  refine ⟨X, _, _, ‹_›, ‹_›, hX, Pm, Pp, E, u, v, hc, hs.isStripMap, hw, ?_⟩
  refine Isotopy.exists_regularStory K hV hVc es hW hg hc hs.isStripMap hn hw hindex
    (hd.imp_right fun h => ⟨h.1, h.2, ?_⟩) hp hp' (hK.movesByTranslation hg x y n ρs hindex w hm)
  exact hs.exists_notMem_bottom K.2 hw (exists_ne_of_mem_tautMaps (by simp [hindex, h.1]) hm)

/-- Where the maps of a static twist form a line, those near each one are its translates. -/
theorem eventually_translate (hK : H.IsRegularStructure p K 1 R)
    (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    (hindex : H.embeddedIndex x y n ρs = 1)
    (w : tautMaps H (K.1 : H.StructureFamily) x y n ρs) :
    ∀ᶠ w' in 𝓝 w, ∃ τ, translate τ w.1 = w'.1 := by
  have hi : H.embeddedIndex x y n ρs = (1 : ℕ) := by simpa using hindex
  have h := eventually_translate_eq hi w.2 (hK.exists_chart x y n ρs 1 (.inl rfl) hi w)
    (.inr ⟨rfl, rfl, hH⟩) one_pos
  exact ((continuous_subtype_val.tendsto w).eventually h).mono fun w' h =>
    (h w'.2).imp fun _ h => h.2.2

variable {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}

/-- **The end with a static story below.** -/
theorem exists_isEnd_of_isLowerPair (hK₀ : H.IsRegularStructure p K 0 {0})
    (hK₁ : H.bot.IsRegularStructure p K 1 univ) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) (hW : IsAngularField H W)
    (he : Topology.IsEmbedding e) {a : H.Generator} {l : ℕ}
    {v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : H.IsLowerPair (K.1 : H.StructureFamily) x y n ρs a l v₁ v₂) :
    let _ := he.comapMetricSpace
    ∃ L, Orbits.IsEnd (Orbits.brokenNhd (Orbits.timed
      (tautMaps H (K.1 : H.StructureFamily) x y n ρs)) (v₁.prodMk (Orbits.heights 0 0))
        (v₂.prodMk (Orbits.heights 0 1))) L := by
  intro _
  obtain ⟨-, n₁, n₂, hn, h₁, h₂, hm₁, hm₂⟩ := h
  have hstat : ∀ z a, ∀ r : ℝ, H.bot.twist (z + r * Complex.I) a = H.bot.twist z a :=
    fun z a r => by simp [Twist.bot, Twist.slice]
  have hg := genus_pos_of_mem_tautMaps (H := H.bot) (by rw [h₁]; exact one_ne_zero) hm₁
  have hne := exists_ne_of_mem_tautMaps (H := H.bot) (by rw [h₁]; exact one_ne_zero) hm₁
  have hW₁ : IsAngularField H.bot W := ⟨hW.toIsAngularField, hW.ne_zero_support⟩
  let es : FlatSystem H.1 := (nonempty_flatSystem (H := H.1)).some
  obtain ⟨X₁, _, _, _, _, _, Pm₁, Pp₁, E₁, u₁, f₁, hc₁, hv₁, hw₁, r₁, hr₁, hD₁⟩ :=
    hK₁.exists_regularStory hp hp' hV hVc hW₁ (.inr ⟨rfl, hstat⟩) hg (by simpa using h₁) es hm₁
  obtain ⟨X₂, _, _, _, _, _, Pm₂, Pp₂, E₂, u₂, f₂, hc₂, hv₂, hw₂, r₂, hr₂, hD₂⟩ :=
    hK₀.exists_regularStory hp hp' hV hVc hW (.inl ⟨rfl, rfl⟩) hg (by simpa using h₂) es hm₂
  obtain ⟨D₁, hrad₁, hδ₁⟩ := hD₁ (min r₁ r₂) (lt_min hr₁ hr₂)
  obtain ⟨D₂, hrad₂, hδ₂⟩ := hD₂ (min r₁ r₂) (lt_min hr₁ hr₂)
  obtain ⟨C₁, G', hG⟩ := D₁.exists_clock hp hV hm₁.1 hw₁ (by rw [h₁]; exact one_ne_zero)
    (hK₁.eventually_translate hstat h₁)
  obtain ⟨C₂⟩ := D₂.nonempty_clock hp
  have key := RegularStory.exists_near_pair (S := H.below) C₁ C₂ hp hV
    (hrad₂ ▸ hδ₁.trans (min_le_right _ _)) (hrad₁ ▸ hδ₂.trans (min_le_left _ _)) hw₁ hw₂ hm₁.1
    hm₂.1 hn hW₁ hW (fun r => ⟨hW.toIsAngularField, hW.ne_zero_support⟩) he
  rw [List.take_append_drop] at key
  have half : Tendsto (fun a : ℝ => a / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hnear : ∀ {a ε : ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)},
      IsNearPair v₁ v₂ (-(a / 2)) (a / 2) ε (translate (-(a / 2)) u) ↔
        IsNearPair v₁ v₂ (-a) 0 ε u :=
    isNearPair_translate_iff (by ring) (by ring)
  have hclock : ∀ (a : ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      shiftForm (-(a / 2)) (arcForm (translate (-(a / 2)) u)) = shiftForm (-a) (arcForm u) :=
    fun a u => by
      rw [Orbits.arcForm_translate, Orbits.shiftForm_shiftForm, ← neg_add, add_halves]
  refine Orbits.exists_isEnd_below hne (apply_topPoint_eq_bottomPoint (S := H.below)
    (isSimpleCurve_of_isCurve hc₁) hw₁ (isSimpleCurve_of_isCurve hc₂) hw₂).1 hG (fun ε hε => ?_) ?_
  · filter_upwards [half.eventually (key.1 ε hε)] with a ⟨w, hw, h0, _⟩
    obtain ⟨u, rfl⟩ := (shiftEquiv H _ x y n ρs (a / 2)).surjective w
    exact ⟨u, hnear.1 hw, hclock a u.1 ▸ h0⟩
  · refine key.2.imp fun ε h =>
      ⟨h.1, (half.eventually h.2).mono fun a ha u u' hu hu' h0 h0' => ?_⟩
    exact (shiftEquiv H _ x y n ρs (a / 2)).injective (ha _ _ (hnear.2 hu) (hnear.2 hu')
      ((congrArg C₁.G (hclock a u.1)).trans h0) (Subsingleton.elim _ _)
      ((congrArg C₁.G (hclock a u'.1)).trans h0') (Subsingleton.elim _ _))

/-- **The end with a static story above**, where the twist does nothing. -/
theorem exists_isEnd_of_isUpperPair (hK₀ : H.IsRegularStructure p K 0 {0})
    (hK₁ : H.top.IsRegularStructure p K 1 univ) (htop : ∀ z a, H.twist.top z a = a) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source)
    (hW : IsAngularField H W) (he : Topology.IsEmbedding e) {a : H.Generator} {l : ℕ}
    {v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : H.IsUpperPair (K.1 : H.StructureFamily) x y n ρs a l v₁ v₂) :
    let _ := he.comapMetricSpace
    ∃ L, Orbits.IsEnd (Orbits.brokenNhd (Orbits.timed
      (tautMaps H (K.1 : H.StructureFamily) x y n ρs)) (v₁.prodMk (Orbits.heights 1 0))
        (v₂.prodMk (Orbits.heights 1 1))) L := by
  intro _
  obtain ⟨-, n₁, n₂, hn, h₁, h₂, hm₁, hm₂⟩ := h
  have hstat : ∀ z a, ∀ r : ℝ, H.top.twist (z + r * Complex.I) a = H.top.twist z a :=
    fun z a r => rfl
  have hg := genus_pos_of_mem_tautMaps (H := H.top) (by rw [h₂]; exact one_ne_zero) hm₂
  have hne := exists_ne_of_mem_tautMaps (H := H.top) (by rw [h₂]; exact one_ne_zero) hm₂
  have hW₂ : IsAngularField H.top W := ⟨hW.toIsAngularField, fun a ha => absurd ha (notMem_empty a)⟩
  let es : FlatSystem H.1 := (nonempty_flatSystem (H := H.1)).some
  obtain ⟨X₁, _, _, _, _, _, Pm₁, Pp₁, E₁, u₁, f₁, hc₁, hv₁, hw₁, r₁, hr₁, hD₁⟩ :=
    hK₀.exists_regularStory hp hp' hV hVc hW (.inl ⟨rfl, rfl⟩) hg (by simpa using h₁) es hm₁
  obtain ⟨X₂, _, _, _, _, _, Pm₂, Pp₂, E₂, u₂, f₂, hc₂, hv₂, hw₂, r₂, hr₂, hD₂⟩ :=
    hK₁.exists_regularStory hp hp' hV hVc hW₂ (.inr ⟨rfl, hstat⟩) hg (by simpa using h₂) es hm₂
  obtain ⟨D₁, hrad₁, hδ₁⟩ := hD₁ (min r₁ r₂) (lt_min hr₁ hr₂)
  obtain ⟨D₂, hrad₂, hδ₂⟩ := hD₂ (min r₁ r₂) (lt_min hr₁ hr₂)
  obtain ⟨C₁⟩ := D₁.nonempty_clock hp
  obtain ⟨C₂, G', hG⟩ := D₂.exists_clock hp hV hm₂.1 hw₂ (by rw [h₂]; exact one_ne_zero)
    (hK₁.eventually_translate hstat h₂)
  have key := RegularStory.exists_near_pair (S := H.above htop) C₁ C₂ hp hV
    (hrad₂ ▸ hδ₁.trans (min_le_right _ _)) (hrad₁ ▸ hδ₂.trans (min_le_left _ _)) hw₁ hw₂ hm₁.1
    hm₂.1 hn hW hW₂ (fun r => ⟨hW.toIsAngularField, hW.ne_zero_support⟩) he
  rw [List.take_append_drop] at key
  have half : Tendsto (fun a : ℝ => a / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hnear : ∀ {a ε : ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)},
      IsNearPair v₁ v₂ (-(a / 2)) (a / 2) ε (translate (- -(a / 2)) u) ↔
        IsNearPair v₁ v₂ 0 a ε u :=
    isNearPair_translate_iff (by ring) (by ring)
  have hclock : ∀ (a : ℝ) (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      shiftForm (a / 2) (arcForm (translate (- -(a / 2)) u)) = shiftForm a (arcForm u) :=
    fun a u => by
      rw [Orbits.arcForm_translate, Orbits.shiftForm_shiftForm, neg_neg, add_halves]
  refine Orbits.exists_isEnd_above hne (apply_topPoint_eq_bottomPoint (S := H.above htop)
    (isSimpleCurve_of_isCurve hc₁) hw₁ (isSimpleCurve_of_isCurve hc₂) hw₂).1 hG (fun ε hε => ?_) ?_
  · filter_upwards [half.eventually (key.1 ε hε)] with a ⟨w, hw, _, h0⟩
    obtain ⟨u, rfl⟩ := (shiftEquiv H _ x y n ρs (-(a / 2))).surjective w
    exact ⟨u, hnear.1 hw, hclock a u.1 ▸ h0⟩
  · refine key.2.imp fun ε h =>
      ⟨h.1, (half.eventually h.2).mono fun a ha u u' hu hu' h0 h0' => ?_⟩
    exact (shiftEquiv H _ x y n ρs (-(a / 2))).injective (ha _ _ (hnear.2 hu) (hnear.2 hu')
      (Subsingleton.elim _ _) ((congrArg C₂.G (hclock a u.1)).trans h0) (Subsingleton.elim _ _)
      ((congrArg C₂.G (hclock a u'.1)).trans h0'))

end TwistedDiagram.IsRegularStructure

end BorderedFloer.Isotopy
