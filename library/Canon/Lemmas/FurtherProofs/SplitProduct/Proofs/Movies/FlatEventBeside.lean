/-
A flat piece beside a far still link.
-/
import Canon.Lemmas.FurtherNotions.CobordismSign
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.BesideSurface
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.EventUnion
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.FlatBeside
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.Retime

/-!
# Flat events beside far still links

Beside a link far enough to the left a flat piece over a disc right of the axis is a flat piece of
the union: the piece put between two products, run through by the clock of that sandwich.  The still
link adds annuli to the surface, so the sign of the piece stays.

## Main results

* `FurtherProofs.SplitProduct.sign_of_still`: a still link beside a cobordism keeps its sign.
* `FurtherProofs.SplitProduct.exists_isFlatEvent_beside`: **the flat piece beside the link.**
-/

open Set AlgebraicTopology GlFoam FoamCat Knot FloerLinks FloerLinks.EventValues
  Lasagna.GlTwo FurtherNotions.CobordismSign
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {Y Y' : DrawnLink} {E : LinkCobordism Y.link Y'.link}
  {U : Set (ℝ × ℝ)}

/-- A still link beside a cobordism does not change its sign. -/
theorem sign_of_still {l m m' : ℕ} {L : Link (𝓡 3) R3 l} {K : Link (𝓡 3) R3 m}
    {K' : Link (𝓡 3) R3 m'} {hd : ∀ i j s t, L i s ≠ K j t} {hd' : ∀ i j s t, L i s ≠ K' j t}
    {S : LinkCobordism (L.append K hd) (L.append K' hd')} {E : LinkCobordism K K'}
    (hS : S.carrier = (LinkCobordism.cylinder L).carrier ∪ E.carrier)
    (hE : ∀ p ∈ E.carrier, p.1 ∉ L.carrier) : sign S = sign E := by
  obtain ⟨_, h₁⟩ := (LinkCobordism.cylinder L).exists_isHomologyFinite_surface
  obtain ⟨_, h₂⟩ := E.exists_isHomologyFinite_surface
  have hχ : eulerCharacteristic S.surface = eulerCharacteristic E.surface := by
    rw [show S.surface = (LinkCobordism.cylinder L).surface ∪ E.surface from
        (congrArg (· ∩ _) hS).trans (union_inter_distrib_right _ _ _),
      ExoticSurfaces.eulerCharacteristic_union (A := (LinkCobordism.cylinder L).surface)
        (B := E.surface) (LinkCobordism.cylinder L).isCompact' E.isCompact'
        (disjoint_left.2 fun p hp hp' => hE p hp'.1 hp.1) h₁ h₂]
    have ⟨_, _, hf⟩ := isTrack_cylinder ⟨l, L⟩
    rw [eulerCharacteristic_track hf, zero_add]
  rw [sign, sign, hχ, Nat.cast_add, Nat.cast_add]
  congr 2
  ring

/-- **A flat piece beside a far still link.**  The union of the event with the still link is
isotopic to a flat event whose map is the map of the piece on the right factor, with the sign of
the event. -/
theorem exists_isFlatEvent_beside {d : ℤ} {T : LocalTerm N}
    {F : GradedChainMap N Y.diagram Y'.diagram d} {z₀ : ℝ} {H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hF : IsFlatMap U T F) (heq : EqOn Y.chart Y'.chart (interior U)ᶜ)
    (hH : Continuous fun p : ℝ × (ℝ × ℝ) => H p.1 p.2)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (H t) Y.chart (interior U)ᶜ)
    (hH₀ : EqOn (H 0) Y.chart (diagramSupport Y.diagram))
    (hH₁ : EqOn (H 1) Y'.chart (diagramSupport Y'.diagram))
    (hstill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∉ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x ∈ Y.link.carrier))
    (hpiece : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, planeProj x ∈ Y.chart '' U →
      ((x, t) ∈ E.carrier ↔ x 2 = z₀ ∧ ∃ q ∈ U, H t q = planeProj x ∧ (q, t) ∈ T.support))
    (hpos : ∀ p ∈ diagramSupport Y.diagram ∪ diagramSupport Y'.diagram ∪ U, 0 < p.1) :
    ∃ (b : ℝ) (E' : LinkCobordism Y.link Y'.link), E.IsotopicB E' ∧
      (∀ p ∈ E'.carrier, b < p.1 0) ∧ ∀ X : DrawnLink, (∀ x ∈ X.link.carrier, x 0 < b) →
      (∀ e, (X.diagram.tail e).1 < 0) →
      (∀ {D₂ E₂ : DrawnDiagram} (B : Beside X.diagram Y.diagram D₂)
        (B' : Beside X.diagram Y'.diagram E₂),
          ∃ G : GradedChainMap N D₂ E₂ d, B.ActsOnRight B' F G) →
        ∃ (Z : EventUnion Y Y' U X)
          (S : LinkCobordism Z.first.toDrawnLink.link Z.last.toDrawnLink.link)
          (B : Beside X.diagram Y.diagram Z.first.diagram)
          (B' : Beside X.diagram Y'.diagram Z.last.diagram)
          (G : GradedChainMap N Z.first.toDrawnLink.diagram Z.last.toDrawnLink.diagram d),
          IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y'.link⟩)
              (U := ⟨_, Z.first.toDrawnLink.link⟩) (U' := ⟨_, Z.last.toDrawnLink.link⟩) S
              (LinkCobordism.cylinder X.link) E' ∧
          IsFlatEvent N k Z.first.toDrawnLink Z.last.toDrawnLink S (sign E • G.homologyMap k) ∧
            B.ActsOnRight B' F G := by
  have hF' := hF
  obtain ⟨m, hA, -⟩ := hF'
  have hright : U ⊆ {p | 0 < p.1} := fun p hp => hpos p (.inr hp)
  obtain ⟨δ₁, hδ₁, hclock⟩ := exists_sandwichTime E
  obtain ⟨δ₀, hδ₀, hflat⟩ := Beside.exists_isFlatMap hright hF
  obtain ⟨b₀, hbU, hZ⟩ := exists_eventUnion hA.2.1 hpos heq
  set δ := min δ₀ δ₁
  have hδ : δ ∈ Ioo (0 : ℝ) (1 / 8) := ⟨lt_min hδ₀.1 hδ₁, (min_le_left _ _).trans_lt hδ₀.2⟩
  obtain ⟨E', hiso, hE'⟩ := hclock δ hδ (min_le_right _ _)
  obtain ⟨c, hc⟩ := exists_levels_bound (L := ⟨_, Y.link⟩) (L' := ⟨_, Y'.link⟩) E'
  set b := min b₀ c
  have hbE' : ∀ p ∈ E'.carrier, b < p.1 0 := fun p hp => (min_le_right _ _).trans_lt (hc p hp)
  refine ⟨b, E', hiso, hbE', fun X hX hXd hmap => ?_⟩
  obtain ⟨Z⟩ := hZ X (fun x hx => (hX x hx).trans_le (min_le_left _ _)) hXd
  obtain ⟨B⟩ := exists_beside Z.besideFirst.sideBySide X.uncoloured Y.uncoloured Z.first.uncoloured
  obtain ⟨B'⟩ := exists_beside Z.besideLast.sideBySide X.uncoloured Y'.uncoloured Z.last.uncoloured
  obtain ⟨G, hG⟩ := hmap B B'
  obtain ⟨T', hT', hsupp⟩ := hflat B B' G hG.1 hG.2
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, sandwichLevel δ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    obtain ⟨h₀, h₁⟩ := sandwichLevel_ends hδ
    have hm := (strictMono_sandwichLevel hδ.1).monotone
    exact ⟨h₀ ▸ hm ht.1, h₁ ▸ hm ht.2⟩
  obtain ⟨S, hS⟩ := Z.exists_cobordism E' hX hbE'
  refine ⟨Z, S, B, B', G, hS, ?_, hG⟩
  -- off the disc the placement is that of the union, on it the given one
  have hoff : ∀ p ∉ interior U, Y.chart.symm (Z.first.chart p) ∉ interior U := fun p hp hq => by
    have e := Z.eqOn_first (interior_subset hq)
    rw [Y.chart.apply_symm_apply] at e
    exact hp (Z.first.chart.injective e ▸ hq)
  have hon : ∀ p ∈ U, Y.chart.symm (Z.first.chart p) = p := fun p hp => by
    rw [Z.eqOn_first hp, Y.chart.symm_apply_apply]
  have hgen : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ interior U,
      H t (Y.chart.symm (Z.first.chart p)) = Z.first.chart p := fun t ht p hp => by
    rw [hout t ht (hoff p hp), Y.chart.apply_symm_apply]
  have hmemY : ∀ {D'' : DrawnDiagram} {W : DrawnLink}, IsSideBySide X.diagram W.diagram D'' →
      ∀ p ∈ U, p ∈ diagramSupport D'' → p ∈ diagramSupport W.diagram := fun hs p hpU hp => by
    rw [diagramSupport_of_isSideBySide hs] at hp
    refine hp.resolve_left fun hpX => ?_
    have h₁ : p.1 < 0 := support_subset_of_tail (H := {q | q.1 < 0})
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0) hXd hpX
    have h₂ : 0 < p.1 := hright hpU
    exact lt_asymm h₁ h₂
  rw [(sign_congr hiso).trans (sign_of_still (hd := Z.disjointFirst) (hd' := Z.disjointLast) hS.1
    fun p hp hpX => lt_asymm (hbE' p hp) (hX _ hpX)).symm]
  refine ⟨U, T', d, G, z₀,
    fun t => Z.first.chart.trans (Y.chart.symm.trans (H (sandwichLevel δ t))), hT', rfl,
    Z.eqOn_outside, ?_, fun t ht p hp => hgen _ (hI t ht) p hp, fun p hp => ?_, fun p hp => ?_,
    fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · show Continuous fun q : ℝ × (ℝ × ℝ) =>
      H (sandwichLevel δ q.1) (Y.chart.symm (Z.first.chart q.2))
    exact hH.comp (((continuous_sandwichLevel δ).comp continuous_fst).prodMk
      (Y.chart.symm.continuous.comp (Z.first.chart.continuous.comp continuous_snd)))
  · show H (sandwichLevel δ 0) (Y.chart.symm (Z.first.chart p)) = Z.first.chart p
    rw [(sandwichLevel_ends hδ).1]
    by_cases hpU : p ∈ interior U
    · have hU := interior_subset hpU
      rw [hon p hU, hH₀ (hmemY Z.besideFirst.sideBySide p hU hp), Z.eqOn_first hU]
    · exact hgen 0 ⟨le_rfl, zero_le_one⟩ p hpU
  · show H (sandwichLevel δ 1) (Y.chart.symm (Z.first.chart p)) = Z.last.chart p
    rw [(sandwichLevel_ends hδ).2]
    by_cases hpU : p ∈ interior U
    · have hU := interior_subset hpU
      rw [hon p hU, hH₁ (hmemY Z.besideLast.sideBySide p hU hp), Z.eqOn_last hU]
    · rw [hgen 1 ⟨zero_le_one, le_rfl⟩ p hpU, Z.eqOn_outside hpU]
  · rw [Z.besideFirst.carrier_eq, hS.1]
    refine or_congr Iff.rfl ((hE' t ht x).trans ?_)
    exact hstill _ (hI t ht) x (Z.image_disc ▸ hx)
  · rw [Z.image_disc] at hx
    have hnX : x ∉ X.link.carrier := fun hxX => by
      obtain ⟨q, hq, e⟩ := hx
      have h₁ := hbU q hq
      rw [e] at h₁
      exact lt_asymm ((hX x hxX).trans_le (min_le_left _ _)) h₁
    rw [hS.1]
    refine (or_iff_right (show ¬(x, t) ∈ (LinkCobordism.cylinder X.link).carrier from hnX)).trans
      (((hE' t ht x).trans (hpiece _ (hI t ht) x hx)).trans
        (and_congr_right fun _ => exists_congr fun q => and_congr_right fun hq => ?_))
    rw [hsupp δ hδ (min_le_left _ _)]
    show _ ↔ H (sandwichLevel δ t) (Y.chart.symm (Z.first.chart q)) = _ ∧ _
    rw [hon q hq]
    rfl

end FurtherProofs.SplitProduct

end
