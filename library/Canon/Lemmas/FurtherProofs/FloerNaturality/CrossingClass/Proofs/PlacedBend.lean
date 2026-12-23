/-
A placed stabilisation with its new circles is the image of a standard bend with its two circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.BallIdentity
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.DiagramPair
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.BendPair
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.ChartPair
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.Proofs.EdgeIsBend

/-!
# The new circles of a placed stabilisation

The new side of a placed stabilisation is a bend of the old side up to an isotopy in a chart.  The
two circles of the bend and the new circles of the stabilisation are pairs with discs in the
sides, so a further diffeomorphism with support in the chart carries the ones to the others.  Both
maps keep every `Spin^c` structure.

## Main results

* `FurtherProofs.CrossingClass.exists_bend_of_isPlacedBy`.
-/

noncomputable section

open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.BendLevel
  FurtherTheory.FloerNaturality FurtherProofs.StabilisationBall
open scoped Manifold ContDiff

namespace FurtherProofs.CrossingClass

private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1),
    TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) x}
  {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **The new circles of a placed stabilisation.**  A diffeomorphism which keeps every `Spin^c`
structure carries a bend of the old side, in a chart off a given part of the old surface, to the new
side, and the circles of the bend to the new circles. -/
theorem exists_bend_of_isPlacedBy (hp : K.IsPlacedBy ε D' J' h) {i j : Fin (D'.genus + 1 - 1)}
    {q : D'.Surface} (hq : range (D'.lower i) ∩ range (D'.upper j) = {q})
    (hij : Disjoint (D'.inclusion '' (range (D'.lower i) ∪ range (D'.upper j)))
      (D.inclusion '' (K.chart.symm '' closedBall 0 1)ᶜ)) {C : Set D.Surface} (hC : IsCompact C)
    (hCK : Disjoint (K.chart.symm '' closedBall 0 1) C) :
    ∃ (ψ : OpenPartialHomeomorph X.carrier Space) (V : Set X.carrier)
      (Φ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier), IsBendIn ψ (interior D.lowerBody) V ∧
      Disjoint ψ.source (D.inclusion '' C) ∧ (∀ s, IsCarriedBy Φ s s) ∧ (∀ x ∉ ψ.source, Φ x = x) ∧
      Φ '' closure V = D'.lowerBody ∧ Φ '' Vᶜ = D'.upperBody ∧
      Φ '' (ψ.symm '' range (ovalLoop 1 1)) = D'.inclusion '' range (D'.lower i) ∧
      Φ '' (ψ.symm '' range (ovalLoop (-1) 2)) = D'.inclusion '' range (D'.upper j) := by
  have hD := D.isDiagram.complexStructure
  obtain ⟨k, hk, hkl, hku, hki, -⟩ := exists_isFreeSplitting_sides D
  obtain ⟨k', hk', hkl', hku', hki', -⟩ := exists_isFreeSplitting_sides D'
  obtain ⟨B, -, hdisc, H⟩ := exists_isGenusChart_of_isPlacedBy hp hk hkl hku hk' hkl' hku'
  obtain ⟨ψ, κ, hψ, hψC, hnew⟩ := H (D.inclusion '' C)ᶜ
    (hC.image hD.contMDiff.continuous).isClosed.isOpen_compl fun x hx hxC => by
      obtain ⟨y, hy, rfl⟩ := hxC
      obtain ⟨z, hz, hzy⟩ := hdisc.le ⟨hx, mem_range_self y⟩
      exact disjoint_left.1 hCK hz (hD.isEmbedding.injective hzy ▸ hy)
  obtain ⟨ψ', V, Φ, L, hψ', ht', hV, hL, hLψ, hΦ, hΦV⟩ := hψ.exists_isBendIn hk'
  have hsplit := D'.isDiagram.isPointed.isHeegaardSplitting
  have hi' : interior D'.lowerBody = {x | k' x < 0} := ext hki'
  have hlow : Φ 1 '' closure V = D'.lowerBody := by
    rw [← (MOV.closure_interior_fst (M := X.toClosed) hsplit).1, hi', ← hΦV]
    exact (Φ 1).toHomeomorph.image_closure V
  have hupp : Φ 1 '' Vᶜ = D'.upperBody := by
    refine (image_compl_eq (f := Φ 1) (Φ 1).bijective).trans (ext fun x => ?_)
    rw [hΦV, mem_compl_iff, mem_ofPred_eq, not_lt, hku']
  -- the two pairs
  have P₁ := (isDiscPair_bend hV.mem_maximalAtlas ht' fun x hx => (hV.mem_iff x hx).2).image (Φ 1)
  rw [hlow, hupp] at P₁
  have hΦψ : ∀ x ∈ ψ.source, Φ 1 x ∈ ψ.source := fun x hx => by
    by_contra hn
    have h1 : Φ 1 x = x := (Φ 1).injective (hΦ.eq_of_notMem 1 (Φ 1 x) fun h => hn (hLψ h))
    exact hn (h1.symm ▸ hx)
  have hs₁ : ∀ y, ψ'.symm y ∈ ψ.source := fun y => hψ' ▸ ψ'.map_target (ht' ▸ mem_univ y)
  obtain ⟨R, hκ⟩ := hψ.exists_isFlatOutside
  obtain ⟨Θ, L', hL', hL'ψ, hΘ, hΘA, hΘB, hΘa, hΘb⟩ := exists_diffeomorph_of_flatChart
    hψ.mem_maximalAtlas hψ.target_eq hκ hsplit.isClosed_fst hsplit.isClosed_snd
    (fun x hx => by rw [hkl', ← not_lt, ← not_lt, (hψ.sign_iff x hx).2])
    (fun x hx => by rw [hku', ← not_lt, ← not_lt, (hψ.sign_iff x hx).1]) hψ.hasGenus P₁
    (union_subset (range_subset_iff.2 fun u => hΦψ _ (hs₁ _))
      (range_subset_iff.2 fun u => hΦψ _ (hs₁ _))) (isDiscPair_diagram D' hq) (by
        rw [range_comp, range_comp, ← image_union]
        exact fun x hx => hnew ⟨image_subset_range _ _ hx, disjoint_left.1 hij hx⟩)
  have hout : ∀ x ∉ L ∪ L', (Φ 1).trans Θ x = x := fun x hx => by
    have h1 : Φ 1 x = x := hΦ.eq_of_notMem 1 x fun h => hx (.inl h)
    exact (congrArg Θ h1).trans (hΘ x fun h => hx (.inr h))
  have himg : ∀ S : Set X.carrier, (Φ 1).trans Θ '' S = Θ '' (Φ 1 '' S) := fun S =>
    (image_image Θ (Φ 1) S).symm
  refine ⟨ψ', V, (Φ 1).trans Θ, (show interior D.lowerBody = {x | k x < 0} from ext hki) ▸ hV,
    hψ' ▸ disjoint_left.2 hψC, isCarriedBy_self_of_eqOn_compl_isCompact hψ.mem_maximalAtlas
      hψ.target_eq (hL.union hL') (union_subset hLψ hL'ψ) hout,
    fun x hx => hout x fun h => hx (hψ' ▸ union_subset hLψ hL'ψ h), by rw [himg, hlow, hΘA],
    by rw [himg, hupp, hΘB], ?_, ?_⟩
  · rw [himg, ← range_comp, ← range_comp, hΘa, range_comp]
  · rw [himg, ← range_comp, ← range_comp, hΘb, range_comp]

end FurtherProofs.CrossingClass

end
