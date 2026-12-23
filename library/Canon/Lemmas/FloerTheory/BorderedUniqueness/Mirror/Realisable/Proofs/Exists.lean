/-
Codes read off analytic diagrams of the torus are realisable.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Potentials
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Proofs.Picture
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realisable.Proofs.Planar
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Code

/-!
# Codes of diagrams are realisable

A loop code read off an analytic diagram of the torus, in which the regions other than that of the
base point are discs with corners, is realisable.  The complements of the two families are
connected, which connects the code, and the potentials off the β-circles give the other half of
the count of faces.

## Main results

* `FloerTheory.BorderedUniqueness.isRealisableCode_of_isBorderedCodeAt`: the theorem.
-/

noncomputable section

open Set Finset Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.AnalyticDiagramTest

namespace FloerTheory.BorderedUniqueness

variable {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}

/-- **The code of an analytic diagram is realisable**, if it is a loop code and the regions off
that of the base point are discs with corners. -/
theorem isRealisableCode_of_isBorderedCodeAt (hγ : IsLoopPair H γ)
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)
    (hL : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hdisc : ∀ y ∈ univ \ (H.alphaSet ∪ H.betaSet),
      w ∉ region univ (H.alphaSet ∪ H.betaSet) y →
        Nonempty (region univ (H.alphaSet ∪ H.betaSet) y ≃ₜ Metric.ball (0 : ℂ) 1) ∧
          ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y) :
    IsRealisableCode p₀ edge low up P := by
  classical
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  obtain ⟨c', strip, side, hcorner, hpic⟩ := exists_isCodePicture hγ h
  set K := diagramCurve H γ
  set own := endCurve p₀ low up
  have hΓ : curvePoints K = H.alphaSet ∪ H.betaSet := by
    rw [curvePoints_diagramCurve, hγ.union_eq, iUnion_range_upperCircles]
  have hregion : ∀ y, region univ (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (curvePoints K)ᶜ y := fun y => by
    rw [hΓ, region, ← compl_eq_univ_sdiff]
  simp only [hregion] at hdisc
  set d₀ : Fin m × ZMod 4 := (p₀, 0)
  have hcorner' : ∀ d (y : H.Surface),
      cornerSet (c d.1) d.2 ⊆ connectedComponentIn (curvePoints K)ᶜ y →
        cornerRegion K c' d = connectedComponentIn (curvePoints K)ᶜ y := fun d y hd => by
    have hm := mem_image_of_mem (c' d.1).symm (middle_mem_sector d.2)
    rw [hcorner] at hm
    exact (connectedComponentIn_eq (hd hm)).symm
  obtain ⟨h7, hP⟩ := h.2.2.2.2.2.2
  simp only [hγ.union_eq, iUnion_range_upperCircles, hregion] at h7 hP
  have hw₀ : cornerRegion K c' d₀ = connectedComponentIn (curvePoints K)ᶜ w := hcorner' d₀ w h7
  have hmem : ∀ d, d ∈ P ↔ cornerRegion K c' d = cornerRegion K c' d₀ := fun d => by
    rw [hP d, hw₀]
    refine ⟨hcorner' d w, fun e => ?_⟩
    rw [← e, ← hcorner]
    exact hpic.corner_subset_region d
  have hreg : ∀ y ∉ curvePoints K, y ∈ cornerRegion K c' d₀ ∨
      ∃ d, y ∈ cornerRegion K c' d ∧
        Nonempty (cornerRegion K c' d ≃ₜ Metric.ball (0 : ℂ) 1) := by
    intro y hy
    by_cases hw : w ∈ connectedComponentIn (curvePoints K)ᶜ y
    · left
      rw [hw₀, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hy
    · obtain ⟨hd, d, hdc⟩ := hdisc y ⟨mem_univ y, hΓ ▸ hy⟩ hw
      rw [hregion, ← hcorner' d y hdc] at hd
      exact .inr ⟨d, hcorner' d y hdc ▸ mem_connectedComponentIn hy, hd⟩
  -- the two families
  have hα : (⋃ k ∈ Set.range Sum.inl, Set.range (K k)) = H.alphaSet := by
    rw [biUnion_range, ← hγ.union_eq]
    simp only [K, diagramCurve, Set.iUnion_sum, Sum.elim_inl, Sum.elim_inr]
  have hβ : (⋃ k ∈ Set.range Sum.inr, Set.range (K k)) = H.betaSet := by
    rw [biUnion_range, ← iUnion_range_upperCircles]
    rfl
  have hownA : ∀ d, own d ∈ Set.range Sum.inl ↔ IsAlphaEnd p₀ d := fun d => by
    by_cases hd : IsAlphaEnd p₀ d <;> simp [own, endCurve, hd]
  have hownB : ∀ d, own d ∈ Set.range Sum.inr ↔ ¬IsAlphaEnd p₀ d := fun d => by
    by_cases hd : IsAlphaEnd p₀ d <;> simp [own, endCurve, hd]
  have hkill : ∀ J : Jump m H.Surface, J.IsConsistent edge pt K →
      (∀ k ∈ Set.range Sum.inr,
        FloerAnalysis.Killed (J.cocycle K edge pt c' strip side) (Set.range (K k))) →
      FloerAnalysis.Killed (J.cocycle K edge pt c' strip side)
        (⋃ k ∈ Set.range Sum.inr, Set.range (K k))ᶜ := fun J hJ hk => by
    rw [hβ]
    exact killed_compl_betaSet H (J.isLocalCocycle_cocycle hpic hJ) fun j => hk _ ⟨j, rfl⟩
  have hface : ∀ {d}, d ∈ P ↔ cornerRegion K c' d = cornerRegion K c' d₀ := fun {d} => hmem d
  -- connected complements
  have hcompl : ∀ s : Set _, IsPreconnected (⋃ k ∈ s, Set.range (K k))ᶜ →
      ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) → (∀ d, R (faceNext edge d) ↔ R d) →
        (∀ d, own d ∉ s → (R (edge d) ↔ R d)) → ∀ d, R d := fun s hs R hR hf he =>
    hpic.forall_of_isPreconnected hreg s hs R (fun d hd => hR d (hface.2 hd)) hf he
  have halpha : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) →
      (∀ d, R (faceNext edge d) ↔ R d) → (∀ d, ¬IsAlphaEnd p₀ d → (R (edge d) ↔ R d)) →
        ∀ d, R d := fun R hR hf he =>
    hcompl (Set.range Sum.inl) (hα ▸ H.connected.1.isPreconnected) R hR hf
      fun d hd => he d fun h' => hd ((hownA d).2 h')
  -- circles
  have hcirc : ∀ d e, own e = own d →
      ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1 := fun d e he =>
    hpic.exists_iterate d (he ▸ hpic.pt_mem_range e)
  have hbeta : ∀ d e, ¬IsAlphaEnd p₀ d → ¬IsAlphaEnd p₀ e → up e.1 = up d.1 →
      ∃ k : ℕ, ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d).1 = e.1 := fun d e hd he hue =>
    hcirc d e (by simp [own, endCurve, hd, he, hue])
  have hlow : ∀ i, ∃ p, p ≠ p₀ ∧ low p = Sum.inl i := fun i => by
    obtain ⟨d, hd⟩ := hpic.exists_own_of_notMem hkill hreg
      (k := Sum.inl (Sum.inl i)) (by simp)
    have hA : IsAlphaEnd p₀ d := (hownA d).1 ⟨_, hd.symm⟩
    simp only [own, endCurve, hA, if_true, Sum.inl.injEq, alphaLabel] at hd
    by_cases hp : d.1 = p₀
    · simp [hp] at hd
    · exact ⟨d.1, hp, by simpa [hp] using hd⟩
  -- the count
  have hle₁ := faces_card_add_le hL.edge_edge hL.isAlphaEnd_edge hL.edge_ne hL.alphaLabel_edge
    hL.faceNext_mem hlow halpha
  have hle₂ := add_card_le_faces_card_add hL.edge_edge hL.isAlphaEnd_edge hL.edge_ne (P := P) hbeta
    fun z hz hflux => by
      obtain ⟨v, hv, hv0, hvz⟩ :=
        hpic.exists_faceFunction hkill hL.isAlphaEnd_edge hownB (d₀ := d₀) hz hflux
      exact ⟨v, hv, fun d hd => hv0 d (hface.1 hd), hvz⟩
  set U := (Finset.univ.filter (· ≠ p₀)).image up with hU
  have hcard : U.card ≤ H.alphaCount + 1 := (Finset.card_le_univ U).trans (Fintype.card_fin _).le
  exact
    { toIsLoopCode := hL
      up_edge := hup
      alpha_circle := fun d e hd he hde => hcirc d e (by simp [own, endCurve, hd, he, hde])
      beta_circle := hbeta
      exists_low := hlow
      exists_up := fun j => by
        have hall : U = Finset.univ := Finset.eq_univ_of_card U (by rw [Fintype.card_fin]; omega)
        obtain ⟨p, hp, hpj⟩ := Finset.mem_image.1 (hall.ge (Finset.mem_univ j))
        exact ⟨p, (Finset.mem_filter.1 hp).2, hpj⟩
      alpha_complement := halpha
      beta_complement := fun R hR hf he =>
        hcompl (Set.range Sum.inr) (by rw [hβ]; exact Strips.isPreconnected_compl_betaSet H) R hR hf
          fun d hd => he d (by_contra fun h' => hd ((hownB d).2 h'))
      genus_eq := by omega }

end FloerTheory.BorderedUniqueness

end
