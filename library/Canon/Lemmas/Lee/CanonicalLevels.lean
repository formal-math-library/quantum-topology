/-
Canonical classes of Lee homology on diagrams related by moves, and their levels.
-/
import Canon.Lemmas.Diagram.PlaneCodeChain
import Canon.Lemmas.Khovanov.FilteredRankBound
import Canon.Lemmas.Lee.LinkingHeights
import Canon.Lemmas.Lee.TrackedInvariance

/-!
# The levels of canonical classes

Two codes of plane diagrams that are related by moves which keep the numbering of the curves have
their canonical classes on the oriented states in the same terms of the filtrations of Lee
homology.  Canonical classes of one homological degree that all lie in one term are independent,
so they are at most as many as the Khovanov groups above that level have dimensions.

## Main results

* `KhovanovB.leeCanonical_mem_leeFiltration_iff_of_numberedEquivalent`: the levels correspond.
* `KhovanovB.card_le_sum_finrank_homology_of_leeCanonical`: the count above a level.
-/

namespace KhovanovB

open Diagram Diagram.PD Module

/-- **The levels of canonical classes are invariant.**  For codes of two plane diagrams related by
moves that keep the numbering of the curves, the canonical classes on the two oriented states lie
in the same terms of the filtrations. -/
theorem leeCanonical_mem_leeFiltration_iff_of_numberedEquivalent {n : ℕ} {Q Q' : PD}
    {o : Q.Orientation} {o' : Q'.Orientation} {D D' : PlaneDiagram n} (hQ : Q.Presents o D)
    (hQ' : Q'.Presents o' D') (h : D.NumberedEquivalentWithin Set.univ D')
    (x : {x : EnhancedState Q // x.IsAlternating}) (hx : x.1.state = Q.orientedState o)
    (y : {y : EnhancedState Q' // y.IsAlternating}) (hy : y.1.state = Q'.orientedState o')
    (m : ℤ) :
    leeCanonical Q.isPlanar x ∈ leeFiltration Q o m ↔
      leeCanonical Q'.isPlanar y ∈ leeFiltration Q' o' m := by
  obtain ⟨comp, par, hm⟩ := hQ
  obtain ⟨comp', par', hm'⟩ := hQ'
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨e', he'⟩ := hm'.exists_componentEquiv
  have hℓ : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
  have hX : D.IsCodeOf Fin.val ⟨Q, o, Fin.val ∘ e, hℓ.comp e.injective⟩ :=
    ⟨comp, par, hm, fun d => congrArg Fin.val (he d), e.surjective.range_comp Fin.val⟩
  have hY : D'.IsCodeOf Fin.val ⟨Q', o', Fin.val ∘ e', hℓ.comp e'.injective⟩ :=
    ⟨comp', par', hm', fun d => congrArg Fin.val (he' d), e'.surjective.range_comp Fin.val⟩
  obtain ⟨Φ, γ, hfilt, -, -, c, hc, hΦ⟩ := exists_isMonomialAlong_of_trackedChain
    (hX.trackedChain hℓ h hY) Q.isPlanar Q'.isPlanar x y hx hy
  exact (hfilt m _).trans (by rw [hΦ, Submodule.smul_mem_iff _ hc])

/-- **Canonical classes above a level.**  Canonical classes of one homological degree in the term
`a` of the filtration are at most as many as the rational Khovanov groups of that degree and of
quantum degree at least `a` have dimensions, `M` being a bound of the quantum degrees. -/
theorem card_le_sum_finrank_homology_of_leeCanonical {Q : PD} {o : Q.Orientation} {i a M : ℤ}
    (S : Finset {x : EnhancedState Q // x.IsAlternating})
    (hdeg : ∀ x ∈ S, leeCanonical Q.isPlanar x ∈ leeHomologyDegree Q o i)
    (hlevel : ∀ x ∈ S, leeCanonical Q.isPlanar x ∈ leeFiltration Q o a)
    (hM : ∀ x : EnhancedState Q, x.qDegree
      + ((Finset.univ.filter fun c => Q.sign o c = 1).card : ℤ)
      - 2 * ((Finset.univ.filter fun c => Q.sign o c = -1).card : ℤ) ≤ M) :
    S.card ≤ ∑ j ∈ Finset.Icc a M, finrank ℚ (homology ℚ Q o i j) := by
  classical
  let v : S → LeeHomology Q := fun x => leeCanonical Q.isPlanar x.1
  have hli : LinearIndependent ℚ v := by
    refine LinearIndependent.of_comp (leeCoordEquiv Q.isPlanar).toLinearMap ?_
    have h : (leeCoordEquiv Q.isPlanar).toLinearMap ∘ v =
        (fun y => (Pi.basisFun ℚ {y : EnhancedState Q // y.IsAlternating}) y) ∘ Subtype.val := by
      funext x
      simp only [Function.comp_apply, v, LinearEquiv.coe_coe, leeCoordEquiv_leeCanonical,
        Pi.basisFun_apply]
    rw [h]
    exact (Pi.basisFun ℚ _).linearIndependent.comp _ Subtype.val_injective
  calc S.card = finrank ℚ ↥(Submodule.span ℚ (Set.range v)) := by
        rw [finrank_span_eq_card hli, Fintype.card_coe]
    _ ≤ finrank ℚ ↥(leeHomologyDegree Q o i ⊓ leeFiltration Q o a) :=
        Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun x =>
          Submodule.mem_inf.2 ⟨hdeg x.1 x.2, hlevel x.1 x.2⟩))
    _ ≤ _ := finrank_leeHomologyDegree_inf_leeFiltration_le Q o hM

end KhovanovB
