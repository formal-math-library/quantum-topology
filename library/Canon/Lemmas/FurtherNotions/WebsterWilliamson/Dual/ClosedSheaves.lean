import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExactDirectImages

/-!
# Direct images from a closed substack and sheafification

The charts of a quotient stack restrict to charts of a closed substack. A presheaf on these charts
without sections on empty charts gives a presheaf on the charts of the stack. Its sheaf is the
direct image of the sheaf of the given presheaf.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.nonempty_presheafToSheaf_closedChart_iso`
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.Equations

open Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {E : Equations S} {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- The coverings of the closed part of a chart come from coverings of the chart, up to charts with
an empty closed part. -/
theorem exists_mem_etaleTopology {p : Chart S F} {T : Sieve ((E.closedChart F).obj p)}
    (hT : T ∈ etaleTopology E.closedStack F _) :
    ∃ T' ∈ etaleTopology S F p, ∀ ⦃q⦄ (f : q ⟶ p), T' f → T ((E.closedChart F).map f) ∨
      ⊥ ∈ etaleTopology E.closedStack F ((E.closedChart F).obj q) := by
  let T' : Sieve p :=
    { arrows q f := T ((E.closedChart F).map f) ∨ E.ideal q.point = ⊤
      downward_closed {q r f} hf g := by
        refine hf.imp (fun h ↦ ?_) fun h ↦ ?_
        · rw [Functor.map_comp]
          exact T.downward_closed h _
        · rw [← E.map_ideal_point g, h, Ideal.map_top] }
  refine ⟨T', fun P ↦ ?_, fun q f h ↦ h.imp_right fun h Q ↦ ?_⟩
  · by_cases hP : E.ideal p.point ≤ P.asIdeal
    · obtain ⟨P', rfl⟩ := exists_comap_quotientMk_eq hP
      obtain ⟨r, g, hg, hg', Q, rfl⟩ := hT P'
      obtain ⟨q, f, h, hf, hP, e⟩ := E.exists_isEtale_closedChart hg' Q rfl
      exact ⟨q, f, .inl (e ▸ T.downward_closed hg h), hf, hP⟩
    · obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
      let A := Localization.Away c
      have : Algebra.Etale p.ring A := .of_isLocalizationAway c
      exact ⟨p.ofEtale A, p.ofEtaleMap A, .inr (Ideal.eq_top_of_isUnit_mem _
        ((E.map_ideal_point (p.ofEtaleMap A)).le (Ideal.mem_map_of_mem (p.ofEtaleMap A).algHom hc))
          (IsLocalization.Away.algebraMap_isUnit (S := A) c)), p.isEtale_ofEtaleMap A,
        (PrimeSpectrum.localization_away_comap_range A c).ge hcP⟩
  · have : Subsingleton ((E.closedChart F).obj q).ring := Ideal.Quotient.subsingleton_iff.2 h
    exact (Q.isPrime.ne_top (Subsingleton.elim _ _)).elim

/-- The restriction of presheaves to the closed parts of charts commutes with sheafification, if
there are no sections on empty charts. -/
theorem nonempty_presheafToSheaf_closedChart_iso {R : Type} [CommRing R]
    (P : (Chart E.closedStack F)ᵒᵖ ⥤ ModuleCat.{0} R)
    (h₀ : ∀ r : Chart E.closedStack F, Subsingleton r.ring → Subsingleton (P.obj (op r))) :
    Nonempty ((presheafToSheaf (etaleTopology S F) _).obj ((E.closedChart F).op ⋙ P) ≅
      (E.directImage F R).obj ((presheafToSheaf (etaleTopology E.closedStack F) _).obj P)) :=
  nonempty_presheafToSheaf_comp_iso (fun _ _ ↦ exists_mem_etaleTopology) P fun _ hX ↦ h₀ _
    (PrimeSpectrum.isEmpty_iff_subsingleton.1 ⟨fun Q ↦ (hX Q).elim fun _ ⟨_, h, _⟩ ↦ h⟩)

end WebsterWilliamson.QuotientStack.Equations
