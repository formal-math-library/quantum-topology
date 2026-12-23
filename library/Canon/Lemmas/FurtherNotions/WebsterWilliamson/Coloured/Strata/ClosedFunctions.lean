import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FunctionMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.QuotientFunctor

/-!
# Locally constant functions on a closed substack

The locally constant functions on a quotient stack restrict to those on a closed substack. The
restriction is the quotient by the functions that vanish off the open complement.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations.closedHom E F`: the functions on the charts as
  functions on their closed subschemes.
* `WebsterWilliamson.QuotientStack.Equations.restriction E F M θ`: the restriction of locally
  constant functions.

## Main results

* `WebsterWilliamson.QuotientStack.Equations.isOpenQuotient_restriction`
-/

open CategoryTheory Limits Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack.Equations

open Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (E : Equations S) (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

/-- The functions on the charts, as functions on their closed subschemes. -/
def closedHom : ChartAlgHom (𝟭 (Chart S F)) (E.closedChart F) where
  algHom p := Ideal.Quotient.mkₐ k (E.ideal p.point)
  level_eq _ := rfl
  power_eq _ := rfl
  algHom_comp _ := rfl

variable {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)

/-- The restriction of locally constant functions to the closed substack. -/
def restriction : locallyConstantSheaf F M θ ∅ ⟶
    (E.directImage F R).obj (locallyConstantSheaf F M θ ∅) :=
  ⟨(E.closedHom F).functionMap M θ⟩

variable {F}

variable {M} in
/-- A locally constant function on the closed part of a chart that can only have the value `m` at a
point is constant near the point. -/
theorem exists_forall_eq {p : Chart S F}
    (t : LocallyConstant (((E.closedChart F).obj p).locus ∅) (M.obj (op p.level)))
    {P : PrimeSpectrum p.ring} {m : M.obj (op p.level)}
    (ht : ∀ Q, ((E.closedHom F).spectrumMap p Q).1 = P → t Q = m) :
    ∃ (q : Chart S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∀ Q, t (locusMap ∅ ((E.closedChart F).map f) Q) = m := by
  have hU : IsOpen {P : PrimeSpectrum p.ring |
      ∀ Q, ((E.closedHom F).spectrumMap p Q).1 = P → t Q = m} := by
    have h₁ := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _
      (Ideal.Quotient.mk (E.ideal p.point)) Ideal.Quotient.mk_surjective).isClosedMap _
        ((isClosed_locus ∅ ((E.closedChart F).obj p)).isClosedMap_subtype_val _
          (t.isLocallyConstant.isOpen_fiber m).isClosed_compl)
    convert h₁.isOpen_compl using 1
    refine Set.ext fun P ↦ ⟨?_, fun h Q hQ ↦ ?_⟩
    · rintro h ⟨_, ⟨Q, hQ, rfl⟩, hP⟩
      exact hQ (h Q hP)
    · by_contra ht
      exact h ⟨_, ⟨Q, ht, rfl⟩, hQ⟩
  obtain ⟨q, f, hf, hP, h⟩ := exists_isEtale_of_isOpen hU ht
  refine ⟨q, f, hf, hP, fun Q ↦ h ⟨((E.closedHom F).spectrumMap q Q).1, rfl⟩ _ ?_⟩
  exact congrArg Subtype.val ((E.closedHom F).spectrumMap_locusMap f Q)

theorem isOpenQuotient_restriction :
    IsOpenQuotient (Charts.openSubstack_of_hom F E.openPart) (E.restriction F M θ) where
  epi := epi_of_locally fun p (t : LocallyConstant _ (M.obj (op p.level))) ↦
    ⟨Presheaf.imageSieve (E.restriction F M θ).hom t, fun P ↦ by
      obtain ⟨m, hm⟩ : ∃ m, ∀ Q, ((E.closedHom F).spectrumMap p Q).1 = P → t Q = m := by
        by_cases h : ∃ Q, ((E.closedHom F).spectrumMap p Q).1 = P
        · obtain ⟨Q, rfl⟩ := h
          exact ⟨t Q, fun Q' h ↦ congrArg t (Subtype.ext
            (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h))⟩
        · exact ⟨0, fun Q hQ ↦ (h ⟨Q, hQ⟩).elim⟩
      obtain ⟨q, f, hf, hP, h⟩ := E.exists_forall_eq t hm
      let y : LocallyConstant (q.locus ∅) (M.obj (op q.level)) := .const _ (valueMap M θ f m)
      exact ⟨q, f, ⟨y, LocallyConstant.ext fun Q ↦
        (ConcreteCategory.congr_hom (M.map_id _) _).trans
          (congrArg (valueMap M θ f) (h Q)).symm⟩, hf, hP⟩, fun _ _ h ↦ h⟩
  app_eq_zero_iff {p} x := by
    let x' : LocallyConstant (p.locus ∅) (M.obj (op p.level)) := x
    have hx : (E.restriction F M θ).hom.app (op p) x = 0 ↔
        ∀ Q, x' ((E.closedHom F).spectrumMap p Q) = 0 :=
      ⟨fun h Q ↦ (ConcreteCategory.congr_hom (M.map_id _) _).symm.trans (DFunLike.congr_fun
        (F := LocallyConstant (((E.closedChart F).obj p).locus ∅) (M.obj (op p.level))) h Q),
        fun h ↦ LocallyConstant.ext fun Q ↦ (congrArg (M.map (𝟙 _)) (h Q)).trans
          (map_zero (M.map (𝟙 _)).hom)⟩
    refine hx.trans ⟨fun hx P ↦ ?_, fun hx Q ↦ ?_⟩
    · by_cases hP : E.ideal p.point ≤ P.asIdeal
      · obtain ⟨Q, rfl⟩ := exists_comap_quotientMk_eq hP
        obtain ⟨q, f, hf, hQ, h⟩ := exists_map_eq_const M θ x' fun _ ↦ hx ⟨Q, fun _ h ↦ h.elim⟩
        exact ⟨q, f, .inr (h.trans (by rw [map_zero]; rfl)), hf, hQ⟩
      · obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
        let q := p.ofEtale (Localization.Away c)
        let f : q ⟶ p := p.ofEtaleMap (Localization.Away c)
        have hu : IsUnit (f.algHom c) :=
          IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
        refine ⟨q, f, .inl (Ideal.eq_top_of_isUnit_mem _
          ((E.map_ideal_point f).le (Ideal.mem_map_of_mem f.algHom hc)) hu),
            p.isEtale_ofEtaleMap _, ?_⟩
        exact (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hcP
    · obtain ⟨q, f, hq | hq, hf, P, hP⟩ := hx ((E.closedHom F).spectrumMap p Q).1
      · refine (P.2.ne_top (top_le_iff.1 (hq.ge.trans ((E.map_ideal_point f).ge.trans
          (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_))))).elim
        refine (congrArg (a ∈ ·.asIdeal) hP).mpr (Ideal.mem_comap.2 ?_)
        exact (congrArg (· ∈ Q.1.asIdeal) (Ideal.Quotient.eq_zero_iff_mem.2 ha)).mpr (zero_mem _)
      · refine (map_eq_zero_iff _ (hf.bijective_valueMap M θ).1).1 ?_
        have h := DFunLike.congr_fun (F := LocallyConstant (q.locus ∅) (M.obj (op q.level))) hq
          ⟨P, fun _ h ↦ h.elim⟩
        exact (congrArg (fun Q ↦ valueMap M θ f (x' Q)) (Subtype.ext hP.symm)).trans h

end WebsterWilliamson.QuotientStack.Equations
