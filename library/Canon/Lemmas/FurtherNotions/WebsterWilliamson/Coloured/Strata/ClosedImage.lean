import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedStack
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.EtaleFunctor

/-!
# The direct image of sheaves on a closed substack

Charts of a quotient stack restrict to charts of a closed substack. So a sheaf on the closed
substack has a direct image, and the direct image is exact.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations.directImage E F R`: the direct image.
-/

open CategoryTheory Limits Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

/-- An étale homomorphism stays étale modulo an ideal and its image. -/
theorem etale_quotientMap {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (hf : f.Etale)
    {I : Ideal A} {J : Ideal B} (h : I.map f = J) :
    (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.1 h.le)).Etale := by
  subst h
  let : Algebra A B := f.toAlgebra
  have : Algebra.Etale A B := hf
  have h : Algebra.Etale (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    .of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
  exact RingHom.etale_algebraMap.2 h

/-- The prime ideals over an ideal are those of the quotient. -/
theorem exists_comap_quotientMk_eq {A : Type} [CommRing A] {I : Ideal A} {P : PrimeSpectrum A}
    (h : I ≤ P.asIdeal) : ∃ Q : PrimeSpectrum (A ⧸ I), Q.comap (Ideal.Quotient.mk I) = P := by
  have := range_comap_of_surjective _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker] at this
  exact this.ge h

open Chart

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (E : Equations S) (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

namespace Equations

theorem isEtaleFunctor_closedChart : IsEtaleFunctor (E.closedChart F) where
  isEtale {p q f} hf := ⟨hf.power_eq, hf.level_eq, etale_quotientMap hf.etale (E.map_ideal_point f)⟩
  isBaseChange {p q r s h' f' g h} H := by
    refine ⟨by rw [← Functor.map_comp, ← Functor.map_comp, H.1], fun B _ _ a b hab ↦ ?_⟩
    let π (p : Chart S F) := Ideal.Quotient.mkₐ k (E.ideal p.point)
    obtain ⟨c, ⟨hc₁, hc₂⟩, hc⟩ := H.2 B (AlgHom.comp a (π p)) (AlgHom.comp b (π q))
      (congrArg (AlgHom.comp · (π r)) hab)
    have h₀ (x : s.ring) (hx : x ∈ E.ideal s.point) : c x = 0 := by
      refine (Ideal.map_le_iff_le_comap (K := RingHom.ker c)).2 (fun y hy ↦ ?_)
        ((E.map_ideal_point h').symm.le hx)
      refine congr($hc₁ y).trans ((congrArg a (Ideal.Quotient.eq_zero_iff_mem.2 hy)).trans ?_)
      exact map_zero a
    refine ⟨Ideal.Quotient.liftₐ _ c h₀, ⟨Ideal.Quotient.algHom_ext _ hc₁,
      Ideal.Quotient.algHom_ext _ hc₂⟩, fun d ⟨hd₁, hd₂⟩ ↦ Ideal.Quotient.algHom_ext _ ?_⟩
    exact hc _ ⟨congrArg (AlgHom.comp · (π p)) hd₁, congrArg (AlgHom.comp · (π q)) hd₂⟩
  exists_point p P := ⟨P.comap (Ideal.Quotient.mk (E.ideal p.point)), fun q f ⟨Q, hQ⟩ ↦ by
    let π (p : Chart S F) := Ideal.Quotient.mk (E.ideal p.point)
    have h : E.ideal q.point ≤ Q.asIdeal := by
      refine (E.map_ideal_point f).symm.le.trans (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
      refine (congrArg (a ∈ ·.asIdeal) hQ).mpr (Ideal.mem_comap.2 ?_)
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact zero_mem _
    obtain ⟨Q', rfl⟩ := exists_comap_quotientMk_eq h
    exact ⟨Q', PrimeSpectrum.comap_injective_of_surjective (π p) Ideal.Quotient.mk_surjective hQ⟩⟩

instance : (E.closedChart F).IsContinuous (etaleTopology S F) (etaleTopology E.closedStack F) :=
  (E.isEtaleFunctor_closedChart F).isContinuous

variable (R : Type) [CommRing R]

/-- The direct image of sheaves on the closed substack. -/
def directImage : Sheaf (etaleTopology E.closedStack F) (ModuleCat.{0} R) ⥤
    Sheaf (etaleTopology S F) (ModuleCat.{0} R) :=
  (E.closedChart F).sheafPushforwardContinuous _ _ _

instance : (E.directImage F R).Additive where

instance : (E.directImage F R).Linear R where

instance : PreservesFiniteLimits (E.directImage F R) := by
  have : PreservesFiniteLimits (E.directImage F R ⋙ sheafToPresheaf _ _) :=
    inferInstanceAs (PreservesFiniteLimits
      (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (E.closedChart F).op))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

variable {F R}

/-- Étale charts over the closed part of a chart are closed parts of étale charts, locally. -/
theorem exists_isEtale_closedChart {p : Chart S F} {r : Chart E.closedStack F}
    {g : r ⟶ (E.closedChart F).obj p} (hg : IsEtale g) (Q : PrimeSpectrum r.ring)
    {P : PrimeSpectrum p.ring} (hQ : (Q.comap g.algHom.toRingHom).comap
      (Ideal.Quotient.mk (E.ideal p.point)) = P) :
    ∃ (q : Chart S F) (f : q ⟶ p) (h : (E.closedChart F).obj q ⟶ r), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ h ≫ g = (E.closedChart F).map f := by
  let I := E.ideal p.point
  let g' : p.ring ⧸ I →ₐ[k] r.ring := g.algHom
  let : Algebra (p.ring ⧸ I) r.ring := g'.toRingHom.toAlgebra
  have : Algebra.Etale (p.ring ⧸ I) r.ring := hg.etale
  let : Algebra p.ring r.ring := Algebra.compHom r.ring (Ideal.Quotient.mk I)
  have : IsScalarTower p.ring (p.ring ⧸ I) r.ring := .of_algebraMap_eq' rfl
  obtain ⟨B, _, _, _, P', hP', ⟨ψ⟩⟩ := exists_etale_algHom_quotient I r.ring Q
  let q := p.ofEtale B
  let f : q ⟶ p := p.ofEtaleMap B
  let π : B →+* ((E.closedChart F).obj q).ring := (Ideal.Quotient.mkₐ k (E.ideal q.point)).toRingHom
  have hπ (b : B) (hb : b ∈ I.map (algebraMap p.ring B)) : π b = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem (R := q.ring)).2 ((E.map_ideal_point f).le hb)
  let c : r.ring →+* ((E.closedChart F).obj q).ring :=
    (Ideal.Quotient.lift _ π hπ).comp ψ.toRingHom
  have hc (a : p.ring ⧸ I) : c (g' a) = E.closedAlgHom f a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (Ideal.Quotient.lift _ π hπ) (ψ.commutes a)
  let c' : r.ring →ₐ[k] ((E.closedChart F).obj q).ring :=
    ⟨c, fun a ↦ (congrArg c (g'.commutes a).symm).trans
      ((hc _).trans ((E.closedAlgHom f).commutes a))⟩
  obtain ⟨h, hh, -⟩ := hg.exists_comp_eq ((E.closedChart F).map f) c' (AlgHom.ext hc)
  exact ⟨_, f, h, p.isEtale_ofEtaleMap B, ⟨P', hP'.trans hQ⟩, hh⟩

instance : PreservesFiniteColimits (E.directImage F R) := by
  have key {X Y : Sheaf (etaleTopology E.closedStack F) (ModuleCat.{0} R)} (e : X ⟶ Y) [Epi e] :
      Epi ((E.directImage F R).map e) := by
    refine epi_of_locally fun p y ↦ ⟨Presheaf.imageSieve ((E.directImage F R).map e).hom y,
      fun P ↦ ?_, fun _ _ h ↦ h⟩
    let y' : Y.obj.obj (op ((E.closedChart F).obj p)) := y
    by_cases hP : E.ideal p.point ≤ P.asIdeal
    · obtain ⟨P', hP'⟩ := exists_comap_quotientMk_eq hP
      obtain ⟨ι, _, r, g, hg, hcov, h⟩ := exists_etale_app_eq e y'
      obtain ⟨i, Q, rfl⟩ := hcov P'
      obtain ⟨x, hx⟩ := h i
      obtain ⟨q, f, c, hf, hP, hc⟩ := E.exists_isEtale_closedChart (hg i) Q hP'
      refine ⟨q, f, ⟨X.obj.map c.op x, ?_⟩, hf, hP⟩
      refine (NatTrans.naturality_apply e.hom c.op x).trans
        ((congrArg (Y.obj.map c.op) hx).trans ?_)
      exact (ConcreteCategory.congr_hom (Y.obj.map_comp (g i).op c.op) y').symm.trans
        (congrArg (fun a ↦ Y.obj.map a.op y') hc)
    · obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
      let q := p.ofEtale (Localization.Away c)
      let f : q ⟶ p := p.ofEtaleMap (Localization.Away c)
      have hu : IsUnit (f.algHom c) :=
        IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c
      have : Subsingleton ((E.closedChart F).obj q).ring := Ideal.Quotient.subsingleton_iff.2
        (Ideal.eq_top_of_isUnit_mem _
          ((E.map_ideal_point f).le (Ideal.mem_map_of_mem f.algHom hc)) hu)
      refine ⟨q, f, ⟨0, (subsingleton_section Y).elim _ _⟩, p.isEtale_ofEtaleMap _, ?_⟩
      exact (PrimeSpectrum.localization_away_comap_range (Localization.Away c) c).ge hcP
  refine ((E.directImage F R).preservesFiniteColimits_tfae.out 0 3).1 fun S hS ↦ ?_
  have := hS.mono_f
  have := hS.epi_g
  exact ⟨hS.exact.map_of_mono_of_preservesKernel (E.directImage F R) ‹_› inferInstance, key S.g⟩

end Equations

end WebsterWilliamson.QuotientStack
