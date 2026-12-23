import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ExactDirectImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage
import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Direct images from a chart are exact

Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`, and let `p` be a smooth
scheme over the spectrum of `B`. Étale schemes over the part of `p` that lies over the spectrum of
`B ⧸ I` are such parts of étale schemes over `p`, locally. So the direct image on the spectrum of
`B` is exact.

## Main results

* `WebsterWilliamson.QuotientStack.exists_isEtale_chartFibre`
* `WebsterWilliamson.Weil.chartImage F hx R` is exact.
-/

open CategoryTheory Limits PrimeSpectrum StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

namespace QuotientStack

/-- Every prime ideal of an étale algebra `S` over `A ⧸ I` comes from the reduction of an étale
algebra over `A` that `S` maps to. -/
theorem exists_etale_mem_range {A : Type} [CommRing A] (I : Ideal A) {S : Type} [CommRing S]
    [Algebra A S] [Algebra (A ⧸ I) S] [IsScalarTower A (A ⧸ I) S] [Algebra.Etale (A ⧸ I) S]
    (Q : PrimeSpectrum S) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B)
      (ψ : S →ₐ[A] B ⧸ I.map (algebraMap A B)), Q ∈ Set.range (comap ψ.toRingHom) := by
  obtain ⟨U, hU, hUQ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1
    (Algebra.QuasiFinite.isDiscrete_comap_preimage_singleton (R := A ⧸ I) (S := S)
      (Q.comap (algebraMap (A ⧸ I) S))) Q rfl
  obtain ⟨_, ⟨a, rfl⟩, ha, haU⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (hUQ.ge rfl).1 hU
  let T := Localization.Away a
  have h (P : PrimeSpectrum T) (hP : (P.comap (algebraMap S T)).comap (algebraMap (A ⧸ I) S) =
      Q.comap (algebraMap (A ⧸ I) S)) : P.comap (algebraMap S T) = Q :=
    hUQ.le ⟨haU ((localization_away_comap_range T a).le ⟨P, rfl⟩), hP⟩
  obtain ⟨Q', rfl⟩ := (localization_away_comap_range T a).ge ha
  have : Algebra.Etale S T := .of_isLocalizationAway a
  have : Algebra.Etale (A ⧸ I) T := .comp (A ⧸ I) S T
  obtain ⟨B, _, _, _, P, hP, ⟨ψ⟩⟩ := exists_etale_algHom_quotient I T Q'
  have hI : I.map (algebraMap A B) ≤ P.asIdeal := Ideal.map_le_iff_le_comap.2 fun b hb ↦ by
    refine (congrArg (b ∈ ·.asIdeal) hP).mpr (Ideal.mem_comap.2 ?_)
    rw [IsScalarTower.algebraMap_apply A (A ⧸ I) T, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 hb, map_zero]
    exact zero_mem _
  obtain ⟨P', rfl⟩ := exists_comap_quotientMk_eq hI
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    ψ.comp (IsScalarTower.toAlgHom A S T), P', h (P'.comap ψ.toRingHom) ?_⟩
  have e : (algebraMap S T).comp ((algebraMap (A ⧸ I) S).comp (Ideal.Quotient.mk I)) =
      algebraMap A T := by
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  have he (P : PrimeSpectrum T) : comap (Ideal.Quotient.mk I) (comap (algebraMap (A ⧸ I) S)
      (comap (algebraMap S T) P)) = comap (algebraMap A T) P := congrArg (comap · P) e
  refine comap_injective_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective ?_
  exact (he _).trans ((congrArg (comap · P') ψ.comp_algebraMap).trans (hP.trans (he _).symm))

open LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- A map to the target of a map `f` lifts to its source, if the map of functions extends. -/
theorem LisseEtale.exists_comp_eq {p q r : LisseEtale S F} (f : q ⟶ p) (g : r ⟶ p)
    (c : q.ring →ₐ[k] r.ring) (hc : c.comp f.algHom = g.algHom) : ∃ h : r ⟶ q, h ≫ f = g ∧
      h.algHom = c := by
  refine ⟨.mk c ?_ ((mapGroup c f.translation)⁻¹ * g.translation) ?_,
    Hom.ext hc (mul_inv_cancel_left _ _), rfl⟩
  · rw [← f.comp_structureMap, ← g.comp_structureMap, ← hc, AlgHom.comp_assoc]
  · rw [mul_smul, g.translation_smul, ← hc, mapPoint_comp, ← f.translation_smul, mapPoint_smul,
      inv_smul_smul]

theorem bot_mem_lisseEtaleTopology {p : LisseEtale S F} [Subsingleton p.ring] :
    ⊥ ∈ lisseEtaleTopology S F p :=
  fun P ↦ (P.isPrime.ne_top (Subsingleton.elim _ _)).elim

variable {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)}
  {hx : IsSmooth x}

/-- Étale schemes over the part of a scheme `p` that lies over a closed subscheme are such parts of
étale schemes over `p`, locally. -/
theorem exists_isEtale_chartFibre {p : LisseEtale (affineStack k B) F} {r : LisseEtale S F}
    {g : r ⟶ (chartFibre F hx).obj p} (hg : IsEtale g) (Q : PrimeSpectrum r.ring) :
    ∃ (q : LisseEtale (affineStack k B) F) (f : q ⟶ p) (h : (chartFibre F hx).obj q ⟶ r),
      IsEtale f ∧ h ≫ g = (chartFibre F hx).map f ∧
        Q ∈ Set.range (comap h.algHom.toRingHom) := by
  let J := p.ideal I
  let g' : p.ring ⧸ J →ₐ[k] r.ring := g.algHom
  let : Algebra (p.ring ⧸ J) r.ring := g'.toRingHom.toAlgebra
  have : Algebra.Etale (p.ring ⧸ J) r.ring := hg
  let : Algebra p.ring r.ring := Algebra.compHom r.ring (Ideal.Quotient.mk J)
  have : IsScalarTower p.ring (p.ring ⧸ J) r.ring := .of_algebraMap_eq' rfl
  obtain ⟨C, _, _, _, ψ, Q', hQ⟩ := exists_etale_mem_range J Q
  let : Algebra k C := Algebra.compHom C (algebraMap k p.ring)
  have : IsScalarTower k p.ring C := .of_algebraMap_eq' rfl
  let q := p.ofEtale C
  let f : q ⟶ p := p.ofEtaleMap C
  let K : Ideal C := q.ideal I
  have hK : J.map (algebraMap p.ring C) = K := map_ideal I f
  let e : C ⧸ J.map (algebraMap p.ring C) ≃+* C ⧸ K := Ideal.quotEquivOfEq hK
  let c : r.ring →+* ((chartFibre F hx).obj q).ring := e.toRingHom.comp ψ.toRingHom
  have hc (a : p.ring ⧸ J) : c (g' a) = ((chartFibre F hx).map f).algHom a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg e (ψ.commutes a)
  obtain ⟨h, hh, hh'⟩ := exists_comp_eq g ((chartFibre F hx).map f)
    ⟨c, fun a ↦ (congrArg c (g'.commutes a).symm).trans
      ((hc _).trans (((chartFibre F hx).map f).algHom.commutes a))⟩ (AlgHom.ext hc)
  refine ⟨_, f, h, p.isEtale_ofEtaleMap C, hh, Q'.comap e.symm.toRingHom, ?_⟩
  rw [hh', ← hQ]
  refine PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)
  change e.symm (e (ψ a)) ∈ Q'.asIdeal ↔ ψ a ∈ Q'.asIdeal
  rw [e.symm_apply_apply]

/-- A point of a scheme outside the part over a closed subscheme has an étale neighbourhood with an
empty part. -/
theorem exists_ideal_eq_top {p : LisseEtale (affineStack k B) F} {P : PrimeSpectrum p.ring}
    (hP : ¬p.ideal I ≤ P.asIdeal) : ∃ (q : LisseEtale (affineStack k B) F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (comap f.algHom.toRingHom) ∧ q.ideal I = ⊤ := by
  obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.1 hP
  let A := Localization.Away c
  have : Algebra.Etale p.ring A := .of_isLocalizationAway c
  exact ⟨p.ofEtale A, p.ofEtaleMap A, p.isEtale_ofEtaleMap A,
    (localization_away_comap_range A c).ge hcP, Ideal.eq_top_of_isUnit_mem _
      ((map_ideal I (p.ofEtaleMap A)).le (Ideal.mem_map_of_mem (p.ofEtaleMap A).algHom hc))
      (IsLocalization.Away.algebraMap_isUnit (S := A) c)⟩

end QuotientStack

open QuotientStack LisseEtale

namespace Weil

variable {k : Type} [Field k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {B : Type} [CommRing B] [Algebra k B] {I : Ideal B}
  {x : S.Points (B ⧸ I)} (hx : IsSmooth x) (R : Type) [CommRing R]

instance : PreservesFiniteColimits (sheafChartImage F hx R) := by
  refine preservesFiniteColimits_sheafPushforwardContinuous R fun p T hT ↦ ?_
  let T' : Sieve p :=
    { arrows q f := T ((chartFibre F hx).map f) ∨ q.ideal I = ⊤
      downward_closed {q r f} hf g := by
        refine hf.imp (fun h ↦ ?_) fun h ↦ ?_
        · rw [Functor.map_comp]
          exact T.downward_closed h _
        · rw [← map_ideal I g, h, Ideal.map_top] }
  refine ⟨T', fun P ↦ ?_, fun q f h ↦ h.imp_right fun h ↦ ?_⟩
  · by_cases hP : p.ideal I ≤ P.asIdeal
    · obtain ⟨P', rfl⟩ := exists_comap_quotientMk_eq hP
      obtain ⟨r, g, hg, hg', Q, rfl⟩ := hT P'
      obtain ⟨q, f, h, hf, e, Q', rfl⟩ := exists_isEtale_chartFibre hg' Q
      refine ⟨q, f, .inl (e ▸ T.downward_closed hg h), hf,
        Q'.comap (Ideal.Quotient.mk (q.ideal I)), ?_⟩
      exact congrArg (fun a ↦ (Q'.comap a.algHom.toRingHom).comap
        (Ideal.Quotient.mk (p.ideal I))) e.symm
    · obtain ⟨q, f, hf, hP, h⟩ := exists_ideal_eq_top hP
      exact ⟨q, f, .inr h, hf, hP⟩
  · have : Subsingleton ((chartFibre F hx).obj q).ring := Ideal.Quotient.subsingleton_iff.2 h
    exact bot_mem_lisseEtaleTopology

variable [Fintype k] [Algebra.IsAlgebraic k F]

instance : (chartImage F hx R).Additive where

instance : PreservesFiniteLimits (chartImage F hx R) :=
  preservesFiniteLimits_of_forgetSystem (G := sheafChartImage F hx R) (Iso.refl _)

instance : PreservesFiniteColimits (chartImage F hx R) :=
  preservesFiniteColimits_of_forgetSystem (G := sheafChartImage F hx R) (Iso.refl _)

end Weil

end WebsterWilliamson
