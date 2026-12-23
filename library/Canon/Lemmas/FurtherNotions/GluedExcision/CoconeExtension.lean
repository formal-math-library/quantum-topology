import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.FurtherNotions.GluedExcision.EquivalentCocones
import Canon.Lemmas.FurtherNotions.GluedExcision.LocalizationColimits
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Colimit cocones extend along localizations

A colimit cocone under a diagram that inverts a class of edges is, up to natural equivalence, the
restriction of a colimit cocone along the localization of its shape at this class.

## Main results

* `FurtherNotions.GluedExcision.exists_isColimitCocone_of_isLocalizationAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat CobordismGeneral.Localisation

namespace FurtherNotions.GluedExcision

variable {K L E : SSet.{u}} [Quasicategory K] [Quasicategory L] [Quasicategory E]
  {S : K _⦋1⦌ → Prop} {g : K ⟶ L}

/-- A cocone under a diagram that inverts a class of edges is the restriction of a cocone along the
localization at this class. -/
theorem exists_cocone_of_isLocalizationAt (hg : IsLocalizationAt S g) {c : K ⊗ Δ[1] ⟶ E}
    {x : E _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x)
    (hS : ∀ e, S e → E.IsInvertibleEdge ((ι₀ ≫ c).app _ e)) :
    ∃ b : L ⊗ Δ[1] ⟶ E, ι₁ ≫ b = SSet.const x ∧ AreNaturallyEquivalent c (g ▷ Δ[1] ≫ b) := by
  have : Quasicategory (Δ[1] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have := quasicategory_tensorObj K Δ[1]
  have := quasicategory_tensorObj L Δ[1]
  obtain ⟨b₀, hb₀⟩ := exists_extension (isLocalizationAt_whiskerRight (B := Δ[1]) hg) ‹_› c (by
    rintro _ ⟨t, e, he, rfl⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact hS e he
    · refine Eq.subst (motive := E.IsInvertibleEdge) ?_ (isInvertibleEdge_σ x)
      exact (InfinityCat.const_app_one x e).symm.trans
        (congrArg (fun φ : K ⟶ E => φ.app _ e) hx).symm)
  have hend : NatEquiv (ι₁ ≫ b₀) (SSet.const x) := natEquiv_of_comp hg ‹_› (by
    have := natEquiv_comp_left ι₁ hb₀
    rwa [ι₁_comp_assoc, hx, ← comp_const g x] at this)
  have : Mono (ι₁ : L ⟶ L ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst L)
  obtain ⟨b, hb, hb'⟩ := exists_comp_eq_of_areNaturallyEquivalent ι₁
    (areNaturallyEquivalent_of_natEquiv hend)
  exact ⟨b, hb, areNaturallyEquivalent_of_natEquiv (natEquiv_trans (natEquiv_symm hb₀)
    (natEquiv_comp_left _ (natEquiv_of_areNaturallyEquivalent hb')))⟩

/-- **Colimit cocones extend along localizations** of shapes whose constant diagrams have constant
colimits. -/
theorem exists_isColimitCocone_of_isLocalizationAt (hg : IsLocalizationAt S g)
    (hK : ∀ x : E _⦋0⦌, IsColimitCocone (SSet.const x : K ⊗ Δ[1] ⟶ E) x) {c : K ⊗ Δ[1] ⟶ E}
    {x : E _⦋0⦌} (hc : IsColimitCocone c x)
    (hS : ∀ e, S e → E.IsInvertibleEdge ((ι₀ ≫ c).app _ e)) :
    ∃ b : L ⊗ Δ[1] ⟶ E, IsColimitCocone b x ∧ AreNaturallyEquivalent c (g ▷ Δ[1] ≫ b) := by
  obtain ⟨b, hb, h⟩ := exists_cocone_of_isLocalizationAt hg hc.1 hS
  refine ⟨b, (isColimitCocone_whiskerRight_iff_of_isLocalizationAt hg hb).1
    (isColimitCocone_of_areNaturallyEquivalent hK ?_ hc h.symm), h⟩
  rw [ι₁_comp_assoc, hb, comp_const]

end FurtherNotions.GluedExcision
