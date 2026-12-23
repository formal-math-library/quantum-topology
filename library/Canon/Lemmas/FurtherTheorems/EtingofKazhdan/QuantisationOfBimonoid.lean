/-
Quantisations of the universal co-Poisson Hopf monoid from bimonoids of formal series.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Comparison
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesAntipode

/-!
# Quantisations and bimonoids of formal series

A bimonoid in the category of formal series over the universal category modulo the variable, whose
constant terms are those of the universal Hopf monoid and whose failure of cocommutativity is the
universal co-Poisson bracket to first order, is a quantisation of the universal co-Poisson Hopf
monoid.

## Main results

* `FurtherTheorems.EtingofKazhdan.nonempty_quantisation_of_bimonObj`: the quantisation.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped Polynomial MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

/-- An invertible antipode stays invertible modulo a scalar. -/
instance Reduction.isIso_antipode {R : Type w} [CommRing R] {h : R} {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
    [BraidedCategory C] {B : C} [HopfObj B] [IsIso 𝒮[B]] : IsIso 𝒮[(⟨B⟩ : Reduction h C)] :=
  inferInstanceAs (IsIso ((Reduction.functor h C).map 𝒮[B]))

variable {k : Type} [CommRing k]

/-- The universal Hopf monoid, as an object of the category of formal series. -/
abbrev seriesLetter (k : Type) [CommRing k] : ClassicalSeries.{w} k :=
  ⟨⟨⟨.letter⟩⟩⟩

/-- **A first order deformation along the universal co-Poisson bracket is a quantisation.** -/
theorem nonempty_quantisation_of_bimonObj [BimonObj (seriesLetter.{w} k)]
    (H : Series.IsDeformation (seriesLetter.{w} k))
    (hd : (Δ[seriesLetter.{w} k] ≫ (β_ _ _).hom - Δ[seriesLetter.{w} k]).coeff 1 =
      HopfTerm.red .cobracket) : Nonempty (Quantisation.{w} k) := by
  let _ := H.hopfObj
  have := H.isIso_antipode
  obtain ⟨d, h⟩ := Series.exists_eq_X_smul (k := k)
    (f := Δ[seriesLetter.{w} k] ≫ (β_ _ _).hom - Δ[seriesLetter.{w} k]) <| by
      have h₁ := (Reduction.isCommComonObj
        (universalModel.{w} (Polynomial.X : k[X])).smul_d).comul_comm
      have h₂ : (β_ (seriesLetter.{w} k) (seriesLetter.{w} k)).hom.coeff 0 = (β_ _ _).hom :=
        Series.coeff_const_zero _
      rw [Series.coeff_sub, Series.coeff_comp_zero, H.comul, h₂, sub_eq_zero]
      exact h₁
  let M : Model.{w} (Polynomial.X : k[X]) :=
    { C := ClassicalSeries.{w} k
      eq_zero_of_smul := Series.eq_zero_of_X_smul
      B := seriesLetter.{w} k
      d := d
      smul_d := h.symm }
  have h₁ : 𝒮[(seriesLetter.{w} k).obj] ≫ (inv 𝒮[seriesLetter.{w} k]).coeff 0 = 𝟙 _ := by
    rw [← H.coeff_antipode, ← Series.coeff_comp_zero, IsIso.hom_inv_id, Series.coeff_id_zero]
  have h₂ : 𝒮[(seriesLetter.{w} k).obj] ≫ HopfTerm.red.{w} (k := k) .antipodeInv = 𝟙 _ :=
    congrArg (Reduction.red _) (Universal.hom_ext fun M => IsIso.hom_inv_id 𝒮[M.B])
  refine ⟨⟨M.maps, M.isModel_maps, ⟨H.mul, H.one, H.comul, H.counit, H.coeff_antipode,
    (cancel_epi _).1 (h₁.trans h₂.symm), ?_⟩⟩⟩
  rw [h, Series.X_smul] at hd
  exact hd

end FurtherTheorems.EtingofKazhdan
