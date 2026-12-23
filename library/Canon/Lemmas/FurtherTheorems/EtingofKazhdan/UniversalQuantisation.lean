/-
The quantisation of the universal co-Poisson Hopf monoid.
-/
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Deformation
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.QuantisationOfBimonoid
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesTransport
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SymmetricModulo

/-!
# The quantisation of the universal co-Poisson Hopf monoid

Over the rational numbers the universal co-Poisson Hopf monoid has a quantisation.  The tensor words
in the universal deformed Hopf monoid `B`, in the centre of the category of its modules, form a
braided category that is symmetric modulo the variable.  A Drinfeld associator turns the
infinitesimal braiding that is left modulo the variable into a braiding, and the Hopf monoid of
coinvariants into a deformation of `B` modulo the variable.

## Main results

* `FurtherTheorems.EtingofKazhdan.nonempty_quantisation`: the quantisation.
-/

universe w v u

open CategoryTheory MonoidalCategory Quantization
open scoped Polynomial MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

open CentreWord

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C] {h : R}

/-- A morphism of bimonoids modulo a scalar. -/
theorem Reduction.isBimonHom_red [BraidedCategory C] {A B : C} [BimonObj A] [BimonObj B] (f : A ⟶ B)
    [H : IsBimonHom f] : IsBimonHom (Reduction.red h f) where
  one_hom := congrArg (Reduction.red h) H.one_hom
  mul_hom := (congrArg (Reduction.red h) H.mul_hom).trans
    (congrArg (· ≫ Reduction.red h μ[B]) (Reduction.red_tensorHom f f))
  hom_counit := congrArg (Reduction.red h) H.hom_counit
  hom_comul := (congrArg (Reduction.red h) H.hom_comul).trans
    (congrArg (Reduction.red h Δ[A] ≫ ·) (Reduction.red_tensorHom f f))

variable [SymmetricCategory C] (hh : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0) {B : C} [HopfObj B]
  [IsIso 𝒮[B]]

include hh in
/-- A nonzerodivisor on the morphisms of a category is one on the morphisms of tensor words. -/
theorem CentreWord.eq_zero_of_smul {a b : CentreWord B} {f : a ⟶ b} (hf : h • f = 0) : f = 0 :=
  hom_ext' (hh (congrArg (fun f => (Hom.map f).hom) hf))

include hh in
/-- A Hopf monoid that is cocommutative modulo `h` has, modulo `h`, a deformation over the formal
series in a new variable that fails to be cocommutative in the same way to first order. -/
theorem exists_deformation_of_hopfObj [Algebra ℚ R] {d : B ⟶ B ⊗ B}
    (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]) :
    ∃ _ : BimonObj (⟨⟨B⟩⟩ : Series (Reduction h C)),
      Series.IsDeformation (⟨⟨B⟩⟩ : Series (Reduction h C)) ∧
        (Δ[(⟨⟨B⟩⟩ : Series (Reduction h C))] ≫ (β_ _ _).hom - Δ).coeff 1 = Reduction.red h d := by
  choose p hp using symmetricModulo hh hd
  obtain ⟨Φ, hΦ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ
  obtain ⟨iB, H, d', hd', h₀⟩ := Reduction.exists_deformation (letter B) (F := coinvariants B) hp
    (CentreWord.eq_zero_of_smul hh) hh isBraidedOplax_coinvariants ⟨Φ, hΦ⟩
  let _ := coinvariantBimon (coinvariants B) (letter B) isBraidedOplax_coinvariants
  let e : (⟨B⟩ : Reduction h C) ≅ ⟨(coinvariants B).obj (letter B ⊗ letter B)⟩ :=
    (Reduction.functor h C).mapIso (asIso (toCoinvariants B))
  have : IsBimonHom (toCoinvariants B) := isBimonHom_toCoinvariants B
  have : IsBimonHom e.hom := Reduction.isBimonHom_red (toCoinvariants B)
  refine ⟨@Series.bimonObjOfIso _ _ _ _ _ _ _ iB _ e, H.ofIso e, ?_⟩
  have h₁ : e.hom ≫ Reduction.red h (coinvariantCobracket (letter B) (coinvariants B)
      (p (letter B) (letter B))) = Reduction.red h d ≫ (e.hom ⊗ₘ e.hom) :=
    (congrArg (Reduction.red h) (toCoinvariants_coinvariantCobracket hh hd (hp _ _))).trans
      (congrArg (Reduction.red h d ≫ ·) (Reduction.red_tensorHom _ _))
  refine (Series.coeff_comul_sub_bimonObjOfIso e 1).trans ?_
  rw [← hd', Series.X_smul, Series.coeff_shift_succ, h₀, reassoc_of% h₁, tensorHom_comp_tensorHom,
    Iso.hom_inv_id, id_tensorHom_id]
  exact Category.comp_id _

end

/-- **The universal co-Poisson Hopf monoid has a quantisation.** -/
theorem nonempty_quantisation : Nonempty (Quantisation.{w} ℚ) := by
  obtain ⟨i, H, hd⟩ := exists_deformation_of_hopfObj (h := (Polynomial.X : ℚ[X]))
    (universalModel.{w} Polynomial.X).eq_zero_of_smul (universalModel.{w} Polynomial.X).smul_d
  exact @nonempty_quantisation_of_bimonObj _ _ i H hd

end FurtherTheorems.EtingofKazhdan
