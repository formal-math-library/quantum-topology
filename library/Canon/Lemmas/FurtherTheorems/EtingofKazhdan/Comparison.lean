/-
Deformed Hopf monoids and co-Poisson Hopf monoids in a complete category.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.TermSeries

/-!
# Deformed Hopf monoids and co-Poisson Hopf monoids in a complete category

Assume that the universal co-Poisson Hopf monoid has a quantisation: structure maps with formal
series as coefficients that satisfy the laws of the universal deformed Hopf monoid.  Then in every
symmetric monoidal category whose spaces of morphisms are complete for the powers of a formal
variable, every deformed Hopf monoid comes from exactly one co-Poisson Hopf monoid on the same
object, and they have the same morphisms.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Quantisation`: a quantisation of the universal co-Poisson Hopf
  monoid.
* `FurtherTheorems.EtingofKazhdan.Quantisation.quantise`,
  `FurtherTheorems.EtingofKazhdan.Quantisation.dequantise`: the two constructions.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open scoped Polynomial

namespace FurtherTheorems.EtingofKazhdan

variable (k : Type) [CommRing k]

/-- A quantisation of the universal co-Poisson Hopf monoid. -/
structure Quantisation where
  /-- The structure maps. -/
  maps : HopfMaps (⟨⟨⟨.letter⟩⟩⟩ : ClassicalSeries.{w} k)
  isModel : HopfMaps.IsModel.{w} maps (RingHom.id k[X]) Polynomial.X
  hasConstantTerms : maps.HasConstantTerms

variable {k} (Q : Quantisation.{w} k) {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k[X] C] [SymmetricCategory C] (hC : HomComplete (Polynomial.X : k[X]) C)
  {B B' : C}

namespace Quantisation

/-- The deformed Hopf monoid of a co-Poisson Hopf monoid. -/
def quantise (D : HopfMaps B) : HopfMaps B :=
  HopfMaps.transfer.{w} D hasConstantTerms_constantMaps.isDense hC Q.maps

/-- The co-Poisson Hopf monoid of a deformed Hopf monoid. -/
def dequantise (A : HopfMaps B) : HopfMaps B :=
  HopfMaps.transfer.{w} A Q.hasConstantTerms.isDense hC (constantMaps.{w} k)

/-- A morphism of deformed Hopf monoids is a morphism of co-Poisson Hopf monoids. -/
theorem isHom_dequantise {A : HopfMaps B} {A' : HopfMaps B'}
    (hA : HopfMaps.IsModel.{w} A (RingHom.id k[X]) Polynomial.X)
    (hA' : HopfMaps.IsModel.{w} A' (RingHom.id k[X]) Polynomial.X) {f : B ⟶ B'}
    (hf : A.IsHom A' f) : (Q.dequantise hC A).IsHom (Q.dequantise hC A') f :=
  hf.transfer _ hC (Q.hasConstantTerms.dominates Q.isModel hA)
    (Q.hasConstantTerms.dominates Q.isModel hA') _

variable [MonoidalPreadditive C] [MonoidalLinear k[X] C]

/-- A morphism of co-Poisson Hopf monoids is a morphism of deformed Hopf monoids. -/
theorem isHom_quantise {D : HopfMaps B} {D' : HopfMaps B'}
    (hD : HopfMaps.IsClassical.{w} D (constantPart k) Polynomial.X)
    (hD' : HopfMaps.IsClassical.{w} D' (constantPart k) Polynomial.X) {f : B ⟶ B'}
    (hf : D.IsHom D' f) : (Q.quantise hC D).IsHom (Q.quantise hC D') f :=
  hf.transfer _ hC (dominates_constantMaps hD) (dominates_constantMaps hD') _

/-- The quantisation of a co-Poisson Hopf monoid satisfies the laws of a deformed Hopf monoid. -/
theorem isModel_quantise {D : HopfMaps B}
    (hD : HopfMaps.IsClassical.{w} D (constantPart k) Polynomial.X) :
    HopfMaps.IsModel.{w} (Q.quantise hC D) (RingHom.id k[X]) Polynomial.X :=
  fun _ _ s t hst => HopfMaps.eval_transfer_eq _ hC (dominates_constantMaps hD) (Q.isModel s t hst)

/-- The dequantisation of a deformed Hopf monoid satisfies the laws of a co-Poisson Hopf monoid. -/
theorem isClassical_dequantise {A : HopfMaps B}
    (hA : HopfMaps.IsModel.{w} A (RingHom.id k[X]) Polynomial.X) :
    HopfMaps.IsClassical.{w} (Q.dequantise hC A) (constantPart k) Polynomial.X :=
  fun _ _ s t hst => HopfMaps.eval_transfer_eq _ hC (Q.hasConstantTerms.dominates Q.isModel hA)
    (isClassical_constantMaps k s t hst)

/-- Dequantisation is inverse to quantisation. -/
theorem dequantise_quantise {D : HopfMaps B}
    (hD : HopfMaps.IsClassical.{w} D (constantPart k) Polynomial.X) :
    Q.dequantise hC (Q.quantise hC D) = D :=
  HopfMaps.transfer_transfer _ hC (dominates_constantMaps hD) _

/-- Quantisation is inverse to dequantisation. -/
theorem quantise_dequantise {A : HopfMaps B}
    (hA : HopfMaps.IsModel.{w} A (RingHom.id k[X]) Polynomial.X) :
    Q.quantise hC (Q.dequantise hC A) = A :=
  HopfMaps.transfer_transfer _ hC (Q.hasConstantTerms.dominates Q.isModel hA) _

/-- Modulo the variable, terms have the same values in the quantisation as in the given co-Poisson
Hopf monoid. -/
theorem exists_eval_quantise_eq {D : HopfMaps B}
    (hD : HopfMaps.IsClassical.{w} D (constantPart k) Polynomial.X) {a b : Word}
    (t : HopfTerm.{w} k[X] a b) : ∃ f, (Q.quantise hC D).eval (RingHom.id k[X]) t =
      D.eval (RingHom.id k[X]) t + (Polynomial.X : k[X]) • f := by
  have h₁ := HopfMaps.coeff_zero_eval Q.hasConstantTerms (ρ := RingHom.id k[X]) (fun _ => rfl) t
  have h₂ := HopfMaps.coeff_zero_eval (hasConstantTerms_constantMaps (k := k))
    (ρ := RingHom.id k[X]) (fun _ => rfl) t
  have h := h₁.trans h₂.symm
  rw [cancel_mono] at h
  obtain ⟨g, hg⟩ := Series.exists_eq_X_smul (k := k) (f := Q.maps.eval (RingHom.id k[X]) t -
    (constantMaps.{w} k).eval (RingHom.id k[X]) t) (by rw [Series.coeff_sub, h, sub_self])
  obtain ⟨f, hf⟩ := (HopfMaps.approx_eval_transfer (K' := D)
    hasConstantTerms_constantMaps.isDense hC Q.maps (RingHom.id k[X]) 1 t).exists_eq
    (dominates_constantMaps hD) (t := t) (g' := g) (by rw [pow_one, ← hg]; abel)
  exact ⟨f, by rw [← pow_one (Polynomial.X : k[X]), ← hf]; rfl⟩

end Quantisation

end FurtherTheorems.EtingofKazhdan
