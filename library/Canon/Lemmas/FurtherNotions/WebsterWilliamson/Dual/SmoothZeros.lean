import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantImage

/-!
# Smooth closed substacks

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.HasSmoothZeros Z`: the common zeros of the functions in `Z` on a
  quotient stack are smooth.
* `FurtherNotions.WebsterWilliamson.hasSmoothZeros_of_lift`: this is true if points lift along ideals of
  square zero.
* `FurtherNotions.WebsterWilliamson.hasSmoothZeros_empty`: stacks with a smooth space.
-/

open CategoryTheory WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}

/-- The common zeros of functions on a quotient stack are smooth, if they are smooth on every affine
scheme of finite type with a smooth map to the stack. -/
def HasSmoothZeros (Z : Set (SemiInvariant S)) : Prop :=
  ∀ ⦃A : Type⦄ [CommRing A] [Algebra k A] [Algebra.FiniteType k A] ⦃x : S.Points A⦄, IsSmooth x →
    Algebra.FormallySmooth k (A ⧸ Ideal.span ((fun c ↦ c.value x) '' Z))

/-- The common zeros are smooth if points lift along ideals of square zero. -/
theorem hasSmoothZeros_of_lift {Z : Set (SemiInvariant S)}
    (hZ : ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I ^ 2 = ⊥ → ∀ y : S.Points (A ⧸ I),
      (∀ c ∈ Z, c.value y = 0) →
        ∃ z : S.Points A, mapPoint (Ideal.Quotient.mkₐ k I) z = y ∧ ∀ c ∈ Z, c.value z = 0) :
    HasSmoothZeros Z := by
  refine fun A _ _ _ x hx ↦ .of_comp_surjective fun D _ _ L hL f ↦ ?_
  let J := Ideal.span ((fun c ↦ c.value x) '' Z)
  let f' : A →ₐ[k] D ⧸ L := f.comp (Ideal.Quotient.mkₐ k J)
  obtain ⟨z, hz, hz'⟩ := hZ D L hL (mapPoint f' x) fun c hc ↦ (c.map_value f' x).symm.trans
    ((congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨c, hc, rfl⟩))).trans
      (map_zero f))
  obtain ⟨h, g, h₁, -, h₂⟩ := hx D L hL z f' 1 ((one_smul _ _).trans hz.symm)
  have h₃ : J ≤ RingHom.ker h := Ideal.span_le.2 (by
    rintro _ ⟨c, hc, rfl⟩
    refine (c.map_value h x).trans (associated_zero_iff_eq_zero _ |>.1 ?_)
    rw [← hz' c hc, ← h₂]
    exact (c.associated_value_smul g _).symm)
  exact ⟨Ideal.Quotient.liftₐ J h fun a ha ↦ h₃ ha, Ideal.Quotient.algHom_ext _ h₁⟩

/-- A stack with a smooth space is smooth. -/
theorem hasSmoothZeros_empty (hS : S.HasSmoothSpace) : HasSmoothZeros (∅ : Set (SemiInvariant S)) :=
  fun A _ _ _ x hx ↦ by
    have := hS.smooth hx
    rw [Set.image_empty, Ideal.span_empty]
    exact .of_equiv (AlgEquiv.quotientBot k A).symm

/-- The zeros on a chart in an affine scheme are smooth. -/
theorem HasSmoothZeros.formallySmooth {Z : Set (SemiInvariant S)} (hZ : HasSmoothZeros Z) {B : Type}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] {I : Ideal B} {x : S.Points (B ⧸ I)}
    (hx : IsSmooth x) : Algebra.FormallySmooth k (B ⧸ (Ideal.span ((fun c ↦ c.value x) '' Z)).comap
      (Ideal.Quotient.mk I)) := by
  have := hZ hx
  let J := Ideal.span ((fun c ↦ c.value x) '' Z)
  let f := (Ideal.Quotient.mkₐ k J).comp (Ideal.Quotient.mkₐ k I)
  have hf : RingHom.ker f = J.comap (Ideal.Quotient.mk I) := Ideal.ext fun b ↦
    Ideal.Quotient.eq_zero_iff_mem (I := J) (a := Ideal.Quotient.mk I b)
  rw [← hf]
  exact .of_equiv (Ideal.quotientKerAlgEquivOfSurjective (f := f)
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)).symm

end FurtherNotions.WebsterWilliamson
