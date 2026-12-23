/-
Morphisms out of the enveloping algebra of a Lie bialgebra over the power series ring.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Enveloping
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitivePart

/-!
# Morphisms out of the enveloping algebra over the power series ring

The enveloping algebra `A` of a Lie bialgebra `V` over `k⟦ħ⟧` has the universal property: a morphism
from `V` to a monoid object that turns the bracket into the commutator extends to a morphism of
monoid objects from `A`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Enveloping.realise`: the homomorphism from the enveloping algebra of
  the Lie algebra of `V` in a realisation.

## Main results

* `FurtherTheorems.EtingofKazhdan.Enveloping.exists_lift`: the universal property.
-/

universe u v t

open CategoryTheory MonoidalCategory FormalHom
open scoped TensorProduct PowerSeries MonObj

namespace FurtherTheorems.EtingofKazhdan.Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V A : SeriesModule.{u, v} k} [LieBialgObj V]
  [MonObj A] (P : Enveloping V A) {B W : SeriesModule.{u, v} k}

section Realise

variable {K : Type t} [CommRing K] [Algebra ℚ K] (E : Realisation (SeriesModule.{u, v} k) K)

/-- The homomorphism from the enveloping algebra of the Lie algebra of `V` in a realisation to the
algebra of `A`. -/
noncomputable def realise : UniversalEnvelopingAlgebra K (E.obj V) →ₐ[K] E.obj A :=
  UniversalEnvelopingAlgebra.lift K (E.lieHom P.incl P.isLieHom)

/-- The homomorphism extends the inclusion of `V`. -/
@[simp]
theorem realise_ι (x : E.obj V) :
    P.realise E (UniversalEnvelopingAlgebra.ι K x) = E.map P.incl x := by
  rw [realise, UniversalEnvelopingAlgebra.lift_ι_apply, Realisation.lieHom_apply]

end Realise

/-- The homomorphism from the enveloping algebra of the Lie algebra `V⟦ħ⟧` to the algebra `A⟦ħ⟧`. -/
noncomputable abbrev toAlg : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₐ[k⟦X⟧]
    (seriesRealisation k).obj A :=
  P.realise (seriesRealisation k)

/-- Morphisms from `A ⊗ A` that agree on the enveloping algebra of `V⟦ħ⟧` are equal. -/
theorem hom_ext_pair {f g : A ⊗ A ⟶ W}
    (h : ∀ x y, (seriesRealisation k).map f ((seriesRealisation k).pair (P.toAlg x) (P.toAlg y)) =
      (seriesRealisation k).map g ((seriesRealisation k).pair (P.toAlg x) (P.toAlg y))) :
    f = g := by
  refine series_hom_ext_pair fun x y => ?_
  refine LinearMap.congr_fun (P.linearMap_ext
    (F := (seriesRealisation k).map f ∘ₗ (seriesRealisation k).pair x)
    (G := (seriesRealisation k).map g ∘ₗ (seriesRealisation k).pair x) fun b => ?_) y
  exact LinearMap.congr_fun (P.linearMap_ext
    (F := (seriesRealisation k).map f ∘ₗ (seriesRealisation k).pair.flip (P.toAlg b))
    (G := (seriesRealisation k).map g ∘ₗ (seriesRealisation k).pair.flip (P.toAlg b))
    fun a => h a b) x

variable [MonObj B]

/-- A morphism from `V` to a monoid object that turns the bracket into the commutator extends to a
morphism of monoid objects from the enveloping algebra. -/
theorem exists_lift {f : V ⟶ B} (hf : IsLieHom f) : ∃ h : A ⟶ B, IsMonHom h ∧ P.incl ≫ h = f := by
  obtain ⟨F, hF⟩ : ∃ F : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₐ[k⟦X⟧]
      (seriesRealisation k).obj B, ∀ x, F (UniversalEnvelopingAlgebra.ι k⟦X⟧ x) =
        (seriesRealisation k).map f x :=
    ⟨UniversalEnvelopingAlgebra.lift k⟦X⟧ ((seriesRealisation k).lieHom f hf), fun x => by
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, Realisation.lieHom_apply]⟩
  obtain ⟨h, hh⟩ := P.exists_map F.toLinearMap
  change ∀ x, (seriesRealisation k).map h (P.toAlg x) = F x at hh
  refine ⟨h, { one_hom := ?_, mul_hom := ?_ }, series_map_injective fun v => ?_⟩
  · refine series_hom_ext_one ?_
    have h1 := hh 1
    rwa [map_one F, map_one P.toAlg, Realisation.one_def, Realisation.one_def,
      ← Realisation.map_comp] at h1
  · refine P.hom_ext_pair fun x y => ?_
    have h1 := hh (x * y)
    rw [map_mul F, map_mul P.toAlg, ← hh, ← hh, Realisation.mul_def, Realisation.mul_def] at h1
    rwa [Realisation.map_comp, Realisation.map_comp, Realisation.map_tensorHom]
  · rw [Realisation.map_comp, ← realise_ι, hh, hF]

end FurtherTheorems.EtingofKazhdan.Enveloping
