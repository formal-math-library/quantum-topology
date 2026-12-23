import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lift
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.AffineGroup.Smooth
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Torsors on the formal disc have sections

Over an algebraically closed field of characteristic zero a torsor under an affine group of finite
type on the spectrum of the power series is smooth with a non-empty closed fibre, so a point of
that fibre lifts to a section.

## Main results

* `LanglandsTheory.exists_torsor_section`: the section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct PowerSeries

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- A non-zero algebra of finite type over an algebraically closed field has a point. -/
theorem exists_algHom_of_finiteType {B : Type u} [CommRing B] [Algebra k B] [Nontrivial B]
    [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType k (B ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k m) Ideal.Quotient.mk_surjective
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  have hb : Function.Bijective (algebraMap k (B ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m)) hb).symm.toAlgHom.comp
    (Ideal.Quotient.mkₐ k m)⟩

variable [CharZero k] {H S : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing S] [Algebra k S]

/-- **A torsor on a copy of the spectrum of the power series has a section.** -/
theorem exists_torsor_section (e : S ≃ₐ[k] k⟦X⟧)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S)).asOver (Spec (.of k)))) :
    ∃ s : (Spec (.of S)).asOver (Spec (.of k)) ⟶ P.tot, s ≫ P.proj = 𝟙 _ := by
  obtain ⟨A, _, _, _, _, ρ, hρ, i, hi⟩ := P.exists_isModel
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := hi.isTorsor.smooth
  have := hi.isTorsor.faithfullyFlat
  let _ : Algebra k⟦X⟧ S := e.symm.toRingHom.toAlgebra
  let _ : Algebra k⟦X⟧ A := ((algebraMap S A).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower k⟦X⟧ S A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k⟦X⟧ S := .of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId k⟦X⟧ S) e.symm.bijective)
  have : Algebra.FormallySmooth k⟦X⟧ A := .comp k⟦X⟧ S A
  let _ : Algebra S k := (PowerSeries.constantCoeff.comp e.toRingHom).toAlgebra
  obtain ⟨z⟩ : Nonempty (k ⊗[S] A →ₐ[k] k) := by
    have : Nontrivial (k ⊗[S] A) := Module.FaithfullyFlat.rTensor_nontrivial S A k
    exact exists_algHom_of_finiteType
  let p : A →+* k :=
    z.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[S] k ⊗[S] A).toRingHom
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := k) (R' := k) p fun f => by
    refine (congrArg z ((AlgHom.commutes
      (Algebra.TensorProduct.includeRight : A →ₐ[S] k ⊗[S] A) (e.symm f)).trans
      (Algebra.TensorProduct.algebraMap_apply (e.symm f)))).trans ?_
    refine (z.commutes (algebraMap S k (e.symm f))).trans ?_
    exact congrArg PowerSeries.constantCoeff (e.apply_symm_apply f)
  have hq' : ∀ s : S, e.symm (q (algebraMap S A s)) = s := fun s => by
    conv_lhs => rw [← e.symm_apply_apply s]
    refine (congrArg e.symm ((hq (e s)).trans ?_)).trans (e.symm_apply_apply s)
    simp
  let σ : A →ₐ[k] S :=
    { e.symm.toRingHom.comp q with
      commutes' := fun c => by
        change e.symm (q (algebraMap k A c)) = _
        rw [IsScalarTower.algebraMap_apply k S A]
        exact hq' _ }
  refine ⟨algHomEquivSpec σ ≫ i.inv, ?_⟩
  rw [Category.assoc, hi.inv_proj, ← algHomEquivSpec_comp,
    show σ.comp (IsScalarTower.toAlgHom k S A) = AlgHom.id k S from AlgHom.ext hq',
    algHomEquivSpec_id]

end LanglandsTheory
