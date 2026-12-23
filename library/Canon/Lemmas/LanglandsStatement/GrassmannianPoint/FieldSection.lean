import Canon.Lemmas.LanglandsTheory.CartanPosition.Section

/-!
# Torsors on the disc over a field extension

Over an algebraically closed extension `K` of a field of characteristic zero a torsor under an
affine group of finite type on the spectrum of `K⟦X⟧` has a section.

## Main results

* `LanglandsStatement.exists_torsor_section_field`: the section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct PowerSeries

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H S : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing S] [Algebra k S] {K : Type u} [Field K] [IsAlgClosed K]
  [Algebra k K]

/-- **A torsor on a copy of the spectrum of the power series over `K` has a section.** -/
theorem exists_torsor_section_field (e : S ≃ₐ[k] K⟦X⟧)
    (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Spec (.of S)).asOver (Spec (.of k)))) :
    ∃ s : (Spec (.of S)).asOver (Spec (.of k)) ⟶ P.tot, s ≫ P.proj = 𝟙 _ := by
  obtain ⟨A, _, _, _, _, ρ, hρ, i, hi⟩ := P.exists_isModel
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := hi.isTorsor.smooth
  have := hi.isTorsor.faithfullyFlat
  let _ : Algebra K⟦X⟧ S := e.symm.toRingHom.toAlgebra
  let _ : Algebra K⟦X⟧ A := ((algebraMap S A).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower K⟦X⟧ S A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth K⟦X⟧ S := .of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId K⟦X⟧ S) e.symm.bijective)
  have : Algebra.FormallySmooth K⟦X⟧ A := .comp K⟦X⟧ S A
  let _ : Algebra S K := (PowerSeries.constantCoeff.comp e.toRingHom).toAlgebra
  obtain ⟨z⟩ : Nonempty (K ⊗[S] A →ₐ[K] K) := by
    have : Nontrivial (K ⊗[S] A) := Module.FaithfullyFlat.rTensor_nontrivial S A K
    exact LanglandsTheory.exists_algHom_of_finiteType
  let p : A →+* K :=
    z.toRingHom.comp (Algebra.TensorProduct.includeRight : A →ₐ[S] K ⊗[S] A).toRingHom
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := K) (R' := K) p fun f => by
    refine (congrArg z ((AlgHom.commutes
      (Algebra.TensorProduct.includeRight : A →ₐ[S] K ⊗[S] A) (e.symm f)).trans
      (Algebra.TensorProduct.algebraMap_apply (e.symm f)))).trans ?_
    refine (z.commutes (algebraMap S K (e.symm f))).trans ?_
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

end LanglandsStatement
