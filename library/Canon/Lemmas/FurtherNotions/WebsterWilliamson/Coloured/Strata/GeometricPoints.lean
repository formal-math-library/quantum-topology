import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.UnitSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Point

/-!
# The free sheaf of a geometric point

The spectrum of an algebraically closed field has no coverings, except those with a section. So the
free sheaf of a chart with the functions `F` has no extensions by other sheaves.

## Main results

* `FurtherNotions.WebsterWilliamson.projective_freeYoneda`: the free sheaf is projective.
* `FurtherNotions.WebsterWilliamson.exists_zsmul_chartUnit_eq`: its maps to a constant sheaf are
  multiples of the constant section one.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {p : Chart S F} (hp : Function.Bijective (algebraMap F p.ring))

include hp

/-- Étale charts over a geometric point have sections. -/
theorem exists_comp_eq_id_of_bijective [IsAlgClosed F] {q : Chart S F} {f : q ⟶ p}
    (hf : Chart.IsEtale f) [Nontrivial q.ring] : ∃ s : p ⟶ q, s.power = 0 ∧ s ≫ f = 𝟙 p := by
  obtain ⟨σ⟩ := IsPoint.nonempty_algHom F q.ring
  let σ' : q.ring →ₐ[k] p.ring := (IsScalarTower.toAlgHom k F p.ring).comp (σ.restrictScalars k)
  have h : σ'.comp f.algHom = AlgHom.id k p.ring := AlgHom.ext fun x ↦ by
    obtain ⟨c, rfl⟩ := hp.2 x
    have h₁ := f.algHom_frobenius c
    rw [hf.power_eq, zpow_zero] at h₁
    exact (congrArg σ' h₁).trans (congrArg (algebraMap F p.ring) (σ.commutes c))
  have ht : mapGroup σ' f.translation • mapPoint σ' q.point = p.point := by
    rw [← mapPoint_smul, f.translation_smul, ← mapPoint_comp, h, mapPoint_id]
  refine ⟨.mk σ' 0 (fun c ↦ congrArg (algebraMap F p.ring) (σ.commutes c))
    (mapGroup σ' f.translation)⁻¹ (inv_smul_eq_iff.2 ht.symm) hf.level_eq.ge, rfl,
    Chart.Hom.ext h ((zero_add _).trans hf.power_eq) (mul_inv_cancel _)⟩

/-- The free sheaf of a geometric point is projective. -/
theorem projective_freeYoneda [IsAlgClosed F] {R : Type} [CommRing R] :
    Projective (Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of R R)) where
  factors {G G'} f e _ := by
    have : Nontrivial p.ring := hp.1.nontrivial
    obtain ⟨T⟩ : Nonempty (PrimeSpectrum p.ring) := inferInstance
    obtain ⟨q, g, hg, ⟨T', -⟩, t, ht⟩ := exists_isEtale_app_eq e (sectionEquiv f) T
    have := T'.nontrivial
    obtain ⟨s, -, hs⟩ := exists_comp_eq_id_of_bijective hp hg
    refine ⟨sectionEquiv.symm (G.obj.map s.op t), sectionEquiv.injective ?_⟩
    rw [sectionEquiv_comp, AddEquiv.apply_symm_apply]
    refine (NatTrans.naturality_apply e.hom s.op t).trans ?_
    rw [ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hs, op_id,
      CategoryTheory.Functor.map_id]
    rfl

/-- The maps from the free sheaf of a geometric point to a twist of the constant sheaf are multiples
of the constant section one. -/
theorem exists_zsmul_chartUnit_eq {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {b : ℤ}
    (f : Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) ⟶
      constantSheaf F ℓ ∅ b) : ∃ a : ℤ, a • chartUnit p b = f := by
  let M := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])} ^ p.level
  let s : LocallyConstant (p.locus ∅) M := sectionEquiv f
  have : Nontrivial p.ring := hp.1.nontrivial
  obtain ⟨T⟩ : Nonempty (PrimeSpectrum p.ring) := inferInstance
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (s ⟨T, fun _ h ↦ h.elim⟩)
  have hc' : (Submodule.Quotient.mk c : M) = (c.appr p.level : ℤ) • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Ideal.span_singleton_pow, zsmul_one,
      Int.cast_natCast]
    exact PadicInt.appr_spec _ c
  refine ⟨c.appr p.level, sectionEquiv.injective ?_⟩
  rw [map_zsmul, sectionEquiv_chartUnit]
  refine LocallyConstant.ext fun T' ↦ ?_
  have hT : T' = ⟨T, fun _ h ↦ h.elim⟩ := Subtype.ext
    (PrimeSpectrum.comap_injective_of_surjective _ hp.2 (Subsingleton.elim _ _))
  exact hc'.symm.trans (hc.trans (congrArg s hT.symm))

end FurtherNotions.WebsterWilliamson
