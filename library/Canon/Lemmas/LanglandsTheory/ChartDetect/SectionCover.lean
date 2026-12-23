import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsTheory.ChartDetect.FiniteCover
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent

/-!
# Sections of torsors on discs after a dominant change of parameters

A torsor under a group of finite type in characteristic zero on the disc of a tuple over a domain
of finite type has sections over the discs over some larger domain of finite type: a section over
the graphs exists over an algebraic closure of the fractions, so over a domain of finite type
algebraic over the first, and lifts to the disc, which is complete along the graphs.

## Main results

* `LanglandsTheory.exists_section_after_cover`: the sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Sections after a change of parameters.**  Over the discs over some domain of finite type
containing the parameters a torsor on a disc has sections. -/
theorem exists_section_after_cover (D : PuncturedDiscData X) (hD : D.punctured = ∅)
    [IsDomain D.algebra] [Algebra.FiniteType k D.algebra]
    (P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (_ : IsDomain A₁)
      (_ : Algebra.FiniteType k A₁) (ι : D.algebra →ₐ[k] A₁), Function.Injective ι ∧
      (∀ x : A₁, x ≠ 0 → ∃ y, y ≠ 0 ∧ x ∣ ι y) ∧
      ∀ (D' : PuncturedDiscData X) (φ : D ⟶ D'), D'.punctured = ∅ →
        ∀ h : A₁ →ₐ[k] D'.algebra, h.comp ι = φ.map.hom →
          ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj D') ⟶ P.tot,
            s ≫ P.proj = testHom (PuncturedDiscData.functionsFunctor.map φ) := by
  let Φ := PuncturedDiscData.functionsFunctor (X := X)
  obtain ⟨T, _, _, _, _, ρ, hρ, e, he⟩ :=
    SchemeTorsor.exists_isModel (k := k) (H := H) (S := (Φ.obj D : Type u)) P
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := he.isTorsor.smooth
  have := he.isTorsor.faithfullyFlat
  let J := LanglandsSpectral.graphsFunctionsIdeal D
  let _ : Algebra D.algebra (Φ.obj D) := DiscSections.baseAlgebra D
  let _ := (Φ.map (PointsDescend.toPunctureAll D)).hom.toRingHom.toAlgebra
  have hband := LanglandsSpectral.isBandIdeal_graphs hD (PointsDescend.toPunctureAll D) rfl
  have := hband.finite_quotient 1
  have := hband.projective_quotient 1
  let Γ := (Φ.obj D : Type u) ⧸ J ^ 1
  obtain ⟨A₁, _, _, _, _, _, _, hinj, halg, f, hf⟩ :=
    exists_algHom_tensorProduct k D.algebra Γ (Γ ⊗[(Φ.obj D : Type u)] T)
  refine ⟨A₁, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k D.algebra A₁, hinj, fun x hx =>
      (halg.isAlgebraic x).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hx),
    fun D' φ hD' h hh => ?_⟩
  let τ : discRing D'.tuple ≃+* (Φ.obj D' : Type u) :=
    RingEquiv.ofBijective (toPuncturedAt D'.tuple D'.puncturedLabels).hom
      (LanglandsSpectral.bijective_toPuncturedAt hD')
  let p := Ideal.Quotient.mk (discKer D'.tuple 0)
  let a : A₁ →+* discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    (p.comp τ.symm.toRingHom).comp (D'.baseHom.comp h.toRingHom)
  let ψ : (Φ.obj D : Type u) →+* discRing D'.tuple :=
    τ.symm.toRingHom.comp (Φ.map φ).hom.toRingHom
  have hψ : ∀ s ∈ J ^ 1, (p.comp ψ) s = 0 := fun s hs => by
    rw [pow_one] at hs
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    obtain ⟨t, ht, e⟩ := (Ideal.mem_map_iff_of_surjective _ τ.surjective).1
      (LanglandsSpectral.map_graphsFunctionsIdeal_le φ (Ideal.mem_map_of_mem _ hs))
    exact (τ.symm_apply_eq.2 e.symm) ▸ ht
  let b := Ideal.Quotient.lift (J ^ 1) (p.comp ψ) hψ
  let _ : Algebra D.algebra (discRing D'.tuple ⧸ discKer D'.tuple 0) :=
    (a.comp (algebraMap D.algebra A₁)).toAlgebra
  let aA : A₁ →ₐ[D.algebra] discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    { a with commutes' := fun _ => rfl }
  let bA : Γ →ₐ[D.algebra] discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    { b with
      commutes' := fun r => by
        show p (τ.symm ((Φ.map φ).hom (D.baseHom r))) = p (τ.symm (D'.baseHom (h _)))
        exact congrArg (fun z => p (τ.symm z))
          ((PuncturedDiscData.functionsFunctor_baseHom φ r).trans
            (congrArg D'.baseHom (AlgHom.congr_fun hh r).symm)) }
  let g := (Algebra.TensorProduct.lift aA bA fun _ _ => Commute.all _ _).toRingHom.comp
    (f.comp (Algebra.TensorProduct.includeRight : T →ₐ[(Φ.obj D : Type u)] Γ ⊗[_] T).toRingHom)
  let _ : Algebra (Φ.obj D : Type u) (discRing D'.tuple) := ψ.toAlgebra
  let gA : T →ₐ[(Φ.obj D : Type u)] discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    { g with
      commutes' := fun s => by
        show Algebra.TensorProduct.lift aA bA (fun _ _ => Commute.all _ _)
          (f (1 ⊗ₜ algebraMap _ T s)) = p (ψ s)
        rw [← Algebra.TensorProduct.algebraMap_apply' (A := Γ) s,
          IsScalarTower.algebraMap_apply (Φ.obj D : Type u) Γ (Γ ⊗[(Φ.obj D : Type u)] T), hf,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rfl }
  have : IsAdicComplete (discKer D'.tuple 0) (discRing D'.tuple) :=
    LanglandsSpectral.isAdicComplete_discKer (k := k) (A := D'.algebra) D'.tuple
  obtain ⟨σ₀, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete gA
  have hσ : ∀ s, τ (σ₀ (algebraMap (Φ.obj D : Type u) T s)) = (Φ.map φ).hom s := fun s =>
    (congrArg τ (σ₀.commutes s)).trans (τ.apply_symm_apply _)
  let σ : T →ₐ[k] (Φ.obj D' : Type u) :=
    { τ.toRingHom.comp σ₀.toRingHom with
      commutes' := fun c => by
        show τ (σ₀ (algebraMap k T c)) = _
        rw [IsScalarTower.algebraMap_apply k (Φ.obj D : Type u) T, hσ]
        exact (Φ.map φ).hom.commutes c }
  refine ⟨algHomEquivSpec σ ≫ e.inv, ?_⟩
  refine ((Category.assoc _ _ _).trans (congrArg (algHomEquivSpec σ ≫ ·) he.inv_proj)).trans ?_
  refine (algHomEquivSpec_comp _ _).symm.trans ?_
  rw [show σ.comp (IsScalarTower.toAlgHom k (Φ.obj D : Type u) T) = (Φ.map φ).hom from
    AlgHom.ext hσ]
  exact Over.OverMorphism.ext rfl

end LanglandsTheory
