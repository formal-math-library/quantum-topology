import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothPointCover
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.DiscQuotientChange
import Canon.Lemmas.LanglandsSpectral.HK.Torsor.DiscDescent

/-!
# Sections of torsors on discs over a smooth covering

A torsor under a group of finite type in characteristic zero on the disc of a tuple has sections
over the discs over a smooth covering of the parameters: the functions on the graphs are finite
projective over the parameters, so a section over the graphs exists on such a covering, and it
lifts to the disc, which is complete along the graphs.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 1.3.7.

## Main results

* `LanglandsTheory.exists_section_after_smooth_cover`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Sections over a smooth covering of the parameters.**  A torsor on the disc of a tuple has
sections on the discs over some smooth covering of the parameters. -/
theorem exists_section_after_smooth_cover (D : PuncturedDiscData X) (hD : D.punctured = ∅)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    ∃ (W : CommAlgCat.{u} k) (ι : D.algebra ⟶ W), ι.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ι.hom.toRingHom) ∧
      ∀ (D' : PuncturedDiscData X) (φ : D ⟶ D'), D'.punctured = ∅ →
        ∀ h : W ⟶ D'.algebra, ι ≫ h = φ.map →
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
  obtain ⟨W, _, _, hWs, hW, ⟨f⟩⟩ := exists_smooth_point_cover (B := D.algebra) (Γ := Γ)
    (T := Γ ⊗[(Φ.obj D : Type u)] T)
  let _ : Algebra k W := ((algebraMap D.algebra W).comp (algebraMap k D.algebra)).toAlgebra
  let ι : D.algebra ⟶ CommAlgCat.of k W :=
    CommAlgCat.ofHom ⟨algebraMap D.algebra W, fun _ => rfl⟩
  refine ⟨CommAlgCat.of k W, ι, RingHom.smooth_algebraMap.2 hWs, hW,
    fun D' φ hD' h hh => ?_⟩
  let τ : discRing D'.tuple ≃+* (Φ.obj D' : Type u) :=
    RingEquiv.ofBijective (toPuncturedAt D'.tuple D'.puncturedLabels).hom
      (LanglandsSpectral.bijective_toPuncturedAt hD')
  let p := Ideal.Quotient.mk (discKer D'.tuple 0)
  let a : W →+* discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    (p.comp τ.symm.toRingHom).comp (D'.baseHom.comp h.hom.toRingHom)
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
    (a.comp (algebraMap D.algebra W)).toAlgebra
  let aA : W →ₐ[D.algebra] discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    { a with commutes' := fun _ => rfl }
  let bA : Γ →ₐ[D.algebra] discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    { b with
      commutes' := fun r => by
        show p (τ.symm ((Φ.map φ).hom (D.baseHom r))) = p (τ.symm (D'.baseHom (h.hom _)))
        exact congrArg (fun z => p (τ.symm z))
          ((PuncturedDiscData.functionsFunctor_baseHom φ r).trans
            (congrArg D'.baseHom (congrArg (fun g : D.algebra ⟶ D'.algebra => g.hom r) hh).symm)) }
  let g := (Algebra.TensorProduct.lift bA aA fun _ _ => Commute.all _ _).toRingHom.comp
    (f.toRingHom.comp
      (Algebra.TensorProduct.includeRight : T →ₐ[(Φ.obj D : Type u)] Γ ⊗[_] T).toRingHom)
  let _ : Algebra (Φ.obj D : Type u) (discRing D'.tuple) := ψ.toAlgebra
  let gA : T →ₐ[(Φ.obj D : Type u)] discRing D'.tuple ⧸ discKer D'.tuple 0 :=
    { g with
      commutes' := fun s => by
        show Algebra.TensorProduct.lift bA aA (fun _ _ => Commute.all _ _)
          (f (1 ⊗ₜ algebraMap _ T s)) = p (ψ s)
        rw [← Algebra.TensorProduct.algebraMap_apply' (A := Γ) s,
          IsScalarTower.algebraMap_apply (Φ.obj D : Type u) Γ (Γ ⊗[(Φ.obj D : Type u)] T),
          f.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.lift_tmul,
          map_one, mul_one]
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
