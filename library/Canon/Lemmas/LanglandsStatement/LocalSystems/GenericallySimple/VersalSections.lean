import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Dedekind
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.ConstantSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.LieDeformation
import Canon.Lemmas.FurtherProofs.CurveTorsor.ExtendLie
import Canon.Lemmas.FurtherProofs.CurveTorsor.Torsor
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedDegree
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.TrivialCocycles

/-!
# Sections of the adjoint bundle at a versal point

The Kodaira–Spencer classes of a torsor of a reductive group over the points of a curve of genus at
least two with values in a field span a subspace of the first cohomology of the adjoint bundle.
When its codimension is at most the number of sections of the adjoint bundle beyond the centre of
the Lie algebra, there are no such sections.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_quotient_span_isDeformation_le`: deformations of
  the semisimple part of the adjoint bundle.
* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_sections_eq_of_finrank_le`: the sections of the
  adjoint bundle are central.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open LieAlgebra (IsCentralSplitting)

universe u

/-- **The genus of a curve over an extension of the ground field.** -/
theorem ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.genus_eq {k K F : Type u} [Field k]
    [IsAlgClosed k] {C : TwoChartCurve k} [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] [Field F] [Algebra K F]
    {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ) : genus K F = finrank k
      (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) := by
  have := hψ.isCurveField
  let _ : Algebra (C.baseChange K).A F := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (C.baseChange K).A F := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : IsFractionRing (C.baseChange K).A F := hψ.isFractionRing
  let f := C.i₀.toLinearMap.coprod C.i₁.toLinearMap
  have h : LinearMap.range (f.baseChange K) =
      LinearMap.range (C.res₀ K).toLinearMap ⊔ LinearMap.range (C.res₁ K).toLinearMap := by
    rw [← LinearMap.range_coprod, ← LinearMap.range_comp_of_range_eq_top _
      (TensorProduct.prodRight k K K C.A₀ C.A₁).range]
    refine congrArg LinearMap.range (TensorProduct.AlgebraTensorModule.ext fun r x ↦ ?_)
    simp [f, tmul_add]
  rw [← LinearMap.range_coprod, ← f.finrank_quotient_range_baseChange K, h]
  exact (C.baseChange K).genus_eq_finrank_quotient F

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field K] [Algebra k K] {C : TwoChartCurve k} {T : TwoChartTorsor H C K} {n : ℕ}
  {b : Basis (Fin n) k (PointDerivation k H)}

/-- The Kodaira–Spencer classes have finite codimension. -/
theorem finite_quotient_span_isKodairaSpencer {d : Fin n → Fin n → H}
    {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
    (hc : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i)) :
    Module.Finite K (T.P.rows (fun i l ↦ antipode k (d l i)) ⧸ Submodule.span K
      {v | ∃ D : Derivation k K K, (Hom.id T).IsKodairaSpencer hb D v}) := by
  obtain ⟨a, φ, hφ⟩ := T.exists_surjective_coprod hc 0
  refine Module.Finite.of_surjective (Submodule.mkQ _ ∘ₗ φ) fun q ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨⟨u, r⟩, rfl⟩ := hφ v
  refine ⟨r, ?_⟩
  rw [LinearMap.coprod_apply, map_add, LinearMap.comp_apply, right_eq_add]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨0, ?_⟩)
  exact Hom.isKodairaSpencer_zero_iff.2 ⟨u, (T.cechBase_apply u).symm⟩

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] [IsAlgClosed K]

section Part

variable {F : Type u} [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F]
  [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)] {ψ : K ⊗[k] C.A →ₐ[K] F}
  {S : Type u} [LieRing S] [LieAlgebra k S] {p : (T.generic ψ).A →ₐ[F] F}
  {π : PointDerivation k H →ₗ⁅k⁆ S} {ι : S →ₗ[k] PointDerivation k H} {κ : Type*} [Fintype κ]
  {χ : κ → Dual k (PointDerivation k H)}

open Classical in
/-- **The deformations of the bundle of Lie algebras** have at most the codimension of the
Kodaira–Spencer classes. -/
theorem finrank_quotient_span_isDeformation_le (hπ : IsCentralSplitting π ι χ)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hb : ∀ j, adjointCoact k H (b j) =
      ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j) :
    finrank K (H1 (T.lieLattice p b ι) ⧸ Submodule.span K (Submodule.mkQ _ ''
      {a : adeles (T.lieLattice p b ι) | ∃ D δ δ', IsDeformation (T.lieLattice p b ι) D δ δ' a})) ≤
    finrank K (T.P.rows (adjointCoeff b) ⧸ Submodule.span K
      {v | ∃ D : Derivation k K K, (Hom.id T).IsKodairaSpencer hb D v}) := by
  have := hψ.isCurveField
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  have := T.finite_quotient_span_isKodairaSpencer (hb := hb) hc
  have hL : IsLatticeFamily (T.lieLattice p b ι) := isLatticeFamily_lieLattice hπ hψ
  let t := ψ (C.coord K)
  let g : T.P.rows (adjointCoeff b) →ₗ[K] F ⊗[k] S :=
    { toFun := fun v ↦ -(T.generic ψ).liePart p b π (T.toFibre ψ _ v)
      map_add' := fun v w ↦ (congrArg Neg.neg ((congrArg ((T.generic ψ).liePart p b π)
        (map_add (T.toFibre ψ _) v w)).trans (map_add _ _ _))).trans (neg_add _ _)
      map_smul' := fun r v ↦ (congrArg Neg.neg ((congrArg ((T.generic ψ).liePart p b π)
        ((T.toFibre_smul ψ _ v).trans (congrArg (· • T.toFibre ψ _ v) (ψ.commutes r)))).trans
          (map_smul _ _ _))).trans ((smul_neg _ _).symm.trans (algebraMap_smul F r _)) }
  let Φ : F ⊗[k] S →ₗ[K] Place K F → F ⊗[k] S :=
    LinearMap.pi fun x ↦ if t ∈ x.ring then 0 else LinearMap.id
  have hΦ (v) : Φ v = fun x ↦ if t ∈ x.ring then 0 else v := funext fun x ↦ by
    by_cases hx : t ∈ x.ring <;> simp [Φ, hx]
  have hΦ' (v) : Φ v ∈ adeles (T.lieLattice p b ι) :=
    mem_adeles.2 ((finite_setOf_notMem (k := K) t).subset fun x hx hxt ↦ hx (by
      rw [hΦ]
      beta_reduce
      rw [if_pos hxt]
      exact zero_mem _))
  let N := Submodule.span K (Submodule.mkQ (Submodule.comap (adeles (T.lieLattice p b ι)).subtype
    (principalPart (T.lieLattice p b ι))) '' {a : adeles (T.lieLattice p b ι) |
      ∃ D δ δ', IsDeformation (T.lieLattice p b ι) D δ δ' a})
  let f : T.P.rows (adjointCoeff b) →ₗ[K] H1 (T.lieLattice p b ι) ⧸ N :=
    N.mkQ ∘ₗ Submodule.mkQ _ ∘ₗ Φ.codRestrict (adeles (T.lieLattice p b ι)) hΦ' ∘ₗ g
  have hf : Function.Surjective f := fun q ↦ by
    obtain ⟨q, rfl⟩ := N.mkQ_surjective q
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨w, hw, hwa⟩ := exists_sub_mem_principalPart hL hψ.transcendental ha
    obtain ⟨v, hv⟩ := (T.mem_range_toFibre_iff hψ hc (T.lieFibre p b ι w)).2 hw
    have hg : g (-v) = w := by
      rw [map_neg]
      exact (neg_neg _).trans ((congrArg ((T.generic ψ).liePart p b π) hv).trans
        ((T.generic ψ).liePart_lieSection p b hπ w))
    refine ⟨-v, congrArg N.mkQ ((Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 ?_))⟩
    change Φ (g (-v)) - a ∈ _
    rwa [hg, hΦ]
  have hker : Submodule.span K {v | ∃ D : Derivation k K K, (Hom.id T).IsKodairaSpencer hb D v} ≤
      LinearMap.ker f := Submodule.span_le.2 fun v ⟨D, hv⟩ ↦
    (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨_, by
      change ∃ D δ δ', IsDeformation (T.lieLattice p b ι) D δ δ' (Φ (g v))
      rw [hΦ]
      exact exists_isDeformation hπ hψ hb hv, rfl⟩)
  exact LinearMap.finrank_le_finrank_of_surjective (f := Submodule.liftQ _ f hker) fun q ↦
    (hf q).imp' (Submodule.mkQ _) fun _ ↦ id

/-- **The sections of the adjoint bundle at a versal point** of a family of torsors are at most the
coordinates on the centre. -/
theorem finrank_H0_lattice_le_of_finrank_le [FiniteDimensional k S] [LieAlgebra.IsKilling k S]
    (hH : HopfAlgebra.IsReductive k H) (hπ : IsCentralSplitting π ι χ)
    (hψ : TwoChartCurve.IsFunctionField ψ) (hb : ∀ j, adjointCoact k H (b j) =
      ∑ i, b i ⊗ₜ FDComod.coeff (adjointComodule k H) b i j) (p : (T.generic ψ).A →ₐ[F] F)
    (hg : 2 ≤ genus K F) (h : finrank K (T.P.rows (adjointCoeff b) ⧸ Submodule.span K
      {v | ∃ D : Derivation k K K, (Hom.id T).IsKodairaSpencer hb D v}) + Fintype.card κ ≤
        finrank K (H0 (T.lattice ψ (adjointCoeff b)))) :
    finrank K (H0 (T.lattice ψ (adjointCoeff b))) ≤ Fintype.card κ := by
  have := hψ.isCurveField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := CurveTorsor.isKilling_tensorProduct (k := k) F S
  have h1 := finrank_H0_lattice_le (T := T) (b := b) (p := p) hπ hψ
  have h2 := finrank_quotient_span_isDeformation_le (T := T) (b := b) (p := p) hπ hψ hb
  have h3 : H0 (T.lieLattice p b ι) = ⊥ := H0_eq_bot_of_isDeformation hg
    (isLatticeFamily_lieLattice hπ hψ) (fun x u hu v hv ↦ lie_mem_lieLattice hπ hu hv)
    (fun x v ↦ mem_lieLattice_iff_killingForm hπ hψ hH) (h2.trans (by omega)) fun a ha ↦ ha
  rwa [h3, finrank_bot, zero_add] at h1

end Part

/-- **The sections of the adjoint bundle at a versal point of a family of torsors are central.** -/
theorem finrank_sections_eq_of_finrank_le {d : Fin n → Fin n → H}
    {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} (hH : HopfAlgebra.IsReductive k H)
    (hg : 2 ≤ finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔
      LinearMap.range C.i₁.toLinearMap)))
    (h : finrank K (T.P.rows (fun i l ↦ antipode k (d l i)) ⧸ Submodule.span K
      {v | ∃ D : Derivation k K K, (Hom.id T).IsKodairaSpencer hb D v}) +
        finrank k (LieAlgebra.center k (PointDerivation k H)) ≤
          finrank K (LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0))) :
    finrank K (LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0)) =
      finrank k (LieAlgebra.center k (PointDerivation k H)) := by
  refine le_antisymm ?_ (T.finrank_center_le_finrank_sections hb)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  have := C.isDedekindDomain₀ K
  have := C.isDedekindDomain₁ K
  have := C.isDomain (K := K)
  obtain ⟨F, _, _, ψ, hψ⟩ : ∃ (F : Type u) (_ : Field F) (_ : Algebra K F)
      (ψ : K ⊗[k] C.A →ₐ[K] F), TwoChartCurve.IsFunctionField ψ :=
    ⟨FractionRing (K ⊗[k] C.A), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _,
      IsFractionRing.injective _ _, fun z ↦ by
        obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] C.A) z
        exact ⟨a, b, rfl⟩⟩
  let _ : Algebra k F := .compHom F (algebraMap k K)
  have : IsScalarTower k K F := .of_algebraMap_eq fun _ ↦ rfl
  obtain rfl := SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb
  have := hψ.isCurveField
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨p⟩ : Nonempty ((T.generic ψ).A →ₐ[F] F) :=
    CurveTorsor.exists_algHom_of_forall_cocycle (T.generic ψ).isTorsor fun _ S hS hc h1 ↦
      SatakeTheory.CoarseFunctor.exists_mul_comp_eq K hH S hS hc h1
  obtain ⟨π, χ, hπ⟩ := LieAlgebra.exists_isCentralSplitting hH.radical_eq_center
  have := LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have h1 := T.finrank_ker_cechBase hψ
    (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  refine h1.trans_le ((finrank_H0_lattice_le_of_finrank_le hH hπ hψ hb p
    (hψ.genus_eq.symm ▸ hg) ?_).trans_eq (Fintype.card_fin _))
  rw [Fintype.card_fin, ← h1]
  exact h

end ClassicalLanglands.BunG.TwoChartTorsor
