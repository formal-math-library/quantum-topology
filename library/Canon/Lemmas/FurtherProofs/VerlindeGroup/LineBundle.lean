/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lemmas.ClassicalLanglands.Semistable.FieldExtension
import Canon.Lemmas.Supplements.BasicLineBundle.AmpleRoot
import Canon.Lemmas.Supplements.BasicLineBundle.UnitaryGroup
import Canon.Lemmas.FurtherNotions.NormalisedForm
import Canon.Lemmas.FurtherProofs.AffineModules.RootVectorData
import Canon.Lemmas.FurtherProofs.BasicBundle.Existence
import Canon.Lemmas.FurtherProofs.BasicBundle.FamilyLine
import Canon.Lemmas.FurtherProofs.BundlePicard.Picard
import Canon.Lemmas.FurtherProofs.BundleProducts.WordCharts
import Canon.Lemmas.FurtherProofs.BundleQuotient.AmpleGenerator
import Canon.Lemmas.FurtherProofs.BundleQuotient.FactorRepresentation
import Canon.Lemmas.FurtherProofs.CompactFactors.BigCell
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Simple
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Cell
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Complexification
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Positive
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.OneFactor
import Canon.Lemmas.FurtherProofs.CompactFactors.CellDatum

/-!
# The ample generator of a curve

The complexification of a simply connected compact group is a group with a cell, so the stack of its
bundles on a curve has a root of the determinant bundles.  The sections of its powers are the vacua
of the levels, whose number is the Verlinde number.  For a simple group it is an ample generator of
the group of line bundles, so a basic line bundle.

## Main results

* `FurtherProofs.VerlindeRow.exists_ampleLineBundle`: **the line bundle.**
* `FurtherProofs.VerlindeRow.finrank_sections_of_isBasicLineBundle`: the sections of its powers
  under every complexification of the group.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup CategoryTheory Limits AlgebraicGeometry
open ClassicalLanglands StatementNotions
open KTheory KTheory.ConjugationTwisting HopfAlgebra LieAlgebra CFT StackVerlinde.Bridge
open LowDimensionalTopology.Complexification
open scoped Matrix.Norms.L2Operator TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace FurtherProofs.VerlindeRow

/-- Semilinear isomorphisms preserve the dimension. -/
theorem finite_and_finrank_eq {R R' M M' : Type*} [CommRing R] [CommRing R'] [AddCommGroup M]
    [AddCommGroup M'] [Module R M] [Module R' M'] (σ : R' ≃+* R) (E : M ≃+ M')
    (hE : ∀ c s, E (σ c • s) = c • E s) [Module.Finite R' M'] :
    Module.Finite R M ∧ finrank R M = finrank R' M' := by
  let f : M' →ₛₗ[(σ : R' →+* R)] M :=
    { toFun := E.symm
      map_add' := map_add _
      map_smul' := fun c s => by
        rw [AddEquiv.symm_apply_eq]
        exact ((hE c (E.symm s)).trans (by rw [E.apply_symm_apply])).symm }
  have : RingHomSurjective (σ : R' →+* R) := ⟨σ.surjective⟩
  refine ⟨Module.Finite.of_surjective f E.symm.surjective, ?_⟩
  have h := lift_rank_eq_of_equiv_equiv σ.symm E σ.symm.bijective fun r m => by
    rw [← hE, σ.apply_symm_apply]
  simpa [finrank] using congrArg Cardinal.toNat h

/-- The functions on a complexification of a compact group of matrices form an algebra of finite
type. -/
theorem finiteType_of_isComplexification {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {B : Type*} [CommRing B]
    [HopfAlgebra ℂ B] {ι : G →* WithConv (B →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    Algebra.FiniteType ℂ B := by
  obtain ⟨f⟩ := CompactFactors.nonempty_bialgEquiv (isComplexification_toPoints
    (continuous_numberedMatrix (G := G)) numberedMatrix_injective numberedMatrix_mem) hι (.refl G)
  exact .equiv inferInstance (f : ClosureRing (numberedMatrix G) ≃ₐ[ℂ] B)

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {N : ℕ} {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b.support}
  {g : ℕ} {S : Type} [TopologicalSpace S]

/-- **The ample generator of a curve** for bundles under a complexification of the group is the root
of determinant bundles and a basic line bundle, and its powers have the Verlinde numbers of
sections. -/
theorem exists_ampleLineBundle_of_isComplexification
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (hC : IsFactorDecomposition H b (fun _ => C) e)
    (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype))
    (hS : Surface.IsOfType S g 0 0) (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] (hX : Nonempty (analyticPoints X ≃ₜ S)) {B : Type} [CommRing B]
    [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B] {ι : G →* WithConv (B →ₐ[ℂ] ℂ)}
    (hι : HopfAlgebra.IsComplexification ι) :
    ∃ (η' : L ≃ₗ⁅ℂ⁆ HopfAlgebra.PointDerivation ℂ B)
      (β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ B)),
      H.IsLongRootNormalized (β.compl₁₂ η'.toLinearMap η'.toLinearMap) ∧
      IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
        (Bun.trivialPoint X ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))) ∧
      ∃ ℒ : StackModule (Bun.toBase :
          Bun X ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ))) ⥤ _),
        FurtherNotions.IsDeterminantRoot X β ℒ ∧ Bun.IsBasicLineBundle X β ℒ ∧
        IsAmpleGenerator Bun.IsSemistable ℒ ∧
        (∀ ℒ', IsAmpleGenerator Bun.IsSemistable ℒ' → Nonempty (ℒ' ≅ ℒ)) ∧ ∀ h : ℕ,
          Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
          (finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections : ℂ) =
            Verlinde.number C h g := by
  let e' : Fin N ≃ ↥b.support := (Equiv.uniqueSigma fun _ : Unit => Fin N).symm.trans e
  obtain ⟨_, η, D, hD, hroot⟩ :=
    CompactFactors.exists_cellDatum_of_base hG (ContinuousMulEquiv.refl G) hι b e' hint
  obtain ⟨A, hA, hm, hlong, hvec⟩ := AffineDatum.exists_of_lieEquiv (hC.isFiniteType ())
    (hC.isIndecomposable ()) (e := e') (fun i j => hC.pairing_eq () i j) η
  have hsimple : LieAlgebra.IsSimple ℂ (PointDerivation ℂ B) :=
    AffineDatum.isSimple_of_lieEquiv inferInstance η
  have hvec' (a) := hvec a _ (hroot a)
  obtain ⟨f⟩ := hX
  obtain ⟨y⟩ : Nonempty (analyticPoints X) := (surfaceHomeo X).symm.surjective.nonempty
  let x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X := Over.homMk y.1 (y.2.trans (Spec.map_id _))
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  have hmod (K : ℕ) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : A.LevelModule (K : ℂ) V) (v : V), A.IsIntegrable ρ 0 v := by
    obtain ⟨V, _, _, ρ, v, hv⟩ := A.exists_isIntegrable K ⟨0, by simp⟩
    refine ⟨V, _, _, ρ, v, ?_⟩
    convert hv using 1
    funext i
    simp
  have hdim {K : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : A.LevelModule (K : ℂ) V} {v : V}
      (hv : A.IsIntegrable ρ 0 v) : Module.Finite ℂ (curveVacua ht ρ) ∧
        (finrank ℂ (curveVacua ht ρ) : ℂ) = Verlinde.number C K g := by
    have h := finrank_conformalBlocks_vacuum A (hC.isFiniteType ()) (hC.isIndecomposable ())
      hA hm hv (hS.of_homeomorph ((surfaceHomeo X).trans f).symm) (pointInsertion ht)
    have := h.1
    exact ⟨Module.Finite.equiv (curveVacuaEquiv ht ρ).symm, (curveVacuaEquiv ht ρ).finrank_eq ▸ h.2⟩
  have hnum (K : ℕ) := Verlinde.number_ne_zero (hC.isFiniteType ()) (hC.isIndecomposable ()) K g
  obtain ⟨V₁, _, _, ρ₁, v₁, h₁⟩ := hmod 1
  obtain ⟨ℒ, hℒ, hsec⟩ := exists_isDeterminantRoot D hvec' ht hD h₁
    fun h0 => hnum 1 (by rw [← (hdim h₁).2, h0, finrank_bot, Nat.cast_zero])
  have hfin (h : ℕ) : Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
      (finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections : ℂ) =
        Verlinde.number C h g := by
    obtain ⟨V, _, _, ρ, v, hv⟩ := hmod h
    obtain ⟨E, hE⟩ := hsec h V ρ v hv
    have := (hdim hv).1
    let σ : ℂ ≃+* Γ(Spec (CommRingCat.of ℂ), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv
    obtain ⟨h1, h2⟩ := finite_and_finrank_eq σ E hE
    exact ⟨h1, by rw [h2, (hdim hv).2]⟩
  -- the line bundle is an ample generator
  have : SimplyConnectedSpace G := simplyConnectedSpace_group hG.simplyConnectedSpace
  have := Algebra.FinitePresentation.of_finiteType.1 ‹Algebra.FiniteType ℂ B›
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ B) := LieAlgebra.isKilling_of_equiv η
  obtain ⟨_, d, -⟩ := exists_twoChartCover_disc ht
  obtain ⟨V, m, hm, hV, hVb⟩ := BundleQuotient.exists_isIrreducible_of_isSimple
    (ρ := (numberedMatrix G).codRestrict _ numberedMatrix_mem)
    (continuous_numberedMatrix.subtype_mk _)
    (fun _ _ h => numberedMatrix_injective (congrArg Subtype.val h)) hι η hlong
  have hred : IsReductive ℂ B := isReductive_of_isKilling
  have hample : IsAmpleGenerator Bun.IsSemistable ℒ :=
    Bun.isSemistable_eq_hasSemistableAdjoint hred X ▸
      BundleQuotient.isAmpleGenerator_of_isDeterminantRoot hred hV hm hVb
        (D.exists_family_line d hD) hℒ (fun M hM => hℒ.exists_iso_tensorPow hD hvec' hM) fun h h0 =>
          hnum h ((hfin h).2.symm.trans (by rw [h0, finrank_bot, Nat.cast_zero]))
  have hunitary := Supplements.exists_unitarySubgroup
    (ρ := (numberedMatrix G).codRestrict _ numberedMatrix_mem) (continuous_numberedMatrix.subtype_mk _)
    (fun _ _ h => numberedMatrix_injective (congrArg Subtype.val h)) hι
  exact ⟨η, A.form, hlong, D.isCoveredByAffineSpaces hred hD d, ℒ, hℒ,
    ⟨isProductOfAmpleGenerators_of_isSimple hsimple hample,
      ⟨_, FurtherNotions.isLongRootNormalized_comap η.symm (fun x y => by simp) hlong⟩, _, hunitary⟩,
    hample, fun ℒ' h => Supplements.nonempty_iso_of_isDeterminantRoot hD hvec' hℒ one_pos
      (fun h0 => hnum 1 ((hfin 1).2.symm.trans (by rw [h0, finrank_bot, Nat.cast_zero]))) h, hfin⟩

/-- **Every curve has one basic line bundle**, an ample generator whose powers have the Verlinde
numbers of sections. -/
theorem exists_ampleLineBundle {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    (b : (rootSystem H).Base) (N : ℕ) (C : CartanDatum (Fin N))
    (e : (Σ _ : Unit, Fin N) ≃ ↥b.support) (hC : IsFactorDecomposition H b (fun _ => C) e)
    (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype))
    (g : ℕ) (S : Type) [TopologicalSpace S] (hS : Surface.IsOfType S g 0 0)
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]
    (hX : Nonempty (analyticPoints X ≃ₜ S)) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (ι : G →* WithConv (B →ₐ[ℂ] ℂ))
      (η' : L ≃ₗ⁅ℂ⁆ HopfAlgebra.PointDerivation ℂ B)
      (β : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ B)),
      HopfAlgebra.IsComplexification ι ∧
      H.IsLongRootNormalized (β.compl₁₂ η'.toLinearMap η'.toLinearMap) ∧
      IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
        (Bun.trivialPoint X ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))) ∧
      ∃ ℒ : StackModule (Bun.toBase (C := X)
          (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))),
        Bun.IsBasicLineBundle X β ℒ ∧
        (∀ ℒ', Bun.IsBasicLineBundle X β ℒ' → Nonempty (ℒ' ≅ ℒ)) ∧
        IsAmpleGenerator Bun.IsSemistable ℒ ∧ ∀ h : ℕ,
          Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
          (finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections : ℂ) =
            Verlinde.number C h g := by
  obtain ⟨B, i₁, i₂, i₃, ι, -, -, hι, -⟩ := exists_complexification H b
    ((Equiv.uniqueSigma fun _ : Unit => Fin N).symm.trans e) hG hint
  obtain ⟨η, β, hβ, hcov, ℒ, -, hℒ, hample, huniq, h⟩ :=
    exists_ampleLineBundle_of_isComplexification hG hC hint hS X hX hι
  have := AffineDatum.isSimple_of_lieEquiv inferInstance η
  exact ⟨B, i₁, i₂, i₃, ι, η, β, hι, hβ, hcov, ℒ, hℒ, fun ℒ' h' =>
    huniq ℒ' (Supplements.isAmpleGenerator_of_isProductOfAmpleGenerators this h'.1), hample, h⟩

/-- **The sections of the powers** of a basic line bundle have the Verlinde numbers as dimensions,
under every complexification of the group and for every choice of the form and of the line bundle,
and there is such a choice. -/
theorem finrank_sections_of_isBasicLineBundle
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
    (hC : IsFactorDecomposition H b (fun _ => C) e)
    (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
      Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype))
    (hS : Surface.IsOfType S g 0 0) (X : Over (Spec (CommRingCat.of ℂ)))
    [IsSmoothProjectiveCurve X.hom] (hX : Nonempty (analyticPoints X ≃ₜ S)) {B : Type} [CommRing B]
    [HopfAlgebra ℂ B] {ι : G →* WithConv (B →ₐ[ℂ] ℂ)} (hι : IsComplexification ι) :
    (∃ (β : LinearMap.BilinForm ℂ (PointDerivation ℂ B)) (ℒ : StackModule (Bun.toBase (C := X)
      (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ))))),
        Bun.IsBasicLineBundle X β ℒ) ∧
      ∀ (β : LinearMap.BilinForm ℂ (PointDerivation ℂ B)) (ℒ : StackModule (Bun.toBase (C := X)
        (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ))))),
        Bun.IsBasicLineBundle X β ℒ → ∀ h : ℕ,
          Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
          (finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections : ℂ) =
            Verlinde.number C h g := by
  have := finiteType_of_isComplexification hι
  obtain ⟨η, β, -, -, ℒ, -, hℒ, -, huniq, hfin⟩ :=
    exists_ampleLineBundle_of_isComplexification hG hC hint hS X hX hι
  refine ⟨⟨β, ℒ, hℒ⟩, fun β' ℒ' h' h => ?_⟩
  obtain ⟨i⟩ := huniq ℒ' (Supplements.isAmpleGenerator_of_isProductOfAmpleGenerators
    (AffineDatum.isSimple_of_lieEquiv inferInstance η) h'.1)
  have hpow : ∀ m : ℕ, Nonempty (ℒ'.tensorPow m ≅ ℒ.tensorPow m) := fun m => by
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih => exact ⟨StackModule.tensorIsoOfIso ih.some i⟩
  obtain ⟨E⟩ := StackModule.nonempty_sections_equiv (hpow h).some
  have := (hfin h).1
  exact ⟨.equiv E.symm, by rw [E.finrank_eq, (hfin h).2]⟩

end FurtherProofs.VerlindeRow

end
