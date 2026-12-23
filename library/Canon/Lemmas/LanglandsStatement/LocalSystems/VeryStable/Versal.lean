/-
Versal torsors have no nilpotent Higgs fields.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.NilpotentHiggs
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.VersalSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.NilpotentRow

/-!
# Versal torsors are very stable

At a versal point of a family of torsors of a reductive group on a curve the Kodaira–Spencer classes
span the first cohomology of the adjoint bundle. The semisimple part of a nilpotent Higgs field is
orthogonal to them, so it is zero, and so is the central part.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.hasNoNilpotentHiggs_of_span_eq_top`.
-/

noncomputable section

open CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Field K] [IsAlgClosed K]
  [Algebra k K] {C : TwoChartCurve k} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} {E : C.CoordinateFields}
  {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {T : TwoChartTorsor H C K}

/-- **A versal torsor has no nilpotent Higgs fields.** -/
theorem hasNoNilpotentHiggs_of_span_eq_top (hH : HopfAlgebra.IsReductive k H) (hE : E.IsDual)
    (h : Submodule.span K {v | ∃ D : Derivation k K K, (Hom.id T).IsKodairaSpencer hb D v} =
      (⊤ : Submodule K (T.P.rows fun i l ↦ antipode k (d l i)))) : T.HasNoNilpotentHiggs E hb := by
  intro v hv hvn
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
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p⟩ : Nonempty ((T.generic ψ).A →ₐ[F] F) :=
    CurveTorsor.exists_algHom_of_forall_cocycle (T.generic ψ).isTorsor fun _ S hS hc h1 ↦
      SatakeTheory.CoarseFunctor.exists_mul_comp_eq K hH S hS hc h1
  obtain ⟨π, χ, hπ⟩ := LieAlgebra.exists_isCentralSplitting hH.radical_eq_center
  have := LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
  have := CurveTorsor.isKilling_tensorProduct (k := k) F
    (LieAlgebra.derivedSeries k (PointDerivation k H) 1)
  have hc := (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  obtain ⟨ω, hω, h₀, h₁⟩ := hE.exists_form hψ
  have hL := isLatticeFamily_lieLattice (T := T) (p := p) (b := b) hπ hψ
  have hw := hvn.mapRows (T.genericHom₁ ψ)
  have h2 : ψ (overlapUnit C K E.g) • T.toFibre₀ ψ _ v.1 = T.toFibre₁ ψ _ v.2 := by
    have h3 := congrArg (T.toFibre ψ _) hv
    rw [scaledCech_apply, map_sub, map_zero, toFibre_smul, toFibre_mapRows₀, toFibre_mapRows₁] at h3
    exact sub_eq_zero.1 h3
  have hu : ψ (overlapUnit C K E.g) ≠ 0 := ((overlapUnit C K E.g).isUnit.map ψ).ne_zero
  have h3 : (T.generic ψ).liePart p b π (T.toFibre₁ ψ _ v.2) = 0 := by
    refine eq_zero_of_isNilpotent_of_isDeformation hL
      (fun x u hu v hv ↦ lie_mem_lieLattice hπ hu hv) hω (hw.isNilpotent_ad_liePart p hπ)
      (S := {a : adeles (T.lieLattice p b _) | ∃ D δ δ', IsDeformation _ D δ δ' a.1})
      (fun x ↦ ?_) ?_ fun a ha ↦ ha
    · rcases x.ring.mem_or_inv_mem (ψ (C.coord K)) with hx | hx
      · refine ⟨(ψ (overlapUnit C K E.g))⁻¹, inv_ne_zero hu, ?_, ?_⟩
        · have h4 : (T.generic ψ).liePart p b π (T.toFibre₁ ψ _ v.2) =
              ψ (overlapUnit C K E.g) • (T.generic ψ).liePart p b π (T.toFibre₀ ψ _ v.1) :=
            (congrArg _ h2.symm).trans (map_smul _ _ _)
          rw [h4, inv_smul_smul₀ hu]
          exact liePart_mem_lieLattice hπ ((T.mem_range_toFibre₀_iff hψ hc _).1 ⟨_, rfl⟩ x hx)
        · rw [inv_inv, smul_mem_regularForms_iff x hω, show formOrder x ω = _ from h₀ x hx, neg_neg]
          exact .inr le_rfl
      · refine ⟨1, one_ne_zero, ?_, ?_⟩
        · rw [one_smul]
          exact liePart_mem_lieLattice hπ ((T.mem_range_toFibre₁_iff hψ hc _).1 ⟨_, rfl⟩ x hx)
        · rw [inv_one, smul_mem_regularForms_iff x hω, show formOrder x ω = 0 from h₁ x hx]
          exact .inr (ord_one x).ge
    · have := hL.isFiniteFamily.2
      have h5 := finrank_quotient_span_isDeformation_le (T := T) (b := b) (p := p) hπ hψ hb
      have := Submodule.Quotient.subsingleton_iff.2 h
      exact Submodule.Quotient.subsingleton_iff.1
        (finrank_zero_iff.1 (Nat.le_zero.1 (h5.trans_eq finrank_zero_of_subsingleton)))
  have h4 : T.toFibre₁ ψ _ v.2 = 0 := hw.eq_zero_of_liePart_eq_zero p hπ hH h3
  rw [h4] at h2
  exact Prod.ext
    (T.toFibre₀_injective hψ hc (((smul_eq_zero.1 h2).resolve_left hu).trans (map_zero _).symm))
    (T.toFibre₁_injective hψ hc (h4.trans (map_zero _).symm))

end ClassicalLanglands.BunG.TwoChartTorsor
