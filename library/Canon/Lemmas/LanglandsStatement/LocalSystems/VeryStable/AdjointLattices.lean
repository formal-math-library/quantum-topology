/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.RowLifts
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.NilpotentRows
import Canon.Lemmas.RingTheory.Valuation.LatticeScale
import Canon.Lemmas.RingTheory.Valuation.NilpotentReduction

/-!
# Two torsors with connection over a valuation ring

Let two torsors with connection over a valuation ring agree over the field of fractions. The
sections of their adjoint bundles are two lattices there, of the same determinant. If they differ,
then a horizontal multiple of the second one lies in the first one and not in its maximal multiple,
so it gives horizontal sections over the residue field. These are nilpotent and commute.

## Main result

* `HopfAlgebra.AffineTorsor.range_mapRows_eq_or_exists_nilpotent`
-/

noncomputable section

open Module TensorProduct
open HopfAlgebra (PointDerivation adjointCoact adjointComodule adjointCoeff antipode)
open LanglandsSpectral (rowsDerivative)
open SatakeTheory.CoarseFunctor.Lambda (coeff_adjointComodule_eq)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {n : ℕ}
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)} {𝒪 F : Type u} [CommRing 𝒪]
  [IsDomain 𝒪] [ValuationRing 𝒪] [Algebra k 𝒪] [Field F] [Algebra k F] [Algebra 𝒪 F]
  [IsFractionRing 𝒪 F] [IsScalarTower k 𝒪 F] {P₀ P : AffineTorsor k H 𝒪} {Q : AffineTorsor k H F}
  (f₀ : Hom (IsScalarTower.toAlgHom k 𝒪 F) P₀ Q) (f : Hom (IsScalarTower.toAlgHom k 𝒪 F) P Q)
  {κ : Type u} [Field κ] [Algebra k κ] {ρ : 𝒪 →ₐ[k] κ} {P' : AffineTorsor k H κ} (s : Hom ρ P₀ P')
  {δ : Derivation k 𝒪 𝒪} {D₀ : Derivation k P₀.A P₀.A} {D : Derivation k P.A P.A}

/-- **Two torsors with connection over a valuation ring** that agree over the field of fractions
have one adjoint bundle, or there are horizontal nilpotent sections over the residue field. -/
theorem range_mapRows_eq_or_exists_nilpotent [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (hρ : Function.Surjective ρ)
    (hδ : ∀ x : 𝒪, ∃ z, δ z = 0 ∧ Associated x z) (hD₀ : P₀.IsConnectionOver δ D₀)
    (hD : P.IsConnectionOver δ D) {DQ : Derivation k Q.A Q.A} (h₀ : f₀.IsRestriction 1 D₀ DQ)
    (h : f.IsRestriction 1 D DQ) {δ' : Derivation k κ κ} {D' : Derivation k P'.A P'.A}
    (hD' : P'.IsConnectionOver δ' D') (hs : s.IsRestriction 1 D₀ D') :
    Set.range (f₀.mapRows (c := fun i l ↦ antipode k (d l i))) =
        Set.range (f.mapRows (c := fun i l ↦ antipode k (d l i))) ∨
      ∃ N : Submodule κ (P'.rows fun i l ↦ antipode k (d l i)), N ≠ ⊥ ∧
        ∀ v ∈ N, P'.IsNilpotentRow hb v ∧ rowsDerivative D' hD'.isEquivariant v ∈ N ∧
          ∀ w ∈ N, ∀ j, P'.rowDerivation hb v ((w : Fin n → P'.A) j) = 0 := by
  obtain rfl := coeff_adjointComodule_eq b hb
  obtain ⟨𝒱, h𝒱, hu⟩ := ValuationRing.exists_valuationSubring 𝒪 F
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff b) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) b).transpose_antipode
  have hdet : (Matrix.of (adjointCoeff b)).det = 1 := by
    have h1 : Matrix.of (adjointCoeff b) = ((antipodeAlgHom k H).mapMatrix
        (Matrix.of (FDComod.coeff (adjointComodule k H) b))).transpose := rfl
    rw [h1, Matrix.det_transpose, ← AlgHom.map_det]
    exact (congrArg _ (hH.det_coeff_adjointComodule b)).trans (map_one _)
  obtain ⟨e₀⟩ := P₀.exists_basis_rows hc
  obtain ⟨E₀, hE₀, hE₀'⟩ := f₀.exists_basis_mapRows hc e₀
  obtain ⟨e⟩ := P.exists_basis_rows hc
  obtain ⟨E, hE, hE'⟩ := f.exists_basis_mapRows hc e
  have h𝒱₀ (v) : v ∈ Set.range (f₀.mapRows (c := adjointCoeff b)) ↔ ∀ i, E₀.repr v i ∈ 𝒱 :=
    (Hom.mem_range_mapRows_iff hE₀ hE₀').trans (forall_congr' fun i ↦ (h𝒱 _).symm)
  by_cases hsub : ∀ i j, E₀.repr (E i) j ∈ 𝒱
  · left
    refine f₀.range_mapRows_eq_of_subset hdet hc f ?_
    rintro _ ⟨w, rfl⟩
    rw [← E.sum_repr (f.mapRows w), h𝒱₀]
    intro j
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, hE']
    exact sum_mem fun i _ ↦ mul_mem ((h𝒱 _).2 ⟨_, rfl⟩) (hsub i j)
  right
  have : NeZero n := ⟨fun hn ↦ by
    subst hn
    exact hsub fun i ↦ i.elim0⟩
  obtain ⟨r, hr, hr𝒱, i, j, hij⟩ := 𝒱.exists_forall_mul_repr_mem (K := F) (e₀ := E₀) (e := E)
    fun z hz ↦ ⟨z⁻¹, by simp [hz]⟩
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hij
  have hr' : r⁻¹ ∉ 𝒱 := fun h1 ↦ hsub fun i j ↦ by
    have h2 := mul_mem h1 (hr𝒱 i j)
    rwa [Algebra.algebraMap_self, RingHom.id_apply, inv_mul_cancel_left₀ hr] at h2
  obtain ⟨x, rfl⟩ := (h𝒱 r).1 ((𝒱.mem_or_inv_mem r).resolve_right hr')
  -- a constant that carries one lattice into the other, but not into its maximal multiple
  obtain ⟨z, hδz, u, rfl⟩ := hδ x
  have hz𝒱 : 𝒱.valuation (algebraMap 𝒪 F (x * u)) < 1 := (hu _).2 fun h1 ↦ hr' ((h𝒱 _).2 (by
    obtain ⟨y, hy⟩ := (isUnit_of_mul_isUnit_left h1).exists_right_inv
    exact ⟨y, eq_inv_of_mul_eq_one_right (by rw [← map_mul, hy, map_one])⟩))
  have hz1 (i j) : algebraMap 𝒪 F (x * u) * E₀.repr (E i) j ∈ 𝒱 := by
    have h1 := mul_mem ((h𝒱 (algebraMap 𝒪 F u)).2 ⟨_, rfl⟩) (hr𝒱 i j)
    rwa [Algebra.algebraMap_self, RingHom.id_apply, ← mul_assoc, ← map_mul, mul_comm (u : 𝒪)] at h1
  have hz2 : ¬ 𝒱.valuation (algebraMap 𝒪 F (x * u) * E₀.repr (E i) j) < 1 := by
    have h1 : algebraMap 𝒪 F (x * u) * E₀.repr (E i) j =
        algebraMap 𝒪 F u * (algebraMap 𝒪 F x * E₀.repr (E i) j) := by
      rw [map_mul]
      ring
    rw [h1, map_mul, hij, mul_one, hu]
    exact not_not.2 u.isUnit
  generalize (x * u : 𝒪) = z at *
  let N : Submodule κ (P'.rows (adjointCoeff b)) :=
    { carrier := {v | ∃ a y, s.mapRows a = v ∧ f₀.mapRows a = algebraMap 𝒪 F z • f.mapRows y}
      add_mem' := by
        rintro _ _ ⟨a, y, rfl, h1⟩ ⟨a', y', rfl, h2⟩
        exact ⟨a + a', y + y', map_add _ _ _, by rw [map_add, map_add, smul_add, h1, h2]⟩
      zero_mem' := ⟨0, 0, map_zero _, by rw [map_zero, map_zero, smul_zero]⟩
      smul_mem' := by
        rintro t _ ⟨a, y, rfl, h1⟩
        obtain ⟨t, rfl⟩ := hρ t
        exact ⟨t • a, t • y, s.mapRows_smul t a, by
          rw [f₀.mapRows_smul, f.mapRows_smul, h1, smul_comm]⟩ }
  refine ⟨N, fun hN ↦ ?_, ?_⟩
  · obtain ⟨E', -, hE₁⟩ := s.exists_basis_mapRows hc e₀
    obtain ⟨a, ha⟩ := (h𝒱₀ (algebraMap 𝒪 F z • E i)).2 fun j ↦ by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact hz1 i j
    have h1 : s.mapRows a ∈ N := ⟨a, e i, rfl, by rw [ha, hE]⟩
    rw [hN, Submodule.mem_bot] at h1
    have h2 := hE₁ a j
    rw [h1, map_zero, Finsupp.zero_apply] at h2
    refine hz2 ?_
    rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, ← ha, hE₀', IsScalarTower.coe_toAlgHom',
      hu]
    exact fun h3 ↦ (h3.map ρ).ne_zero h2.symm
  · have hρ₀ (y) (hy : 𝒱.valuation (algebraMap 𝒪 F y) < 1) : ρ y = 0 := by
      have h1 := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
      exact (h1 ▸ (IsLocalRing.mem_maximalIdeal y).2 ((hu y).1 hy) : y ∈ RingHom.ker ρ)
    rintro _ ⟨a, y, rfl, hay⟩
    refine ⟨isNilpotentRow_mapRows hb f₀ s hρ₀ fun {n c} hc e E hE hE' ↦ ?_,
      ⟨rowsDerivative D₀ hD₀.isEquivariant a, rowsDerivative D hD.isEquivariant y, ?_, ?_⟩, ?_⟩
    · obtain ⟨e'⟩ := P.exists_basis_rows hc
      obtain ⟨E', h1, h2⟩ := f.exists_basis_mapRows hc e'
      rw [hay, map_smul]
      refine 𝒱.exists_valuation_pow_lt_one (e := E') (fun i j ↦ ?_) hz𝒱 fun i j ↦ ?_
      · exact f.repr_adjointAction_mem (fun y ↦ (h𝒱 _).2 ⟨y, rfl⟩) hc h1 h2 y i j
      · have h3 := f₀.repr_adjointAction_mem (fun y ↦ (h𝒱 _).2 ⟨y, rfl⟩) hc hE hE' a i j
        rwa [hay, map_smul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] at h3
    · rw [s.mapRows_rowsDerivative D₀ hD₀.isEquivariant hD'.isEquivariant hs, one_smul]
    · have h1 : DQ (algebraMap F Q.A (algebraMap 𝒪 F z)) = 0 := by
        rw [show algebraMap F Q.A (algebraMap 𝒪 F z) = f.toAlgHom (algebraMap 𝒪 P.A z) from
          (f.map_algebraMap z).symm, h, hD.apply_algebraMap, hδz, map_zero, map_zero, mul_zero]
      refine Subtype.ext (funext fun i ↦ ?_)
      have h2 := congrFun (congrArg Subtype.val hay) i
      have h3 := h₀ ((a : Fin n → P₀.A) i)
      have h4 : f₀.toAlgHom ((a : Fin n → P₀.A) i) =
          algebraMap F Q.A (algebraMap 𝒪 F z) * f.toAlgHom ((y : Fin n → P.A) i) :=
        h2.trans (Algebra.smul_def _ _)
      rw [map_one, one_mul, h4, Derivation.leibniz, h1, smul_zero, add_zero, h, map_one,
        one_mul] at h3
      exact h3.symm.trans (Algebra.smul_def _ _).symm
    · rintro _ ⟨a', y', rfl, hay'⟩ l
      obtain ⟨a'', ha''⟩ := (h𝒱₀ (algebraMap 𝒪 F z • f.mapRows (P.adjointAction b hc y y'))).2
        fun j ↦ by
          rw [map_smul, ← E.sum_repr (f.mapRows _)]
          simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
            smul_eq_mul, hE', Finset.mul_sum]
          exact sum_mem fun i _ ↦ mul_left_comm (algebraMap 𝒪 F z) _ _ ▸
            mul_mem ((h𝒱 _).2 ⟨_, rfl⟩) (hz1 i j)
      have h1 : P₀.adjointAction b hc a a' = z • a'' :=
        f₀.mapRows_injective hc (IsFractionRing.injective 𝒪 F) (by
          rw [f₀.mapRows_adjointAction b hc, f₀.mapRows_smul, ha'', hay, hay',
            f.mapRows_adjointAction b hc, map_smul, map_smul, LinearMap.smul_apply]
          rfl)
      rw [P'.rowDerivation_apply_row hb hc, ← s.mapRows_adjointAction b hc, h1, s.mapRows_smul,
        hρ₀ z hz𝒱, zero_smul]
      rfl

end HopfAlgebra.AffineTorsor
