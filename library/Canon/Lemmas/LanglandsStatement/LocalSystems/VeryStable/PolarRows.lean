/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.HorizontalSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.NilpotentRows
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Canon.Lemmas.RingTheory.Valuation.PolarPart

/-!
# The polar part of the difference of two connections

Let two torsors with connection over a valuation ring agree over the field of fractions, up to a
section of the adjoint bundle of the first one, divided by a horizontal function `z`. If the
functions on both agree up to powers of `z`, then that section is nilpotent over the residue field.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.isConnectionOver_fractionRing`
* `HopfAlgebra.AffineTorsor.isNilpotentRow_of_pole`
-/

noncomputable section

open Module TensorProduct
open HopfAlgebra (PointDerivation adjointCoact adjointComodule adjointCoeff antipode)
open LanglandsSpectral (rowsDerivative)
open SatakeTheory.CoarseFunctor.Lambda (coeff_adjointComodule_eq)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A row of functions that come from a torsor is a row of the torsor. -/
theorem Hom.mem_range_mapRows_of_forall {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {φ : B →ₐ[k] B'} (hφ : Function.Injective φ) {P : AffineTorsor k H B}
    {Q : AffineTorsor k H B'} (f : Hom φ P Q) {n : ℕ} {c : Fin n → Fin n → H} {w : Q.rows c}
    (hw : ∀ j, (w : Fin n → Q) j ∈ Set.range f.toAlgHom) : w ∈ Set.range (f.mapRows (c := c)) := by
  choose v hv using hw
  refine ⟨⟨v, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_⟩,
    Subtype.ext (funext hv)⟩
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) f.toAlgHom.toLinearMap
    (f.injective hφ) ?_
  rw [f.isEquivariant.apply, AlgHom.toLinearMap_apply, hv,
    (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j, map_sum]
  simp [hv]

variable {𝒪 F : Type u} [CommRing 𝒪] [Algebra k 𝒪] [Field F] [Algebra k F] [Algebra 𝒪 F]
  [IsFractionRing 𝒪 F] [IsScalarTower k 𝒪 F] {P₀ P : AffineTorsor k H 𝒪} {Q : AffineTorsor k H F}
  (f₀ : Hom (IsScalarTower.toAlgHom k 𝒪 F) P₀ Q) (f : Hom (IsScalarTower.toAlgHom k 𝒪 F) P Q)

/-- A connection on a torsor over a domain over the field of fractions. -/
theorem Hom.isConnectionOver_fractionRing [IsDomain 𝒪] {δ : Derivation k 𝒪 𝒪}
    {D : Derivation k P.A P.A} (hD : P.IsConnectionOver δ D) {DQ : Derivation k Q.A Q.A}
    (h : f.IsRestriction 1 D DQ) : Q.IsConnectionOver (δ.fractionRing F) DQ := by
  obtain ⟨ρ, hρ, hρ', hρf⟩ := f.exists_derivation D hD.isEquivariant hD.apply_algebraMap
    (δ.fractionRing F) (e := 1) fun b ↦ by simp
  have h1 (a) : DQ (f.toAlgHom a) = ρ (f.toAlgHom a) := (h a).trans (hρf a).symm
  have h2 (x : F) : (DQ - ρ) (algebraMap F Q.A x) = 0 := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪) x
    have h3 (a : 𝒪) : (DQ - ρ) (algebraMap F Q.A (algebraMap 𝒪 F a)) = 0 := by
      rw [show algebraMap F Q.A (algebraMap 𝒪 F a) = f.toAlgHom (algebraMap 𝒪 P.A a) from
        (f.map_algebraMap a).symm, Derivation.sub_apply, h1, sub_self]
    have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) hb
    have h4 := h3 a
    rw [← div_mul_cancel₀ (algebraMap 𝒪 F a) hb0, map_mul, Derivation.leibniz, h3, smul_zero,
      zero_add, smul_eq_mul] at h4
    exact (IsUnit.mul_right_eq_zero ((IsUnit.mk0 _ hb0).map _)).1 h4
  have h5 : DQ = ρ := by
    ext x
    rw [← sub_eq_zero, ← Derivation.sub_apply]
    induction x using f.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | mul b a => rw [Derivation.leibniz, h2, smul_zero, add_zero, Derivation.sub_apply, h1,
        sub_self, smul_zero]
  exact h5 ▸ ⟨hρ, hρ'⟩

/-- If the functions on one torsor come from another one up to powers of a function on the base,
then so do the rows, with one power for finitely many of them. -/
theorem Hom.exists_pow_smul_mem_range {z : 𝒪}
    (h : ∀ a', ∃ m a, f₀.toAlgHom a = f.toAlgHom (algebraMap 𝒪 P.A z ^ m * a')) {n : ℕ}
    {c : Fin n → Fin n → H} {ι : Type*} [Finite ι] (w : ι → P.rows c) :
    ∃ m, ∀ N ≥ m, ∀ i,
      algebraMap 𝒪 F z ^ N • f.mapRows (w i) ∈ Set.range (f₀.mapRows (c := c)) := by
  have := Fintype.ofFinite ι
  choose m a ha using fun i j ↦ h ((w i : Fin n → P.A) j)
  refine ⟨Finset.univ.sup fun i ↦ Finset.univ.sup (m i), fun N hN i ↦
    f₀.mem_range_mapRows_of_forall (IsFractionRing.injective 𝒪 F) fun j ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (((Finset.le_sup (f := m i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i ↦ Finset.univ.sup (m i)) (Finset.mem_univ i))).trans hN)
  refine ⟨algebraMap 𝒪 P₀.A z ^ t * a i j, ?_⟩
  have h1 : f₀.toAlgHom (algebraMap 𝒪 P₀.A z) = algebraMap F Q.A (algebraMap 𝒪 F z) :=
    f₀.map_algebraMap z
  have h2 : f.toAlgHom (algebraMap 𝒪 P.A z) = algebraMap F Q.A (algebraMap 𝒪 F z) :=
    f.map_algebraMap z
  refine Eq.trans ?_ (Algebra.smul_def _ _).symm
  rw [map_mul, map_pow, h1, ha, map_mul, map_pow, h2, map_pow, pow_add]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

variable [IsDomain 𝒪] [ValuationRing 𝒪] [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} {κ : Type u} [Field κ] [Algebra k κ] {ρ : 𝒪 →ₐ[k] κ}
  {P' : AffineTorsor k H κ} (s : Hom ρ P₀ P') {δ : Derivation k 𝒪 𝒪} {D₀ : Derivation k P₀.A P₀.A}
  {D : Derivation k P.A P.A}

/-- **The polar part of the difference of two connections** on torsors over a valuation ring, equal
up to the pole, is nilpotent over the residue field. -/
theorem isNilpotentRow_of_pole (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (hρ : Function.Surjective ρ) (hD₀ : P₀.IsConnectionOver δ D₀) (hD : P.IsConnectionOver δ D)
    {DQ₀ DQ : Derivation k Q.A Q.A} (h₀ : f₀.IsRestriction 1 D₀ DQ₀) (h : f.IsRestriction 1 D DQ)
    {z : 𝒪} (hz : ρ z = 0) (hδz : δ z = 0) {φ : P₀.rows fun i l ↦ antipode k (d l i)}
    (hφ : ∀ a, algebraMap F Q.A (algebraMap 𝒪 F z) * DQ a =
      algebraMap F Q.A (algebraMap 𝒪 F z) * DQ₀ a + Q.rowDerivation hb (f₀.mapRows φ) a)
    (h₁ : ∀ a, ∃ m a', f.toAlgHom a' = f₀.toAlgHom (algebraMap 𝒪 P₀.A z ^ m * a))
    (h₂ : ∀ a', ∃ m a, f₀.toAlgHom a = f.toAlgHom (algebraMap 𝒪 P.A z ^ m * a')) :
    P'.IsNilpotentRow hb (s.mapRows φ) := by
  obtain rfl := coeff_adjointComodule_eq b hb
  obtain ⟨𝒱, h𝒱, hu⟩ := ValuationRing.exists_valuationSubring 𝒪 F
  have hQ₀ := f₀.isConnectionOver_fractionRing hD₀ h₀
  have hQ := f.isConnectionOver_fractionRing hD h
  refine isNilpotentRow_mapRows hb f₀ s (𝒱 := 𝒱) (fun y hy ↦ ?_) fun {n c} hc e₀ E₀ hE₀ hE₀' ↦ ?_
  · have h1 := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
    exact (h1 ▸ (IsLocalRing.mem_maximalIdeal y).2 ((hu y).1 hy) : y ∈ RingHom.ker ρ)
  obtain ⟨e⟩ := P.exists_basis_rows hc
  obtain ⟨E, hE, hE'⟩ := f.exists_basis_mapRows hc e
  have key (x : Q.rows c) : algebraMap 𝒪 F z • rowsDerivative DQ hQ.isEquivariant x =
      algebraMap 𝒪 F z • rowsDerivative DQ₀ hQ₀.isEquivariant x +
        Q.adjointAction b hc (f₀.mapRows φ) x := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have h1 := hφ ((x : Fin n → Q.A) j)
    rw [← Algebra.smul_def, ← Algebra.smul_def] at h1
    exact h1.trans (congrArg _ (Q.rowDerivation_apply_row hb hc (f₀.mapRows φ) x j))
  rcases eq_or_ne (algebraMap 𝒪 F z) 0 with hz0 | hz0
  · have h1 : Q.adjointAction b hc (f₀.mapRows φ) = 0 := LinearMap.ext fun x ↦ by
      have h2 := key x
      rw [hz0, zero_smul, zero_smul, zero_add] at h2
      exact h2.symm
    exact ⟨1, fun i j ↦ by
      rw [h1, pow_one, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, map_zero]
      exact zero_lt_one⟩
  have h𝒱' (y) : algebraMap 𝒪 F y ∈ 𝒱 := (h𝒱 _).2 ⟨y, rfl⟩
  obtain ⟨m, hm⟩ := f₀.exists_pow_smul_mem_range f h₂ e
  obtain ⟨m', hm'⟩ := f.exists_pow_smul_mem_range f₀ h₁ e₀
  have h3 := ValuationSubring.exists_valuation_pow_lt_one_of_derivation (𝒱 := 𝒱) (e := E)
    (e₀ := E₀) (δ := (δ.fractionRing F).restrictScalars ℤ) (m := max m m')
    (D := (rowsDerivative DQ hQ.isEquivariant).toAddMonoidHom)
    (D₀ := (rowsDerivative DQ₀ hQ₀.isEquivariant).toAddMonoidHom)
    (A := (algebraMap 𝒪 F z)⁻¹ • Q.adjointAction b hc (f₀.mapRows φ)) (z := algebraMap 𝒪 F z)
    (fun y hy ↦ ?_) hQ.rowsDerivative_smul hQ₀.rowsDerivative_smul (fun i j ↦ ?_) (fun i j ↦ ?_)
    (fun x ↦ ?_) ?_ ?_ (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rwa [smul_inv_smul₀ hz0] at h3
  · obtain ⟨y, rfl⟩ := (h𝒱 y).1 hy
    exact (δ.fractionRing_algebraMap F y).symm ▸ h𝒱' _
  · have h4 : rowsDerivative DQ hQ.isEquivariant (E i) =
        f.mapRows (rowsDerivative D hD.isEquivariant (e i)) := by
      rw [← hE, f.mapRows_rowsDerivative D hD.isEquivariant hQ.isEquivariant h, one_smul]
    exact h4 ▸ hE' _ j ▸ h𝒱' _
  · have h4 : rowsDerivative DQ₀ hQ₀.isEquivariant (E₀ i) =
        f₀.mapRows (rowsDerivative D₀ hD₀.isEquivariant (e₀ i)) := by
      rw [← hE₀, f₀.mapRows_rowsDerivative D₀ hD₀.isEquivariant hQ₀.isEquivariant h₀, one_smul]
    exact h4 ▸ hE₀' _ j ▸ h𝒱' _
  · exact smul_right_injective _ hz0 ((key x).trans
      ((smul_add _ _ _).trans (congrArg _ (smul_inv_smul₀ hz0 _))).symm)
  · exact (hu z).2 fun h4 ↦ (h4.map ρ).ne_zero hz
  · exact (δ.fractionRing_algebraMap F z).trans (by rw [hδz, map_zero])
  · have h4 := (Hom.mem_range_mapRows_iff hE₀ hE₀').1 (hm _ (le_max_left m m') i) j
    rw [hE, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
    exact (h𝒱 _).2 h4
  · have h4 := (Hom.mem_range_mapRows_iff hE hE').1 (hm' _ (le_max_right m m') i) j
    rw [hE₀, map_smul, Finsupp.smul_apply, smul_eq_mul] at h4
    exact (h𝒱 _).2 h4
  · rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hz0]
    exact f₀.repr_adjointAction_mem h𝒱' hc hE₀ hE₀' φ i j

end HopfAlgebra.AffineTorsor
