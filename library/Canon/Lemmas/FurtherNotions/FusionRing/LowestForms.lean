/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.DimensionBound
import Canon.Lemmas.FurtherProofs.AffineModules.FiniteRepresentation
import Canon.Lemmas.FurtherProofs.LevelVacua.WeightMultiplicity
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Forms of lowest weight

Let `V` be a finite-dimensional representation of a simple complex Lie algebra with Chevalley
generators `e i`, `f i`, `h i`.  It is a sum of irreducible representations, of the highest weights
`x 1, …, x n`.  The forms on `V` that vanish on the images of all `f i` and have the weight `y` are
at least as many as the `j` with `x j = y`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.IsKilling Module QuantumGroup UniversalEnvelopingAlgebra

namespace FurtherNotions.FusionRing

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (R : g →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The forms of weight `y` that vanish on the images of the lowering generators. -/
def lowestForms (y : ι → ℤ) : Submodule ℂ (Dual ℂ V) where
  carrier := {η | (∀ i z, η (R (b.f i) z) = 0) ∧ ∀ i z, η (R (b.h i) z) = y i * η z}
  add_mem' := fun ⟨h, h'⟩ ⟨k, k'⟩ =>
    ⟨fun i z => by simp [h, k], fun i z => by simp [h', k', mul_add]⟩
  zero_mem' := by simp
  smul_mem' c η := fun ⟨h, h'⟩ => ⟨fun i z => by simp [h], fun i z => by simp [h', mul_left_comm]⟩

/-- A subspace of a module of the enveloping algebra that the Lie algebra maps to itself is a
submodule. -/
theorem exists_restrictScalars_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (UniversalEnvelopingAlgebra ℂ g) V] [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]
    {T : Submodule ℂ V} (hT : ∀ (x : g), ∀ u ∈ T, UniversalEnvelopingAlgebra.ι ℂ x • u ∈ T) :
    ∃ S : Submodule (UniversalEnvelopingAlgebra ℂ g) V, S.restrictScalars ℂ = T :=
  ⟨{ T with
    smul_mem' := fun a u hu => by
      induction a using UniversalEnvelopingAlgebra.induction_left with
      | one => rwa [one_smul]
      | add a c ha hc => rw [add_smul]; exact T.add_mem ha hc
      | smul c a ha => rw [smul_assoc]; exact T.smul_mem c ha
      | ι_mul x a ha => rw [mul_smul]; exact hT x _ ha }, rfl⟩

variable [IsSimple ℂ g] [FiniteDimensional ℂ g] [FiniteDimensional ℂ V]

/-- A representation that is not zero has a vector of highest weight. -/
theorem exists_highest [Nontrivial V] : ∃ (v : V) (x : ι → ℕ), v ≠ 0 ∧
    (∀ i, R (b.e i) v = 0) ∧ v ∈ b.weightVectors R fun i => x i := by
  have := b.isCartanSubalgebra
  let _ : Module (UniversalEnvelopingAlgebra ℂ g) V :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ R).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ R) c u) w⟩
  have hact (x : g) (w : V) : UniversalEnvelopingAlgebra.ι ℂ x • w = R x w :=
    LinearMap.congr_fun (lift_ι_apply ℂ R x) w
  obtain ⟨v, μ, hv, he, hh⟩ := exists_highest_of_finiteDimensional (V := V) b.base
  have he' (i : ι) : R (b.e i) v = 0 := by
    rw [← hact]
    refine he (b.baseSupportEquiv i)
      (RootPairing.Base.isPos_of_mem_support (b.baseSupportEquiv i).2) _ ?_
    refine LieModule.weightSpace_le_genWeightSpace _ _
      ((LieModule.mem_weightSpace _ _).2 fun x => ?_)
    exact (b.baseSupp_apply_smul_e i x).symm
  choose x hx _ using fun i => b.exists_nat_of_highest R hv (he' i) (a := μ (b.h' i))
    ((hact _ v).symm.trans (hh (b.h' i)))
  refine ⟨v, x, hv, he', Basis.mem_weightVectors.2 fun i => ?_⟩
  rw [← hact, Int.cast_natCast, ← hx]
  exact hh (b.h' i)

variable {C : CartanDatum ι} (hC : C.IsFiniteType) (hA : ∀ i j, b.A i j = C.cartan j i)

include hC hA

omit [FiniteDimensional ℂ V] in
/-- An irreducible representation of highest weight `x` has a form of lowest weight `x`. -/
theorem exists_mem_lowestForms [FiniteDimensional ℂ V]
    (hR : ∀ S : Submodule ℂ V, (∀ x, ∀ u ∈ S, R x u ∈ S) → S = ⊥ ∨ S = ⊤) {v : V} (hv : v ≠ 0)
    {x : ι → ℤ} (hx : C.IsDominant x) (he : ∀ i, R (b.e i) v = 0) (hw : v ∈ b.weightVectors R x) :
    ∃ η ∈ lowestForms b R x, η ≠ 0 := by
  classical
  have htop := Basis.iSup_weightVectors_eq_top hR hv hw
  have hind := Basis.iSupIndep_weightVectors (b := b) (R := R)
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_le_ker_of_notMem
    (p := ⨆ (μ) (_ : μ ≠ x), b.weightVectors R μ) (v := v) fun h =>
      hv (Submodule.disjoint_def.1 (hind x) v hw h)
  have hne {μ : ι → ℤ} (hμ : μ ≠ x) {z : V} (hz : z ∈ b.weightVectors R μ) : η z = 0 :=
    hη0 (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hz))
  refine ⟨η, ⟨fun i z => ?_, fun i z => ?_⟩, fun h => hη (by rw [h, LinearMap.zero_apply])⟩
  · have hz : z ∈ ⨆ μ, b.weightVectors R μ := htop ▸ Submodule.mem_top
    induction hz using Submodule.iSup_induction' with
    | mem μ z hz =>
      have h1 := Basis.apply_mem_weightVectors (m := fun j => -b.A i j) (b.lie_h_f i) hz
      by_cases h : μ + (fun j => -b.A i j) = x
      · have h2 : b.weightVectors R μ = ⊥ := by
          by_contra h2
          have h3 := b.finrank_weightVectors hA hR hv hx he hw μ
          obtain ⟨β, hβ, h4⟩ := hC.exists_of_coeff_weylCharacter_ne_zero hx (z := μ)
            (h3 ▸ Int.natCast_ne_zero.2 fun h => h2 (Submodule.finrank_eq_zero.1 h))
          have h5 : C.toWeight (β + Pi.single i 1) = C.toWeight 0 := by
            rw [C.toWeight_add, C.toWeight_single, C.toWeight_zero]
            refine funext fun j => ?_
            have h6 := congrFun h j
            have h7 := congrFun h4 j
            rw [Pi.add_apply] at h6
            rw [Pi.sub_apply] at h7
            rw [Pi.add_apply, Pi.zero_apply, show C.simpleRoot i j = b.A i j from (hA i j).symm]
            omega
          have h6 := congrFun (hC.toWeight_injective h5) i
          have h7 : 0 ≤ β i := hβ i
          rw [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h6
          omega
        rw [h2, Submodule.mem_bot] at hz
        rw [hz, map_zero, map_zero]
      · exact hne h h1
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, map_add, hz, hw, add_zero]
  · have hz : z ∈ ⨆ μ, b.weightVectors R μ := htop ▸ Submodule.mem_top
    induction hz using Submodule.iSup_induction' with
    | mem μ z hz =>
      rw [Basis.mem_weightVectors.1 hz i, map_smul, smul_eq_mul]
      by_cases h : μ = x
      · rw [h]
      · rw [hne h hz, mul_zero, mul_zero]
    | zero => simp
    | add z w _ _ hz hw => rw [map_add, map_add, map_add, hz, hw, mul_add]

/-- **The weights of the irreducible summands** of a representation, with at least as many forms of
lowest weight. -/
theorem exists_weights : ∃ (n : ℕ) (x : Fin n → ι → ℤ), (∀ j, C.IsDominant (x j)) ∧
    (∀ μ, (finrank ℂ (b.weightVectors R μ) : ℤ) = ∑ j, (C.weylCharacter (x j)).coeff μ) ∧
    ∀ y, Nat.card {j // x j = y} ≤ finrank ℂ (lowestForms b R y) := by
  classical
  let _ : Module (UniversalEnvelopingAlgebra ℂ g) V :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ R).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ R) c u) w⟩
  have hact (x : g) (w : V) : UniversalEnvelopingAlgebra.ι ℂ x • w = R x w :=
    LinearMap.congr_fun (lift_ι_apply ℂ R x) w
  have : Module.Finite (UniversalEnvelopingAlgebra ℂ g) V :=
    Module.Finite.of_restrictScalars_finite ℂ _ V
  have : IsSemisimpleModule (UniversalEnvelopingAlgebra ℂ g) V := by
    refine (isSemisimpleModule_iff _ _).2 ⟨fun U => ?_⟩
    obtain ⟨U', hU, hst⟩ := R.exists_isCompl_stable (U := U.restrictScalars ℂ) fun x w hw => by
      rw [← hact]
      exact U.smul_mem _ hw
    obtain ⟨T, rfl⟩ := exists_restrictScalars_eq (T := U') fun x w hw => by
      rw [hact]
      exact hst x w hw
    refine ⟨T,
      Submodule.disjoint_def.2 fun w hw hw' => Submodule.disjoint_def.1 hU.disjoint w hw hw',
      codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
    obtain ⟨u, hu, u', hu', rfl⟩ :=
      Submodule.mem_sup.1 (hU.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact Submodule.add_mem_sup hu hu'
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp
    (UniversalEnvelopingAlgebra ℂ g) V
  let E : V ≃ₗ[ℂ] ∀ j, S j := (e.restrictScalars ℂ).trans (DFinsupp.linearEquivFunOnFintype)
  let A (j : Fin n) : g →ₗ⁅ℂ⁆ Module.End ℂ (S j) := envelopingAction ℂ g (S j)
  have hE (a : g) (z : V) (j : Fin n) : E (R a z) j = A j a (E z j) := by
    rw [← hact]
    exact DFunLike.congr_fun (map_smul e _ z) j
  have hfin (j : Fin n) : FiniteDimensional ℂ (S j) :=
    inferInstanceAs (FiniteDimensional ℂ ((S j).restrictScalars ℂ))
  have hirr (j : Fin n) (T : Submodule ℂ (S j)) (hT : ∀ a, ∀ u ∈ T, A j a u ∈ T) :
      T = ⊥ ∨ T = ⊤ := by
    obtain ⟨T, rfl⟩ := exists_restrictScalars_eq hT
    refine (IsSimpleOrder.eq_bot_or_eq_top T).imp ?_ ?_ <;> rintro rfl <;> rfl
  have hnt (j : Fin n) : Nontrivial (S j) :=
    IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra ℂ g) _
  choose v x hv he hw using fun j => exists_highest b (A j)
  have hdom (j : Fin n) : C.IsDominant fun i => (x j i : ℤ) := fun i => Int.natCast_nonneg _
  refine ⟨n, fun j i => x j i, hdom, fun μ => ?_, fun y => ?_⟩
  · have h1 (z : V) : z ∈ b.weightVectors R μ ↔ ∀ j, E z j ∈ b.weightVectors (A j) μ := by
      simp only [Basis.mem_weightVectors]
      rw [forall_comm]
      refine forall_congr' fun i => ?_
      rw [← E.injective.eq_iff, funext_iff]
      simp only [hE, map_smul, Pi.smul_apply]
    let F : b.weightVectors R μ ≃ₗ[ℂ] ∀ j, b.weightVectors (A j) μ :=
      { toFun := fun z j => ⟨E z j, (h1 z).1 z.2 j⟩
        invFun := fun w => ⟨E.symm fun j => w j, (h1 _).2 fun j => by
          rw [E.apply_symm_apply]
          exact (w j).2⟩
        left_inv := fun z => Subtype.ext (E.symm_apply_apply z.1)
        right_inv := fun w => funext fun j => Subtype.ext (congrFun (E.apply_symm_apply _) j)
        map_add' := fun z w => funext fun j => Subtype.ext (congrFun (map_add E z.1 w.1) j)
        map_smul' := fun c z => funext fun j => Subtype.ext (congrFun (map_smul E c z.1) j) }
    rw [F.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ =>
      b.finrank_weightVectors hA (hirr j) (hv j) (hdom j) (he j) (hw j) μ
  · choose η hη hη0 using fun j =>
      exists_mem_lowestForms b (A j) hC hA (hirr j) (hv j) (hdom j) (he j) (hw j)
    let f (j : {j // (fun i => (x j i : ℤ)) = y}) : lowestForms b R y :=
      ⟨η j ∘ₗ LinearMap.proj j.1 ∘ₗ E.toLinearMap, fun i z => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
          hE]
        exact (hη j.1).1 i _, fun i z => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
          hE]
        exact ((hη j.1).2 i _).trans (by rw [← congrFun j.2 i]; rfl)⟩
    rw [Nat.card_eq_fintype_card]
    refine LinearIndependent.fintype_card_le_finrank (b := f) (Fintype.linearIndependent_iff.2
      fun c hc j => ?_)
    obtain ⟨s, hs⟩ : ∃ s, η j s ≠ 0 := by
      by_contra! h
      exact hη0 j (LinearMap.ext h)
    have h1 := LinearMap.congr_fun (congrArg Subtype.val hc) (E.symm (Pi.single j.1 s))
    rw [Submodule.coe_sum, LinearMap.sum_apply, Finset.sum_eq_single j] at h1
    · have h2 : c j * η j (E (E.symm (Pi.single j.1 s)) j.1) = 0 := h1
      rw [E.apply_symm_apply, Pi.single_eq_same] at h2
      exact (mul_eq_zero.1 h2).resolve_right hs
    · intro k _ hk
      change c k * η k (E (E.symm (Pi.single j.1 s)) k.1) = 0
      rw [E.apply_symm_apply, Pi.single_eq_of_ne fun h => hk (Subtype.ext h), map_zero, mul_zero]
    · simp

end FurtherNotions.FusionRing
