/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LinearSymbol
import Canon.Lemmas.KTheory.CompactThom.UnitaryStates
import Canon.Lemmas.KTheory.Spinors.Vacuum
import Canon.Lemmas.Topology.ContinuousZero

/-!
# Spinors of unitary representations

Every unitary matrix lifts to the spinors of its space in exactly one way that fixes the vacuum.  So
every unitary representation has spinors, for any topological group, and so does the
complexification of every orthogonal representation.

## Main definitions

* `KTheory.Spinors.IsVacuumLift`: the lifts of a unitary matrix that fix the vacuum.
* `KTheory.Spinors.vacuumLift`: the lift, a representation of the unitary group.
* `KTheory.Spinors.unitarySpinors`: the spinors of a unitary representation.
* `KTheory.Spinors.complexify`: complex coordinates of a complexification.

## Main results

* `KTheory.Spinors.nonempty_spinorModule_of_unitary`: a unitary representation has spinors.
* `KTheory.Spinors.nonempty_spinorModule_complexification`: the complexification.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

namespace KTheory.Spinors

variable {P : ℕ}

/-- The coordinates of `ℂ^P`. -/
def complexCoords (P : ℕ) : (Fin P → ℂ) ≃ₗ[ℝ] (Fin (2 * (0 + P)) → ℝ) :=
  have : Unique (Fin (2 * 0) → ℝ) := inferInstanceAs (Unique (Fin 0 → ℝ))
  LinearEquiv.uniqueProd.symm.trans (planeCoordsEquiv 0 P)

theorem complexCoords_apply (z : Fin P → ℂ) : complexCoords P z = planeCoords 0 P (0, z) :=
  have : Subsingleton (Fin (2 * 0) → ℝ) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  congrArg (fun u => planeCoords 0 P (u, z)) (Subsingleton.elim _ _)

theorem complexGamma_complexCoords (z : Fin P → ℂ) :
    complexGamma (0 + P) (complexCoords P z) = unitaryClifford P z :=
  congrArg _ (complexCoords_apply z)

theorem complexCoords_dotProduct (z : Fin P → ℂ) :
    complexCoords P z ⬝ᵥ complexCoords P z = linesNorm z := by
  rw [complexCoords_apply, planeCoords_dotProduct, zero_dotProduct, zero_add]
  exact Finset.sum_congr rfl fun j _ => Complex.normSq_eq_norm_sq _

/-- The matrix `T` is a lift of the unitary matrix `U` to the spinors, and fixes the vacuum. -/
structure IsVacuumLift (U : Matrix (Fin P) (Fin P) ℂ)
    (T : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ) : Prop where
  mem_unitaryGroup : T ∈ Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ
  clifford (z : Fin P → ℂ) : T * unitaryClifford P z = unitaryClifford P (U *ᵥ z) * T
  vacuum : T *ᵥ vacuum P = vacuum P

namespace IsVacuumLift

variable {U U' : Matrix (Fin P) (Fin P) ℂ} {T T' : Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ}

/-- A lift is unique. -/
theorem unique (h : IsVacuumLift U T) (h' : IsVacuumLift U T') : T = T' := by
  have h₁ : Tᴴ * T = 1 := mem_unitaryGroup_iff'.1 h.mem_unitaryGroup
  have h₂ : T * Tᴴ = 1 := mem_unitaryGroup_iff.1 h.mem_unitaryGroup
  obtain ⟨r, hr⟩ := exists_smul_one_of_commute_complexGamma (X := Tᴴ * T') fun u => by
    obtain ⟨z, rfl⟩ := (complexCoords P).surjective u
    rw [complexGamma_complexCoords, Commute, SemiconjBy, mul_assoc, h'.clifford, ← mul_assoc,
      ← mul_assoc]
    congr 1
    calc Tᴴ * unitaryClifford P (U *ᵥ z) = Tᴴ * (unitaryClifford P (U *ᵥ z) * T) * Tᴴ := by
          rw [mul_assoc, mul_assoc, h₂, mul_one]
      _ = _ := by rw [← h.clifford, ← mul_assoc, h₁, one_mul]
  have h₃ : T' = r • T := by
    rw [← one_mul T', ← h₂, mul_assoc, hr, mul_smul_comm, mul_one]
  have h₄ : (1 : ℂ) • Spinors.vacuum P = r • Spinors.vacuum P := by
    conv_lhs => rw [one_smul, ← h'.vacuum, h₃, smul_mulVec, h.vacuum]
  rw [h₃, ← smul_left_injective ℂ (vacuum_ne_zero P) h₄, one_smul]

theorem one : IsVacuumLift (1 : Matrix (Fin P) (Fin P) ℂ) 1 :=
  ⟨one_mem _, fun z => by rw [one_mul, one_mulVec, mul_one], one_mulVec _⟩

theorem mul (h : IsVacuumLift U T) (h' : IsVacuumLift U' T') : IsVacuumLift (U * U') (T * T') :=
  ⟨mul_mem h.mem_unitaryGroup h'.mem_unitaryGroup, fun z => by
    rw [mul_assoc, h'.clifford, ← mul_assoc, h.clifford, mul_assoc, mulVec_mulVec], by
    rw [← mulVec_mulVec, h'.vacuum, h.vacuum]⟩

/-- A lift keeps the grading. -/
theorem commute (h : IsVacuumLift U T) : Commute T (spinorGrading (0 + P)) := by
  have hε := spinorGrading_mul_self (0 + P)
  have hc : ∀ z, spinorGrading (0 + P) * unitaryClifford P z =
      -(unitaryClifford P z * spinorGrading (0 + P)) := fun z => spinorGrading_mul_complexGamma _ _
  have hU : spinorGrading (0 + P) ∈ Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ :=
    mem_unitaryGroup_iff.2 ((congrArg _ (conjTranspose_spinorGrading _)).trans hε)
  have h' : IsVacuumLift U (spinorGrading (0 + P) * T * spinorGrading (0 + P)) :=
    ⟨mul_mem (mul_mem hU h.mem_unitaryGroup) hU, fun z => by
      rw [mul_assoc, hc, mul_neg, ← mul_assoc, mul_assoc _ T, h.clifford, ← mul_assoc, hc, neg_mul,
        neg_mul, neg_neg, mul_assoc, mul_assoc, mul_assoc], by
      rw [← mulVec_mulVec, ← mulVec_mulVec, spinorGrading_mulVec_vacuum, h.vacuum,
        spinorGrading_mulVec_vacuum]⟩
  have h₁ := congrArg (· * spinorGrading (0 + P)) (h.unique h')
  rwa [mul_assoc _ (spinorGrading (0 + P)), hε, mul_one] at h₁

end IsVacuumLift

/-- Every unitary matrix has a lift that fixes the vacuum. -/
theorem exists_isVacuumLift {U : Matrix (Fin P) (Fin P) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin P) ℂ) : ∃ T, IsVacuumLift U T := by
  let c : (Fin (2 * (0 + P)) → ℝ) →ₗ[ℝ] Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ :=
    unitaryClifford P ∘ₗ (U.mulVecLin.restrictScalars ℝ) ∘ₗ (complexCoords P).symm.toLinearMap
  have hc : ∀ z, c (complexCoords P z) = unitaryClifford P (U *ᵥ z) := fun z =>
    congrArg (fun w => unitaryClifford P (U *ᵥ w)) ((complexCoords P).symm_apply_apply z)
  obtain ⟨T, hT, hcT⟩ := exists_unitary_complexGamma c (fun u => by
    obtain ⟨z, rfl⟩ := (complexCoords P).surjective u
    rw [hc, ← complexGamma_complexCoords, complexGamma_mul_self, complexCoords_dotProduct,
      complexCoords_dotProduct, linesNorm_mulVec hU, Complex.coe_smul]) fun u => by
    obtain ⟨z, rfl⟩ := (complexCoords P).surjective u
    rw [hc]
    exact conjTranspose_complexGamma _ _
  have hT₁ : ∀ z, unitaryClifford P (U *ᵥ z) * T = T * unitaryClifford P z := fun z => by
    rw [← hc, hcT, complexGamma_complexCoords]
  have hT₂ : ∀ z, annihilation (U *ᵥ z) * T = T * annihilation z := fun z => by
    rw [annihilation, annihilation, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hT₁,
      ← mulVec_smul, hT₁]
  obtain ⟨r, hr⟩ := exists_eq_smul_vacuum (x := T *ᵥ vacuum P) fun z => by
    have hz : z = U *ᵥ (Uᴴ *ᵥ z) := by
      rw [mulVec_mulVec, show U * Uᴴ = 1 from mem_unitaryGroup_iff.1 hU, one_mulVec]
    rw [hz, mulVec_mulVec, hT₂, ← mulVec_mulVec, annihilation_mulVec_vacuum, mulVec_zero]
  have hr₁ : star r * r = 1 := by
    have h₁ := congrArg (fun x => star x ⬝ᵥ x) hr
    simp only [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_smul, smul_dotProduct,
      dotProduct_smul, show Tᴴ * T = 1 from mem_unitaryGroup_iff'.1 hT, one_mulVec,
      smul_eq_mul] at h₁
    refine mul_right_cancel₀ (dotProduct_star_self_eq_zero.not.2 (vacuum_ne_zero P)) ?_
    linear_combination -h₁
  refine ⟨star r • T, mem_unitaryGroup_iff.2 ?_, fun z => ?_, ?_⟩
  · rw [star_smul, smul_mul_smul_comm, star_star, hr₁, mem_unitaryGroup_iff.1 hT, one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, hT₁]
  · rw [smul_mulVec, hr, smul_smul, hr₁, one_smul]

/-- The lift of the unitary matrices to the spinors that fixes the vacuum. -/
def vacuumLift (P : ℕ) : Matrix.unitaryGroup (Fin P) ℂ →*
    Matrix (Fin (2 ^ (0 + P))) (Fin (2 ^ (0 + P))) ℂ where
  toFun U := (exists_isVacuumLift U.2).choose
  map_one' := (exists_isVacuumLift (one_mem _)).choose_spec.unique .one
  map_mul' U U' := (exists_isVacuumLift (U * U').2).choose_spec.unique
    ((exists_isVacuumLift U.2).choose_spec.mul (exists_isVacuumLift U'.2).choose_spec)

theorem isVacuumLift (U : Matrix.unitaryGroup (Fin P) ℂ) : IsVacuumLift U.1 (vacuumLift P U) :=
  (exists_isVacuumLift U.2).choose_spec

/-- The lift is continuous. -/
theorem continuous_vacuumLift : Continuous (vacuumLift P) := by
  have := CompactThom.compactSpace_unitaryGroup (Fin (2 ^ (0 + P)))
  let f : Matrix.unitaryGroup (Fin P) ℂ → Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ := fun U =>
    ⟨vacuumLift P U, (isVacuumLift U).mem_unitaryGroup⟩
  refine continuous_subtype_val.comp (Continuous.of_isClosed_graph (f := f) ?_)
  have h : {p : Matrix.unitaryGroup (Fin P) ℂ × Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ |
      p.2 = f p.1} = (⋂ z, {p | p.2.1 * unitaryClifford P z =
        unitaryClifford P (p.1.1 *ᵥ z) * p.2.1}) ∩ {p | p.2.1 *ᵥ vacuum P = vacuum P} := by
    refine Set.ext fun p => ⟨fun hp => ?_, fun hp => Subtype.ext ?_⟩
    · have h₁ : p.2.1 = vacuumLift P p.1 := congrArg Subtype.val hp
      refine ⟨Set.mem_iInter.2 fun z => ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, h₁]
        exact (isVacuumLift p.1).clifford z
      · rw [Set.mem_ofPred_eq, h₁]
        exact (isVacuumLift p.1).vacuum
    · exact IsVacuumLift.unique ⟨p.2.2, fun z => Set.mem_iInter.1 hp.1 z, hp.2⟩ (isVacuumLift p.1)
  have h₁ : Continuous fun p : Matrix.unitaryGroup (Fin P) ℂ ×
      Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : Matrix.unitaryGroup (Fin P) ℂ ×
      Matrix.unitaryGroup (Fin (2 ^ (0 + P))) ℂ => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h₃ : Continuous (unitaryClifford P) := LinearMap.continuous_of_finiteDimensional _
  rw [h]
  exact (isClosed_iInter fun z => isClosed_eq (h₂.matrix_mul continuous_const)
    ((h₃.comp (h₁.matrix_mulVec continuous_const)).matrix_mul h₂)).inter
      (isClosed_eq (h₂.matrix_mulVec continuous_const) continuous_const)

/-- The spinors of a unitary representation, with the vacuum fixed. -/
def unitarySpinors {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [MulAction G V]
    {q : V → ℝ} {γ : G →* Matrix.unitaryGroup (Fin P) ℂ} (hγ : Continuous γ)
    (e : V ≃ₗ[ℝ] (Fin P → ℂ)) (he : ∀ (g : G) v, e (g • v) = (γ g).1 *ᵥ e v)
    (hq : ∀ v, q v = linesNorm (e v)) : SpinorModule G V q :=
  coveringSpinors (e.trans (complexCoords P))
    (fun v => (hq v).trans (complexCoords_dotProduct _).symm) ((vacuumLift P).comp γ)
      (continuous_vacuumLift.comp hγ) (fun g => (isVacuumLift (γ g)).mem_unitaryGroup)
        (fun g => (isVacuumLift (γ g)).commute) fun g v => by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, complexGamma_complexCoords,
      complexGamma_complexCoords, he]
    exact (isVacuumLift (γ g)).clifford (e v)

/-- **A unitary representation has spinors.** -/
theorem nonempty_spinorModule_of_unitary {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ}
    (e : V ≃ₗ[ℝ] (Fin P → ℂ)) (hq : ∀ v, q v = linesNorm (e v))
    (hg : ∀ g : G, ∃ U ∈ Matrix.unitaryGroup (Fin P) ℂ, ∀ v, e (g • v) = U *ᵥ e v) :
    Nonempty (SpinorModule G V q) := by
  choose U hU hUe using hg
  have hz : ∀ g z, U g *ᵥ z = e (g • e.symm z) := fun g z => by
    rw [hUe, e.apply_symm_apply]
  let γ : G →* Matrix.unitaryGroup (Fin P) ℂ :=
    { toFun := fun g => ⟨U g, hU g⟩
      map_one' := Subtype.ext (ext_of_mulVec_single fun i => by
        change U 1 *ᵥ _ = (1 : Matrix (Fin P) (Fin P) ℂ) *ᵥ _
        rw [hz, one_smul, e.apply_symm_apply, one_mulVec])
      map_mul' := fun g h => Subtype.ext (ext_of_mulVec_single fun i => by
        change U (g * h) *ᵥ _ = (U g * U h) *ᵥ _
        rw [← mulVec_mulVec, hz, hz, hz, e.symm_apply_apply, mul_smul]) }
  have hγ : Continuous γ := by
    have : FiniteDimensional ℝ V := e.symm.finiteDimensional
    have he : Continuous e := LinearMap.continuous_of_finiteDimensional (e : V →ₗ[ℝ] (Fin P → ℂ))
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have h : ∀ g, U g i j = e (g • e.symm (Pi.single j 1)) i := fun g => by
      rw [← hz, mulVec_single_one]
      rfl
    simp only [h]
    exact (continuous_apply i).comp (he.comp (continuous_id.smul continuous_const))
  exact ⟨unitarySpinors hγ e hUe hq⟩

/-- Matrices that keep the sum of the squares are unitary. -/
theorem mem_unitaryGroup_of_linesNorm {U : Matrix (Fin P) (Fin P) ℂ}
    (h : ∀ z, linesNorm (U *ᵥ z) = linesNorm z) : U ∈ Matrix.unitaryGroup (Fin P) ℂ := by
  have hn : ∀ z : EuclideanSpace ℂ (Fin P), ‖z‖ ^ 2 = linesNorm z.ofLp := fun z =>
    EuclideanSpace.norm_sq_eq z
  let φ := toEuclideanCLM (n := Fin P) (𝕜 := ℂ)
  refine mem_unitaryGroup_iff'.2 (EquivLike.injective φ ?_)
  rw [map_mul, map_star, map_one, ContinuousLinearMap.star_eq_adjoint]
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun z => ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [hn, hn]
  exact h z.ofLp

section complexify

variable {W : Type*} [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] (Fin P → ℝ))

/-- The complex coordinates `e v + i e w` of the vector `(v, w)` of the complexification. -/
def complexify : (W × W) ≃ₗ[ℝ] (Fin P → ℂ) where
  toFun w j := ⟨e w.1 j, e w.2 j⟩
  invFun z := (e.symm fun j => (z j).re, e.symm fun j => (z j).im)
  map_add' w w' := funext fun j => by
    apply Complex.ext <;> simp
  map_smul' r w := funext fun j => by
    apply Complex.ext <;> simp
  left_inv w := by simp
  right_inv z := by simp

/-- The length of a vector of the complexification. -/
theorem linesNorm_complexify (w : W × W) :
    linesNorm (complexify e w) = e w.1 ⬝ᵥ e w.1 + e w.2 ⬝ᵥ e w.2 := by
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq _).symm

end complexify

/-- **The complexification of an orthogonal representation has spinors.** -/
theorem nonempty_spinorModule_complexification {G W : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [MulAction G W] [ContinuousSMul G W] {q : W → ℝ}
    (e : W ≃ₗ[ℝ] (Fin P → ℝ)) (hq : ∀ w, q w = e w ⬝ᵥ e w) (hinv : ∀ (g : G) w, q (g • w) = q w)
    (hg : ∀ g : G, ∃ f : W →ₗ[ℝ] W, ∀ w, f w = g • w) :
    Nonempty (SpinorModule G (W × W) fun w => q w.1 + q w.2) := by
  let E := complexify e
  have hE : ∀ w, linesNorm (E w) = q w.1 + q w.2 := fun w => by
    rw [hq, hq, linesNorm_complexify]
  refine nonempty_spinorModule_of_unitary E (fun w => (hE w).symm) fun g => ?_
  obtain ⟨f, hf⟩ := hg g
  have hU : ∀ w, E (g • w) = (LinearMap.toMatrix' (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap)).map
      Complex.ofReal *ᵥ E w := fun w => by
    have h : ∀ x i, e (g • x) i = ∑ j,
        LinearMap.toMatrix' (e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap) i j * e x j := fun x i => by
      refine Eq.trans ?_ (congrFun (LinearMap.toMatrix'_mulVec _ (e x)) i).symm
      simp [hf]
    refine funext fun i => Complex.ext ?_ ?_
    · refine (h w.1 i).trans ?_
      simp [mulVec, dotProduct, E, complexify]
    · refine (h w.2 i).trans ?_
      simp [mulVec, dotProduct, E, complexify]
  refine ⟨_, mem_unitaryGroup_of_linesNorm fun z => ?_, hU⟩
  obtain ⟨w, rfl⟩ := E.surjective z
  rw [← hU, hE, hE, Prod.smul_fst, Prod.smul_snd, hinv, hinv]

end KTheory.Spinors

end
