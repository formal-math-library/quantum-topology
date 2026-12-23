/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.KTheory.CircleMonodromy
import Canon.Lemmas.Lie.Sl2Roots
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# `SU(2)`, its maximal torus and twistings of the torus

The group `SU(2)` and its maximal torus as groups of unitary matrices, with the Cartan
subalgebra, the simple root and the coroot loop of `sl₂`, and for every integer a twisting of the
torus acting on itself by conjugation whose monodromy along that loop is twice the integer.

## Main definitions

* `KTheory.SU2Torus.su`, `KTheory.SU2Torus.torus`: the groups.
* `KTheory.SU2Torus.incl`, `KTheory.SU2Torus.numbering`: the Lie algebra and its simple root.

## Main results

* `KTheory.SU2Torus.exists_hasLoopMonodromy`: the twistings.
-/

noncomputable section

open Module LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KTheory.SU2Torus

open LieAlgebra Sl2Chevalley SpecialLinear

/-- `SU(2)` as a subgroup of the unitary group. -/
def su : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  ((Matrix.detMonoidHom (R := ℂ) (n := Fin 2)).comp
    (Matrix.unitaryGroup (Fin 2) ℂ).subtype).ker

/-- Its matrices are `SU(2)`. -/
theorem matrixSubmonoid_su : matrixSubmonoid su = Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  ext A
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, hu⟩
  · rintro ⟨hA, hd⟩
    exact ⟨⟨A, hA⟩, hd, rfl⟩

/-- The inclusion of `sl₂` in the matrices. -/
def incl : sl (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (sl (Fin 2) ℂ).toSubmodule.subtype

/-- The base of the positive root of `sl₂`. -/
abbrev base : (rootSystem (cartan ℂ)).Base := (LieAlgebra.Sl2Chevalley.basis ℂ).base

/-- The numbering of its one simple root. -/
def numbering : (Σ _ : Fin 1, Fin 1) ≃ ↥base.support :=
  (show (Σ _ : Fin 1, Fin 1) ≃ Unit from
    ⟨fun _ => (), fun _ => ⟨0, 0⟩, fun ⟨a, c⟩ => by rw [Fin.eq_zero a, Fin.eq_zero c],
      fun _ => rfl⟩).trans
    (LieAlgebra.Sl2Chevalley.basis ℂ).baseSupportEquiv

/-- The simple root has the value `2` at `h`. -/
theorem root_numbering (x : Σ _ : Fin 1, Fin 1) :
    (rootSystem (cartan ℂ)).root (numbering x : (cartan ℂ).root) (hCartan ℂ) = 2 := by
  have h1 : (rootSystem (cartan ℂ)).root (numbering x : (cartan ℂ).root) =
      (LieAlgebra.Sl2Chevalley.basis ℂ).baseSupp () := by
    show (rootSystem (cartan ℂ)).root
      ((LieAlgebra.Sl2Chevalley.basis ℂ).baseSupportEquiv () : (cartan ℂ).root) = _
    exact (LieAlgebra.Sl2Chevalley.basis ℂ).coe_baseSupportEquiv_apply ()
  rw [h1, show hCartan ℂ = (LieAlgebra.Sl2Chevalley.basis ℂ).h' () from rfl,
    Basis.baseSupp_apply_h']
  norm_num [LieAlgebra.Sl2Chevalley.basis]

/-- The simple coroot is `h`. -/
theorem coroot_numbering (x : Σ _ : Fin 1, Fin 1) :
    (rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root) = hCartan ℂ := by
  have h2 := (rootSystem (cartan ℂ)).root_coroot_two (numbering x : (cartan ℂ).root)
  set v := (rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root)
  rw [eq_smul_hCartan ℂ v] at h2 ⊢
  simp only [map_smul] at h2
  change _ • (rootSystem (cartan ℂ)).root (numbering x : (cartan ℂ).root) (hCartan ℂ) = 2 at h2
  rw [root_numbering x, smul_eq_mul] at h2
  rw [show (v : cartan ℂ).1.val 0 0 = 1 by linear_combination h2 / 2, one_smul]

/-- The matrix `2 π i h` of a full turn of the maximal torus. -/
theorem turn_eq : (2 * Real.pi * Complex.I : ℂ) • incl (hCartan ℂ : cartan ℂ) =
    Matrix.diagonal ![2 * Real.pi * Complex.I, -(2 * Real.pi * Complex.I)] := by
  show (2 * Real.pi * Complex.I : ℂ) • (h ℂ).val = _
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [h, val_singleSubSingle]

/-- The coroot times `2 π i` is in the Lie algebra of `SU(2)`. -/
theorem coroot_mem_su (x : Σ _ : Fin 1, Fin 1) : (2 * Real.pi * Complex.I : ℂ) •
    incl ((rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root) : cartan ℂ) ∈
      Gauge.lieAlgebra (matrixSubmonoid su) := by
    rw [coroot_numbering, turn_eq, matrixSubmonoid_su,
      Gauge.mem_lieAlgebra_specialUnitaryGroup_iff]
    refine ⟨?_, by simp⟩
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
    congr 1
    ext i
    fin_cases i <;> simp

/-- A full turn of the torus of `SU(2)` is closed. -/
theorem exp_turn (x : Σ _ : Fin 1, Fin 1) : NormedSpace.exp ((2 * Real.pi * Complex.I : ℂ) •
    incl ((rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root) : cartan ℂ)) = 1 := by
  rw [coroot_numbering, turn_eq, Matrix.exp_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]

/-- The exponential of a multiple of the coroot loop. -/
theorem exp_sum (y : (Σ _ : Fin 1, Fin 1) → ℝ) : NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) •
        incl ((rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root) : cartan ℂ))) =
      Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * y ⟨0, 0⟩),
        Complex.exp (-(2 * Real.pi * Complex.I * y ⟨0, 0⟩))] := by
  have hu : (Finset.univ : Finset (Σ _ : Fin 1, Fin 1)) = {⟨0, 0⟩} := by decide
  rw [hu, Finset.sum_singleton, coroot_numbering, turn_eq, ← Matrix.diagonal_smul,
    Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> simp [Complex.real_smul] <;> ring_nf

/-- The diagonal matrix of a point of the circle in `SU(2)`. -/
def diagHom : Circle →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun z := ⟨Matrix.diagonal ![(z : ℂ), ((z⁻¹ : Circle) : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [← mul_inv, Complex.mul_conj', Circle.norm_coe]⟩
  map_one' := Subtype.ext <| by
    show Matrix.diagonal _ = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  map_mul' z z' := Subtype.ext <| by
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [mul_comm]

/-- The maximal torus of `SU(2)`. -/
def torus : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) :=
  diagHom.range

/-- The torus is abelian. -/
theorem torus_comm (g g' : torus) : g * g' = g' * g := by
  obtain ⟨_, z, rfl⟩ := g
  obtain ⟨_, z', rfl⟩ := g'
  refine Subtype.ext ?_
  show diagHom z * diagHom z' = diagHom z' * diagHom z
  rw [← map_mul, ← map_mul, mul_comm]

/-- The coordinate of the torus. -/
def coordinate : torus →* Circle where
  toFun g := ⟨toMatrix torus g 0 0, by
    obtain ⟨_, z, rfl⟩ := g
    simp [toMatrix, diagHom, Submonoid.unitSphere]
    exact Circle.norm_coe z⟩
  map_one' := Circle.ext <| by simp [toMatrix]
  map_mul' g g' := Circle.ext <| by
    obtain ⟨_, z, rfl⟩ := g
    obtain ⟨_, z', rfl⟩ := g'
    show ((diagHom z * diagHom z' : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (diagHom z : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (diagHom z' : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [← map_mul]
    simp [diagHom]

/-- The coordinate is continuous. -/
theorem continuous_coordinate : Continuous coordinate := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.comp continuous_subtype_val).matrix_elem 0 0

/-- The coroot times `2 π i` is in the Lie algebra of the torus. -/
theorem coroot_mem_torus (x : Σ _ : Fin 1, Fin 1) : (2 * Real.pi * Complex.I : ℂ) •
    incl ((rootSystem (cartan ℂ)).coroot (numbering x : (cartan ℂ).root) : cartan ℂ) ∈
      Gauge.lieAlgebra (matrixSubmonoid torus) := by
  intro t
  rw [coroot_numbering, turn_eq, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  refine ⟨diagHom (Circle.exp (2 * Real.pi * t)), ⟨_, rfl⟩, ?_⟩
  show Matrix.diagonal _ = _
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> simp [Circle.coe_exp, Complex.real_smul, ← Complex.exp_neg] <;> ring_nf

/-- For every integer `k` a twisting of the torus acting on itself by conjugation has monodromy
`y ↦ 2 k y` along the loop of the coroot. -/
theorem exists_hasLoopMonodromy (k : ℤ) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : MulAction torus P)
      (τ : CompactOperatorBundle torus (Conjugation torus) Winding.Space P)
      (a : ((Σ _ : Fin 1, Fin 1) → ℝ) → torus),
      (∀ y, toMatrix torus (a y) = Matrix.diagonal
        ![Complex.exp (2 * Real.pi * Complex.I * y ⟨0, 0⟩),
          Complex.exp (-(2 * Real.pi * Complex.I * y ⟨0, 0⟩))]) ∧
      τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, 0⟩ s)))
        (fun _ => 2 * (k : ℝ)) := by
  classical
  have hfix : ∀ (g : torus) (x : Conjugation torus), g • x = x := fun g x => by
    show g * x.out * g⁻¹ = x.out
    rw [torus_comm g, mul_inv_cancel_right]
  let f := Winding.familyRep (-(2 * k)) coordinate continuous_coordinate
    (fun x : Conjugation torus => coordinate x.out) continuous_coordinate hfix
  let : TopologicalSpace f.Frames := FamilyRep.instTopologicalSpaceFrames f
  let : MulAction torus f.Frames := FamilyRep.instMulActionFrames f
  let a : ((Σ _ : Fin 1, Fin 1) → ℝ) → torus := fun y =>
    ⟨diagHom (Circle.exp (2 * Real.pi * y ⟨0, 0⟩)), _, rfl⟩
  have ha : ∀ y, toMatrix torus (a y) = Matrix.diagonal
      ![Complex.exp (2 * Real.pi * Complex.I * y ⟨0, 0⟩),
        Complex.exp (-(2 * Real.pi * Complex.I * y ⟨0, 0⟩))] := by
    intro y
    show Matrix.diagonal _ = _
    congr 1
    funext i
    fin_cases i <;> simp [Circle.coe_exp, ← Complex.exp_neg] <;> ring_nf
  have : Subsingleton (Σ _ : Fin 1, Fin 1) :=
    ⟨fun ⟨i, l⟩ ⟨i', l'⟩ => by rw [Subsingleton.elim i i', Subsingleton.elim l l']⟩
  have hco : ∀ t : ℝ, coordinate (a fun _ => t) = Circle.exp (2 * Real.pi * t) := fun t =>
    Circle.ext (by
      show Matrix.diagonal _ (0 : Fin 2) 0 = _
      rw [Matrix.diagonal_apply_eq]
      rfl)
  have hm : f.twisting.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, 0⟩ s)))
      (fun _ => 2 * (k : ℝ)) := by
    have h := Winding.hasLoopMonodromy (-(2 * k)) coordinate continuous_coordinate
      (fun x : Conjugation torus => coordinate x.out) continuous_coordinate hfix a (fun _ => 1)
      (fun y => by
        rw [show y = fun _ => y ⟨0, 0⟩ from funext fun x => congrArg y (Subsingleton.elim _ _)]
        rw [hco, show (Finset.univ : Finset (Σ _ : Fin 1, Fin 1)) = {⟨0, 0⟩} by decide]
        simp)
      (fun s => Conjugation.mk (a (Pi.single ⟨0, 0⟩ s))) ?_ ?_ (fun t => ?_)
    · simpa [mul_comm] using h
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine continuous_matrix fun i l => ?_
      fin_cases i <;> fin_cases l <;> simp [← Complex.exp_neg] <;> fun_prop
    · refine congrArg Conjugation.mk (Subtype.ext (Subtype.ext ((ha _).trans
        (Eq.trans ?_ (ha _).symm))))
      simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    · rw [show Pi.single (⟨0, 0⟩ : Σ _ : Fin 1, Fin 1) t = fun _ => t from
        funext fun x => by rw [Subsingleton.elim x ⟨0, 0⟩, Pi.single_eq_same]]
      exact hco t
  exact ⟨f.Frames, _, _, f.twisting, a, ha, hm⟩

end KTheory.SU2Torus

end
