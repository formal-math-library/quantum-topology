/-
Equivalences of sutured annular homology that commute with the exterior current algebra.
-/
import Canon.Lemmas.Khovanov.AnnularAction
import Canon.Lemmas.Homology.EquivariantEquiv
import Canon.Lemmas.LieSuper.CurrentSl2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# An equivalence that keeps three operators keeps the whole action

An equivalence of sutured annular homology that keeps the tridegree and intertwines the lowering
operator `f` and the operator `v₋₂ = ∂₋` intertwines any two actions of `sl₂(∧)` induced by the
chain operators (`KhovanovB.exists_equivariant_linearEquiv`): `h` is the annular degree, and the
raising operator and the other odd ones follow in finite-dimensional representations.
-/

namespace KhovanovB

open Diagram Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard elements `e`, `f`, `h` of `sl₂(ℂ)`, as an element with prescribed entries. -/
def slElement (a b c : ℂ) : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  ⟨!![a, b; c, -a], LinearMap.mem_ker.2 (by simp [Matrix.trace_fin_two])⟩

/-- The brackets among the standard elements. -/
theorem slElement_lie :
    ⁅slElement 0 1 0, slElement 0 0 1⁆ = slElement 1 0 0 ∧
      ⁅slElement 1 0 0, slElement 0 1 0⁆ = (2 : ℂ) • slElement 0 1 0 ∧
      ⁅slElement 1 0 0, slElement 0 0 1⁆ = -((2 : ℂ) • slElement 0 0 1) ∧
      ⁅slElement 0 1 0, slElement 1 0 0⁆ = -((2 : ℂ) • slElement 0 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext (Matrix.ext fun i j => ?_) <;>
    fin_cases i <;> fin_cases j <;> norm_num [slElement, Ring.lie_def]

/-- An element of `sl₂(ℂ)` is a combination of the standard ones. -/
theorem slElement_sum (u : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    u = u.1 0 0 • slElement 1 0 0 + u.1 0 1 • slElement 0 1 0 + u.1 1 0 • slElement 0 0 1 := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [slElement, CurrentRelations.sl_diag u]

/-- The operators `f` and `v₋₂` on the chains. -/
noncomputable def annularOperators (A : AnnularPD) (b : Bool) :
    (EnhancedState A.toPD → ℂ) →ₗ[ℂ] (EnhancedState A.toPD → ℂ) :=
  if b then lowerOperator A else evenOperator ℂ A !![0, 0; 1, 0]

/-- Sutured annular homology over `ℂ` is finite-dimensional. -/
theorem finiteDimensional_SKh (A : AnnularPD) : FiniteDimensional ℂ (SKh ℂ A) :=
  Module.Finite.of_surjective (SKh.class ℂ A) (Submodule.mkQ_surjective _)

/-- **Equivariance.**  An equivalence of the annular chains in each tridegree that intertwines
`f` and `v₋₂` on homology gives an isomorphism of homology that keeps the tridegrees and
intertwines all of `sl₂(∧)`, whichever induced actions are taken. -/
theorem exists_equivariant_linearEquiv {A A' : AnnularPD} {w : A.toPD.Edge → ℤ}
    {w' : A'.toPD.Edge → ℤ} (hw : IsAnnularWeight A w) (hw' : IsAnnularWeight A' w')
    {o : A.toPD.Orientation} {o' : A'.toPD.Orientation}
    (H : Cancellation.HomologyEquivOver (annularDifferential ℂ A)
      (orientedTriDegree A o) (annularOperators A)
      (annularDifferential ℂ A')
      (orientedTriDegree A' o') (annularOperators A'))
    {ρ : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ A)}
    {ρ' : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ A')}
    (hρ : IsAnnularAction A o ρ) (hρ' : IsAnnularAction A' o' ρ') :
    ∃ e : SKh ℂ A ≃ₗ[ℂ] SKh ℂ A',
      (∀ i j k : ℤ, (skhPiece ℂ A o i j k).map e.toLinearMap = skhPiece ℂ A' o' i j k) ∧
        ∀ x v, e (ρ x v) = ρ' x (e v) := by
  obtain ⟨e, hpiece, hop⟩ := exists_linearEquiv_map_skhPiece H
  -- `f` and `v₋₂`
  have hgen : ∀ (b : Bool) (x : SlTwoWedge), currentOperator A x = annularOperators A b →
      currentOperator A' x = annularOperators A' b →
      e.toLinearMap ∘ₗ ρ x = ρ' x ∘ₗ e.toLinearMap := by
    intro b x hx hx'
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk z))
    obtain ⟨h1, e1⟩ := hρ.2 x z
    obtain ⟨h2, e2⟩ := hρ'.2 x y
    have hR : ∀ a, annularOperators A' b (annularDifferential ℂ A' a) ∈
        LinearMap.range (annularDifferential ℂ A') := by
      intro a
      have h := (annular_currentRelations ℂ hw').pairOperator_mem x
      refine (?_ : annularOperators A' b ∈ DifferentialModule.stableEnd _).2 ⟨a, rfl⟩
      rw [← hx', currentOperator_eq_pairOperator]
      exact h
    show e (ρ x (SKh.class ℂ A z)) = ρ' x (e (SKh.class ℂ A z))
    rw [e1, show e (SKh.class ℂ A z) = SKh.class ℂ A' y from hy.symm, e2]
    have := hop b z y (by rw [← hx]; exact h1) (by rw [← hx']; exact h2) hR hy.symm
    simp only [← hx, ← hx'] at this
    exact this
  -- `h` is the annular degree on each piece
  have hh : e.toLinearMap ∘ₗ ρ (slElement 1 0 0, 0) = ρ' (slElement 1 0 0, 0) ∘ₗ e.toLinearMap := by
    have hsl : (slElement 1 0 0).1 = !![(1 : ℂ), 0; 0, -1] := rfl
    have hk := (eigenspace_h_eq_skhWeightPiece hw o hρ _ hsl).2.1
    have hk' := (eigenspace_h_eq_skhWeightPiece hw' o' hρ' _ hsl).2.1
    have hle : ∀ (B : AnnularPD) (p : B.toPD.Orientation) (i j k : ℤ),
        skhPiece ℂ B p i j k ≤ skhWeightPiece ℂ B k := by
      rintro B p i j k _ ⟨z, hz, rfl⟩
      exact ⟨z, (mem_span_generators _ _).2 fun g hg => ((mem_span_generators _ _).1 hz g hg).2.2,
        rfl⟩
    refine LinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine class_mem_of_parts ℂ (LinearMap.eqLocus (e.toLinearMap ∘ₗ ρ (slElement 1 0 0, 0))
      (ρ' (slElement 1 0 0, 0) ∘ₗ e.toLinearMap)) z fun t hm ht => ?_
    obtain ⟨x, -, rfl⟩ := ht
    have hmem : SKh.class ℂ A ⟨_, hm⟩ ∈
        skhPiece ℂ A o (x.homologicalDegree o) (x.quantumDegree o) (kDegree A x) := by
      refine ⟨⟨_, hm⟩, (mem_span_generators _ _).2 fun y hy => ?_, rfl⟩
      replace hy : (if triDegree A y = triDegree A x then z.1 y else 0) ≠ 0 := hy
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
      exact tridegree_gradings o hy.1
    have h1 : ρ (slElement 1 0 0, 0) (SKh.class ℂ A ⟨_, hm⟩) =
        (kDegree A x : ℂ) • SKh.class ℂ A ⟨_, hm⟩ := by
      rw [← Module.End.mem_eigenspace_iff, hk]
      exact hle _ _ _ _ _ hmem
    have h2 : ρ' (slElement 1 0 0, 0) (e (SKh.class ℂ A ⟨_, hm⟩)) =
        (kDegree A x : ℂ) • e (SKh.class ℂ A ⟨_, hm⟩) := by
      rw [← Module.End.mem_eigenspace_iff, hk']
      exact hle _ o' _ _ _ (hpiece _ _ _ ▸ Submodule.mem_map_of_mem hmem)
    show e (ρ _ _) = ρ' _ (e _)
    rw [h1, h2, map_smul]
  have hf := hgen false (slElement 0 0 1, 0)
    (by simp [currentOperator, annularOperators, slEntry, slMatrix, slElement])
    (by simp [currentOperator, annularOperators, slEntry, slMatrix, slElement])
  have hv := hgen true (0, slElement 0 0 1)
    (by simp [currentOperator, annularOperators, slEntry, slMatrix, slElement])
    (by simp [currentOperator, annularOperators, slEntry, slMatrix, slElement])
  have hee : ∀ {B : AnnularPD} {p : B.toPD.Orientation}
      {σ : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ B)}, IsAnnularAction B p σ →
      ∀ a c, σ (⁅a, c⁆, 0) = σ (a, 0) * σ (c, 0) - σ (c, 0) * σ (a, 0) ∧
        σ (0, ⁅a, c⁆) = σ (a, 0) * σ (0, c) - σ (0, c) * σ (a, 0) := by
    intro B p σ hσ a c
    have hmem : ∀ u : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
        ((u, 0) : SlTwoWedge) ∈ slTwoWedge.part 0 ∧
          ((0, u) : SlTwoWedge) ∈ slTwoWedge.part 1 := fun u => by
      simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
    exact ⟨by simpa [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket]
        using hσ.1.2.2 0 0 (a, 0) (c, 0) (hmem a).1 (hmem c).1,
      by simpa [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket]
        using hσ.1.2.2 0 1 (a, 0) (0, c) (hmem a).1 (hmem c).2⟩
  have hn : ∀ (c : ℂ) (u : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)),
      ((-(c • u), (0 : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))) : SlTwoWedge) =
        -(c • (u, 0)) ∧
      (((0 : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)), -(c • u)) : SlTwoWedge) =
        -(c • (0, u)) := fun c u => by constructor <;> simp
  obtain ⟨bEF, bHE, bHF, bEH⟩ := slElement_lie
  have rels : ∀ {B : AnnularPD} {p : B.toPD.Orientation}
      {σ : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ B)}, IsAnnularAction B p σ →
      let E := σ (slElement 0 1 0, 0); let F := σ (slElement 0 0 1, 0)
      let N := σ (slElement 1 0 0, 0); let V := σ (0, slElement 0 0 1)
      let V₀ := σ (0, slElement 1 0 0); let V₂ := σ (0, slElement 0 1 0)
      E * F - F * E = N ∧ N * E - E * N = (2 : ℂ) • E ∧ N * F - F * N = -((2 : ℂ) • F) ∧
        E * V - V * E = V₀ ∧ E * V₀ - V₀ * E = -((2 : ℂ) • V₂) := by
    intro B p σ hσ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← (hee hσ _ _).1, bEF]
    · rw [← (hee hσ _ _).1, bHE, ← map_smul, Prod.smul_mk, smul_zero]
    · rw [← (hee hσ _ _).1, bHF, (hn _ _).1, map_neg, map_smul]
    · rw [← (hee hσ _ _).2, bEF]
    · rw [← (hee hσ _ _).2, bEH, (hn _ _).2, map_neg, map_smul]
  have := finiteDimensional_SKh A
  have := finiteDimensional_SKh A'
  obtain ⟨r1, r2, r3, r4, r5⟩ := rels hρ
  obtain ⟨s1, s2, s3, s4, s5⟩ := rels hρ'
  obtain ⟨he, hv0, hv2⟩ :=
    CurrentSl2.intertwine_odd r1 r2 r3 s1 s2 s3 r4 r5 s4 s5 e.toLinearMap hh hf hv
  refine ⟨e, hpiece, fun x v => ?_⟩
  obtain ⟨a, b⟩ := x
  have hx : ((a, b) : SlTwoWedge) = a.1 0 0 • (slElement 1 0 0, 0) +
      a.1 0 1 • (slElement 0 1 0, 0) + a.1 1 0 • (slElement 0 0 1, 0) +
      (b.1 0 0 • (0, slElement 1 0 0) + b.1 0 1 • (0, slElement 0 1 0) +
        b.1 1 0 • (0, slElement 0 0 1)) := by
    refine Prod.ext ?_ ?_
    · simpa using slElement_sum a
    · simpa using slElement_sum b
  have k0 := LinearMap.congr_fun hh v
  have k1 := LinearMap.congr_fun he v
  have k2 := LinearMap.congr_fun hf v
  have k3 := LinearMap.congr_fun hv0 v
  have k4 := LinearMap.congr_fun hv2 v
  have k5 := LinearMap.congr_fun hv v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at k0 k1 k2 k3 k4 k5
  rw [hx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, k0, k1, k2, k3, k4, k5]

end KhovanovB
