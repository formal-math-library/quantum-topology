/-
Highest weight representations given by matrices.
-/
import Canon.Lie.HighestWeightModule
import Canon.Lemmas.Lie.HighestWeightCharacter.Symmetry
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Highest weight representations by matrices, and their irreducibility

## Main statements

* `LieAlgebra.IsKilling.isHighestWeightModule_toLin'`: an irreducible matrix representation with a
  highest weight vector is a highest weight representation.
* `LieAlgebra.IsKilling.IsHighestWeightModule.exists_matrix`: the converse data in matrix form.
* `LieAlgebra.IsKilling.IsHighestWeightModule.eq_bot_or_eq_top`: by Weyl's theorem a
  finite-dimensional highest weight representation is irreducible.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {μ : Dual K H}

/-- An irreducible matrix representation with a highest weight vector of weight `μ` is a highest
weight representation with highest weight `μ`. -/
theorem isHighestWeightModule_toLin' {k : ℕ} (ρ : L →ₗ[K] Matrix (Fin k) (Fin k) K)
    (hρ : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule K (Fin k → K), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : Fin k → K} (hv : v ≠ 0)
    (hpos : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), (ρ x).mulVec v = 0)
    (hwt : ∀ h : H, (ρ (h : L)).mulVec v = μ h • v) :
    IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ := by
  refine ⟨fun x y => ?_, v, hv, hpos, hwt, fun W hW hvW => (hirr W hW).resolve_left fun h => ?_⟩
  · change Matrix.toLin' (ρ ⁅x, y⁆) = _
    rw [hρ, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl
  · rw [h, Submodule.mem_bot] at hvW
    exact hv hvW

/-- A highest weight representation by matrices takes brackets to commutators and has a highest
weight vector. -/
theorem IsHighestWeightModule.exists_matrix {k : ℕ} {ρ : L →ₗ[K] Matrix (Fin k) (Fin k) K}
    (h : IsHighestWeightModule H b (Matrix.toLin'.toLinearMap ∘ₗ ρ) μ) :
    (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∃ v : Fin k → K, v ≠ 0 ∧
      (∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), (ρ x).mulVec v = 0) ∧
      ∀ h : H, (ρ (h : L)).mulVec v = μ h • v := by
  obtain ⟨hρ, v, hv, hpos, hwt, -⟩ := h
  refine ⟨fun x y => Matrix.toLin'.injective ?_, v, hv, hpos, hwt⟩
  rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
  exact hρ x y

variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- By Weyl's theorem a finite-dimensional highest weight representation is irreducible. -/
theorem IsHighestWeightModule.eq_bot_or_eq_top {ρ : L →ₗ[K] Module.End K M}
    (h : IsHighestWeightModule H b ρ μ) {W : Submodule K M} (hW : ∀ x, ∀ w ∈ W, ρ x w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨hρ, v, hv, hpos, hwt, hgen⟩ := h
  have hlie : ∀ {x y : L}, ρ ⁅x, y⁆ = ⁅ρ x, ρ y⁆ := fun {x y} => by
    rw [hρ, LieRing.of_associative_ring_bracket]
  let φ : L →ₗ⁅K⁆ Module.End K M := { ρ with map_lie' := hlie }
  let _ := LieRingModule.compLieHom M φ
  have _ : LieModule K L M := LieModule.compLieHom (R := K) M φ
  let WL : LieSubmodule K L M := { W with lie_mem := fun {x w} hw => hW x w hw }
  obtain ⟨W', hcompl⟩ := exists_isCompl_lieSubmodule K L WL
  have hc : IsCompl W W'.toSubmodule := LieSubmodule.isCompl_toSubmodule.2 hcompl
  -- the module of the enveloping algebra, for the multiplicity of the highest weight
  let _ : Module (UniversalEnvelopingAlgebra K L) M :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift K φ).toRingHom
  have : IsScalarTower K (UniversalEnvelopingAlgebra K L) M :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift K φ) c u) w⟩
  have hact : ∀ (x : L) (w : M), ι K x • w = ρ x w := fun x w =>
    LinearMap.congr_fun (lift_ι_apply K φ x) w
  have hgen' : ∀ w : M, ∃ u : UniversalEnvelopingAlgebra K L, u • v = w := fun w => by
    have h1 := hgen ((Submodule.span (UniversalEnvelopingAlgebra K L) {v}).restrictScalars K)
      (fun x w hw => hact x w ▸ Submodule.smul_mem _ (ι K x) hw) (Submodule.subset_span rfl)
    exact Submodule.mem_span_singleton.1
      (show w ∈ (Submodule.span (UniversalEnvelopingAlgebra K L) {v}).restrictScalars K by
        rw [h1]; trivial)
  have hh : ∀ h : H, ι K (h : L) • v = μ h • v := fun h => (hact _ v).trans (hwt h)
  have hone := finrank_weightSpace_highest
    (fun α hα x hx => (hact x v).trans (hpos α hα x hx)) hh hgen' hv
  obtain ⟨w, hw, w', hw', hsum⟩ := Submodule.mem_sup.1
    (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W'.toSubmodule)
  have hμw : w ∈ formalCharacter.weightSpace H M μ := formalCharacter.mem_weightSpace_iff.2
    fun h => by
      rw [hact]
      have e : ρ (h : L) w - μ h • w = -(ρ (h : L) w' - μ h • w') := by
        have e2 := hwt h
        rw [← hsum, map_add, smul_add, ← sub_eq_zero] at e2
        rw [eq_neg_iff_add_eq_zero, ← e2]
        abel
      have h0 := Submodule.disjoint_def.1 hc.disjoint _
        (sub_mem (hW _ _ hw) (W.smul_mem _ hw))
        (e ▸ neg_mem (sub_mem (W'.lie_mem hw') (W'.toSubmodule.smul_mem _ hw')))
      exact sub_eq_zero.1 h0
  have hline : formalCharacter.weightSpace H M μ = K ∙ v :=
    (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2
      (formalCharacter.mem_weightSpace_iff.2 hh)) ((finrank_span_singleton hv).trans hone.symm)).symm
  rw [hline] at hμw
  obtain ⟨c, hcw⟩ := Submodule.mem_span_singleton.1 hμw
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul] at hcw
    rw [← hcw, zero_add] at hsum
    refine Or.inl (eq_bot_iff.2 fun z hz => ?_)
    have htop := hgen W'.toSubmodule (fun x w hw => W'.lie_mem hw) (hsum ▸ hw')
    exact hc.disjoint.le_bot ⟨hz, htop ▸ Submodule.mem_top⟩
  · refine Or.inr (hgen W hW ?_)
    rw [← inv_smul_smul₀ hc0 v, hcw]
    exact W.smul_mem _ hw

end LieAlgebra.IsKilling

end
