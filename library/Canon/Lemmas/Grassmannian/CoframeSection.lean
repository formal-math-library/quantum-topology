/-
Continuous dependence of points of a complex Grassmannian on their coframes.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous coframes

## Main results

* `Module.Grassmannian.t2Space_pairs`: sets of pairs of subspaces are Hausdorff spaces.
* `Module.Grassmannian.continuous_of_isCoframe_rowForms`: a point depends continuously on the rows
  of a coframe.
* `Module.Grassmannian.exists_section_rowForms`: near every point the rows can be chosen
  continuously.
-/

open Set Topology

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

section Basis

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n a b c : ℕ}

/-- A set of pairs of subspaces is a Hausdorff space. -/
theorem t2Space_pairs [Module.Finite ℂ V] (S : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)) :
    T2Space S := by
  have key : ∀ c, T2Space (Grassmannian ℂ V c) := fun c => by
    obtain ⟨e, -⟩ := exists_homeomorph_projectors (Module.finBasis ℂ V) c
    exact e.symm.t2Space
  have := key a
  have := key b
  infer_instance

variable {B : Basis (Fin n) ℂ V}

/-- The point with given independent rows in a basis depends continuously on them. -/
theorem continuous_of_isCoframe_rowForms {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin c) (Fin n) ℂ} (hA : Continuous A) {π : X → Grassmannian ℂ V c}
    (h : ∀ x, (π x).IsCoframe (rowForms B (A x))) : Continuous π := by
  let _ : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (Dual ℂ V) := ⟨rfl⟩
  have := IsModuleTopology.toContinuousAdd ℂ (Dual ℂ V)
  refine continuous_induced_rng.2 ?_
  let L : (Fin n → ℂ) →ₗ[ℂ] Dual ℂ V := (B.constr ℂ).toLinearMap
  have hc : Continuous fun x => (⟨rowForms B (A x), (h x).linearIndependent⟩ :
      {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ}) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (IsModuleTopology.continuous_of_linearMap L).comp ((continuous_apply i).comp hA)
  let _ : TopologicalSpace (Submodule ℂ V) :=
    .coinduced (fun φ : {φ : Fin c → Dual ℂ V // LinearIndependent ℂ φ} =>
      ⨅ i, LinearMap.ker (φ.1 i)) inferInstance
  exact (continuous_coinduced_rng.comp hc).congr h

variable (B) in
/-- Near every point of a Grassmannian the coframes can be chosen continuously. -/
theorem exists_section_rowForms (W₀ : Grassmannian ℂ V c) :
    ∃ (N : Set (Grassmannian ℂ V c)) (σ : Grassmannian ℂ V c → Matrix (Fin c) (Fin n) ℂ),
      IsOpen N ∧ W₀ ∈ N ∧ Continuous σ ∧ ∀ W ∈ N, W.IsCoframe (rowForms B (σ W)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_projectors B c
  obtain ⟨I, -, hI⟩ := (he W₀).exists_rows
  have hc : Continuous fun W => (e W).1 := continuous_subtype_val.comp e.continuous
  refine ⟨{W | ((e W).1.submatrix I I).det ≠ 0}, fun W => (e W).1.submatrix I id,
    isOpen_ne_fun (hc.matrix_submatrix I I).matrix_det continuous_const, hI,
    hc.matrix_submatrix I id, fun W hW => ?_⟩
  exact (he W).isCoframe_rows hW

end Basis

/-- The point with given independent rows depends continuously on them. -/
theorem continuous_of_isCoframe {X : Type*} [TopologicalSpace X] {n c : ℕ}
    {A : X → Matrix (Fin c) (Fin n) ℂ} (hA : Continuous A)
    {π : X → Grassmannian ℂ (Fin n → ℂ) c}
    (h : ∀ x, (π x).IsCoframe (rowForms (Pi.basisFun ℂ (Fin n)) (A x))) :
    Continuous π :=
  continuous_of_isCoframe_rowForms hA h

/-- Near every point of a Grassmannian of `ℂ^n` the coframes can be chosen continuously. -/
theorem exists_section_coframe {n c : ℕ} (W₀ : Grassmannian ℂ (Fin n → ℂ) c) :
    ∃ (N : Set (Grassmannian ℂ (Fin n → ℂ) c))
      (σ : Grassmannian ℂ (Fin n → ℂ) c → Matrix (Fin c) (Fin n) ℂ),
      IsOpen N ∧ W₀ ∈ N ∧ Continuous σ ∧
        ∀ W ∈ N, W.IsCoframe (rowForms (Pi.basisFun ℂ (Fin n)) (σ W)) :=
  exists_section_rowForms _ W₀

end Module.Grassmannian
