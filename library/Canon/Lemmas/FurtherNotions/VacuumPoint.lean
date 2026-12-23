/-
The vacua of a marked curve do not depend on the point and its coordinate.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SlVacua.Properties
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation

/-!
# The point of the vacua of a marked curve

The vacua of the curve that the half-plane covers are taken at the image of `i`, with the coordinate
`z - i`.  By propagation of vacua another point with any coordinate gives the same space: both are
the vacua of the two points together, with the highest vector at one of them.

## Main results

* `FurtherNotions.existsUnique_vacua_equiv`: **another point.**
* `FurtherNotions.nonempty_vacua_equiv`: any point and any coordinate.
-/

noncomputable section

open CFT CFT.Propagation FlatConnection LaszloLoops LieAlgebra QuantumRep.SUn
open scoped MatrixGroups TensorProduct Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions

section Forms

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Forms at one point are determined by their values at vectors. -/
private theorem eq_of_tprod {B : Submodule ℂ (Module.Dual ℂ (⨂[ℂ] _ : Unit, V))} {φ ψ : B}
    (h : ∀ u, φ.1 (PiTensorProduct.tprod ℂ fun _ => u) = ψ.1 (PiTensorProduct.tprod ℂ fun _ => u)) :
    φ = ψ :=
  Subtype.ext (PiTensorProduct.ext (MultilinearMap.ext fun v => h (v ())))

/-- Exchanging two points exchanges the vectors at them. -/
private theorem reindex_swap_tprod (u v : V) :
    PiTensorProduct.reindex ℂ (fun _ : Option Unit => V) (Equiv.swap none (some ())).symm
        (PiTensorProduct.tprod ℂ fun j => j.elim v fun _ => u) =
      PiTensorProduct.tprod ℂ fun j => j.elim u fun _ => v := by
  refine (PiTensorProduct.reindex_tprod _ _).trans
    (congrArg (PiTensorProduct.tprod ℂ) (funext fun j => ?_))
  cases j <;> simp

/-- Forms at two points which are determined by their values with a fixed vector at either point. -/
private theorem existsUnique_equiv {A : Submodule ℂ (Module.Dual ℂ (⨂[ℂ] _ : Option Unit, V))}
    {B B' : Submodule ℂ (Module.Dual ℂ (⨂[ℂ] _ : Unit, V))} {v₀ : V} (e₁ : A ≃ₗ[ℂ] B)
    (h₁ : ∀ ψ u, (e₁ ψ).1 (PiTensorProduct.tprod ℂ fun _ => u) =
      ψ.1 (PiTensorProduct.tprod ℂ fun j => j.elim v₀ fun _ => u)) (e₂ : A ≃ₗ[ℂ] B')
    (h₂ : ∀ ψ u, (e₂ ψ).1 (PiTensorProduct.tprod ℂ fun _ => u) =
      ψ.1 (PiTensorProduct.tprod ℂ fun j => j.elim u fun _ => v₀)) (i : W ≃ₗ[ℂ] B) {f : W → V → ℂ}
    (hi : ∀ φ u, (i φ).1 (PiTensorProduct.tprod ℂ fun _ => u) = f φ u) :
    ∃! e : W ≃ₗ[ℂ] B', ∀ ψ ∈ A, ∀ φ,
      (∀ u, f φ u = ψ (PiTensorProduct.tprod ℂ fun j => j.elim v₀ fun _ => u)) →
        ∀ u, (e φ).1 (PiTensorProduct.tprod ℂ fun _ => u) =
          ψ (PiTensorProduct.tprod ℂ fun j => j.elim u fun _ => v₀) := by
  refine ⟨i.trans (e₁.symm.trans e₂), fun ψ hψ φ hφ u => ?_, fun e he =>
    LinearEquiv.ext fun φ => eq_of_tprod fun u => ?_⟩
  · have h3 : e₁ ⟨ψ, hψ⟩ = i φ := eq_of_tprod fun u => by rw [h₁, hi, hφ]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← h3, e₁.symm_apply_apply, h₂]
  · rw [he _ (e₁.symm (i φ)).2 φ fun u => by rw [← h₁, e₁.apply_symm_apply, hi],
      LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₂]

end Forms

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {P : ℂ → X}
  (hP : IsUniformisation h P) (hc : h (SurfaceGroupExtension.centre g) = 1) {N : ℕ} (hN : 2 ≤ N)
  (K : ℕ)

/-- The first one of two marked points. -/
abbrev firstPoint (Q : InsertionData X (Option Unit)) : InsertionData X Unit :=
  (Q.reindex (Equiv.swap none (some ()))).forgetNone

/-- Forgetting the first one of two points. -/
private theorem exists_slVacua_equiv_second (Q : InsertionData X (Option Unit)) :
    ∃ e : (slVacua hN Q fun _ => vacuumWeight hN K) ≃ₗ[ℂ]
        slVacua hN Q.forgetNone fun _ => vacuumWeight hN K,
      ∀ ψ u, (e ψ).1 (PiTensorProduct.tprod ℂ fun _ => u) = ψ.1 (PiTensorProduct.tprod ℂ fun j =>
        j.elim (slHighestVector hN (vacuumWeight hN K)) fun _ => u) := by
  obtain ⟨e, he⟩ := FarTopology.ConformalBlocks.exists_slVacua_equiv_forgetNone hN Q
    (fun _ => vacuumWeight hN K) rfl
  refine ⟨e, fun ψ u => (he ψ _).trans (congrArg ψ.1 ((insertNone_tprod _ _).trans
    (congrArg (PiTensorProduct.tprod ℂ) (funext fun j => ?_))))⟩
  cases j <;> rfl

/-- Forgetting the second one of two points. -/
private theorem exists_slVacua_equiv_first (Q : InsertionData X (Option Unit)) :
    ∃ e : (slVacua hN Q fun _ => vacuumWeight hN K) ≃ₗ[ℂ]
        slVacua hN (firstPoint Q) fun _ => vacuumWeight hN K,
      ∀ ψ u, (e ψ).1 (PiTensorProduct.tprod ℂ fun _ => u) = ψ.1 (PiTensorProduct.tprod ℂ fun j =>
        j.elim u fun _ => slHighestVector hN (vacuumWeight hN K)) := by
  obtain ⟨e, he⟩ := exists_slVacua_equiv_second hN K (Q.reindex (Equiv.swap none (some ())))
  obtain ⟨E, hE⟩ := FarTopology.ConformalBlocks.exists_slVacua_equiv_reindex hN
    (Equiv.swap none (some ())) Q fun _ => vacuumWeight hN K
  refine ⟨E.symm.trans e, fun ψ u => ?_⟩
  obtain ⟨χ, rfl⟩ := E.surjective ψ
  rw [LinearEquiv.trans_apply, E.symm_apply_apply, he, hE]
  exact congrArg χ.1 (reindex_swap_tprod _ _).symm

include hP hc

/-- The vacua of a curve with the image of `i` as its marked point. -/
private theorem exists_vacua_equiv_slVacua (Q : InsertionData X Unit)
    (hpt : Q.point () = P Complex.I)
    (hco : ∀ᶠ s in 𝓝 (0 : ℂ), (Q.coord ()).symm s = P (Complex.I + s)) :
    ∃ e : vacua hN K h ≃ₗ[ℂ] slVacua hN Q fun _ => vacuumWeight hN K,
      ∀ φ u, (e φ).1 (PiTensorProduct.tprod ℂ fun _ => u) = vacuaForm hN K h φ u := by
  set E := (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Unit => vacuumModule hN K)
    default).dualMap
  have hE : (vacuaFibre hN K h).map E.toLinearMap = slVacua hN Q fun _ => vacuumWeight hN K := by
    ext ψ
    rw [Submodule.mem_map_equiv]
    refine (hP.mem_vacuaFibre_iff hc hpt hco hN K _).trans ?_
    exact iff_of_eq (congrArg (· ∈ slVacua hN Q fun _ => vacuumWeight hN K) (E.apply_symm_apply ψ))
  refine ⟨E.ofSubmodules _ _ hE, fun φ u => ?_⟩
  exact congrArg (vacuaForm hN K h φ) (PiTensorProduct.subsingletonEquiv_apply_tprod _ _)

/-- **The vacua at another point.**  Let `Q` mark the image of `i`, with the coordinate `z - i`, and
a further point with any coordinate.  The vacua of the curve are those at the further point: a
vacuum of both points gives one of each when the highest vector is put at the other. -/
theorem existsUnique_vacua_equiv (Q : InsertionData X (Option Unit))
    (hpt : Q.point (some ()) = P Complex.I)
    (hco : ∀ᶠ s in 𝓝 (0 : ℂ), (Q.coord (some ())).symm s = P (Complex.I + s)) :
    ∃! e : vacua hN K h ≃ₗ[ℂ] slVacua hN (firstPoint Q) fun _ => vacuumWeight hN K,
      ∀ ψ ∈ slVacua hN Q fun _ => vacuumWeight hN K, ∀ φ,
        (∀ u, vacuaForm hN K h φ u = ψ (PiTensorProduct.tprod ℂ fun j =>
          j.elim (slHighestVector hN (vacuumWeight hN K)) fun _ => u)) →
        ∀ u, (e φ).1 (PiTensorProduct.tprod ℂ fun _ => u) = ψ (PiTensorProduct.tprod ℂ fun j =>
          j.elim u fun _ => slHighestVector hN (vacuumWeight hN K)) := by
  obtain ⟨i, hi⟩ := exists_vacua_equiv_slVacua hP hc hN K Q.forgetNone hpt hco
  obtain ⟨e₁, h₁⟩ := exists_slVacua_equiv_second hN K Q
  obtain ⟨e₂, h₂⟩ := exists_slVacua_equiv_first hN K Q
  exact existsUnique_equiv e₁ h₁ e₂ h₂ i hi

/-- **Neither the point nor the coordinate matters** for the vacua of a curve. -/
theorem nonempty_vacua_equiv (Q : InsertionData X Unit) :
    Nonempty (vacua hN K h ≃ₗ[ℂ] slVacua hN Q fun _ => vacuumWeight hN K) := by
  obtain ⟨Q₀, hpt, hco⟩ := hP.exists_insertionData Unit
  by_cases hQ : Q.point () = P Complex.I
  · obtain ⟨e, -⟩ := exists_vacua_equiv_slVacua hP hc hN K Q₀ hpt (.of_forall hco)
    obtain ⟨e'⟩ := FarTopology.ConformalBlocks.nonempty_slVacua_equiv_of_point_eq hN Q Q₀
      (fun _ => hpt.trans hQ.symm) fun _ => vacuumWeight hN K
    exact ⟨e.trans e'⟩
  · let R : InsertionData X (Option Unit) :=
      ⟨(⟨fun j => j.elim (Q.point ()) fun _ => Q₀.point (), fun i j hij => by
          rcases i with _ | i <;> rcases j with _ | j
          exacts [rfl, (hQ (hij.trans hpt)).elim, (hQ (hij.symm.trans hpt)).elim, rfl]⟩,
        fun j => j.elim (Q.coord ()) fun _ => Q₀.coord ()), fun j => by
          rcases j with _ | j
          exacts [Q.2 (), Q₀.2 ()]⟩
    obtain ⟨e, -⟩ := existsUnique_vacua_equiv hP hc hN K R hpt (.of_forall hco)
    obtain ⟨e'⟩ := FarTopology.ConformalBlocks.nonempty_slVacua_equiv_of_point_eq hN Q
      (firstPoint R) (fun _ => rfl) fun _ => vacuumWeight hN K
    exact ⟨e.trans e'⟩

end FurtherNotions
