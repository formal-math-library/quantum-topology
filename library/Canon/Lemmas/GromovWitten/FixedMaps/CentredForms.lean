/-
Differentials with values in the cotangent bundle and given residues at the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MarkAction
import Canon.Lemmas.GromovWitten.FixedMaps.NormalBundle
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Differentials whose residues at the discs vanish on a space

Let discs be joined to the domain `C` of a stable map `f` to the resolved conifold `X`.  The
sections of `f^*TX` whose values at the discs lie in a space `V` are those of a subsheaf `E`.  By
Serre duality `H¹(C, E)` is the dual of the space of the differentials with values in `f^*T^*X` that
may have simple poles at the discs, with residues that vanish on `V`.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.discResidue`: the residue at a disc.
* `GromovWitten.FixedMaps.StableMap.centredForms`: the differentials whose residues vanish on `V`.
-/

open Function Module Set GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g d h n : ℕ} (F : StableMap g (h + n) d)

/-- The **differentials with values in `F^*T^*X`** that may have simple poles at the discs. -/
abbrev DiscForms : Type :=
  ∀ i : Fin 3, markForms F.curve.node F.toFun (-lineDegree i) (discMarks F)

/-- The **residue at a disc** of a differential with values in `F^*T^*X`, in the coordinates of the
disc. -/
def discResidue (j : Fin h) : F.DiscForms →ₗ[ℂ] Fin 3 → ℂ where
  toFun θ i := markResidues _ _ _ _ (θ i.rev) ⟨F.curve.mark (j.castAdd n), mem_range_self j⟩
  map_add' θ η := by
    ext i
    simp
  map_smul' c θ := by
    ext i
    simp

/-- The residues at the discs, as a functional on the tangent vectors of `X` there. -/
def discResidues : F.DiscForms →ₗ[ℂ] Dual ℂ (Fin h → Fin 3 → ℂ) :=
  ∑ j : Fin h, (LinearMap.proj j).dualMap ∘ₗ (dotProductEquiv ℂ (Fin 3)).toLinearMap ∘ₗ
    F.discResidue j

theorem discResidues_apply (θ : F.DiscForms) (x : Fin h → Fin 3 → ℂ) :
    F.discResidues θ x = ∑ j : Fin h, F.discResidue j θ ⬝ᵥ x j := by
  simp [discResidues, LinearMap.sum_apply]

theorem discResidues_single (θ : F.DiscForms) (j : Fin h) (w : Fin 3 → ℂ) :
    F.discResidues θ (Pi.single j w) = F.discResidue j θ ⬝ᵥ w := by
  rw [discResidues_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hk => by
    rw [Pi.single_eq_of_ne hk, dotProduct_zero], Pi.single_eq_same]

/-- The differentials with values in `F^*T^*X` **whose residues at the discs vanish on `V`**. -/
def centredForms (V : Submodule ℂ (Fin 3 → ℂ)) : Submodule ℂ F.DiscForms :=
  (Submodule.pi univ fun _ : Fin h => V).dualAnnihilator.comap F.discResidues

variable {F}

theorem mem_centredForms {V : Submodule ℂ (Fin 3 → ℂ)} {θ : F.DiscForms} :
    θ ∈ F.centredForms V ↔ ∀ j : Fin h, ∀ w ∈ V, F.discResidue j θ ⬝ᵥ w = 0 := by
  rw [centredForms, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine ⟨fun h0 j w hw => (F.discResidues_single θ j w).symm.trans (h0 _ fun k _ => ?_),
    fun h0 x hx => (F.discResidues_apply θ x).trans
      (Finset.sum_eq_zero fun j _ => h0 j _ (hx j trivial))⟩
  obtain rfl | hk := eq_or_ne k j
  · rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk]
    exact V.zero_mem

end GromovWitten.FixedMaps.StableMap
