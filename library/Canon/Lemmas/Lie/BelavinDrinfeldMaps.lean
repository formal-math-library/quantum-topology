import Canon.Algebra.Lie.BelavinDrinfeld.Triple
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The additive extension of a Belavin-Drinfeld triple

The extension to integer combinations is additive, preserves the form and, on independent
vectors, is single valued.  The triple `α₁ ↦ α₂` of the root system `A₂` is an example.

## Main results

* `LieAlgebra.BelavinDrinfeldTriple.maps_add`: additivity.
* `LieAlgebra.BelavinDrinfeldTriple.maps_unique_of_linearIndependent`: single valuedness.
* `LieAlgebra.BelavinDrinfeldTriple.form_eq_of_maps`: the form is preserved on the whole span.
* `LieAlgebra.BelavinDrinfeldTriple.exists_triple_A2`: the triple of `sl₃`.
-/

namespace LieAlgebra.BelavinDrinfeldTriple

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {α : ι → V} (T : BelavinDrinfeldTriple B α)

/-- The extension carries zero to zero. -/
theorem maps_zero : T.Maps 0 0 := ⟨0, by simp, by simp⟩

/-- The extension is additive. -/
theorem maps_add {x y x' y' : V} (h : T.Maps x y) (h' : T.Maps x' y') :
    T.Maps (x + x') (y + y') := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨d, rfl, rfl⟩ := h'
  exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib],
    by simp [add_smul, Finset.sum_add_distrib]⟩

/-- The extension commutes with negation. -/
theorem maps_neg {x y : V} (h : T.Maps x y) : T.Maps (-x) (-y) := by
  obtain ⟨c, rfl, rfl⟩ := h
  exact ⟨-c, by simp, by simp⟩

/-- The extension extends the bijection. -/
theorem maps_map (γ : T.source) : T.Maps (α γ) (α (T.map γ)) := by
  classical
  exact ⟨Pi.single γ 1, by simp [Pi.single_apply], by simp [Pi.single_apply]⟩

/-- On independent vectors the extension is single valued. -/
theorem maps_unique_of_linearIndependent
    (hα : LinearIndependent ℤ fun γ : T.source => α γ) {x y y' : V}
    (h : T.Maps x y) (h' : T.Maps x y') : y = y' := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  have hcd : c = d := funext fun γ => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 hα (c - d)
      (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hd, sub_self]) γ)
  rw [hcd]

/-- The extension preserves the form on the whole span. -/
theorem form_eq_of_maps {x y x' y' : V} (h : T.Maps x y) (h' : T.Maps x' y') :
    B y y' = B x x' := by
  obtain ⟨c, rfl, rfl⟩ := h
  obtain ⟨d, rfl, rfl⟩ := h'
  simp [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, T.form_map]

/-- The simple roots `α₁`, `α₂` of `A₂`, with the Cartan matrix as form, carry the triple
`α₁ ↦ α₂`; its extension sends `m α₁` to `m α₂` and has no value at the positive root
`α₁ + α₂`. -/
theorem exists_triple_A2 :
    ∃ (Φ : LinearMap.BilinForm ℚ (Fin 2 → ℚ)) (T : BelavinDrinfeldTriple Φ
        (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℚ))),
      (∀ i j, Φ (Pi.single i 1) (Pi.single j 1) = if i = j then 2 else -1) ∧
        T.source = {0} ∧
        (∀ m : ℤ, T.Maps (m • Pi.single 0 1) (m • Pi.single 1 1)) ∧
        ∀ y, ¬ T.Maps (Pi.single 0 1 + Pi.single 1 1) y := by
  let Φ : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
    Matrix.toBilin' !![2, -1; -1, 2]
  have hΦ : ∀ i j, Φ (Pi.single i 1) (Pi.single j 1) = if i = j then (2 : ℚ) else -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Φ, Matrix.toBilin'_single]
  let e : ({0} : Finset (Fin 2)) ≃ ({1} : Finset (Fin 2)) := Equiv.ofUnique _ _
  have he : ∀ γ, (e γ : Fin 2) = 1 := fun γ => Finset.mem_singleton.1 (e γ).2
  let T : BelavinDrinfeldTriple Φ (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℚ)) :=
    { source := {0}
      target := {1}
      map := e
      form_map := fun γ δ => by
        simp only [he, Finset.mem_singleton.1 γ.2, Finset.mem_singleton.1 δ.2, hΦ, if_true]
      nilpotent := fun γ => ⟨0, fun _ => γ, rfl, fun j => j.elim0, by simp [he]⟩ }
  refine ⟨Φ, T, hΦ, rfl, fun m => ⟨fun _ => m, ?_, ?_⟩, ?_⟩
  · show _ = ∑ γ : ({0} : Finset (Fin 2)), _
    simp
  · show _ = ∑ γ : ({0} : Finset (Fin 2)), m • (Pi.single (e γ : Fin 2) 1 : Fin 2 → ℚ)
    simp [he]
  · rintro y ⟨c, hc, -⟩
    have h1 := congrFun hc 1
    change _ = (∑ γ : ({0} : Finset (Fin 2)), c γ • (Pi.single (γ : Fin 2) 1 : Fin 2 → ℚ)) 1 at h1
    simp at h1

end LieAlgebra.BelavinDrinfeldTriple
