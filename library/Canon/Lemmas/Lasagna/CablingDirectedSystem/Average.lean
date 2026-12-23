/-
The average over a group of permutations of the parallels of a cable.
-/
import Canon.Lasagna.CablingDirectedSystem
import Canon.Lemmas.StatementNotions.StrandPermutation.Basic

/-!
# The average over permutations of parallels

If each permutation in a group `G` of permutations of the parallels of a cable acts by exactly one
map, and the order of the group is invertible, then the average of these maps is the projection onto
the classes that they fix.

## Main results

* `Lasagna.exists_average`: the average.
-/

open scoped Manifold DirectSum
open Metric StatementNotions

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {G : Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))}

/-- **The average over a group of permutations** of the parallels of a cable is a linear map. -/
theorem exists_average (hG : IsUnit (Nat.card G : R))
    (h : ∀ σ ∈ G, ∃! f, IsStrandPermutation.InTheory A T σ f) :
    ∃ a : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T k) d),
      (∀ {d d'} {x : A.space (cable T k) d} {y : A.space (cable T k) d'},
        IsCablingDirectedSystem.IsAverage A T G x y ↔
          DirectSum.of (fun d => A.space (cable T k) d) d' y =
            DirectSum.of (fun d => A.space (cable T k) d) d (a d x)) ∧
      (∀ σ ∈ G, ∀ f, IsStrandPermutation.InTheory A T σ f → f * a = a ∧ a * f = a) ∧
      (∀ d x, (∀ σ ∈ G, ∀ f, IsStrandPermutation.InTheory A T σ f → f d x = x) → a d x = x) ∧
      ∀ (d) (M : Type v) [AddCommGroup M] [Module R M] (g : A.space (cable T k) d →ₗ[R] M),
        (∀ σ ∈ G, ∀ f, IsStrandPermutation.InTheory A T σ f → ∀ x, g (f d x) = g x) →
          ∀ x, g (a d x) = g x := by
  classical
  choose f hf hu using fun σ : G => h σ.1 σ.2
  have hmul : ∀ σ τ : G, f (σ * τ) = f σ * f τ := fun σ τ => (hu _ _ ((hf σ).mul (hf τ))).symm
  obtain ⟨u, hu'⟩ := hG
  have card_smul : ∀ {M : Type _} [AddCommGroup M] [Module R M] (z : M), Nat.card G • z = u • z :=
    fun z => by rw [← Nat.cast_smul_eq_nsmul R, ← hu']; rfl
  let a : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T k) d) := fun d => (u⁻¹ : Rˣ) • ∑ σ, f σ d
  have ha : ∀ d x, a d x = (u⁻¹ : Rˣ) • ∑ σ, f σ d x := fun d x => by
    simp only [a, LinearMap.smul_apply, LinearMap.sum_apply]
  have hof : ∀ (d : ℤ × ℤ) (x : A.space (cable T k) d),
      u • DirectSum.of (fun d => A.space (cable T k) d) d (a d x) =
        ∑ᶠ σ, DirectSum.of (fun d => A.space (cable T k) d) d (f σ d x) := fun d x => by
    rw [finsum_eq_sum_of_fintype, ← map_sum, ← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R,
      Units.smul_def, ← map_smul, ha, ← Units.smul_def, smul_inv_smul]
  refine ⟨a, fun {d d' x y} => ⟨fun ⟨f', hf', e⟩ => ?_, fun e => ⟨f, hf, ?_⟩⟩,
    fun σ hσ g hg => ?_, fun d x hx => ?_, fun d M _ _ g hg x => ?_⟩
  · obtain rfl : f' = f := funext fun σ => hu σ _ (hf' σ)
    rw [card_smul, ← hof] at e
    exact smul_left_cancel u e
  · rw [card_smul, e, hof]
  · obtain rfl : g = f ⟨σ, hσ⟩ := hu ⟨σ, hσ⟩ _ hg
    refine ⟨funext fun d => LinearMap.ext fun x => ?_, funext fun d => LinearMap.ext fun x => ?_⟩
    · change f ⟨σ, hσ⟩ d (a d x) = a d x
      rw [ha, Units.smul_def, map_smul, map_sum]
      refine congrArg _ ((Finset.sum_congr rfl fun τ _ => ?_).trans
        (Equiv.sum_comp (Equiv.mulLeft (⟨σ, hσ⟩ : G)) fun τ => f τ d x))
      exact (congrFun (hmul ⟨σ, hσ⟩ τ) d ▸ rfl)
    · change a d (f ⟨σ, hσ⟩ d x) = a d x
      rw [ha, ha]
      refine congrArg _ ((Finset.sum_congr rfl fun τ _ => ?_).trans
        (Equiv.sum_comp (Equiv.mulRight (⟨σ, hσ⟩ : G)) fun τ => f τ d x))
      exact (congrFun (hmul τ ⟨σ, hσ⟩) d ▸ rfl)
  · rw [ha, Finset.sum_congr rfl fun σ _ => hx σ.1 σ.2 _ (hf σ), Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_smul, inv_smul_smul]
  · rw [ha, Units.smul_def, map_smul, map_sum,
      Finset.sum_congr rfl fun σ _ => hg σ.1 σ.2 _ (hf σ) x, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, card_smul, ← Units.smul_def, inv_smul_smul]

end Lasagna
