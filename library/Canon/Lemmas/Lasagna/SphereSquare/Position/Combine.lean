/-
Isotopies with disjoint supports run together.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Isotopy

/-!
# Isotopies with disjoint supports

Finitely many isotopies, each moving only points of one of pairwise disjoint sets, make one
isotopy which is each of them on its set.

## Main results

* `Lasagna.exists_isFixingIsotopy_combine`: the combined isotopy.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A bijection fixing every point outside a set keeps the set. -/
theorem mapsTo_of_forall_notMem_eq {α : Type*} {f : α → α} (hf : Injective f) {O : Set α}
    (hoff : ∀ y ∉ O, f y = y) : MapsTo f O O := fun y hy => by
  by_contra h
  exact h ((hf (hoff _ h)).symm ▸ hy)

/-- **The combined isotopy.** -/
theorem exists_isFixingIsotopy_combine {κ : Type*} [Finite κ] (O : κ → Set W)
    (hd : Pairwise fun i j => Disjoint (O i) (O j)) (θ : κ → ℝ → W ≃ₘ^∞⟮I, I⟯ W)
    (hθ : ∀ i, IsFixingIsotopy (θ i)) (hoff : ∀ i t, ∀ y ∉ O i, θ i t y = y) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W, IsFixingIsotopy ψ ∧
      (∀ t y, (∀ i, y ∉ O i) → ψ t y = y) ∧ ∀ i t, ∀ y ∈ O i, ψ t y = θ i t y := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, ∃ ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W, IsFixingIsotopy ψ ∧
      (∀ t y, (∀ i ∈ s, y ∉ O i) → ψ t y = y) ∧ ∀ i ∈ s, ∀ t, ∀ y ∈ O i, ψ t y = θ i t y by
    obtain ⟨ψ, h1, h2, h3⟩ := this Finset.univ
    exact ⟨ψ, h1, fun t y hy => h2 t y fun i _ => hy i, fun i => h3 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => Diffeomorph.refl I W ∞, IsFixingIsotopy.refl, fun _ _ _ => rfl,
      fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨ψ, h1, h2, h3⟩ := ih
    refine ⟨fun t => (ψ t).trans (θ a t), h1.trans (hθ a), fun t y hy => ?_, fun i hi t y hy => ?_⟩
    · simp only [Diffeomorph.coe_trans, comp_apply]
      rw [h2 t y fun i hi => hy i (Finset.mem_insert_of_mem hi),
        hoff a t y (hy a (Finset.mem_insert_self a s))]
    · simp only [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hi with rfl | his
      · rw [h2 t y fun j hj hyj => disjoint_left.1 (hd fun e => ha (by rwa [e])) hy hyj]
      · have hm : θ i t y ∈ O i :=
          mapsTo_of_forall_notMem_eq (θ i t).injective (hoff i t) hy
        rw [h3 i his t y hy, hoff a t _ fun h => disjoint_left.1
          (hd fun e => ha (by rwa [← e])) hm h]

end Lasagna
