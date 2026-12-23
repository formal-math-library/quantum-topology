/-
The homology modulo two of two generators joined by an odd count.
-/
import Canon.Sutured.Floer

/-!
# An odd count cancels a pair of generators

When a diagram has two generators `x` and `y`, the count modulo two from `x` to `y` is one and the
other three counts are zero, the homology modulo two vanishes; so it is not always the space on
all generators.

## Main results

* `FarFloer.Sutured.subsingleton_homologyModTwo_of_pair`.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))

/-- Two generators with count one from the first to the second and no other count cancel. -/
theorem subsingleton_homologyModTwo_of_pair (J : T.Path) {x y : D.Generator} (hxy : x ≠ y)
    (hall : ∀ z : D.Generator, z = x ∨ z = y)
    (hc : ∀ u v : D.Generator, diskCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J.1 (u : D.SymProduct) v (D.IsCounted u v) = 1 ↔ u = x ∧ v = y) :
    Subsingleton (D.homologyModTwo T J) := by
  classical
  set c : D.Generator → D.Generator → ZMod 2 := fun u v => diskCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) J.1 (u : D.SymProduct) v (D.IsCounted u v)
  have hc0 : ∀ u v, ¬(u = x ∧ v = y) → c u v = 0 := fun u v h =>
    (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ fun h1 => h ((hc u v).1 h1)
  have hrow : ∀ u : D.Generator, (∑ᶠ v : D.Generator, Finsupp.single v (c u v)) =
      if u = x then Finsupp.single y 1 else 0 := fun u => by
    rw [finsum_eq_single _ y fun v hv => by simp [hc0 u v fun h => hv h.2]]
    split_ifs with h
    · rw [show c u y = 1 from (hc u y).2 ⟨h, rfl⟩]
    · rw [hc0 u y fun h' => h h'.1, Finsupp.single_zero]
  have hd : ∀ v : D.Generator →₀ ZMod 2, Finsupp.linearCombination (ZMod 2)
      (fun u : D.Generator => ∑ᶠ w : D.Generator, Finsupp.single w (c u w)) v =
        Finsupp.single y (v x) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, hv, hw, Finsupp.add_apply, Finsupp.single_add]
    | single z a =>
      rw [Finsupp.linearCombination_single, hrow]
      by_cases hz : z = x <;> simp [hz]
  refine ⟨fun p q => ?_⟩
  obtain ⟨⟨p, hp⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ p
  obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, hd, Finsupp.single_eq_zero] at hp hq
  refine (Submodule.Quotient.eq _).2 ⟨Finsupp.single x (p y - q y), ?_⟩
  refine (hd _).trans (Finsupp.ext fun z => ?_)
  rcases hall z with rfl | rfl
  · simp [hp, hq, hxy]
  · simp

end FarFloer.Sutured
