/-
Tubes from families of solid tori.
-/
import Canon.Knot.Tube

/-!
# Tubes from families of solid tori

* `Knot.Tube.exists_of_family`: immersed solid tori with disjoint injective images are a tube of the
  link of their cores.
-/

open scoped Manifold ContDiff
open Function

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {m n : ℕ}

/-- A family of immersed solid tori with disjoint injective images is a tube of the link of its
cores. -/
theorem exists_of_family (G : Fin n → ℝ × ℂ → M)
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (G i))
    (hp : ∀ i t w, G i (t + 2 * Real.pi, w) = G i (t, w))
    (hd : ∀ i p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G i) p))
    (hi : ∀ i j s t w w', G i (s, w) = G j (t, w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ (L : Link (𝓡 3) M n) (T : Tube L), ∀ i, T i = G i := by
  let L : Link (𝓡 3) M n :=
    { toFun := fun i t => G i (t, 0)
      contMDiff' := fun i => contMDiff_comp_curve (hG i) contDiff_id contDiff_const
      periodic' := fun i t => hp i t 0
      mfderiv_ne_zero' := fun i t => mfderiv_comp_ne_zero (hG i) (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hd i _)
      injective' := fun i j s t h => ⟨(hi i j s t 0 0 h).1, (hi i j s t 0 0 h).2.2⟩ }
  exact ⟨L, ⟨G, hG, hp, hd, hi, fun _ _ => rfl⟩, fun _ => rfl⟩

end Knot.Tube
