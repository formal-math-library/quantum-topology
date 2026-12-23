/-
Chains of transverse smooth curves and the official chains of curves.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Lemmas.Links2.Proofs.Surface.MeetsOnce
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Surface.CurveChain

/-!
# Chains of smooth curves

In `Canon.IsTransverseChain` each of the smooth closed curves `c 1, …, c n` meets the next one in
one point, transversally, and is disjoint from the others.  The official `Surface.IsCurveChain` is
about sets of points and asks for a topological crossing of neighbours; so it allows smooth curves
that are tangent where they cross.

## Main result

* `Published2.Links.CurveChain.isTransverseChain_iff`: for transverse neighbours both notions agree.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.CurveChain

/-- Smooth closed curves `c 1, …, c n` of a surface form a chain of transverse curves exactly when
neighbours are transverse and the sets of points of the curves form a chain in the official
sense. -/
theorem isTransverseChain_iff {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (c : ℕ → Canon.SimpleClosedCurve (𝓡 2) F) (n : ℕ) :
    Canon.IsTransverseChain c n ↔
      (∀ i, 1 ≤ i → i + 1 ≤ n → (c i).IsTransverse (c (i + 1))) ∧
        Surface.IsCurveChain fun i : Fin n => (c (i + 1)).range := by
  constructor
  · refine fun h => ⟨h.isTransverse, fun i => Links.Surface.isSimpleClosedCurve_range _,
      fun i j hij => ?_, fun i j hij => h.disjoint _ _ (by omega) (by omega) (by omega)⟩
    rw [hij]
    exact MeetsOnce.crossOnce_of_isTransverse (h.isTransverse _ (by omega) (by omega))
      (h.ncard_inter _ (by omega) (by omega))
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun i h1 hn => ?_, fun i j h1 hij hn => ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
      have := h.crossOnce ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
      rw [ncard_def, this.encard_inter, ENat.toNat_one]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      exact h.disjoint ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp only; omega)

end Published2.Links.CurveChain
