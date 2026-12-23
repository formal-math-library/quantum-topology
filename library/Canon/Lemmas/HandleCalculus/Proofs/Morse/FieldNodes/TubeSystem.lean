/-
Changes of the coordinates of systems of tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Cylinder
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node

/-!
# Changes of the coordinates of tubes

A system of tubes composed with self-maps of the cylinder `ℝ × ℂ` which are immersions, commute
with the period and separate points not differing by a period is a system of tubes.

## Main results

* `HandleCalculus.Cerf.IsTubeSystem.comp`: tubes in changed coordinates.
* `HandleCalculus.Cerf.Node.withTube`: a node with other tubes in its level.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- A map of the cylinder smooth as a map of the vector space is smooth for the product
structure. -/
theorem contMDiff_cylinder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × ℂ → F}
    (hG : ContDiff ℝ ∞ G) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, F) ∞ G := by
  have h := hG.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes composed with immersions of the cylinder which commute with the period and separate
points not differing by a period are tubes. -/
theorem IsTubeSystem.comp {m : ℕ} {S : Set M} {T : Fin m → ℝ × ℂ → M} (hT : IsTubeSystem S T)
    {G : Fin m → ℝ × ℂ → ℝ × ℂ} (hG : ∀ i, ContDiff ℝ ∞ (G i))
    (hd : ∀ i p, Injective (fderiv ℝ (G i) p))
    (hper : ∀ i t w, (G i (t + 2 * Real.pi, w)).2 = (G i (t, w)).2 ∧
      ∃ k : ℤ, (G i (t + 2 * Real.pi, w)).1 = (G i (t, w)).1 + k * (2 * Real.pi))
    (hinj : ∀ i s t w w', (G i (s, w)).2 = (G i (t, w')).2 →
      (∃ k : ℤ, (G i (s, w)).1 - (G i (t, w')).1 = k * (2 * Real.pi)) →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    IsTubeSystem S fun i p => T i (G i p) where
  contMDiff i := (hT.contMDiff i).comp (contMDiff_prod_of_contDiff (hG i))
  periodic i t w := by
    obtain ⟨h2, k, h1⟩ := hper i t w
    calc T i (G i (t + 2 * Real.pi, w))
        = T i ((G i (t, w)).1 + k * (2 * Real.pi), (G i (t, w)).2) := by rw [← h1, ← h2]
      _ = T i (G i (t, w)) := apply_add_int (hT.periodic i) k _ _
  mfderiv_injective i p := by
    have h1 := (hT.contMDiff i).mdifferentiable (by simp) (G i p)
    have h2 := (contMDiff_prod_of_contDiff (hG i)).mdifferentiable (by simp) p
    rw [show (fun p => T i (G i p)) = T i ∘ G i from rfl, mfderiv_comp p h1 h2]
    refine (hT.mfderiv_injective i (G i p)).comp ?_
    rw [mfderiv_prod_eq_fderiv]
    exact hd i p
  injective i j s t w w' h := by
    obtain ⟨rfl, h2, h1⟩ := hT.injective i j _ _ _ _ h
    exact ⟨rfl, hinj i s t w w' h2 h1⟩
  mem i p := hT.mem i _

namespace Node

/-- The node with the same cut and other tubes. -/
def withTube (N : Node M) (T : Fin N.count → ℝ × ℂ → M) : Node M := ⟨N.cut, N.count, T⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- The node with other tubes in the level is regular. -/
theorem IsRegular.withTube {N : Node M} (h : N.IsRegular) {T : Fin N.count → ℝ × ℂ → M}
    (hT : IsTubeSystem N.level T) : (N.withTube T).IsRegular :=
  ⟨h.contMDiff_cut, h.mfderiv_ne_zero, hT⟩

end Node

end HandleCalculus.Cerf

end
