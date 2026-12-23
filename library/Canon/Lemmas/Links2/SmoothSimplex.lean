/-
Smooth singular simplices of a vector space extend to smooth maps of the whole ambient space.
-/
import Canon.Published2.SmoothSimplex
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth singular simplices of a vector space
-/

open scoped Manifold ContDiff Topology

namespace Published2.SmoothSimplex

/-- A map of the standard simplex to a normed space is a smooth singular simplex exactly when it is
the restriction of a smooth map of the whole space around the simplex. -/
theorem isSmoothOnSimplex_iff_exists_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {σ : stdSimplex ℝ (Fin (k + 1)) → V} :
    Manifold.IsSmoothOnSimplex 𝓘(ℝ, V) V k σ ↔
      ∃ g : (Fin (k + 1) → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ x : stdSimplex ℝ (Fin (k + 1)), g x = σ x := by
  constructor
  · rintro ⟨U, g, hU, hs, hg, h⟩
    obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Fin (k + 1) → ℝ) (n := ⊤)
      (t := fun y => {w : V | ∀ hy : y ∈ stdSimplex ℝ (Fin (k + 1)), w = σ ⟨y, hy⟩})
      (fun y u hu v hv a b _ _ hab hy => by rw [hu hy, hv hy, ← add_smul, hab, one_smul])
      fun y => by
        by_cases hy : y ∈ stdSimplex ℝ (Fin (k + 1))
        · exact ⟨U, hU.mem_nhds (hs hy), g, hg, fun z _ hz => h ⟨z, hz⟩⟩
        · exact ⟨(stdSimplex ℝ (Fin (k + 1)))ᶜ,
            (isClosed_stdSimplex ℝ (Fin (k + 1))).isOpen_compl.mem_nhds hy, fun _ => 0,
            contMDiffOn_const, fun z hz hz' => absurd hz' hz⟩
    exact ⟨f, f.contMDiff.contDiff, fun x => hf x x.2⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨Set.univ, g, isOpen_univ, Set.subset_univ _, hg.contMDiff.contMDiffOn, h⟩

end Published2.SmoothSimplex
