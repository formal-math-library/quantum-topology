/-
The complex of a cube of links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Necks
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.WallSweeps

/-!
# The complex of a cube

The changes of a cube of links, which take place at free times, make one complex out of the chains
of all links.  Its lines are exact.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_complex`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology
open FurtherProofs.InstantonKnot (Slab)
open SingularInstanton (inducedHom)

noncomputable section

namespace FurtherProofs.SingularCube

open SkeinTriangle Orbifold OrbifoldSpace Bordism

variable {N : ℕ} {X : SaddleCube N}

/-- **The complex of a cube**, whose lines are exact. -/
theorem SaddleCube.Realization.exists_complex (R : X.Realization 5)
    {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
    {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}
    (hR : IsAngular h U f R.saddles) (h₀ : Nonempty (R.vertex 0).Generator) :
    ∃ (s : _) (hs : X.AreSteps s), ∃ f : ∀ v w, (R.vertex v).Chain →+ (R.vertex w).Chain,
      (∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • (R.vertex v).boundary) ∧
      (∀ v w, ¬w ≤ v → f v w = 0) ∧
      (∀ k : Fin N, IsComplexOn f (corner N k ∪ corner N (k + 1))) ∧
      (∀ k : Fin N, ∀ v ∈ corner N k, IsExactOn f (line k v)) ∧
      ∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 →
        (R.withSteps hs).IsEdge (embed (raise N (update u i 1))) (embed (raise N u))
          (inducedHom _ _ (f (raise N (update u i 1)) (raise N u))) := by
  let c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) :=
    ⟨.refl ℝ _, .refl _, fun _ => rfl⟩
  let i := borel (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5)))
  have j : BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube 5))) := ⟨rfl⟩
  obtain ⟨ε, m, Ψ, ρ, hε, hm, hΨ, hρ, hd, H⟩ := R.exists_isSweep_of_areWalls hR c₀
  obtain ⟨c, hc, hc'⟩ : ∃ c, 14 * ((N : ℝ) + 1) ≤ c ∧ 19 ≤ c :=
    ⟨max (14 * ((N : ℝ) + 1)) 19, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨s, hs, T, F, V, K, G, C, f, hK⟩ :=
    R.exists_necks c₀ hm hΨ hρ hd (fun k => isOpen_innerPlace (hε k).ne')
      (fun k => isPreconnected_innerPlace (hε k)) (fun _ => setOf_snd_eq_zero_subset_innerPlace)
      (fun _ => image_closedBall_subset_innerPlace) (r := c + 10) (by linarith)
  let L : Slab (c + 10) := ⟨c + 7, c + 8, by linarith, by linarith, by linarith⟩
  obtain ⟨H', J, Y, W, hW, hW', hWW⟩ := H (L := L) hK (by linarith) (by show 21 ≤ c + 7; linarith)
    (by show c + 8 + 21 ≤ 2 * (c + 10); linarith) hc'
  exact ⟨s, hs, @exists_complex_of_isSweep N X c₀ (c + 10) c (R.withSteps hs) i j h₀ T F V
    hK.isPositive hK.map_mul hK.isCovered K hK.eq_refl hK.place_eq hK.map_eq H' J Y W L hc le_rfl
    (by show c + 8 + 2 ≤ c + 10; linarith) hW hW' hWW⟩

end FurtherProofs.SingularCube
