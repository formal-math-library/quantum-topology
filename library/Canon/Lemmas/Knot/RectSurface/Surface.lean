/-
The tiled diagram of levelled, sign framed spine data.
-/
import Canon.Lemmas.Knot.RectSurface.Surface.Diagram
import Canon.Lemmas.Knot.RectSurface.Surface.Switches
import Canon.Lemmas.Knot.RectSurface.Surface.Tiles

/-!
# The tiled diagram of levelled, sign framed data

The small level curves of levelled, sign framed rectilinear data are presented by a diagram of
grid number `n` with a tiled surface of `n + 2 g - 1` tiles (`Knot.SpineModel.exists_tiling`).
-/

open Set
open scoped Manifold

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail}

/-- **The tiled diagram.** -/
theorem exists_tiling (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (hf : IsSignFramed g d r) :
    ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      (G : Grid.Diagram n) (start : Fin 1 → Fin n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (ι : Type) (_ : Fintype ι) (T : ι → Grid.RectB n) (σ : ι → ℤˣ),
      (∀ θ, K 0 θ = realise g a δ d (level g a u θ)) ∧ G.IsGridLink L start ∧ L.IsotopicB K ∧
        G.IsTiling T σ ∧ Fintype.card ι + 1 = n + 2 * g := by
  obtain ⟨η, hη⟩ := h.exists_isGap
  obtain ⟨d', h', hf', u₀, hu₀, hu⟩ := exists_switched hr hδ h hl hf hη
  refine ⟨u₀, hu₀, fun u hu' => ?_⟩
  obtain ⟨K, L₁, hK, hiso, hS⟩ := hu u hu'
  obtain ⟨n, G, α, β, start, L, -, hα, hβ, hX, hO, hG, hL⟩ :=
    hS.exists_diagram hr hδ.1.le h' hη
  obtain ⟨ι, hι, T, σ, hT, hcard⟩ := exists_isTiling_of_marks hr hδ.1.le h' hf' hη hα hβ hX hO
  exact ⟨K, n, G, start, L, ι, hι, T, σ, hK, hG, hL.trans hiso.symm, hT, hcard⟩

end Knot.SpineModel

end
