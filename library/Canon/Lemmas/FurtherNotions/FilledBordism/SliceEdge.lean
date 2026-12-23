import Canon.Lemmas.FurtherNotions.FilledBordism.MovingIntervals
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceProduct

/-!
# The edge from a bordism to the product of its slice with an interval

## Main results

* `FurtherNotions.IsHalfSlice.exists_edge`: a bordism with coloured boundary and the product of its
  slice with an interval are joined by an edge.
-/

open Bundle Module Set Function Topology HigherBord FusionFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {m r : ℕ} [NeZero m] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E] {k : Fin (m + 1) → ℕ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W]
  [IsManifold (𝓡∂ m) ∞ W] {φ : Q → OrthonormalFrameB (m + 1) E}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E (r + 1) (m + 1) (m + 1) k 0} {c : ℝ}
  {o : Manifold.Orientation (𝓡∂ m) W} {j : W → (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)}

/-- **A bordism with coloured boundary is joined to the product of its slice with an interval.** -/
theorem IsHalfSlice.exists_edge [CompactSpace W] (h : IsHalfSlice φ σ c o j)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) (hk : k (Fin.last m) = 0)
    (hc : c ∈ Ioo ((σ.I (Fin.last m)).a 0 (ExtSimplex.vertex 0))
      ((σ.I (Fin.last m)).b (Fin.last _) (ExtSimplex.vertex 0)))
    (hbtw : ∀ z ∈ σ.graphInf, 0 ≤ z.1.1.1 0 → ∀ i : Fin m,
      (σ.I i.castSucc).b 0 (ExtSimplex.vertex 0) < z.1.1.2.1 i.castSucc ∧
      z.1.1.2.1 i.castSucc < (σ.I i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ (g : W → X) (B : ∀ w, ((Fin (r + 1) → ℝ) × (Fin m → ℝ)) × ℝ →ₗ[ℝ] E (g w))
      (γ : StableBdryTuple (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) (m + 1) 1 k 1),
      IsStructuredPlace φ o σ.I (dropHeight (r + 1) m ∘ j) g B ∧
      (γ.spatial fun _ : Fin (0 + 1) => 0).1 =
        (σ.I, fun _ => σ.graphInf ∩ GraphInf.halfSpace _ E (m + 1) 0) ∧
      (γ.spatial fun _ : Fin (0 + 1) => 1).1 =
        (σ.I, fun _ => heightGraph σ.I (dropHeight (r + 1) m ∘ j) g B) ∧
      ∀ z ∈ γ.1.2 0, ∀ i : Fin m, (γ.1.1 i.castSucc).b 0 z.1.1.2.2 < z.1.1.2.1 i.castSucc ∧
        z.1.1.2.1 i.castSucc < (γ.1.1 i.castSucc).a (Fin.last _) z.1.1.2.2 := by
  obtain ⟨ξ, hξ⟩ := σ.toPBordSimplex.exists_vertical hk
  have hξc := ξ.continuous
  let τ := σ.zoomEdge Fin.le_last hk hc hξc hξ
  let γ : StableBdryTuple (EuclideanSpace ℝ (Fin (m + 1))) E (m + 1) (m + 1) 1 k 1 :=
    ⟨(fun i => (σ.I i).spatial fun _ => 0, fun _ => τ.graphInf ∩ GraphInf.halfSpace _ E (m + 1) 1),
      ⟨(fun i => (σ.I i).spatial fun _ => 0, fun _ => τ.graphInf), ⟨_, fun _ => ⟨τ, rfl, rfl⟩⟩,
        fun a b hab => absurd (Subsingleton.elim a b) hab⟩, rfl,
      fun _ => σ.isTransverse_zoomEdge Fin.le_last hk hc hξc hξ htr, fun _ => rfl⟩
  have hI (b : Fin 2) : (fun i => ((σ.I i).spatial fun _ : Fin 2 => 0).spatial
      fun _ : Fin (0 + 1) => b) = σ.I := funext fun i => spatial_spatial_zero (σ.I i) _
  have h₀ : Fin.last (k (Fin.last m)) = 0 := Fin.ext (by simp [hk])
  refine ⟨fun x => σ.base (h.point x), h.productMap ξ, γ,
    h.isStructuredPlace htr hc.1.le (h₀ ▸ hc.2.le) (fun x i => ?_) hξc hξ,
    Prod.ext (hI 0) (funext fun _ => Set.ext fun z => ?_),
    Prod.ext (hI 1) (funext fun _ => h.preimage_zoomEdge_eq hk hc hξc hξ), fun z hz i => ?_⟩
  · exact hbtw _ ⟨⟨((h.point x).1, 0), (h.point x).2, Submodule.zero_mem _⟩, rfl⟩
      ((h.mem x).2.2.trans_eq (firstCoord_apply (j x).1)) i
  · exact and_congr (σ.map_mem_graphInf_zoomEdge_zero Fin.le_last hk hc hξc hξ) Iff.rfl
  · obtain ⟨z', hz', h₁, h₂⟩ := σ.exists_of_mem_graphInf_zoomEdge Fin.le_last hk hc hξc hξ hz.1
    have h₃ := hbtw z' hz' (hz.2.trans_eq (congrFun h₁ 0).symm) i
    rw [h₂ _ (Fin.castSucc_lt_last i).ne] at h₃
    have h₄ : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) z.1.1.2.2 = ExtSimplex.vertex 0 :=
      Subsingleton.elim _ _
    rw [← h₄] at h₃
    exact h₃

end FurtherNotions
