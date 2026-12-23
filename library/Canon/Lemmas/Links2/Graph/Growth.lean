import Canon.Lemmas.Links2.Graph.TransitionMatrix
import Canon.Lemmas.Links2.PerronFrobenius.SpectralRadius
import Canon.Published2.GraphMap.Growth

/-!
# Growth and metrics

The growth rate of a self-map of a finite graph is the infimum of the factors by which it stretches
the edges at most, in some metric on the graph. A metric that the map stretches evenly gives the
growth rate. -/

namespace Published2

open Matrix

variable {V L : Type*} {Γ : LinkGraph V L}

/-- A metric on a graph is a positive function on its edges. -/
theorem Graph.isMetric_iff {ℓ : L → ℝ} :
    IsMetric Γ ℓ ↔ ∃ w : Edge Γ → ℝ, (∀ b, 0 < w b) ∧ ℓ = w ∘ edge Γ := by
  refine ⟨fun h => ⟨Quot.lift ℓ fun e e' he => ?_, ?_, rfl⟩, ?_⟩
  · rw [he, (h e).2]
  · intro b
    obtain ⟨e, rfl⟩ := edge_surjective Γ b
    exact (h e).1
  · rintro ⟨w, hw, rfl⟩ e
    exact ⟨hw _, congrArg w (edge_reverse Γ e)⟩

namespace GraphMap

variable [Fintype (Graph.Edge Γ)] (f : GraphMap Γ Γ)

/-- The length of the image of an edge, by the transition matrix. -/
theorem sum_map_onEdge (w : Graph.Edge Γ → ℝ) (e : L) :
    ((f.onEdge e).map (w ∘ Graph.edge Γ)).sum =
      ((f.transitionMatrix.map ((↑) : ℕ → ℝ))ᵀ *ᵥ w) (Graph.edge Γ e) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    transitionMatrix_edge]
  induction f.onEdge e with
  | nil => simp
  | cons k p ih =>
    simp [List.countP_cons, add_mul, Finset.sum_add_distrib, ← ih, add_comm]

/-- The factors by which edges are stretched at most, in some metric, are the subinvariant numbers
of the transposed transition matrix. -/
theorem subInvariant_iff {c : ℝ} :
    (f.transitionMatrix.map ((↑) : ℕ → ℝ))ᵀ.SubInvariant c ↔
      ∃ ℓ, Graph.IsMetric Γ ℓ ∧ ∀ e, ((f.onEdge e).map ℓ).sum ≤ c * ℓ e := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w ∘ Graph.edge Γ, Graph.isMetric_iff.mpr ⟨w, hw, rfl⟩, fun e =>
      (sum_map_onEdge f w e).trans_le (h _)⟩
  · rintro ⟨ℓ, hℓ, h⟩
    obtain ⟨w, hw, rfl⟩ := Graph.isMetric_iff.mp hℓ
    refine ⟨w, hw, fun b => ?_⟩
    obtain ⟨e, rfl⟩ := Graph.edge_surjective Γ b
    exact (sum_map_onEdge f w e).symm.trans_le (h e)

variable [DecidableEq (Graph.Edge Γ)]

/-- The growth rate by the transposed real transition matrix. -/
private theorem growth_eq : f.growth =
    (spectralRadius ℂ ((f.transitionMatrix.map ((↑) : ℕ → ℝ))ᵀ.map ((↑) : ℝ → ℂ))).toReal := by
  rw [← PerronFrobenius.spectralRadius_transpose, growth]
  congr 2

omit [Fintype (Graph.Edge Γ)] [DecidableEq (Graph.Edge Γ)] in
private theorem nonneg (a b : Graph.Edge Γ) :
    0 ≤ (f.transitionMatrix.map ((↑) : ℕ → ℝ))ᵀ a b :=
  Nat.cast_nonneg _

/-- A map that stretches every edge at most by the factor `c` has growth rate at most `c`. -/
theorem growth_le {c : ℝ} (hc : 0 ≤ c) {ℓ : L → ℝ} (hℓ : Graph.IsMetric Γ ℓ)
    (h : ∀ e, ((f.onEdge e).map ℓ).sum ≤ c * ℓ e) : f.growth ≤ c := by
  rw [growth_eq]
  exact ENNReal.toReal_le_of_le_ofReal hc
    (PerronFrobenius.spectralRadius_le_of_subInvariant (nonneg f)
      ((subInvariant_iff f).mpr ⟨ℓ, hℓ, h⟩))

/-- Above the growth rate there is a metric in which every edge is stretched at most by the given
factor. -/
theorem exists_isMetric {c : ℝ} (h : f.growth < c) :
    ∃ ℓ, Graph.IsMetric Γ ℓ ∧ ∀ e, ((f.onEdge e).map ℓ).sum ≤ c * ℓ e := by
  rw [← subInvariant_iff]
  rw [growth_eq] at h
  exact PerronFrobenius.subInvariant_of_spectralRadius_lt (nonneg f)
    ((ENNReal.lt_ofReal_iff_toReal_lt (PerronFrobenius.spectralRadius_ne_top (nonneg f))).mpr h)

/-- The growth rate is the infimum of the factors by which the edges are stretched at most, in some
metric. -/
theorem growth_eq_sInf : f.growth = sInf {c | 0 ≤ c ∧
    ∃ ℓ, Graph.IsMetric Γ ℓ ∧ ∀ e, ((f.onEdge e).map ℓ).sum ≤ c * ℓ e} := by
  have hb : BddBelow {c | 0 ≤ c ∧
      ∃ ℓ, Graph.IsMetric Γ ℓ ∧ ∀ e, ((f.onEdge e).map ℓ).sum ≤ c * ℓ e} := ⟨0, fun c hc => hc.1⟩
  refine le_antisymm (le_csInf ⟨f.growth + 1, ?_, exists_isMetric f (lt_add_one _)⟩ ?_) ?_
  · exact add_nonneg ENNReal.toReal_nonneg zero_le_one
  · rintro c ⟨hc, ℓ, hℓ, h⟩
    exact growth_le f hc hℓ h
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => csInf_le hb ⟨?_, exists_isMetric f hc⟩
    exact ENNReal.toReal_nonneg.trans hc.le

/-- If a map stretches every edge by the factor `c`, this is its growth rate. -/
theorem growth_eq_of_isMetric [Nonempty L] {c : ℝ} {ℓ : L → ℝ} (hℓ : Graph.IsMetric Γ ℓ)
    (h : ∀ e, ((f.onEdge e).map ℓ).sum = c * ℓ e) : f.growth = c := by
  obtain ⟨e₀⟩ := ‹Nonempty L›
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((h e₀).symm ▸ List.sum_nonneg (by
    rintro _ hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact (hℓ k).1.le)) (hℓ e₀).1
  refine le_antisymm (growth_le f hc hℓ fun e => (h e).le) ?_
  obtain ⟨w, hw, rfl⟩ := Graph.isMetric_iff.mp hℓ
  rw [growth_eq]
  refine (ENNReal.ofReal_le_iff_le_toReal (PerronFrobenius.spectralRadius_ne_top (nonneg f))).mp
    (PerronFrobenius.ofReal_le_spectralRadius (w := w)
      (fun h0 => (hw (Graph.edge Γ e₀)).ne' (congrFun h0 _)) (funext fun b => ?_))
  obtain ⟨e, rfl⟩ := Graph.edge_surjective Γ b
  exact (sum_map_onEdge f w e).symm.trans (h e)

end GraphMap

end Published2
