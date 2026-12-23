import Canon.Lemmas.LanglandsSatake.Graph.LoopGraph

/-!
# Composition of the graphs of loops between windows

The graphs of loops between windows compose as the loops do, and the graph of a loop carries the
window of a lattice in the band to the window of the translated lattice.

## Main results

* `LanglandsSatake.exists_loopGraph_comp_iff`: composition is multiplication.
* `LanglandsSatake.exists_loopGraph_image_iff`: the image of a window.
* `LanglandsSatake.inBand_map`: translated lattices stay in a larger band.
* `LanglandsSatake.bandWindow_map_bound_zero`: the window of a translate of the trivial lattice.
-/

noncomputable section

open Matrix LaurentSeries

namespace LanglandsSatake

variable {k : Type*} [Field k] {n : ℕ}

/-- Composition of graphs is multiplication of the matrices: the composite of the graph of `A`
and that of `B` is the graph of `B A`, whose inverse is `A' B'`. -/
theorem exists_loopGraph_comp_iff {M L R d : ℕ} (hd : M + d ≤ L)
    {A A' B' : Matrix (Fin n) (Fin n) (LaurentSeries k)} (hAA' : A * A' = 1)
    (hA : ∀ a b, A a b ∈ degreeGE (-d : ℤ)) (hA' : ∀ a b, A' a b ∈ degreeGE (-d : ℤ))
    {u : Fin n × Fin (2 * M) → k} {w : Fin n × Fin (2 * R) → k} :
    (∃ v : Fin n × Fin (2 * L) → k,
        Sum.elim u v ∈ loopGraph M L A' ∧ Sum.elim v w ∈ loopGraph L R B') ↔
      Sum.elim u w ∈ loopGraph M R (A' * B') := by
  simp only [mem_loopGraph_iff, Sum.elim_comp_inl, Sum.elim_comp_inr, ← Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨v, h1, h2⟩
    have h3 := add_mem (mulVec_mem_bound hA' (q := (M : ℤ)) (by omega) h2) h1
    rwa [Matrix.mulVec_sub, sub_add_sub_cancel] at h3
  · intro h
    set z := B' *ᵥ windowVec R w with hz
    have h1 : A' *ᵥ z ∈ bound (-M : ℤ) := by
      simpa using add_mem (bound_anti (by omega) h) (windowVec_mem_bound u)
    have h2 : z ∈ bound (-L : ℤ) := by
      have := mulVec_mem_bound hA (q := (-L : ℤ)) (by omega) h1
      rwa [Matrix.mulVec_mulVec, hAA', Matrix.one_mulVec] at this
    have h3 := sub_windowVec_truncate_mem h2
    refine ⟨truncate L z, ?_, h3⟩
    have h4 := sub_mem h (mulVec_mem_bound hA' (q := (M : ℤ)) (by omega) h3)
    convert h4 using 1
    rw [Matrix.mulVec_sub]
    abel

/-- The image of a subspace in the band is in the larger band. -/
theorem inBand_map {N L d : ℕ} (h : N + d ≤ L) {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hAA' : A * A' = 1) (hA : ∀ a b, A a b ∈ degreeGE (-d : ℤ))
    (hA' : ∀ a b, A' a b ∈ degreeGE (-d : ℤ))
    {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ) :
    InBand L (Λ.map (mulVecLinear A)) := by
  refine ⟨fun v hv => ⟨A' *ᵥ v, hΛ.1 (mulVec_mem_bound hA' (by omega) hv), ?_⟩,
    Submodule.map_le_iff_le_comap.2 fun v hv => mulVec_mem_bound hA (by omega) (hΛ.2 hv)⟩
  rw [mulVecLinear_apply, Matrix.mulVec_mulVec, hAA', Matrix.one_mulVec]

/-- A translate of a subspace is a preimage under the inverse. -/
theorem mem_map_mulVecLinear_iff {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) {Λ : Submodule k (Fin n → LaurentSeries k)}
    {y : Fin n → LaurentSeries k} : y ∈ Λ.map (mulVecLinear A) ↔ A' *ᵥ y ∈ Λ := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [mulVecLinear_apply, Matrix.mulVec_mulVec, hA'A, Matrix.one_mulVec]
  · exact fun hy => ⟨_, hy, by
      rw [mulVecLinear_apply, Matrix.mulVec_mulVec, hAA', Matrix.one_mulVec]⟩

/-- The graph of a loop carries the window of a subspace in the band to that of its translate. -/
theorem exists_loopGraph_image_iff {N L : ℕ}
    {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)} (hAA' : A * A' = 1) (hA'A : A' * A = 1)
    {Λ : Submodule k (Fin n → LaurentSeries k)} (hΛ : InBand N Λ)
    {w : Fin n × Fin (2 * L) → k} :
    (∃ v ∈ bandWindow N Λ, Sum.elim v w ∈ loopGraph N L A') ↔
      w ∈ bandWindow L (Λ.map (mulVecLinear A)) := by
  simp only [mem_loopGraph_iff, Sum.elim_comp_inl, Sum.elim_comp_inr, bandWindow,
    Submodule.mem_comap, mem_map_mulVecLinear_iff hAA' hA'A]
  constructor
  · rintro ⟨v, hv, h⟩
    simpa using add_mem (hΛ.1 h) hv
  · intro hw
    exact ⟨truncate N (A' *ᵥ windowVec L w), (hΛ.mem_iff.1 hw).2,
      sub_windowVec_truncate_mem (hΛ.2 hw)⟩

/-- The window of a translate of the trivial lattice is spanned by the truncated columns. -/
theorem bandWindow_map_bound_zero {N : ℕ} {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) (hA : ∀ a b, A a b ∈ degreeGE (-N : ℤ))
    (hA' : ∀ a b, A' a b ∈ degreeGE (-N : ℤ)) :
    bandWindow N ((bound 0).map (mulVecLinear A)) =
      Submodule.span k (Set.range (truncatedColumn N A)) := by
  ext y
  rw [mem_span_truncatedColumns_iff hAA' hA'A hA hA', bandWindow, Submodule.mem_comap,
    mem_map_mulVecLinear_iff hAA' hA'A]

end LanglandsSatake

end
