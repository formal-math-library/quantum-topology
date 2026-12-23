import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SpanPoint
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Minors of the frames of graphs

A subspace `Γ` of `K^ι ⊕ K^κ` mapping onto `K^ι` and injectively to `K^κ` has, in every frame, a
non-zero maximal minor with all columns in `κ` and one whose columns contain all of `ι`.

## Main results

* `LanglandsSatake.exists_minor_inr`, `LanglandsSatake.exists_minor_inl`.
-/

universe u

namespace LanglandsSatake

variable {K : Type u} [Field K] {ι κ : Type u} [Fintype ι] [Fintype κ] {d : ℕ}
  {M : Matrix (Fin d) (ι ⊕ κ) K}

omit [Fintype ι] in
/-- A frame of a subspace meeting `K^ι ⊕ 0` in zero has a non-zero minor with columns in `κ`. -/
theorem exists_minor_inr (hM : LinearIndependent K M.row)
    (h : ∀ v ∈ Submodule.span K (Set.range M.row), v ∘ Sum.inr = 0 → v = 0) :
    ∃ J : Fin d → κ, IsUnit (M.submatrix id (Sum.inr ∘ J)).det := by
  refine Grassmannian.exists_minor_isUnit (M := M.submatrix id Sum.inr) ?_
  refine hM.map (f := LinearMap.funLeft K K Sum.inr) ?_
  exact disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun v hv => h v hv.1 hv.2)

/-- A frame of a subspace mapping onto `K^ι` has a non-zero minor containing all columns in
`ι`. -/
theorem exists_minor_inl (hM : LinearIndependent K M.row)
    (h : ∀ f : ι → K, ∃ v ∈ Submodule.span K (Set.range M.row), v ∘ Sum.inl = f) :
    ∃ J : Fin d → ι ⊕ κ, (∀ a, Sum.inl a ∈ Set.range J) ∧ IsUnit (M.submatrix id J).det := by
  classical
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols, hM.rank_matrix, Fintype.card_fin,
      Module.finrank_fin_fun]
  have hinl : LinearIndepOn K M.col (Set.range (Sum.inl : ι → ι ⊕ κ)) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    change LinearIndependent K (M.submatrix id Sum.inl).col
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    have : Submodule.span K (Set.range (M.submatrix id Sum.inl).row) = ⊤ := by
      refine eq_top_iff.2 fun f _ => ?_
      obtain ⟨v, hv, rfl⟩ := h f
      have he : Set.range (M.submatrix id Sum.inl).row =
          LinearMap.funLeft K K Sum.inl '' Set.range M.row := by
        rw [← Set.range_comp]
        rfl
      rw [he, ← Submodule.map_span]
      exact ⟨v, hv, rfl⟩
    rw [this, finrank_top, Module.finrank_pi]
  obtain ⟨b, -, hsub, hspan, hli⟩ := exists_linearIndepOn_extension hinl (Set.subset_univ _)
  rw [Set.image_univ] at hspan
  have hb : Submodule.span K (Set.range fun x : b => M.col x) = ⊤ := by
    refine eq_top_iff.2 (htop.ge.trans (Submodule.span_le.2 ?_))
    refine hspan.trans_eq ?_
    rw [← Set.image_eq_range]
  let B : Module.Basis b K (Fin d → K) := Module.Basis.mk hli hb.ge
  let e : Fin d ≃ b := (Fintype.equivFinOfCardEq (by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun])).symm
  refine ⟨fun i => (e i).1, fun a => ⟨e.symm ⟨_, hsub ⟨a, rfl⟩⟩, by simp⟩, ?_⟩
  have hc : LinearIndependent K (M.submatrix id fun i => (e i).1).col :=
    hli.linearIndependent.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hc)

end LanglandsSatake
