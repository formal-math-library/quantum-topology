/-
The dual tree of a collared set.
-/
import Canon.Lemmas.Port.Topology.SurfaceTree.Tree
import Canon.Published3.BassSerre.DualTree

/-!
# The dual tree of a collared set

For a compact set with a collar the dual tree is the graph whose edges are the components of the
preimage of the set in the universal covering, each joining the components on its two sides.

## Main results

* `Published3.BassSerre.dualTree_surface`.
* `Published3.BassSerre.isTree_dualTree`: the dual graph of a collared set is a tree.
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open Port

namespace Published3.BassSerre

variable {M : Type*} [TopologicalSpace M] {x₀ : M} (C : TwoSidedCut M)

/-- Off the set a point of the collar lies in one of the two ends of its edge. -/
theorem of_eq_minus_or_plus {x : M} (hx : x ∈ range C.collar) (hS : x ∈ C.surfaceᶜ)
    (q : Quotient x₀ x) : Piece.of hS q = C.minus (C.collarLabelling.toFun x hx q) ∨
      Piece.of hS q = C.plus (C.collarLabelling.toFun x hx q) := by
  obtain ⟨⟨s, t⟩, rfl⟩ := hx
  have ht : t ≠ 0 := fun h => hS (C.collar_mem_surface_iff.2 h)
  rw [C.collarLabelling_collar]
  rcases lt_or_gt_of_ne ht with h | h
  · exact .inl (C.side_edgeAt _ ht (by linarith) q).symm
  · exact .inr (C.side_edgeAt one_ne_zero ht (by linarith) q).symm

/-- The dual tree of a collared set is the graph of the edges that join the two sides of the
components over the set. -/
theorem dualTree_surface : dualTree x₀ C.surface = C.graph x₀ := by
  let r : Piece x₀ C.surfaceᶜ → Piece x₀ C.surfaceᶜ → Prop := fun u v =>
    ∃ (a b : M) (ha : a ∈ C.surfaceᶜ) (hb : b ∈ C.surfaceᶜ) (p : Quotient x₀ a) (γ : Path a b),
      (∃! t, γ t ∈ C.surface) ∧ .of ha p = u ∧ .of hb (p.trans (qmk γ)) = v
  have h1 : ∀ u v, C.IsPositive u v → r u v := by
    rintro _ _ ⟨e, rfl, rfl⟩
    obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    refine ⟨_, _, _, fun h => one_ne_zero (C.collar_mem_surface_iff.1 h),
      p.trans (C.out ⟨x, hx⟩ (-1)), C.fibrePath ⟨x, hx⟩ (-1) 1, ?_, rfl, ?_⟩
    · have key (t : unitInterval) : C.fibrePath ⟨x, hx⟩ (-1) 1 t ∈ C.surface ↔ (t : ℝ) = 1 / 2 := by
        rw [C.fibrePath_apply, C.collar_mem_surface_iff, AffineMap.lineMap_apply_module']
        constructor <;> intro h <;> [skip; rw [h]] <;> simp at * <;> linarith
      exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, (key _).2 rfl,
        fun t ht => Subtype.ext ((key t).1 ht)⟩
    · rw [Path.Homotopic.Quotient.trans_assoc, C.out_trans]
      rfl
  have h2 : ∀ u v, u ≠ v → r u v → C.IsPositive u v ∨ C.IsPositive v u := by
    rintro _ _ huv ⟨a, b, ha, hb, p, γ, ⟨t₀, ht₀, huniq⟩, rfl, rfl⟩
    -- the class of the beginning of the path up to the time `t`
    let q (t : unitInterval) : Quotient x₀ (γ t) := p.trans (qmk (initialSegment γ t))
    have hq (s t : unitInterval) : (q s).trans (qmk (γ.subpath s t)) = q t := by
      rw [Path.Homotopic.Quotient.trans_assoc, mk_initialSegment_trans]
    have hoff {t : unitInterval} (h : t ≠ t₀) : γ t ∈ C.surfaceᶜ := fun h' => h (huniq t h')
    have hsub {s t : unitInterval} (hst : s ≤ t) (u) : γ.subpath s t u ∈ γ '' Icc s t := by
      rw [← γ.range_subpath_of_le s t hst]
      exact mem_range_self u
    -- a window about the crossing, in the collar
    have h0 : 0 < t₀ := by
      refine lt_of_le_of_ne t₀.2.1 ?_
      rintro rfl
      exact ha (γ.source ▸ ht₀)
    have h1 : t₀ < 1 := by
      refine lt_of_le_of_ne t₀.2.2 ?_
      rintro rfl
      exact hb (γ.target ▸ ht₀)
    obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, h0⟩ ⟨1, h1⟩).1
      ((C.isOpenEmbedding.isOpen_range.preimage γ.continuous).mem_nhds
        (C.surface_subset_range ht₀))
    obtain ⟨t₁, hl₁, ht₁⟩ := exists_between hl
    obtain ⟨t₂, ht₂, hr₂⟩ := exists_between hr
    have hw {t : unitInterval} (h1 : t₁ ≤ t) (h2 : t ≤ t₂) : γ t ∈ range C.collar :=
      hlr ⟨hl₁.trans_le h1, h2.trans_lt hr₂⟩
    have hu : Piece.of ha p = Piece.of (hoff ht₁.ne) (q t₁) := by
      refine (Piece.of_trans ha (hoff ht₁.ne) p (initialSegment γ t₁) fun u => ?_).symm
      obtain ⟨t, ht, h⟩ := hsub (show 0 ≤ t₁ from t₁.2.1) u
      exact h ▸ hoff (ht.2.trans_lt ht₁).ne
    have hv : Piece.of hb (p.trans (qmk γ)) = Piece.of (hoff ht₂.ne') (q t₂) := by
      have e : (q t₂).trans (qmk ((γ.subpath t₂ 1).cast rfl γ.target.symm)) = p.trans (qmk γ) := by
        rw [Path.Homotopic.Quotient.mk_cast, ← quotient_trans_cast_right, hq,
          quotient_trans_cast_right, ← Path.Homotopic.Quotient.mk_cast]
        refine congrArg (fun δ => p.trans (qmk δ)) (Path.ext (funext fun t => ?_))
        exact congrFun (congrArg DFunLike.coe γ.subpath_zero_one) t
      rw [← e]
      refine Piece.of_trans (hoff ht₂.ne') hb (q t₂) _ fun u => ?_
      obtain ⟨t, ht, h⟩ := hsub (show t₂ ≤ 1 from t₂.2.2) u
      exact h ▸ hoff (ht₂.trans_le ht.1).ne'
    have he : C.collarLabelling.toFun _ (hw le_rfl (ht₁.trans ht₂).le) (q t₁) =
        C.collarLabelling.toFun _ (hw (ht₁.trans ht₂).le le_rfl) (q t₂) := by
      rw [← hq t₁ t₂]
      refine (C.collarLabelling.map_path _ _ _ _ _ _ fun u => ?_).symm
      obtain ⟨t, ht, h⟩ := hsub (ht₁.trans ht₂).le u
      exact h ▸ hw ht.1 ht.2
    rw [hu, hv] at huv ⊢
    rcases of_eq_minus_or_plus C (hw le_rfl (ht₁.trans ht₂).le) (hoff ht₁.ne) (q t₁) with
        h3 | h3 <;>
      rcases of_eq_minus_or_plus C (hw (ht₁.trans ht₂).le le_rfl) (hoff ht₂.ne') (q t₂) with
        h4 | h4 <;> rw [h3, h4, he] at huv ⊢
    · exact (huv rfl).elim
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr ⟨_, rfl, rfl⟩
    · exact (huv rfl).elim
  rw [dualTree, TwoSidedCut.graph]
  ext u v
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
  exact and_congr_right fun huv => ⟨fun h => h.elim (h2 u v huv) fun h => (h2 v u huv.symm h).symm,
    fun h => h.imp (h1 u v) (h1 v u)⟩

/-- The dual tree of a collared set is a tree, when the space has a universal covering. -/
theorem isTree_dualTree [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a)) : (dualTree x₀ C.surface).IsTree :=
  dualTree_surface C ▸ C.isTree_graph hloc

end Published3.BassSerre
