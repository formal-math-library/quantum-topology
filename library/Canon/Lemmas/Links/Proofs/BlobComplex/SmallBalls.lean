import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxCharts

/-!
# Small balls in piecewise-linear manifolds

Every point of a compact piecewise-linear manifold has arbitrarily small neighbourhoods that are
balls and whose complements are manifolds.

## Main definitions

* `Published.Links.BlobSkein.IsBallAround O a b`: the ball `a` is a neighbourhood of the points of
  the open set `O`, and `b` is the rest.

## Main results

* `Published.Links.BlobSkein.exists_isBallAround`
-/

open Set Filter Topology PLBlob PLTopology

namespace Published.Links.BlobSkein

variable {n : ℕ} {X M M' : Manifold (n + 1)}

/-- The ball `M`, embedded in `X` by `a`, and the manifold `M'`, embedded by `b`, cover `X` and meet
in a manifold in their boundaries.  The open set `O` consists of points of the ball that do not lie
in `M'`, and the boundary of the ball meets it only in boundary points of `X`. -/
structure IsBallAround (O : Set X) (a : M → X) (b : M' → X) : Prop where
  exists_isCover : ∃ (N : Manifold n) (s : N → M.boundary) (s' : N → M'.boundary), IsCover a b s s'
  isBall : M.IsBall
  isOpen : IsOpen O
  subset_range : O ⊆ range a
  disjoint_range : Disjoint O (range b)
  mem_range_incl : ∀ m, a (M.incl m) ∈ O → a (M.incl m) ∈ range X.incl

/-- **Every point of a manifold lies in small balls**, the complements of which are manifolds. -/
theorem exists_isBallAround (z : X) {V : Set X} (hV : V ∈ 𝓝 z) :
    ∃ (O : Set X) (M M' : Manifold (n + 1)) (a : M → X) (b : M' → X),
      IsBallAround O a b ∧ z ∈ O ∧ range a ⊆ V := by
  obtain ⟨C⟩ := nonempty_boxChart X z
  obtain ⟨ε, hε, hεV⟩ := C.exists_forall_radius_le hV
  obtain ⟨T, hT, h⟩ := exists_finite_isCover_level X C.isPL_radius
  obtain ⟨t, ⟨ht0, ht1⟩, htT⟩ := ((Ioo_infinite (lt_min hε C.size_pos)).sdiff hT).nonempty
  obtain ⟨M, M', N, a, b, s, s', hab, ha, hb⟩ := h t htT
  have hpiece : IsPiece a {x | C.radius x ≤ t} := ⟨hab.isPL_left, hab.injective_left, ha⟩
  obtain ⟨e, -⟩ := (C.isPiece_ofBox ht0 (ht1.trans_le (min_le_right _ _))).exists_homeo hpiece
  refine ⟨{x | C.radius x < t}, M, M', a, b, ⟨⟨N, s, s', hab⟩,
    (Polytope.isBall (cubeBox C.centre ht0)).map e.trans,
    isOpen_lt C.continuous_radius continuous_const, fun x (hx : C.radius x < t) => ?_, ?_,
    fun m (hm : C.radius _ < t) => ?_⟩, C.radius_self.trans_lt ht0, ?_⟩
  · rw [ha]
    exact hx.le
  · rw [hb]
    exact disjoint_left.2 fun x (hx : C.radius x < t) hx' => hx.not_ge hx'
  · by_contra hX
    exact C.notMem_rim hpiece hm hX ⟨m, rfl⟩
  · rw [ha]
    exact fun x hx => hεV x (le_trans hx (ht1.le.trans (min_le_left _ _)))

end Published.Links.BlobSkein
