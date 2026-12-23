/-
The class of the reversed field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Uniqueness
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Upper
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Reverse.Node
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Reverse.Walls

/-!
# The class of a field turned upside down

Pieces of a node of a field, in the opposite order, are carried to pieces of a node of the opposite
field: the good side of the tubes gives by surgery a good side of the belt tubes, and the reversed
walls are rebuilt from the corner over it.  So two fields have one class if their opposites have.

## Main results

* `HandleCalculus.Trisect.IsFieldTriple.exists_reversed`: the pieces of the opposite field.
* `HandleCalculus.Trisect.keepsClass_of_neg`: opposites which keep the class.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {X Y : M → EuclideanSpace ℝ (Fin 4)} {T : Fin 3 → Set M}

/-- **The pieces of the opposite field**: a triple of a field in the opposite order is carried to
one of the opposite field. -/
theorem IsFieldTriple.exists_reversed (o : Manifold.Orientation (𝓡 4) M) (hX : IsGenericField X)
    (hT : IsFieldTriple X T) :
    ∃ T', IsFieldTriple (fun x => -X x) T' ∧ IsCarried o (reversedPieces T) T' := by
  obtain ⟨f, hf, hfX⟩ := hX.1
  obtain ⟨φ, N, hN, -, L, κ, S, g, U, ν, v, hL, hκ, hS, hSt, hg, hU, hb, hν⟩ := hT
  have := hL
  obtain ⟨W, hW, hWs, hWr, hlev, hside, hc⟩ := hb.exists_straight_walls o
  obtain ⟨c, hB, hcs, hN'⟩ := exists_isFieldNode_neg hf hfX hN hW.cut_top hW.top_neg_iff
  have hrange : range κ = {x | W.right x = 0} := hκ.range_eq.trans (Set.ext fun x => (hlev x).symm)
  have hU' : U = {q | W.left (κ q) < 0} := Set.ext fun q =>
    (hν q).symm.trans (hside _ ((hκ.range_eq.subset (mem_range_self q) :))).symm
  obtain ⟨L', κ', S', g', hL', hκ', hinj', himm', hlev', hS', hS't, hg', hgood⟩ :=
    hW.exists_upper_splitting o.toOther hκ.contMDiff hκ.injective hκ.mfderiv_injective hrange hS
      hB.isFlowBox hB.zero_iff (fun i s w => by rw [hSt]; exact hcs i s w) (by norm_num) hg
      (hU' ▸ hU)
  obtain ⟨u, hu, hpc, hsgn, hnear⟩ := hW.exists_reversed
  set W' : WallTriple M := ⟨fun x => -u x, fun x => -W.top x, fun x => -W.right x⟩
  have hsurf : ∀ x ∈ W'.surface, x ∈ W.surface := fun x hx => by
    have hxt : W.top x = 0 := neg_eq_zero.1 hx.2
    have hl := ((hsgn x hxt.ge).2.1).1 (neg_eq_zero.1 hx.1)
    exact ⟨hl, (hW.isRegular.top_eq_zero_iff hl).1 hxt⟩
  have hW's : W'.IsStraight := by
    rw [WallTriple.IsStraight, eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [hnear x (hsurf x hx), eventually_nhdsSet_iff_forall.1 hWs x (hsurf x hx)]
      with y hy hyl
    show -u y = -W.right y + -W.top y
    rw [hy, hyl]
    ring
  have hW'r : ∀ x ∈ W'.surface, ∀ᶠ y in 𝓝 x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) W'.right y (-X y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) W'.top y (-X y) = 1 := fun x hx => by
    filter_upwards [hWr x (hsurf x hx)] with y ⟨h1, h2⟩
    constructor
    · rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -W.top z) y =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) W.top y from mfderiv_neg]
      simpa using h2
    · rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -W.right z) y =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) W.right y from mfderiv_neg]
      simpa using h1
  obtain ⟨ν', v', hA, hside', hev⟩ := hu.exists_isCarried_builtWalls hW's hW'r o
  obtain ⟨δ₀, hδ₀, hex⟩ := hA.exists_isBuilt
  obtain ⟨δ, hδev, hδ⟩ := Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Filter.inter_mem hev (Ioc_mem_nhdsGT hδ₀))
  obtain ⟨η₀, hs, -⟩ := hex δ hδ
  obtain ⟨η, ⟨-, hcar⟩, hη⟩ := Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Filter.inter_mem hδev (Ioc_mem_nhdsGT hs.pos))
  have hbuilt : IsBuilt (fun x => -X x) (fun t => φ (-t)) ⟨W'.right, ν', v'⟩
      (builtWalls W'.right ν' v' δ η).piece :=
    ⟨hA, δ, η, ⟨hη.1, hδ.1, hs.thin, fun η' h => hs.walls η' ⟨h.1, h.2.trans hη.2⟩⟩, rfl⟩
  refine ⟨(builtWalls W'.right ν' v' δ η).piece, ⟨_, _, hN', ?_, L', κ', S', g',
    {q | 0 < W.left (κ' q)}, ν', v', hL', ⟨hκ', hinj', himm', ?_⟩, hS', hS't, hg', hgood,
    hbuilt, fun q => ?_⟩, ?_⟩
  · exact (twoSet_subset_core hN').trans (iUnion_mono fun i => image_mono (prod_mono Subset.rfl
      (singleton_subset_iff.2 (mem_ball_self (by norm_num)))))
  · exact hlev'.trans (Set.ext fun x => neg_eq_zero.symm)
  · have hq : W.top (κ' q) = 0 := (hlev'.subset (mem_range_self q) :)
    have h := Set.ext_iff.1 hside' (κ' q)
    simp only [WallTriple.side, mem_ofPred_eq, W', hq, neg_zero, true_and, neg_lt_zero] at h
    exact h.trans (hsgn _ hq.ge).2.2
  · exact hc.reversed.trans (hpc ▸ hcar)

/-- **Fields whose opposites keep the class keep it.** -/
theorem keepsClass_of_neg {o : Manifold.Orientation (𝓡 4) M} (hX : IsGenericField X)
    (hY : IsGenericField Y) (h : KeepsClass o (fun x => -X x) fun x => -Y x) :
    KeepsClass o X Y := by
  obtain ⟨T, T', hT, hT', he⟩ := h
  obtain ⟨S, hS, hc⟩ := hT.exists_reversed o (isGenericField_neg hX)
  obtain ⟨S', hS', hc'⟩ := hT'.exists_reversed o (isGenericField_neg hY)
  simp only [neg_neg] at hS hS'
  exact ⟨S, S', hS, hS', ((IsStablyEquivalent.of_isCarried hc.symm).trans he.reversed
    hT.isLocallyTrisected.reversed).trans (.of_isCarried hc') hT'.isLocallyTrisected.reversed⟩

end HandleCalculus.Trisect

end
