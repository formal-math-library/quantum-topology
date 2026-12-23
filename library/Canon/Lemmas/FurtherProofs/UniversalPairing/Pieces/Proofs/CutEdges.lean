/-
The edges of a cut, seen from a part with another collar.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Ends

/-!
# The edges of a cut

A space is cut along a collared surface, and the part of the collar that is taken out is the image
of such a part of another collar, in a subspace.  Then the ends of an edge of the tree of the cut
are the pieces at the two ends of a fibre of the other collar.

## Main results

* `UniversalPairing.exists_ends_of_adj`
-/

open Function Set Topology NormalSurfaces.TorusUniqueness LowDimensionalTopology.Chambers
open Canon (Piece TwoSidedCut)
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace UniversalPairing

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] [T2Space X] {C : TwoSidedCut X}
  {D : TwoSidedCut M} {i : C(M, X)} (hi : IsEmbedding i)
  (hcut : (cutSet C.collar)ᶜ = i '' (cutSet D.collar)ᶜ)
include hi hcut

/-- **The ends of an edge** are the pieces at the ends of a fibre of the other collar. -/
theorem exists_ends_of_adj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (.refl a))
    {x₀ : X} {v w : Piece x₀ C.surfaceᶜ} (hvw : (C.graph x₀).Adj v w) :
    ∃ (s : D.surface) (q : Path.Homotopic.Quotient x₀ (i s))
      (h₁ : i (D.collar (s, -1)) ∈ C.surfaceᶜ) (h₂ : i (D.collar (s, 1)) ∈ C.surfaceᶜ),
      v = Piece.of h₁ (q.trans ((D.out s (-1)).map i)) ∧
          w = Piece.of h₂ (q.trans ((D.out s 1).map i)) ∨
        v = Piece.of h₂ (q.trans ((D.out s 1).map i)) ∧
          w = Piece.of h₁ (q.trans ((D.out s (-1)).map i)) := by
  have hcl : IsClosed (i '' (D.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) := by
    have := isCompact_iff_compactSpace.1 D.isCompact
    have h : {p : D.surface × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 := by
      ext
      simp
    rw [h]
    exact (((isCompact_univ.prod isCompact_Icc).image D.isOpenEmbedding.continuous).image
      i.continuous).isClosed
  have hsub : ∀ (σ : C.surface) {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 →
      C.collar (σ, t) ∈ i '' (D.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun σ t ht => by
    rw [← closure_Ioo (by norm_num)] at ht
    refine hcl.closure_subset (map_mem_closure (f := fun t => C.collar (σ, t))
      (C.isOpenEmbedding.continuous.comp (by fun_prop)) ht fun t ht => ?_)
    have h : C.collar (σ, t) ∈ (cutSet C.collar)ᶜ := not_not.2 ⟨(σ, t), ht, rfl⟩
    rw [hcut] at h
    obtain ⟨m, hm, hm'⟩ := h
    obtain ⟨p, hp, rfl⟩ := not_not.1 hm
    exact ⟨_, ⟨p, Ioo_subset_Icc_self hp, rfl⟩, hm'⟩
  have hmem : ∀ (s : D.surface) {ε : ℝ}, ε = 1 ∨ ε = -1 → i (D.collar (s, ε)) ∈ cutSet C.collar :=
    fun s ε hε => by
      rw [← notMem_compl_iff, hcut]
      rintro ⟨m, hm, e⟩
      obtain rfl := hi.injective e
      obtain ⟨p, hp, e⟩ := not_not.1 hm
      rw [D.isOpenEmbedding.injective e] at hp
      rcases hε with rfl | rfl <;> simp at hp
  have hmap : ∀ {a b c : M} (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c),
      (p.trans r).map i = (p.map i).trans (r.map i) := fun {a b c} p r =>
    (FundamentalGroupoid.map i).map_comp (X := .mk a) (Y := .mk b) (Z := .mk c) p r
  -- the end of a path in the closed collar
  have key : ∀ {y : D.surface} {t₀ : ℝ} (q : Path.Homotopic.Quotient x₀ (i (D.collar (y, t₀))))
      {z : X} (η : Path (i (D.collar (y, t₀))) z),
      (∀ u, η u ∈ i '' (D.collar '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) → ∀ hz : z ∈ cutSet C.collar,
      ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1), Piece.of (cutSet_subset_compl C hz) (q.trans (qmk η)) =
        Piece.of (cutSet_subset_compl C (hmem y hε))
          ((q.trans ((D.out y t₀).map i).symm).trans ((D.out y ε).map i)) := by
    intro y t₀ q z η hη hz
    obtain ⟨_, ⟨⟨y', ε⟩, hε, rfl⟩, rfl⟩ := η.target ▸ hη 1
    have hε' : ε = 1 ∨ ε = -1 := by
      by_contra! h
      exact hcut.superset ⟨_, not_not.2 ⟨(y', ε), ⟨hε.1.lt_of_ne h.2.symm, hε.2.lt_of_ne h.1⟩,
        rfl⟩, rfl⟩ hz
    obtain ⟨η, rfl⟩ := exists_map_path_eq hi η fun u => image_subset_range _ _ (hη u)
    have hη' : ∀ u, η u ∈ range D.collar := fun u => by
      obtain ⟨_, ⟨p, -, rfl⟩, e⟩ := hη u
      exact ⟨p, hi.injective e⟩
    obtain ⟨Γ, rfl⟩ := exists_map_path_eq (f := D.collarMap) D.isOpenEmbedding.isEmbedding η hη'
    let Γ' : Path (y, ε) (y', ε) := (Γ.map continuous_fst).prod (Path.refl ε)
    have h1 : (D.out y t₀).trans (qmk (Γ.map D.isOpenEmbedding.continuous)) =
        (D.out y ε).trans (qmk (Γ'.map D.isOpenEmbedding.continuous)) :=
      (D.out_trans_collar Γ).trans (D.out_trans_collar Γ').symm
    have h2 := congrArg (fun p => (q.trans ((D.out y t₀).map i).symm).trans (p.map i)) h1
    rw [hmap, hmap, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc q, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h2
    refine ⟨ε, hε', (congrArg (Piece.of _) h2).trans ?_⟩
    have h3 : ∀ u, i (D.collar (Γ' u)) ∈ C.surfaceᶜ := fun u =>
      cutSet_subset_compl C (hmem (Γ' u).1 hε')
    exact Piece.of_trans _ _ _ ((Γ'.map D.isOpenEmbedding.continuous).map i.continuous) h3
  obtain ⟨e, he⟩ : ∃ e, v = C.minus e ∧ w = C.plus e ∨ v = C.plus e ∧ w = C.minus e := by
    rcases (C.graph_adj_iff hloc).1 hvw with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [⟨e, .inl ⟨rfl, rfl⟩⟩, ⟨e, .inr ⟨rfl, rfl⟩⟩]
  obtain ⟨s, hs, q, rfl⟩ := e.exists_of
  have hsc : s ∈ (cutSet C.collar)ᶜ := not_not.2 ⟨(⟨s, hs⟩, 0), by norm_num, C.collar_zero ⟨s, hs⟩⟩
  rw [hcut] at hsc
  obtain ⟨m, hm, rfl⟩ := hsc
  obtain ⟨⟨y, t₀⟩, -, rfl⟩ := not_not.1 hm
  have hside : ∀ {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) (h0 : δ ≠ 0), ∃ (ε : ℝ) (hε : ε = 1 ∨ ε = -1),
      C.side h0 (Piece.of hs q) = Piece.of (cutSet_subset_compl C (hmem y hε))
          ((q.trans ((D.out y t₀).map i).symm).trans ((D.out y ε).map i)) := fun {δ} hδ h0 => by
    have h1 : C.collar (⟨_, hs⟩, δ) ∈ cutSet C.collar := by
      rintro ⟨p, hp, e⟩
      rw [C.isOpenEmbedding.injective e] at hp
      rcases hδ with rfl | rfl <;> simp at hp
    obtain ⟨ε, hε, h2⟩ := key q ((C.fibrePath ⟨_, hs⟩ 0 δ).cast (C.collar_zero ⟨_, hs⟩).symm rfl)
      (fun u => hsub _ (by
        have h := u.2
        rw [Path.segment_apply, AffineMap.lineMap_apply_ring']
        rcases hδ with rfl | rfl <;> constructor <;> linarith [h.1, h.2])) h1
    rw [← C.out_eq] at h2
    exact ⟨ε, hε, h2⟩
  obtain ⟨ε, hε, h1⟩ := hside (.inl rfl) one_ne_zero
  obtain ⟨ε', hε', h2⟩ := hside (.inr rfl) (neg_ne_zero.2 one_ne_zero)
  have hne : ε' ≠ ε := by
    rintro rfl
    exact C.minus_ne_plus_self hloc _ (h2.trans h1.symm)
  refine ⟨y, q.trans ((D.out y t₀).map i).symm, cutSet_subset_compl C (hmem y (.inr rfl)),
    cutSet_subset_compl C (hmem y (.inl rfl)), ?_⟩
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · exact (hne rfl).elim
  · exact he.imp (fun h => ⟨h.1.trans h2, h.2.trans h1⟩) fun h => ⟨h.1.trans h1, h.2.trans h2⟩
  · exact he.symm.imp (fun h => ⟨h.1.trans h1, h.2.trans h2⟩) fun h => ⟨h.1.trans h2, h.2.trans h1⟩
  · exact (hne rfl).elim

end UniversalPairing
