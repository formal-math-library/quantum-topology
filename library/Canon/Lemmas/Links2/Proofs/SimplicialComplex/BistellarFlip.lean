/-
Bistellar moves on sets of top simplices and on simplicial complexes.
-/
import Canon.Lemmas.Checks.Proofs.BistellarFacets
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm
import Canon.Other.Proofs.Lemmas.Manifold.Bistellar.Move

/-!
# Bistellar moves on sets of top simplices

The proofs describe a pure complex by the finite set `F` of its top simplices, and a bistellar move
at `A` and `B` by the exchange `Canon.Bistellar.flip F A B` of the simplices on `A ∪ B` that omit a
vertex of `B` for those that omit a vertex of `A`.  The official move is made on the complex itself.
Here `complexOf F` is the complex spanned by `F`, and the two moves correspond exactly when the top
simplices that contain `A` are those that the exchange takes out.  On a closed combinatorial
manifold this always holds, and so it does at sets `A` of two or more vertices of a singular
3-manifold.

## Main results

* `Published2.Links.SimplicialComplex.complexOf_flip`: the exchange spans the flipped complex.
* `Published2.Links.SimplicialComplex.isBistellarMoveOfDim_complexOf_iff`: the moves of dimension
  `n` of any pure complex of dimension `n`.
* `Published2.Links.SimplicialComplex.isBistellarMoveOfDim_three_iff`: those of a closed
  combinatorial 3-manifold.
-/

open Finset Canon.Bistellar PreAbstractSimplicialComplex

namespace Published2.Links.SimplicialComplex

variable {V : Type*}

/-- The simplicial complex spanned by a finite set of finite sets: its simplices are the nonempty
subsets of the members. -/
def complexOf (F : Finset (Finset V)) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ f ∈ F, s ⊆ f}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ hf => ⟨hf.1, hts.trans hf.2⟩⟩⟩

variable [DecidableEq V] {F : Finset (Finset V)} {A B : Finset V} {n : ℕ}

/-- If the top simplices that contain `A` are taken out by the exchange at `A` and `B`, the complex
spanned by the new top simplices is the official flip of the old one along `(A, B)`. -/
theorem complexOf_flip (h : ∀ f ∈ F, A ⊆ f → f ∈ omitting A B) :
    complexOf (flip F A B) = (complexOf F).bistellarFlip A B := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
  · rintro ⟨hs, f, hf, hsf⟩
    obtain ⟨hfF, hf⟩ | hf := mem_flip.1 hf
    · exact Or.inl ⟨⟨hs, f, hfF, hsf⟩, fun hA => hf (h f hfF (hA.trans hsf))⟩
    · obtain ⟨a, ha, rfl⟩ := mem_omitting.1 hf
      exact Or.inr ⟨hs, union_comm B A ▸ hsf.trans (erase_subset _ _),
        fun hA => notMem_erase a _ (hsf (hA ha))⟩
  · have key (hs : s.Nonempty) (hsU : s ⊆ A ∪ B) (hA : ¬ A ⊆ s) :
        s ∈ (complexOf (flip F A B)).faces := by
      obtain ⟨a, ha, has⟩ := not_subset.1 hA
      exact ⟨hs, _, mem_flip.2 (Or.inr (mem_omitting.2 ⟨a, ha, rfl⟩)),
        subset_erase.2 ⟨union_comm A B ▸ hsU, has⟩⟩
    rintro (⟨⟨hs, f, hf, hsf⟩, hA⟩ | ⟨hs, hsU, hA⟩)
    · by_cases hfo : f ∈ omitting A B
      · obtain ⟨b, -, rfl⟩ := mem_omitting.1 hfo
        exact key hs (hsf.trans (erase_subset _ _)) hA
      · exact ⟨hs, f, mem_flip.2 (Or.inl ⟨hf, hfo⟩), hsf⟩
    · exact key hs hsU hA

/-- In a pure complex of dimension `n`, a pair `(A, B)` with `n + 2` vertices supports an official
bistellar move exactly when `B` is no simplex and the top simplices that contain `A` are those on
`A ∪ B` that omit a vertex of `B`. -/
theorem isBistellarPair_complexOf_iff (hF : ∀ f ∈ F, f.card = n + 1)
    (hc : A.card + B.card = n + 2) :
    (complexOf F).IsBistellarPair A B ↔ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      (∀ f ∈ F, ¬ B ⊆ f) ∧ F.filter (A ⊆ ·) = omitting A B := by
  have hmem (hAB : Disjoint A B) {b : V} (hb : b ∈ B) : A ∪ B.erase b = (A ∪ B).erase b := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 hAB hb)]
  constructor
  · rintro ⟨⟨hA, f₀, hf₀, hAf₀⟩, hB, hAB, hBF, hl⟩
    have hcU : (A ∪ B).card = n + 2 := by rw [card_union_of_disjoint hAB, hc]
    refine ⟨hA, hB, hAB, fun f hf hBf => hBF ⟨hB, f, hf, hBf⟩, Finset.ext fun f => ?_⟩
    rw [mem_filter, mem_omitting]
    constructor
    · rintro ⟨hf, hAf⟩
      have hsub : f \ A ⊂ B := by
        obtain he | he := (f \ A).eq_empty_or_nonempty
        · exact he ▸ hB.empty_ssubset
        · refine (hl _ he disjoint_sdiff).1 ?_
          rw [union_sdiff_of_subset hAf]
          exact ⟨hA.mono hAf, f, hf, subset_rfl⟩
      obtain ⟨b, hb, hbf⟩ := exists_of_ssubset hsub
      have hfU : f ⊆ A ∪ B := sdiff_le_iff.1 hsub.subset
      refine ⟨b, hb, (eq_of_subset_of_card_le (subset_erase.2 ⟨hfU, fun h =>
        hbf (mem_sdiff.2 ⟨h, disjoint_right.1 hAB hb⟩)⟩) ?_).symm⟩
      rw [card_erase_of_mem (mem_union_right A hb), hF f hf]
      omega
    · rintro ⟨b, hb, rfl⟩
      refine ⟨?_, hmem hAB hb ▸ subset_union_left⟩
      have hface : A ∪ B.erase b ∈ (complexOf F).faces := by
        obtain he | he := (B.erase b).eq_empty_or_nonempty
        · rw [he, union_empty]
          exact ⟨hA, f₀, hf₀, hAf₀⟩
        · exact (hl _ he (hAB.mono_right (erase_subset _ _))).2 (erase_ssubset hb)
      obtain ⟨-, f, hf, hsf⟩ := hface
      rw [hmem hAB hb] at hsf
      rwa [eq_of_subset_of_card_le hsf (by
        rw [card_erase_of_mem (mem_union_right A hb), hF f hf]; omega)]
  · rintro ⟨hA, hB, hAB, hBF, hfil⟩
    have hin {b : V} (hb : b ∈ B) : (A ∪ B).erase b ∈ F :=
      (mem_filter.1 (hfil ▸ mem_omitting.2 ⟨b, hb, rfl⟩)).1
    refine ⟨?_, hB, hAB, fun ⟨_, f, hf, hBf⟩ => hBF f hf hBf, fun t ht hAt => ⟨?_, fun htB => ?_⟩⟩
    · obtain ⟨b, hb⟩ := hB
      exact ⟨hA, _, hin hb, hmem hAB hb ▸ subset_union_left⟩
    · rintro ⟨-, f, hf, hsf⟩
      obtain ⟨b, hb, rfl⟩ := mem_omitting.1 (hfil ▸
        mem_filter.2 ⟨hf, subset_union_left.trans hsf⟩ : f ∈ omitting A B)
      have htU := subset_union_right.trans hsf
      refine ssubset_of_subset_of_ne (fun x hx => ?_) fun e => ?_
      · exact (mem_union.1 (mem_of_mem_erase (htU hx))).resolve_left (disjoint_right.1 hAt hx)
      · exact notMem_erase b _ (htU (e ▸ hb))
    · obtain ⟨b, hb, hbt⟩ := exists_of_ssubset htB
      exact ⟨hA.mono subset_union_left, _, hin hb,
        hmem hAB hb ▸ union_subset_union_right (subset_erase.2 ⟨htB.subset, hbt⟩)⟩

/-- **Bistellar moves of a pure complex.**  Let `F` be a finite set of `n`-simplices.  The official
bistellar moves of dimension `n` of the complex spanned by `F` are the exchanges
`Canon.Bistellar.flip F A B` at disjoint nonempty sets `A` and `B` with `n + 2` vertices such that
`B` is no simplex and the members of `F` that contain `A` are those taken out. -/
theorem isBistellarMoveOfDim_complexOf_iff (hF : ∀ f ∈ F, f.card = n + 1)
    {L : PreAbstractSimplicialComplex V} :
    (complexOf F).IsBistellarMoveOfDim n L ↔ ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ A.card + B.card = n + 2 ∧ (∀ f ∈ F, ¬ B ⊆ f) ∧
      F.filter (A ⊆ ·) = omitting A B ∧ L = complexOf (flip F A B) := by
  rw [PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff]
  refine exists₂_congr fun A B => ⟨?_, ?_⟩
  · rintro ⟨h, hc, rfl⟩
    obtain ⟨hA, hB, hAB, hBF, hfil⟩ := (isBistellarPair_complexOf_iff hF hc).1 h
    exact ⟨hA, hB, hAB, hc, hBF, hfil, (complexOf_flip fun f hf hAf =>
      hfil ▸ mem_filter.2 ⟨hf, hAf⟩).symm⟩
  · rintro ⟨hA, hB, hAB, hc, hBF, hfil, rfl⟩
    exact ⟨(isBistellarPair_complexOf_iff hF hc).2 ⟨hA, hB, hAB, hBF, hfil⟩, hc,
      complexOf_flip fun f hf hAf => hfil ▸ mem_filter.2 ⟨hf, hAf⟩⟩

/-- In a closed combinatorial manifold the top simplices that contain `A` are those that a possible
exchange at `A` and `B` takes out. -/
theorem filter_eq_omitting_of_closed (hF : ∀ f ∈ F, f.card = n + 1)
    (hK : (complexOf F).IsClosedCombinatorialManifold n) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (hc : A.card + B.card = n + 2) (hin : omitting A B ⊆ F) :
    F.filter (A ⊆ ·) = omitting A B := by
  have hmem {b : V} (hb : b ∈ B) : A ∪ B.erase b = (A ∪ B).erase b := by
    rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 hAB hb)]
  have hcU : (A ∪ B).card = n + 2 := by rw [card_union_of_disjoint hAB, hc]
  have hsub (b : V) (hb : b ∈ B) : A ∪ B.erase b ∈ (complexOf F).faces :=
    ⟨hA.mono subset_union_left, _, hin (mem_omitting.2 ⟨b, hb, rfl⟩), (hmem hb).subset⟩
  have hAK : A ∈ (complexOf F).faces := by
    obtain ⟨b, hb⟩ := hB
    exact ((complexOf F).isRelLowerSet_faces (hsub b hb)).2 subset_union_left hA
  refine Finset.ext fun f => ?_
  rw [mem_filter]
  refine ⟨fun ⟨hf, hAf⟩ => ?_, fun hf => ⟨hin hf, ?_⟩⟩
  · have hfB : f \ A ⊂ B :=
      (Checks.BistellarFacets.union_mem_iff hK hAK hAB hc hsub disjoint_sdiff).1 (by
        rw [union_sdiff_of_subset hAf]
        exact ⟨hA.mono hAf, f, hf, subset_rfl⟩)
    obtain ⟨b, hb, hbf⟩ := exists_of_ssubset hfB
    have hfU : f ⊆ A ∪ B := sdiff_le_iff.1 hfB.subset
    refine mem_omitting.2 ⟨b, hb, (eq_of_subset_of_card_le (subset_erase.2 ⟨hfU, fun h =>
      hbf (mem_sdiff.2 ⟨h, disjoint_right.1 hAB hb⟩)⟩) ?_).symm⟩
    rw [card_erase_of_mem (mem_union_right A hb), hF f hf]
    omega
  · obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hf
    exact hmem hb ▸ subset_union_left

/-- In a singular 3-manifold the tetrahedra that contain a set `A` of two or more vertices are those
that a possible exchange at `A` and `B` takes out. -/
theorem filter_eq_omitting_of_singular (hF : IsSingularFacets F) (h : CanFlip F A B)
    (hA : 2 ≤ A.card) : F.filter (A ⊆ ·) = omitting A B := by
  have hc : A.card + B.card = 5 := by rw [← card_union_of_disjoint h.disjoint, h.card_eq]
  have hB := h.nonempty.card_pos
  have hAo : ∀ f ∈ omitting A B, A ⊆ f := fun f hf => by
    obtain ⟨b, hb, rfl⟩ := mem_omitting.1 hf
    exact subset_erase.2 ⟨subset_union_left, disjoint_right.1 h.disjoint hb⟩
  suffices key : ∀ f ∈ F, A ⊆ f → f ∈ omitting A B from
    Finset.ext fun f => mem_filter.trans
      ⟨fun hf => key f hf.1 hf.2, fun hf => ⟨h.omitting_subset hf, hAo f hf⟩⟩
  intro f hf hAf
  -- a tetrahedron that shares with a removed one a triangle containing `A` is removed
  have step {g k t : Finset V} (hg : g ∈ omitting A B) (hk : k ∈ F) (hAt : A ⊆ t) (htg : t ⊆ g)
      (htk : t ⊆ k) (ht : t.card = 3) : k ∈ omitting A B := by
    have htU := subset_union_of_subset_omitting hg htg
    have hBt : (B \ t).card = 2 := by
      have := card_sdiff_of_subset htU
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.2 hAt, empty_union, h.card_eq] at this
      omega
    have he := eq_of_subset_of_card_le (filter_subset_filter (t ⊆ ·) h.omitting_subset)
      (by rw [hF.triangle t ht k hk htk, card_filter_omitting A B t htU, hBt])
    exact (mem_filter.1 (he.symm ▸ mem_filter.2 ⟨hk, htk⟩ :
      k ∈ (omitting A B).filter (t ⊆ ·))).1
  obtain ⟨b, hb⟩ := h.nonempty
  have hb' : (A ∪ B).erase b ∈ omitting A B := mem_omitting.2 ⟨b, hb, rfl⟩
  obtain hA2 | hA3 | hA4 : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  · have hpath := hF.edge_connected A hA2 _ (h.mem b hb) f hf (hAo _ hb') hAf
    induction hpath with
    | refl => exact hb'
    | tail _ hs ih =>
      exact step (ih hs.1 hs.2.2.1) hs.2.1 (subset_inter hs.2.2.1 hs.2.2.2.1) inter_subset_left
        inter_subset_right hs.2.2.2.2
  · exact step hb' hf subset_rfl (hAo _ hb') hAf hA3
  · have h1 := eq_of_subset_of_card_le hAf (by rw [hF.card_eq f hf, hA4])
    have h2 := eq_of_subset_of_card_le (hAo _ hb') (by rw [hF.card_eq _ (h.mem b hb), hA4])
    rwa [← h1.symm.trans h2] at hb'

/-- **Bistellar moves of closed 3-manifolds.**  Let the finite set `F` of tetrahedra span a closed
combinatorial 3-manifold.  Its official bistellar moves of dimension three are the exchanges
`Canon.Bistellar.flip F A B` that are possible in the sense of the proofs, at nonempty sets `A`. -/
theorem isBistellarMoveOfDim_three_iff (hF : ∀ f ∈ F, f.card = 4)
    (hK : (complexOf F).IsClosedCombinatorialManifold 3) {L : PreAbstractSimplicialComplex V} :
    (complexOf F).IsBistellarMoveOfDim 3 L ↔
      ∃ A B : Finset V, A.Nonempty ∧ CanFlip F A B ∧ L = complexOf (flip F A B) := by
  rw [isBistellarMoveOfDim_complexOf_iff hF]
  refine exists₂_congr fun A B => ⟨?_, ?_⟩
  · rintro ⟨hA, hB, hAB, hc, hBF, hfil, hL⟩
    exact ⟨hA, ⟨hAB, by rw [card_union_of_disjoint hAB, hc], hB, fun b hb =>
      (mem_filter.1 (hfil ▸ mem_omitting.2 ⟨b, hb, rfl⟩)).1, hBF⟩, hL⟩
  · rintro ⟨hA, h, hL⟩
    have hc : A.card + B.card = 3 + 2 := by rw [← card_union_of_disjoint h.disjoint, h.card_eq]
    exact ⟨hA, h.nonempty, h.disjoint, hc, h.not_face,
      filter_eq_omitting_of_closed hF hK hA h.nonempty h.disjoint hc h.omitting_subset, hL⟩

end Published2.Links.SimplicialComplex
