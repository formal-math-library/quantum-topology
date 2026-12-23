/-
Moves between the codes of a closed space.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness

/-!
# Moves of codes

A closed space can be made of the pieces of different closed trees: the two halves may be exchanged,
and a node next to the root stands between three subtrees, which may be permuted.

## Main definition and results

* `GraphManifold.RealisesAround`: the spaces made of a pair of pants times the circle and the pieces
  of three trees.
* `GraphManifold.ClosedCode.realises_node_iff`: these are the spaces of the closed trees with a node
  on the left.
* `GraphManifold.ClosedCode.Realises.symm`, `GraphManifold.ClosedCode.Realises.rotate`,
  `GraphManifold.ClosedCode.Realises.swap`: the moves.
-/

open Topology Manifold3 Set Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The two halves of a closed tree may be exchanged. -/
theorem ClosedCode.Realises.symm {s t : Code} {A : Gluing} {Y : Type u} [TopologicalSpace Y]
    (h : (⟨s, A, t⟩ : ClosedCode).Realises Y) : (⟨t, A.symm, s⟩ : ClosedCode).Realises Y := by
  obtain ⟨K, L, f, g, hK, hL, hs, ht, hcov, hKL, hfg⟩ := h
  have hA (x : Circle × Circle) : Torus.monomialMap A.1 (Torus.monomialMap A.symm.1 x) = x := by
    rw [← ContinuousMap.comp_apply, ← Torus.monomialMap_mul]
    simp [Gluing.symm, Matrix.mul_adjugate, A.2, Torus.monomialMap_one]
  have hgf (x : Circle × Circle) : (f x : Y) = g (Torus.monomialMap A.symm.1 x) := by
    rw [hfg, hA]
  refine ⟨L, K, g, f, hL, hK, ht, hs, by rw [union_comm, hcov], ?_, hgf⟩
  rw [inter_comm, hKL]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (hgf x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, (hfg x).symm⟩

/-- The space `Y` is made of a pair of pants times the circle and the pieces of three trees, which
are attached to its boundary tori. -/
def RealisesAround (A : Fin 3 → Gluing) (c : Fin 3 → Code) (Y : Type u) [TopologicalSpace Y] :
    Prop :=
  ∃ (j : holedAnnulus 1 × Circle → Y) (L : Fin 3 → Set Y), IsClosedEmbedding j ∧
    (∀ i, ∃ f : Circle × Circle → L i, IsAttached j i (A i) (L i) f ∧ (c i).Realises (L i) f) ∧
      Pairwise (Disjoint on L) ∧ range j ∪ ⋃ i, L i = univ

/-- The three trees may be permuted. -/
theorem RealisesAround.perm {A : Fin 3 → Gluing} {c : Fin 3 → Code} {Y : Type u}
    [TopologicalSpace Y] (h : RealisesAround A c Y) (σ : Equiv.Perm (Fin 3)) :
    RealisesAround (A ∘ σ) (c ∘ σ) Y := by
  obtain ⟨j, L, hj, hL, hd, hcov⟩ := h
  obtain ⟨e, he⟩ := exists_pants_perm σ
  have hE (i : Fin 3) : (j ∘ e.prodCongr (.refl Circle)) ∘ pantsTorus i = j ∘ pantsTorus (σ i) :=
    funext fun x => congrArg j (Prod.ext (he i x.1) rfl)
  refine ⟨j ∘ e.prodCongr (.refl Circle), L ∘ σ, hj.comp (Homeomorph.isClosedEmbedding _),
    fun i => ?_, fun i k hik => hd (σ.injective.ne hik), ?_⟩
  · obtain ⟨f, hf, hr⟩ := hL (σ i)
    refine ⟨f, ⟨hf.isClosed, ?_, fun x => ?_⟩, hr⟩
    · rw [hE, (Homeomorph.surjective _).range_comp, ← hf.range_inter_eq]
      rfl
    · exact (hf.apply_eq x).trans (congrFun (hE i) _).symm
  · rw [(Homeomorph.surjective _).range_comp, ← hcov]
    exact congrArg _ (σ.surjective.iUnion_comp L)

/-- A closed embedding carries over attached parts. -/
theorem IsAttached.image {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {e : M → N}
    (he : IsClosedEmbedding e) {j : holedAnnulus 1 × Circle → M} {i : Fin 3} {A : Gluing}
    {K : Set M} {f : Circle × Circle → K} (h : IsAttached j i A K f) :
    IsAttached (e ∘ j) i A (e '' K) (he.isEmbedding.homeomorphImage K ∘ f) where
  isClosed := he.isClosedMap _ h.isClosed
  range_inter_eq := by
    rw [range_comp, ← image_inter he.injective, h.range_inter_eq, ← range_comp, comp_assoc]
  apply_eq x := congrArg e (h.apply_eq x)

/-- A closed embedding reflects attached parts. -/
theorem IsAttached.preimage {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {e : M → N}
    (he : IsClosedEmbedding e) {j : holedAnnulus 1 × Circle → M} {i : Fin 3} {A : Gluing}
    {K : Set N} {f : Circle × Circle → K} (h : IsAttached (e ∘ j) i A K f) (hK : K ⊆ range e) :
    IsAttached j i A (e ⁻¹' K) ((he.isEmbedding.homeomorphOfSubsetRange hK).symm ∘ f) where
  isClosed := h.isClosed.preimage he.continuous
  range_inter_eq := he.injective.image_injective (by
    rw [image_inter he.injective, image_preimage_eq_of_subset hK, ← range_comp, h.range_inter_eq,
      ← range_comp, comp_assoc])
  apply_eq x := he.injective (by
    rw [← he.isEmbedding.homeomorphOfSubsetRange_apply_coe hK, comp_apply,
      Homeomorph.apply_symm_apply, h.apply_eq, comp_apply])

/-- A closed tree with a node on the left consists of this node and three subtrees. -/
theorem ClosedCode.realises_node_iff {r s t : Code} {A B C : Gluing} {Y : Type u}
    [TopologicalSpace Y] :
    (⟨.node A s B t, C, r⟩ : ClosedCode).Realises Y ↔ RealisesAround ![C, A, B] ![r, s, t] Y := by
  constructor
  · rintro ⟨K, L, f, g, hK, hL, ⟨j, K₁, K₂, f₁, f₂, hj, h₁, hs, h₂, ht, hd, hcov, rfl⟩, hr, hU, hKL,
      hfg⟩
    have he : IsClosedEmbedding ((↑) : K → Y) := hK.isClosedEmbedding_subtypeVal
    have h₀ : range (((↑) : K → Y) ∘ j) ∩ L = range (((↑) : K → Y) ∘ j ∘ pantsTorus 0) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨x, rfl⟩, hx⟩
        exact hKL.subset ⟨(j x).2, hx⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨⟨_, rfl⟩, (hKL.superset ⟨x, rfl⟩).2⟩
    have hdis {i : Fin 3} (hi : 0 ≠ i) {K' : Set K}
        (hK' : range j ∩ K' = range (j ∘ pantsTorus i)) : Disjoint L ((↑) '' K') := by
      rw [disjoint_left]
      rintro _ hx ⟨k, hk, rfl⟩
      obtain ⟨x, hx⟩ := hKL.subset ⟨k.2, hx⟩
      obtain rfl : j (pantsTorus 0 x) = k := Subtype.ext hx
      obtain ⟨y, hy⟩ := hK'.subset ⟨⟨_, rfl⟩, hk⟩
      exact pantsCircle_ne hi x.1 y.1 (congrArg Prod.fst (hj.injective hy.symm))
    refine ⟨(↑) ∘ j, ![L, (↑) '' K₁, (↑) '' K₂], he.comp hj, fun i => ?_, fun i k hik => ?_,
      eq_univ_of_forall fun y => ?_⟩
    · fin_cases i
      · exact ⟨g, ⟨hL, h₀, hfg⟩, hr⟩
      · exact ⟨_, h₁.image he, hs.congr _⟩
      · exact ⟨_, h₂.image he, ht.congr _⟩
    · have d₁ := hdis (by decide) h₁.range_inter_eq
      have d₂ := hdis (by decide) h₂.range_inter_eq
      have d₃ := (disjoint_image_iff he.injective).2 hd
      fin_cases i <;> fin_cases k
      exacts [absurd rfl hik, d₁, d₂, d₁.symm, absurd rfl hik, d₃, d₂.symm, d₃.symm,
        absurd rfl hik]
    · rcases hU.superset (mem_univ y) with hy | hy
      · rcases hcov.superset (mem_univ ⟨y, hy⟩) with (⟨x, hx⟩ | h) | h
        · exact .inl ⟨x, congrArg Subtype.val hx⟩
        · exact .inr (mem_iUnion.2 ⟨1, _, h, rfl⟩)
        · exact .inr (mem_iUnion.2 ⟨2, _, h, rfl⟩)
      · exact .inr (mem_iUnion.2 ⟨0, hy⟩)
  · rintro ⟨j, L, hj, hL, hd, hcov⟩
    obtain ⟨g, hg, hr⟩ : ∃ f, IsAttached j 0 C (L 0) f ∧ r.Realises (L 0) f := hL 0
    obtain ⟨f₁, h₁, hs⟩ : ∃ f, IsAttached j 1 A (L 1) f ∧ s.Realises (L 1) f := hL 1
    obtain ⟨f₂, h₂, ht⟩ : ∃ f, IsAttached j 2 B (L 2) f ∧ t.Realises (L 2) f := hL 2
    obtain ⟨K, hK⟩ : ∃ K, K = range j ∪ L 1 ∪ L 2 := ⟨_, rfl⟩
    have hKc : IsClosed K := hK ▸ (hj.isClosed_range.union h₁.isClosed).union h₂.isClosed
    have he : IsClosedEmbedding ((↑) : K → Y) := hKc.isClosedEmbedding_subtypeVal
    obtain ⟨j, rfl⟩ : ∃ j' : holedAnnulus 1 × Circle → K, j = (↑) ∘ j' :=
      ⟨fun x => ⟨j x, hK ▸ .inl (.inl ⟨x, rfl⟩)⟩, rfl⟩
    have k₁ : L 1 ⊆ range ((↑) : K → Y) := by
      rw [Subtype.range_coe, hK]
      exact fun x hx => .inl (.inr hx)
    have k₂ : L 2 ⊆ range ((↑) : K → Y) := by
      rw [Subtype.range_coe, hK]
      exact fun x hx => .inr hx
    refine ⟨K, L 0, j ∘ pantsTorus 0, g, hKc, hg.isClosed, ⟨j, (↑) ⁻¹' L 1, (↑) ⁻¹' L 2, _, _,
      he.of_comp_iff.1 hj, h₁.preimage he k₁, hs.congr _, h₂.preimage he k₂, ht.congr _, ?_, ?_,
      rfl⟩, hr, ?_, ?_, hg.apply_eq⟩
    · exact (hd (i := 1) (j := 2) (by decide)).preimage _
    · refine eq_univ_of_forall fun y => ?_
      rcases hK.subset y.2 with (⟨x, hx⟩ | h) | h
      exacts [.inl (.inl ⟨x, Subtype.ext hx⟩), .inl (.inr h), .inr h]
    · refine eq_univ_of_forall fun y => ?_
      rcases hcov.superset (mem_univ y) with hy | hy
      · exact .inl (hK.superset (.inl (.inl hy)))
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        fin_cases i
        exacts [.inr hi, .inl (hK.superset (.inl (.inr hi))), .inl (hK.superset (.inr hi))]
    · refine (congrArg (· ∩ L 0) hK).trans ?_
      rw [union_inter_distrib_right, union_inter_distrib_right,
        (hd (i := 1) (j := 0) (by decide)).inter_eq, (hd (i := 2) (j := 0) (by decide)).inter_eq,
        union_empty, union_empty, hg.range_inter_eq]
      rfl

/-- The three subtrees at the node next to the root may be permuted cyclically. -/
theorem ClosedCode.Realises.rotate {r s t : Code} {A B C : Gluing} {Y : Type u}
    [TopologicalSpace Y] (h : (⟨.node A s B t, C, r⟩ : ClosedCode).Realises Y) :
    (⟨.node B t C r, A, s⟩ : ClosedCode).Realises Y := by
  rw [ClosedCode.realises_node_iff] at h ⊢
  convert h.perm (finRotate 3) using 1
  · ext i : 1
    fin_cases i <;> rfl
  · ext i : 1
    fin_cases i <;> rfl

/-- Two of them may be exchanged. -/
theorem ClosedCode.Realises.swap {r s t : Code} {A B C : Gluing} {Y : Type u}
    [TopologicalSpace Y] (h : (⟨.node A s B t, C, r⟩ : ClosedCode).Realises Y) :
    (⟨.node B t A s, C, r⟩ : ClosedCode).Realises Y := by
  rw [ClosedCode.realises_node_iff] at h ⊢
  convert h.perm (.swap 1 2) using 1
  · ext i : 1
    fin_cases i <;> rfl
  · ext i : 1
    fin_cases i <;> rfl

end FurtherProofs.GraphManifold
