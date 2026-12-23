import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SplitWeb

/-!
# Webs in which columns are split off several times

The first columns of the square blocks of a web can be split off for one level of every block, or
for several levels. If two levels of a block are neighbours, then the web for both levels splits a
single column off the web for one of them.

## Main definitions

* `WebsterWilliamson.Web.middleWeb κ I J`: the web in which columns are split off for two levels.

## Main results

* `WebsterWilliamson.Web.isSplit_fromMiddleWeb`: a single column is split off.
* `WebsterWilliamson.Web.card_kernelWeb_edge_eq`: the size of its strand.
-/

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} {W : Web N}

section Refined

variable {V : Web N} {D : W.Edge → Set (Fin N)}

/-- A map to a web in which the strands are cut. -/
def Hom.toRefined (f : V.Hom W)
    (h : ∀ x i j, V.edge (f.edge x) i = V.edge (f.edge x) j → (i ∈ D x ↔ j ∈ D x)) :
    V.Hom (W.refined D) where
  vertex := f.vertex
  edge := f.edge
  left_vertex := f.left_vertex
  right_vertex := f.right_vertex
  vertex_eq := f.vertex_eq
  edge_eq x i j hij := (refinedBlocks_eq_iff _ _).2 ⟨f.edge_eq x i j hij, h x i j hij⟩

/-- The strands are cut in such a way that a single index is split off. -/
theorem isSplit_fromRefined {x : W.Edge} {p : Fin N}
    (h : ∀ i j, W.edge x i = W.edge x j → ((i ∈ D x ↔ j ∈ D x) ↔ (i = p ↔ j = p)))
    (h' : ∀ y ≠ x, ∀ i j, W.edge y i = W.edge y j → (i ∈ D y ↔ j ∈ D y)) :
    (W.fromRefined D).IsSplit x p where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  edge_eq hy i j hij := (refinedBlocks_eq_iff _ _).2 ⟨hij, h' _ hy i j hij⟩
  edge_eq_iff i j := by
    refine (refinedBlocks_eq_iff _ _).trans ?_
    have := h i j
    change W.edge x i = W.edge x j ∧ (i ∈ D x ↔ j ∈ D x) ↔ _
    grind

end Refined

variable {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {A B I J : ι → ℕ}

/-- The columns on an edge depend on the level of one letter. -/
theorem kernelColumns_congr {x : W.Edge} (h : ∀ t, W.right (κ t).vertex = x → I t = J t) :
    kernelColumns κ I x = kernelColumns κ J x := by
  refine Set.ext fun q ↦ exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [h t ht]

variable (κ I J) in
/-- The web in which the first columns of square blocks are split off twice. -/
abbrev middleWeb : Web N :=
  (kernelWeb κ I).refined (kernelColumns (W := W) κ J)

/-- The strands of the web in which the first columns are split off. -/
theorem kernelWeb_edge_eq_iff {x : W.Edge} {i j : Fin N} :
    (kernelWeb κ I).edge x i = (kernelWeb κ I).edge x j ↔
      W.edge x i = W.edge x j ∧ (i ∈ kernelColumns κ I x ↔ j ∈ kernelColumns κ I x) :=
  refinedBlocks_eq_iff _ _

/-- The strands of the web in which the first columns are split off twice. -/
theorem middleWeb_edge_eq_iff {x : W.Edge} {i j : Fin N} :
    (middleWeb κ I J).edge x i = (middleWeb κ I J).edge x j ↔
      (kernelWeb κ I).edge x i = (kernelWeb κ I).edge x j ∧
        (i ∈ kernelColumns κ J x ↔ j ∈ kernelColumns κ J x) :=
  refinedBlocks_eq_iff _ _

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

include hκ

/-- The columns for a level that has the values of two other levels. -/
theorem kernelColumns_eq_or (h : ∀ t, I t = A t ∨ I t = B t) (x : W.Edge) :
    kernelColumns κ I x = kernelColumns κ A x ∨ kernelColumns κ I x = kernelColumns κ B x := by
  by_cases hx : ∃ t, W.right (κ t).vertex = x
  · obtain ⟨t, rfl⟩ := hx
    refine (h t).imp (fun h ↦ kernelColumns_congr fun s hs ↦ ?_) fun h ↦
      kernelColumns_congr fun s hs ↦ ?_
    all_goals obtain rfl := hκ hs; exact h
  · exact .inl (kernelColumns_congr fun t ht ↦ (hx ⟨t, ht⟩).elim)

variable {t : ι}

/-- The columns of a square block that are split off. -/
theorem mem_kernelColumns_iff {q : Fin N} : q ∈ kernelColumns κ I (W.right (κ t).vertex) ↔
    ∃ j : Fin (m t), (j : ℕ) < I t ∧ (κ t).col j = q := by
  refine ⟨?_, fun h ↦ ⟨t, rfl, h⟩⟩
  rintro ⟨s, hs, h⟩
  obtain rfl := hκ hs
  exact h

variable {n : Fin (m t)}

/-- Neighbouring levels of a square block distinguish one column. -/
theorem mem_kernelColumns_iff_iff (h : A t = n ∧ B t = n + 1 ∨ A t = n + 1 ∧ B t = n)
    {i j : Fin N} (hij : i ∈ kernelColumns κ B (W.right (κ t).vertex) ↔
      j ∈ kernelColumns κ B (W.right (κ t).vertex)) :
    (i ∈ kernelColumns κ A (W.right (κ t).vertex) ↔
      j ∈ kernelColumns κ A (W.right (κ t).vertex)) ↔ (i = (κ t).col n ↔ j = (κ t).col n) := by
  have key {I J : ι → ℕ} (hI : I t = n) (hJ : J t = n + 1) (q : Fin N) :
      (q ∈ kernelColumns κ J (W.right (κ t).vertex) ↔
        q = (κ t).col n ∨ q ∈ kernelColumns κ I (W.right (κ t).vertex)) ∧
          (q = (κ t).col n → q ∉ kernelColumns κ I (W.right (κ t).vertex)) := by
    rw [mem_kernelColumns_iff hκ, mem_kernelColumns_iff hκ, hI, hJ]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      obtain h | h := Nat.lt_succ_iff_lt_or_eq.1 hj
      exacts [.inr ⟨j, h, rfl⟩, .inl (congrArg _ (Fin.ext h))]
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [⟨_, Nat.lt_succ_self _, rfl⟩, ⟨j, hj.trans (Nat.lt_succ_self _), rfl⟩]
    · rintro rfl ⟨j, hj, h⟩
      exact hj.ne congr(($((κ t).col.injective h) : ℕ))
  obtain ⟨hA, hB⟩ | ⟨hA, hB⟩ := h
  · have h₁ := key hA hB i
    have h₂ := key hA hB j
    grind
  · have h₁ := key hB hA i
    have h₂ := key hB hA j
    grind

section Split

variable (h : A t = n ∧ B t = n + 1 ∨ A t = n + 1 ∧ B t = n) (h' : ∀ s ≠ t, A s = B s)

include h h'

/-- The map from the web for two neighbouring levels splits off a column. -/
theorem isSplit_fromMiddleWeb : ((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A)).IsSplit
    (W.right (κ t).vertex) ((κ t).col n) := by
  refine isSplit_fromRefined (fun i j hij ↦ ?_) fun y hy i j hij ↦ ?_
  · exact mem_kernelColumns_iff_iff hκ h (kernelWeb_edge_eq_iff.1 hij).2
  · have e : kernelColumns κ A y = kernelColumns κ B y :=
      kernelColumns_congr fun s hs ↦ h' s fun e ↦ hy (by rw [← hs, e])
    exact e ▸ (kernelWeb_edge_eq_iff.1 hij).2

/-- The map from the web for several levels splits off a column. -/
theorem isSplit_fromRefined_middleWeb :
    ((middleWeb κ I B).fromRefined (kernelColumns (W := W) κ A)).IsSplit (W.right (κ t).vertex)
      ((κ t).col n) := by
  refine isSplit_fromRefined (fun i j hij ↦ ?_) fun y hy i j hij ↦ ?_
  · exact mem_kernelColumns_iff_iff hκ h (middleWeb_edge_eq_iff.1 hij).2
  · have e : kernelColumns κ A y = kernelColumns κ B y :=
      kernelColumns_congr fun s hs ↦ h' s fun e ↦ hy (by rw [← hs, e])
    exact e ▸ (middleWeb_edge_eq_iff.1 hij).2

end Split

section Card

variable {d : ℕ} (h : B t = n + 1 ∧ d = n ∨ B t = n ∧ d + 1 + n = m t)
  (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j))

include h hs

/-- The size of the strand from which a column is split off. -/
theorem card_kernelWeb_edge_eq :
    Fintype.card {q // (kernelWeb κ B).edge (W.right (κ t).vertex) q =
      (kernelWeb κ B).edge (W.right (κ t).vertex) ((κ t).col n)} = d + 1 := by
  have key (j : Fin (m t)) : (κ t).col j ∈ kernelColumns κ B (W.right (κ t).vertex) ↔
      (j : ℕ) < B t := by
    rw [mem_kernelColumns_iff hκ]
    refine ⟨?_, fun h ↦ ⟨j, h, rfl⟩⟩
    rintro ⟨i, hi, h⟩
    rwa [← (κ t).col.injective h]
  let f (j : {j : Fin (m t) // (j : ℕ) < B t ↔ (n : ℕ) < B t}) :
      {q // (kernelWeb κ B).edge (W.right (κ t).vertex) q =
        (kernelWeb κ B).edge (W.right (κ t).vertex) ((κ t).col n)} :=
    ⟨(κ t).col j, kernelWeb_edge_eq_iff.2 ⟨hs _ _, by rw [key, key]; exact j.2⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij ↦ Subtype.ext ((κ t).col.injective congr(($hij).1)), fun ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := kernelWeb_edge_eq_iff.1 hq
    obtain ⟨j, rfl⟩ := (κ t).exists_col n q h₁.symm
    exact ⟨⟨j, by rwa [key, key] at h₂⟩, rfl⟩
  rw [← Fintype.card_of_bijective hf, Fintype.card_subtype]
  obtain ⟨hB, rfl⟩ | ⟨hB, hd⟩ := h
  · rw [← Fin.card_Iic n]
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    rw [Finset.mem_filter_univ, Finset.mem_Iic, Fin.le_def]
    lia
  · have h : d + 1 = m t - n := by lia
    rw [h, ← Fin.card_Ici n]
    refine congrArg Finset.card (Finset.ext fun j ↦ ?_)
    rw [Finset.mem_filter_univ, Finset.mem_Ici, Fin.le_def]
    lia

/-- The size of the strand from which a column is split off, for several levels. -/
theorem card_middleWeb_edge_eq (hI : I t = B t) :
    Fintype.card {q // (middleWeb κ I B).edge (W.right (κ t).vertex) q =
      (middleWeb κ I B).edge (W.right (κ t).vertex) ((κ t).col n)} = d + 1 := by
  rw [← card_kernelWeb_edge_eq hκ (hI ▸ h) hs]
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun q ↦ middleWeb_edge_eq_iff.trans ?_)
  have e : kernelColumns κ B (W.right (κ t).vertex) = kernelColumns κ I (W.right (κ t).vertex) :=
    kernelColumns_congr fun s hs ↦ by rw [hκ hs, hI]
  rw [e]
  exact and_iff_left_of_imp fun h ↦ (kernelWeb_edge_eq_iff.1 h).2

end Card

end WebsterWilliamson.Web
