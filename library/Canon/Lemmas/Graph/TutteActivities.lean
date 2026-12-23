import Canon.Lemmas.Graph.TutteDeletionContraction
import Mathlib.Data.Finset.Max

/-!
# The Tutte polynomial: the spanning tree expansion

For a total order on the edges of a finite multigraph `G`, the Tutte polynomial is the sum of
`x ^ i * y ^ j` over the spanning trees `T` of `G` (the independent sets of edges of full rank,
when `G` is not connected), where `i` is the internal and `j` the external activity of `T`:
`tuttePolynomial_eq_sum_activities` and `tuttePolynomial_eq_sum_activities_of_connected`.

The proof works with rank functions of matroids on finite sets (`IsRankFunction`): the rank
generating sum `rankSum` and the sum over bases `activitySum` satisfy the same recursion at the
largest element `e` of the ground set. A loop gives the factor `y`, a coloop the factor `x`, and
otherwise both are the sum of the values for the deletion and for the contraction of `e`
(`rankSum_eq_activitySum`). The rank of a finite multigraph is such a rank function
(`isRankFunction_rank`).
-/

namespace Graph

section Rank

variable {α β : Type*} {G : Graph α β}

/-- A new edge raises the rank of a set of edges by at most one. -/
theorem rank_insert_le (hV : V(G).Finite) (A : Set β) (e : β) :
    G.rank (insert e A) ≤ G.rank A + 1 := by
  by_cases he : e ∈ E(G)
  · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
    by_cases hr : (G.restrict A).toSimpleGraph.Reachable ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩
    · rw [rank_insert_of_reachable huv hr]
      exact Nat.le_succ _
    · rw [rank_insert_of_not_reachable hV huv hr]
  · rw [rank_insert_of_notMem_edgeSet he]
    exact Nat.le_succ _

/-- An edge that does not raise the rank of a set of edges does not raise the rank of a larger
set: its ends are already joined by a path. -/
theorem rank_insert_eq_of_subset (hV : V(G).Finite) {A B : Set β} (hAB : A ⊆ B) {e : β}
    (h : G.rank (insert e A) = G.rank A) : G.rank (insert e B) = G.rank B := by
  by_cases he : e ∈ E(G)
  · obtain ⟨u, v, huv⟩ := exists_isLink_of_mem_edgeSet he
    have hr : (G.restrict A).toSimpleGraph.Reachable ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩ := by
      by_contra hr
      have h1 := rank_insert_of_not_reachable hV huv hr
      omega
    apply rank_insert_of_reachable huv
    exact reachable_toSimpleGraph_of_isLink_imp (G := G.restrict A) (K := G.restrict B)
      (fun e' x y hxy => by
        rw [restrict_isLink] at hxy ⊢
        exact ⟨hAB hxy.1, hxy.2⟩) _ _ _ _ hr
  · exact rank_insert_of_notMem_edgeSet he B

/-- In a connected finite multigraph a set of edges has full rank exactly when its spanning
subgraph is connected. -/
theorem rank_eq_rank_edgeSet_iff_of_connected (hV : V(G).Finite) (hc : G.numComponentsB = 1)
    (A : Set β) : G.rank A = G.rank E(G) ↔ (G.restrict A).numComponentsB = 1 := by
  have h1 := numComponents_restrict_le_ncard hV A
  have h5 := numComponents_restrict_le_ncard hV E(G)
  rw [restrict_self] at h5
  rw [rank_edgeSet, rank_eq_sub_numComponents]
  omega

end Rank

variable {β : Type*} [LinearOrder β]

/-- The axioms of the rank function of a matroid, on the finite subsets of `β`: the empty set has
rank zero, a new element raises the rank by zero or one, and an element that does not raise the
rank of a set does not raise the rank of a larger set. -/
def IsRankFunction (ρ : Finset β → ℕ) : Prop :=
  ρ ∅ = 0 ∧ (∀ A e, ρ A ≤ ρ (insert e A)) ∧ (∀ A e, ρ (insert e A) ≤ ρ A + 1) ∧
    ∀ A B e, A ⊆ B → ρ (insert e A) = ρ A → ρ (insert e B) = ρ B

namespace IsRankFunction

variable {ρ : Finset β → ℕ}

/-- A rank function is monotone. -/
theorem mono (h : IsRankFunction ρ) {A B : Finset β} (hAB : A ⊆ B) : ρ A ≤ ρ B := by
  have key : ∀ C : Finset β, ρ A ≤ ρ (A ∪ C) := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.union_insert]
      exact ih.trans (h.2.1 _ _)
  have h1 := key B
  rwa [Finset.union_eq_right.mpr hAB] at h1

/-- The rank of a set exceeds the rank of a subset by at most the number of new elements. -/
theorem le_add_card_sdiff (h : IsRankFunction ρ) {A B : Finset β} (hAB : A ⊆ B) :
    ρ B ≤ ρ A + (B \ A).card := by
  have key : ∀ C : Finset β, ρ (A ∪ C) ≤ ρ A + C.card := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.union_insert, Finset.card_insert_of_notMem ha]
      exact (h.2.2.1 _ _).trans (by omega)
  have h1 := key (B \ A)
  rwa [Finset.union_sdiff_of_subset hAB] at h1

/-- The rank of a set is at most its number of elements. -/
theorem le_card (h : IsRankFunction ρ) (A : Finset β) : ρ A ≤ A.card := by
  have h1 := h.le_add_card_sdiff (Finset.empty_subset A)
  rwa [h.1, Finset.sdiff_empty, Nat.zero_add] at h1

/-- A subset of an independent set is independent. -/
theorem eq_card_of_subset (h : IsRankFunction ρ) {S T : Finset β} (hST : S ⊆ T)
    (hT : ρ T = T.card) : ρ S = S.card := by
  have h1 := h.le_add_card_sdiff hST
  have h2 := h.le_card S
  have h3 : (T \ S).card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hST
  omega

/-- A new element raises the rank by zero or by one. -/
theorem insert_eq_or (h : IsRankFunction ρ) (A : Finset β) (e : β) :
    ρ (insert e A) = ρ A ∨ ρ (insert e A) = ρ A + 1 := by
  have h1 := h.2.1 A e
  have h2 := h.2.2.1 A e
  omega

/-- Adding elements each of which does not raise the rank does not raise the rank. -/
theorem union_eq_of_forall_insert_eq (h : IsRankFunction ρ) {A B : Finset β}
    (hB : ∀ f ∈ B, ρ (insert f A) = ρ A) : ρ (A ∪ B) = ρ A := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have ih' := ih fun f hf => hB f (Finset.mem_insert_of_mem hf)
    rw [Finset.union_insert, h.2.2.2 A (A ∪ s) a Finset.subset_union_left
      (hB a (Finset.mem_insert_self a s)), ih']

/-- An element of positive rank lies in every set of positive rank containing it. -/
theorem one_le_insert (h : IsRankFunction ρ) {e : β} (he : ρ {e} = 1) (A : Finset β) :
    1 ≤ ρ (insert e A) := by
  have h1 := h.mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self e A))
  omega

/-- Contraction of an element that is not a loop: `A ↦ ρ (A ∪ {e}) - 1` is a rank function. -/
theorem contract (h : IsRankFunction ρ) {e : β} (he : ρ {e} = 1) :
    IsRankFunction fun A => ρ (insert e A) - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ρ (insert e ∅) - 1 = 0
    rw [show insert e (∅ : Finset β) = {e} from rfl, he]
  · intro A f
    show ρ (insert e A) - 1 ≤ ρ (insert e (insert f A)) - 1
    rw [Finset.insert_comm]
    exact Nat.sub_le_sub_right (h.2.1 _ _) 1
  · intro A f
    show ρ (insert e (insert f A)) - 1 ≤ ρ (insert e A) - 1 + 1
    rw [Finset.insert_comm]
    have h1 := h.2.2.1 (insert e A) f
    have h2 := h.one_le_insert he A
    omega
  · intro A B f hAB hf
    show ρ (insert e (insert f B)) - 1 = ρ (insert e B) - 1
    have hf' : ρ (insert e (insert f A)) - 1 = ρ (insert e A) - 1 := hf
    rw [Finset.insert_comm] at hf' ⊢
    have h1 := h.one_le_insert he A
    have h2 := h.2.1 (insert e A) f
    have e1 : ρ (insert f (insert e A)) = ρ (insert e A) := by omega
    rw [h.2.2.2 (insert e A) (insert e B) f (Finset.insert_subset_insert e hAB) e1]

/-- The fundamental circuit of an element that is not a loop: if `T` is independent, `e ∉ T` does
not raise the rank of `T` and `e` is not a loop, then some `f ∈ T` can be exchanged for `e`
without lowering the rank. -/
theorem exists_mem_erase_eq (h : IsRankFunction ρ) {T : Finset β} {e : β} (heT : e ∉ T)
    (hT : ρ T = T.card) (he : ρ {e} = 1) (hins : ρ (insert e T) = ρ T) :
    ∃ f ∈ T, ρ ((insert e T).erase f) = ρ T := by
  have hne : (T.powerset.filter fun S => ρ (insert e S) = ρ S).Nonempty :=
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr subset_rfl, hins⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hST, hSe⟩ := hS
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [show insert e (∅ : Finset β) = {e} from rfl, he, h.1] at hSe
    exact one_ne_zero hSe
  obtain ⟨f, hfS⟩ := hSne
  have hfT := hST hfS
  have hfe : f ≠ e := fun h' => heT (h' ▸ hfT)
  refine ⟨f, hfT, ?_⟩
  have hsub : S.erase f ⊆ T := (Finset.erase_subset f S).trans hST
  have hS' : ρ (insert e (S.erase f)) ≠ ρ (S.erase f) := by
    intro h'
    have h1 := hmin (S.erase f) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, h'⟩)
    have h2 := Finset.card_erase_lt_of_mem hfS
    omega
  have hSind : ρ S = S.card := h.eq_card_of_subset hST hT
  have hSeind : ρ (S.erase f) = (S.erase f).card := h.eq_card_of_subset hsub hT
  have hcard : (S.erase f).card + 1 = S.card := Finset.card_erase_add_one hfS
  have h3 := h.insert_eq_or (S.erase f) e
  have h4 : insert f (insert e (S.erase f)) = insert e S := by
    rw [Finset.insert_comm, Finset.insert_erase hfS]
  have h5 : ρ (insert f (insert e (S.erase f))) = ρ (insert e (S.erase f)) := by
    rw [h4, hSe]
    omega
  have hsub' : insert e (S.erase f) ⊆ (insert e T).erase f := by
    intro a ha
    rw [Finset.mem_insert, Finset.mem_erase] at ha
    rw [Finset.mem_erase, Finset.mem_insert]
    rcases ha with rfl | ⟨haf, haS⟩
    · exact ⟨fun h' => hfe h'.symm, Or.inl rfl⟩
    · exact ⟨haf, Or.inr (hST haS)⟩
  have h6 := h.2.2.2 _ _ f hsub' h5
  rw [Finset.insert_erase (Finset.mem_insert_of_mem hfT)] at h6
  rw [← h6, hins]

/-- If `e` is not a coloop of `E₀ ∪ {e}` and `T ∪ {e}` is a basis of it, then some `f ∈ E₀` can
be exchanged for `e`. -/
theorem exists_mem_insert_eq (h : IsRankFunction ρ) {E₀ T : Finset β} {e : β} (hT : T ⊆ E₀)
    (hE : ρ (insert e E₀) = ρ E₀) (hb : ρ (insert e T) = ρ (insert e E₀))
    (hc : T.card + 1 = ρ (insert e E₀)) : ∃ f ∈ E₀, ρ (insert f T) = ρ (insert e E₀) := by
  by_contra hcon
  have h1 := h.le_card T
  have h2 := h.2.2.1 T e
  have hall : ∀ f ∈ E₀, ρ (insert f T) = ρ T := fun f hf => by
    have h3 : ρ (insert f T) ≠ ρ (insert e E₀) := fun h' => hcon ⟨f, hf, h'⟩
    have h4 := h.insert_eq_or T f
    omega
  have h5 := h.union_eq_of_forall_insert_eq hall
  rw [Finset.union_eq_right.mpr hT] at h5
  omega

end IsRankFunction

/-- The internally active elements of a subset `T` of `E`, for a rank function `ρ` and the order
of `β`: the `g ∈ T` that are least among the `f ∈ E` for which `T - g + f` has full rank. -/
def internallyActive (ρ : Finset β → ℕ) (E T : Finset β) : Finset β :=
  T.filter fun g => ∀ f ∈ E, ρ (insert f (T.erase g)) = ρ E → g ≤ f

/-- The externally active elements of a subset `T` of `E`, for a rank function `ρ` and the order
of `β`: the `g ∈ E \ T` that are least among `g` and the `f ∈ T` for which `T + g - f` has full
rank. -/
def externallyActive (ρ : Finset β → ℕ) (E T : Finset β) : Finset β :=
  (E \ T).filter fun g => ∀ f ∈ T, ρ ((insert g T).erase f) = ρ E → g ≤ f

section Activities

variable {ρ : Finset β → ℕ} {E₀ T : Finset β} {e : β}

/-- The largest element of the ground set plays no part in the internal activity of a set that
does not contain it, when it does not raise the rank of the ground set. -/
theorem internallyActive_insert_of_subset (hT : T ⊆ E₀) (hlt : ∀ f ∈ E₀, f < e)
    (hE : ρ (insert e E₀) = ρ E₀) :
    internallyActive ρ (insert e E₀) T = internallyActive ρ E₀ T := by
  unfold internallyActive
  apply Finset.filter_congr
  intro g hg
  rw [hE]
  constructor
  · intro H f hf
    exact H f (Finset.mem_insert_of_mem hf)
  · intro H f hf
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · intro _
      exact (hlt g (hT hg)).le
    · exact H f hf'

/-- The external activity of a set not containing the largest element `e` of the ground set, when
`e` can be exchanged for an element of the set: `e` is not active. -/
theorem externallyActive_insert_of_exists (hT : T ⊆ E₀) (hlt : ∀ f ∈ E₀, f < e)
    (hE : ρ (insert e E₀) = ρ E₀) (hex : ∃ f ∈ T, ρ ((insert e T).erase f) = ρ E₀) :
    externallyActive ρ (insert e E₀) T = externallyActive ρ E₀ T := by
  have heT : e ∉ T := fun h' => lt_irrefl e (hlt e (hT h'))
  unfold externallyActive
  rw [Finset.insert_sdiff_of_notMem _ heT, Finset.filter_insert, hE, if_neg]
  intro H
  obtain ⟨f, hfT, hf⟩ := hex
  exact absurd (H f hfT hf) (not_le.mpr (hlt f (hT hfT)))

/-- The external activity of a set not containing the largest element `e` of the ground set, when
`e` cannot be exchanged for any element of the set: `e` is active. -/
theorem externallyActive_insert_of_forall (hT : T ⊆ E₀) (hlt : ∀ f ∈ E₀, f < e)
    (hE : ρ (insert e E₀) = ρ E₀) (hall : ∀ f ∈ T, ρ ((insert e T).erase f) ≠ ρ E₀) :
    externallyActive ρ (insert e E₀) T = insert e (externallyActive ρ E₀ T) := by
  have heT : e ∉ T := fun h' => lt_irrefl e (hlt e (hT h'))
  unfold externallyActive
  rw [Finset.insert_sdiff_of_notMem _ heT, Finset.filter_insert, hE, if_pos]
  intro f hfT hf
  exact absurd hf (hall f hfT)

/-- The external activity of a set containing the largest element `e` of the ground set is the
external activity of the rest for the contracted rank function. -/
theorem externallyActive_insert_insert (h : IsRankFunction ρ) (he : ρ {e} = 1) (hT : T ⊆ E₀)
    (hlt : ∀ f ∈ E₀, f < e) :
    externallyActive ρ (insert e E₀) (insert e T) =
      externallyActive (fun A => ρ (insert e A) - 1) E₀ T := by
  have heE : e ∉ E₀ := fun h' => lt_irrefl e (hlt e h')
  unfold externallyActive
  rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem heE]
  apply Finset.filter_congr
  intro g hg
  have hgE : g ∈ E₀ := (Finset.mem_sdiff.mp hg).1
  have h1 := h.one_le_insert he E₀
  have key : ∀ f ∈ T, (insert g (insert e T)).erase f = insert e ((insert g T).erase f) := by
    intro f hfT
    have hef : e ≠ f := fun h' => heE (h' ▸ hT hfT)
    rw [Finset.insert_comm, Finset.erase_insert_of_ne hef]
  constructor
  · intro H f hfT hf
    have h2 := h.one_le_insert he ((insert g T).erase f)
    apply H f (Finset.mem_insert_of_mem hfT)
    rw [key f hfT]
    have hf' : ρ (insert e ((insert g T).erase f)) - 1 = ρ (insert e E₀) - 1 := hf
    omega
  · intro H f hf
    rcases Finset.mem_insert.mp hf with rfl | hfT
    · intro _
      exact (hlt g hgE).le
    · intro hf'
      rw [key f hfT] at hf'
      apply H f hfT
      show ρ (insert e ((insert g T).erase f)) - 1 = ρ (insert e E₀) - 1
      rw [hf']

/-- The internal activity of a set containing the largest element `e` of the ground set: apart
from `e` itself it is the internal activity of the rest for the contracted rank function. -/
theorem filter_internallyActive_insert_insert (h : IsRankFunction ρ) (he : ρ {e} = 1)
    (hT : T ⊆ E₀) (hlt : ∀ f ∈ E₀, f < e) :
    (T.filter fun g => ∀ f ∈ insert e E₀, ρ (insert f ((insert e T).erase g)) = ρ (insert e E₀) →
      g ≤ f) = internallyActive (fun A => ρ (insert e A) - 1) E₀ T := by
  have heE : e ∉ E₀ := fun h' => lt_irrefl e (hlt e h')
  unfold internallyActive
  apply Finset.filter_congr
  intro g hg
  have hgE : g ∈ E₀ := hT hg
  have heg : e ≠ g := fun h' => heE (h' ▸ hgE)
  have h1 := h.one_le_insert he E₀
  have key : ∀ f, insert f ((insert e T).erase g) = insert e (insert f (T.erase g)) := by
    intro f
    rw [Finset.erase_insert_of_ne heg, Finset.insert_comm]
  constructor
  · intro H f hfE hf
    have h2 := h.one_le_insert he (insert f (T.erase g))
    apply H f (Finset.mem_insert_of_mem hfE)
    rw [key f]
    have hf' : ρ (insert e (insert f (T.erase g))) - 1 = ρ (insert e E₀) - 1 := hf
    omega
  · intro H f hf
    rcases Finset.mem_insert.mp hf with rfl | hfE
    · intro _
      exact (hlt g hgE).le
    · intro hf'
      rw [key f] at hf'
      apply H f hfE
      show ρ (insert e (insert f (T.erase g))) - 1 = ρ (insert e E₀) - 1
      rw [hf']

/-- The internal activity of a set containing the largest element `e` of the ground set, when `e`
can be exchanged for another element of the ground set: `e` is not active. -/
theorem internallyActive_insert_insert_of_exists (h : IsRankFunction ρ) (he : ρ {e} = 1)
    (hT : T ⊆ E₀) (hlt : ∀ f ∈ E₀, f < e)
    (hex : ∃ f ∈ E₀, ρ (insert f T) = ρ (insert e E₀)) :
    internallyActive ρ (insert e E₀) (insert e T) =
      internallyActive (fun A => ρ (insert e A) - 1) E₀ T := by
  have heT : e ∉ T := fun h' => lt_irrefl e (hlt e (hT h'))
  rw [← filter_internallyActive_insert_insert h he hT hlt]
  unfold internallyActive
  rw [Finset.filter_insert, if_neg]
  intro H
  obtain ⟨f, hfE, hf⟩ := hex
  have h1 := H f (Finset.mem_insert_of_mem hfE)
  rw [Finset.erase_insert heT] at h1
  exact absurd (h1 hf) (not_le.mpr (hlt f hfE))

/-- The internal activity of a set containing the largest element `e` of the ground set, when `e`
cannot be exchanged for any other element of the ground set: `e` is active. -/
theorem internallyActive_insert_insert_of_forall (h : IsRankFunction ρ) (he : ρ {e} = 1)
    (hT : T ⊆ E₀) (hlt : ∀ f ∈ E₀, f < e)
    (hall : ∀ f ∈ E₀, ρ (insert f T) ≠ ρ (insert e E₀)) :
    internallyActive ρ (insert e E₀) (insert e T) =
      insert e (internallyActive (fun A => ρ (insert e A) - 1) E₀ T) := by
  have heT : e ∉ T := fun h' => lt_irrefl e (hlt e (hT h'))
  rw [← filter_internallyActive_insert_insert h he hT hlt]
  unfold internallyActive
  rw [Finset.filter_insert, if_pos]
  intro f hf
  rcases Finset.mem_insert.mp hf with rfl | hfE
  · intro _
    exact le_rfl
  · intro hf'
    rw [Finset.erase_insert heT] at hf'
    exact absurd hf' (hall f hfE)

end Activities

section Sums

variable {R : Type*} [CommRing R] {ρ : Finset β → ℕ} {E₀ : Finset β} {e : β}

/-- The rank generating sum `∑ (x - 1) ^ (ρ E - ρ A) * (y - 1) ^ (|A| - ρ A)` over the subsets
`A` of `E`. -/
def rankSum (ρ : Finset β → ℕ) (E : Finset β) (x y : R) : R :=
  ∑ A ∈ E.powerset, (x - 1) ^ (ρ E - ρ A) * (y - 1) ^ (A.card - ρ A)

/-- The sum of `x ^ i * y ^ j` over the bases `T` of `E` (independent sets of full rank), with `i`
the number of internally and `j` the number of externally active elements of `T`. -/
def activitySum (ρ : Finset β → ℕ) (E : Finset β) (x y : R) : R :=
  ∑ T ∈ E.powerset.filter (fun T => ρ T = ρ E ∧ T.card = ρ E),
    x ^ (internallyActive ρ E T).card * y ^ (externallyActive ρ E T).card

/-- A sum over the subsets of `E₀ ∪ {e}` with a property splits into the subsets of `E₀` and the
subsets of `E₀` with `e` added. -/
theorem sum_filter_powerset_insert {M : Type*} [AddCommMonoid M] (he : e ∉ E₀)
    (p : Finset β → Prop) [DecidablePred p] (g : Finset β → M) :
    ∑ T ∈ (insert e E₀).powerset.filter p, g T =
      ∑ T ∈ E₀.powerset.filter p, g T +
        ∑ T ∈ E₀.powerset.filter (fun T => p (insert e T)), g (insert e T) := by
  rw [Finset.sum_filter, Finset.sum_powerset_insert he, Finset.sum_filter, Finset.sum_filter]

/-- A loop does not change the rank of any set. -/
theorem IsRankFunction.insert_eq_of_loop (h : IsRankFunction ρ) (hl : ρ {e} = 0)
    (A : Finset β) : ρ (insert e A) = ρ A :=
  h.2.2.2 ∅ A e (Finset.empty_subset A)
    (by rw [show insert e (∅ : Finset β) = {e} from rfl, hl, h.1])

/-- The rank generating sum gains the factor `y` from a loop. -/
theorem rankSum_insert_of_loop (h : IsRankFunction ρ) (he : e ∉ E₀) (hl : ρ {e} = 0)
    (x y : R) : rankSum ρ (insert e E₀) x y = y * rankSum ρ E₀ x y := by
  unfold rankSum
  rw [Finset.sum_powerset_insert he, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have heA : e ∉ A := fun h' => he (Finset.mem_powerset.mp hA h')
  have h1 := h.le_card A
  rw [h.insert_eq_of_loop hl E₀, h.insert_eq_of_loop hl A, Finset.card_insert_of_notMem heA,
    show A.card + 1 - ρ A = A.card - ρ A + 1 by omega, pow_succ]
  ring

/-- The sum over the bases gains the factor `y` from a loop that is the largest element: the
loop lies in no basis and is externally active for every basis. -/
theorem activitySum_insert_of_loop (h : IsRankFunction ρ) (hlt : ∀ f ∈ E₀, f < e)
    (hl : ρ {e} = 0) (x y : R) :
    activitySum ρ (insert e E₀) x y = y * activitySum ρ E₀ x y := by
  have he : e ∉ E₀ := fun h' => lt_irrefl e (hlt e h')
  unfold activitySum
  rw [sum_filter_powerset_insert he]
  have h2 : ∑ T ∈ E₀.powerset.filter (fun T => ρ (insert e T) = ρ (insert e E₀) ∧
      (insert e T).card = ρ (insert e E₀)),
      x ^ (internallyActive ρ (insert e E₀) (insert e T)).card *
        y ^ (externallyActive ρ (insert e E₀) (insert e T)).card = 0 := by
    apply Finset.sum_eq_zero
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTE, hρ, hc⟩ := hT
    have heT : e ∉ T := fun h' => he (hTE h')
    have h3 := h.le_card T
    rw [h.insert_eq_of_loop hl T] at hρ
    rw [Finset.card_insert_of_notMem heT] at hc
    exfalso
    omega
  rw [h2, add_zero, Finset.mul_sum, h.insert_eq_of_loop hl E₀]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTE, hρ, hc⟩ := hT
  have hall : ∀ f ∈ T, ρ ((insert e T).erase f) ≠ ρ E₀ := by
    intro f hfT
    have hef : e ≠ f := fun h' => he (h' ▸ hTE hfT)
    rw [Finset.erase_insert_of_ne hef, h.insert_eq_of_loop hl]
    have h3 := h.le_card (T.erase f)
    have h4 := Finset.card_erase_lt_of_mem hfT
    omega
  have hmem : e ∉ externallyActive ρ E₀ T := fun h' =>
    he (Finset.mem_sdiff.mp (Finset.mem_filter.mp h').1).1
  rw [internallyActive_insert_of_subset hTE hlt (h.insert_eq_of_loop hl E₀),
    externallyActive_insert_of_forall hTE hlt (h.insert_eq_of_loop hl E₀) hall,
    Finset.card_insert_of_notMem hmem, pow_succ]
  ring

/-- The part of the rank generating sum over the sets containing an element `e` that is not a
loop is the rank generating sum of the contraction. -/
theorem sum_rank_insert (h : IsRankFunction ρ) (he : e ∉ E₀) (hn : ρ {e} = 1) (x y : R) :
    ∑ A ∈ E₀.powerset, (x - 1) ^ (ρ (insert e E₀) - ρ (insert e A)) *
        (y - 1) ^ ((insert e A).card - ρ (insert e A)) =
      rankSum (fun A => ρ (insert e A) - 1) E₀ x y := by
  unfold rankSum
  apply Finset.sum_congr rfl
  intro A hA
  have heA : e ∉ A := fun h' => he (Finset.mem_powerset.mp hA h')
  have h1 := h.one_le_insert hn A
  have h2 := h.one_le_insert hn E₀
  rw [Finset.card_insert_of_notMem heA]
  show _ = (x - 1) ^ (ρ (insert e E₀) - 1 - (ρ (insert e A) - 1)) *
    (y - 1) ^ (A.card - (ρ (insert e A) - 1))
  rw [show ρ (insert e E₀) - 1 - (ρ (insert e A) - 1) = ρ (insert e E₀) - ρ (insert e A) by omega,
    show A.card - (ρ (insert e A) - 1) = A.card + 1 - ρ (insert e A) by omega]

/-- Deletion and contraction for the rank generating sum at an element that is neither a loop nor
a coloop. -/
theorem rankSum_insert_of_ordinary (h : IsRankFunction ρ) (he : e ∉ E₀) (hn : ρ {e} = 1)
    (hE : ρ (insert e E₀) = ρ E₀) (x y : R) :
    rankSum ρ (insert e E₀) x y =
      rankSum ρ E₀ x y + rankSum (fun A => ρ (insert e A) - 1) E₀ x y := by
  rw [← sum_rank_insert h he hn, rankSum, Finset.sum_powerset_insert he, hE, rankSum]

/-- The rank generating sum gains the factor `x` from a coloop. -/
theorem rankSum_insert_of_coloop (h : IsRankFunction ρ) (he : e ∉ E₀) (hn : ρ {e} = 1)
    (hE : ρ (insert e E₀) ≠ ρ E₀) (x y : R) :
    rankSum ρ (insert e E₀) x y = x * rankSum (fun A => ρ (insert e A) - 1) E₀ x y := by
  have hE' := h.insert_eq_or E₀ e
  have hA : ∀ A ⊆ E₀, ρ (insert e A) = ρ A + 1 := fun A hA => by
    have h1 := h.insert_eq_or A e
    have h2 : ρ (insert e A) ≠ ρ A := fun h' => hE (h.2.2.2 A E₀ e hA h')
    omega
  have key : ∑ A ∈ E₀.powerset, (x - 1) ^ (ρ (insert e E₀) - ρ A) * (y - 1) ^ (A.card - ρ A) =
      (x - 1) * rankSum (fun A => ρ (insert e A) - 1) E₀ x y := by
    unfold rankSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A hAm
    have hAE := Finset.mem_powerset.mp hAm
    have h1 := hA A hAE
    have h2 := h.mono hAE
    show _ = (x - 1) * ((x - 1) ^ (ρ (insert e E₀) - 1 - (ρ (insert e A) - 1)) *
      (y - 1) ^ (A.card - (ρ (insert e A) - 1)))
    rw [show ρ (insert e E₀) - ρ A = ρ (insert e E₀) - 1 - (ρ (insert e A) - 1) + 1 by omega,
      show A.card - (ρ (insert e A) - 1) = A.card - ρ A by omega, pow_succ]
    ring
  rw [rankSum, Finset.sum_powerset_insert he, key, sum_rank_insert h he hn]
  ring

/-- The part of the sum over the bases containing the largest element `e`, not a loop: it is the
sum over the bases of the contraction, with the factor `x` when `e` is a coloop. -/
theorem sum_activity_insert (h : IsRankFunction ρ) (hn : ρ {e} = 1) (hlt : ∀ f ∈ E₀, f < e)
    (x y : R) :
    ∑ T ∈ E₀.powerset.filter (fun T => ρ (insert e T) = ρ (insert e E₀) ∧
        (insert e T).card = ρ (insert e E₀)),
        x ^ (internallyActive ρ (insert e E₀) (insert e T)).card *
          y ^ (externallyActive ρ (insert e E₀) (insert e T)).card =
      (if ρ (insert e E₀) = ρ E₀ then 1 else x) *
        activitySum (fun A => ρ (insert e A) - 1) E₀ x y := by
  have he : e ∉ E₀ := fun h' => lt_irrefl e (hlt e h')
  have h1 := h.one_le_insert hn E₀
  have hfilter : (E₀.powerset.filter fun T => ρ (insert e T) = ρ (insert e E₀) ∧
      (insert e T).card = ρ (insert e E₀)) =
      E₀.powerset.filter (fun T => ρ (insert e T) - 1 = ρ (insert e E₀) - 1 ∧
        T.card = ρ (insert e E₀) - 1) := by
    apply Finset.filter_congr
    intro T hT
    have heT : e ∉ T := fun h' => he (Finset.mem_powerset.mp hT h')
    have h2 := h.one_le_insert hn T
    rw [Finset.card_insert_of_notMem heT]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨a, b⟩
      exact ⟨by omega, by omega⟩
  rw [hfilter]
  unfold activitySum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTE, hρ, hc⟩ := hT
  have heT : e ∉ T := fun h' => he (hTE h')
  have h2 := h.one_le_insert hn T
  rw [externallyActive_insert_insert h hn hTE hlt]
  split_ifs with hE
  · rw [internallyActive_insert_insert_of_exists h hn hTE hlt
      (h.exists_mem_insert_eq hTE hE (by omega) (by omega)), one_mul]
  · have hall : ∀ f ∈ E₀, ρ (insert f T) ≠ ρ (insert e E₀) := by
      intro f hfE h'
      have h3 := h.mono (Finset.insert_subset hfE hTE)
      have h4 := h.insert_eq_or E₀ e
      omega
    have hmem : e ∉ internallyActive (fun A => ρ (insert e A) - 1) E₀ T := fun h' =>
      heT (Finset.mem_filter.mp h').1
    rw [internallyActive_insert_insert_of_forall h hn hTE hlt hall,
      Finset.card_insert_of_notMem hmem, pow_succ]
    ring

/-- The part of the sum over the bases not containing the largest element `e`, when `e` is
neither a loop nor a coloop: the sum over the bases of the deletion. -/
theorem sum_activity_of_ordinary (h : IsRankFunction ρ) (hn : ρ {e} = 1)
    (hlt : ∀ f ∈ E₀, f < e) (hE : ρ (insert e E₀) = ρ E₀) (x y : R) :
    ∑ T ∈ E₀.powerset.filter (fun T => ρ T = ρ (insert e E₀) ∧ T.card = ρ (insert e E₀)),
        x ^ (internallyActive ρ (insert e E₀) T).card *
          y ^ (externallyActive ρ (insert e E₀) T).card = activitySum ρ E₀ x y := by
  have he : e ∉ E₀ := fun h' => lt_irrefl e (hlt e h')
  unfold activitySum
  rw [hE]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  obtain ⟨hTE, hρ, hc⟩ := hT
  have heT : e ∉ T := fun h' => he (hTE h')
  have hins : ρ (insert e T) = ρ T := by
    have h1 := h.2.1 T e
    have h2 := h.mono (Finset.insert_subset_insert e hTE)
    omega
  obtain ⟨f, hfT, hf⟩ := h.exists_mem_erase_eq heT (by omega) hn hins
  rw [internallyActive_insert_of_subset hTE hlt hE,
    externallyActive_insert_of_exists hTE hlt hE ⟨f, hfT, by omega⟩]

/-- No basis avoids a coloop. -/
theorem sum_activity_of_coloop (h : IsRankFunction ρ) (hE : ρ (insert e E₀) ≠ ρ E₀)
    (g : Finset β → R) :
    ∑ T ∈ E₀.powerset.filter (fun T => ρ T = ρ (insert e E₀) ∧ T.card = ρ (insert e E₀)),
      g T = 0 := by
  apply Finset.sum_eq_zero
  intro T hT
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have h1 := h.mono hT.1
  have h2 := h.insert_eq_or E₀ e
  exfalso
  omega

/-- The rank generating sum of a rank function is the sum over its bases of `x ^ i * y ^ j`, with
`i` the internal and `j` the external activity of the basis, for any total order of the ground
set. -/
theorem rankSum_eq_activitySum (x y : R) (E : Finset β) :
    ∀ ρ : Finset β → ℕ, IsRankFunction ρ → rankSum ρ E x y = activitySum ρ E x y := by
  induction E using Finset.induction_on_max with
  | empty =>
    intro ρ h
    have hf : (∅ : Finset β).powerset.filter (fun T => ρ T = ρ ∅ ∧ T.card = ρ ∅) = {∅} := by
      rw [Finset.powerset_empty, Finset.filter_singleton, if_pos]
      exact ⟨rfl, by rw [Finset.card_empty, h.1]⟩
    rw [rankSum, activitySum, hf, Finset.powerset_empty, Finset.sum_singleton,
      Finset.sum_singleton]
    simp [internallyActive, externallyActive]
  | insert e E₀ hlt ih =>
    intro ρ h
    have he : e ∉ E₀ := fun h' => lt_irrefl e (hlt e h')
    rcases h.insert_eq_or ∅ e with hl | hn
    · have hl' : ρ {e} = 0 := by
        rw [show ({e} : Finset β) = insert e ∅ from rfl, hl, h.1]
      rw [rankSum_insert_of_loop h he hl', activitySum_insert_of_loop h hlt hl', ih ρ h]
    · have hn' : ρ {e} = 1 := by
        rw [show ({e} : Finset β) = insert e ∅ from rfl, hn, h.1]
      by_cases hE : ρ (insert e E₀) = ρ E₀
      · rw [rankSum_insert_of_ordinary h he hn' hE, activitySum,
          sum_filter_powerset_insert he, sum_activity_of_ordinary h hn' hlt hE,
          sum_activity_insert h hn' hlt, if_pos hE, one_mul, ih ρ h, ih _ (h.contract hn')]
      · rw [rankSum_insert_of_coloop h he hn' hE, activitySum,
          sum_filter_powerset_insert he, sum_activity_of_coloop h hE,
          sum_activity_insert h hn' hlt, if_neg hE, zero_add, ih _ (h.contract hn')]

end Sums

section GraphRank

variable {α : Type*} {G : Graph α β}

open MvPolynomial

/-- The rank of a finite multigraph, on finite sets of edges, satisfies the axioms of the rank
function of a matroid. -/
theorem isRankFunction_rank (hV : V(G).Finite) :
    IsRankFunction fun A : Finset β => G.rank (A : Set β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show G.rank ((∅ : Finset β) : Set β) = 0
    rw [Finset.coe_empty]
    exact rank_empty_eq_zero G
  · intro A e
    show G.rank (A : Set β) ≤ G.rank ((insert e A : Finset β) : Set β)
    rw [Finset.coe_insert]
    exact rank_le_rank_of_subset hV (Set.subset_insert e _)
  · intro A e
    show G.rank ((insert e A : Finset β) : Set β) ≤ G.rank (A : Set β) + 1
    rw [Finset.coe_insert]
    exact rank_insert_le hV _ e
  · intro A B e hAB hA
    show G.rank ((insert e B : Finset β) : Set β) = G.rank (B : Set β)
    have hA' : G.rank ((insert e A : Finset β) : Set β) = G.rank (A : Set β) := hA
    rw [Finset.coe_insert] at hA' ⊢
    exact rank_insert_eq_of_subset hV (Finset.coe_subset.mpr hAB) hA'

/-- The spanning tree expansion of the Tutte polynomial of a finite multigraph whose edges are
totally ordered: the sum, over the sets `T` of edges that are independent of full rank (the
spanning trees of a connected graph), of `x ^ i * y ^ j`, where `i` is the number of internally
active edges of `T` (the `g ∈ T` that are least among the edges `f` with `T - g + f` of full
rank) and `j` the number of externally active edges (the `g ∉ T` that are less than every
`f ∈ T` with `T + g - f` of full rank). -/
theorem tuttePolynomial_eq_sum_activities (hV : V(G).Finite) (hE : E(G).Finite) :
    G.tuttePolynomialB =
      ∑ T ∈ hE.toFinset.powerset.filter (fun T : Finset β =>
          G.rank (T : Set β) = G.rank E(G) ∧ T.card = G.rank E(G)),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (T.filter fun g => ∀ f ∈ hE.toFinset,
            G.rank ((insert f (T.erase g) : Finset β) : Set β) = G.rank E(G) → g ≤ f).card *
          X 1 ^ ((hE.toFinset \ T).filter fun g => ∀ f ∈ T,
            G.rank (((insert g T).erase f : Finset β) : Set β) = G.rank E(G) → g ≤ f).card := by
  have h := isRankFunction_rank (G := G) hV
  have key := rankSum_eq_activitySum (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) hE.toFinset _ h
  have hcoe : ((hE.toFinset : Finset β) : Set β) = E(G) := hE.coe_toFinset
  rw [tuttePolynomial_eq_sum hV hE]
  unfold rankSum activitySum internallyActive externallyActive at key
  simp only [hcoe] at key
  rw [← key]
  apply Finset.sum_congr rfl
  intro A hA
  have hAE : (A : Set β) ⊆ E(G) := by
    rw [← hcoe]
    exact Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)
  rw [nullity, Set.inter_eq_self_of_subset_right hAE, Set.ncard_coe_finset]

/-- The spanning tree expansion of the Tutte polynomial of a connected finite multigraph whose
edges are totally ordered: the sum over the spanning trees `T` (the sets of `|V| - 1` edges with
connected spanning subgraph) of `x ^ i * y ^ j`, where `i` is the number of `g ∈ T` that are
least among the edges `f` with `T - g + f` connected, and `j` the number of `g ∉ T` that are less
than every `f ∈ T` with `T + g - f` connected. -/
theorem tuttePolynomial_eq_sum_activities_of_connected (hV : V(G).Finite) (hE : E(G).Finite)
    (hc : G.numComponentsB = 1) :
    G.tuttePolynomialB =
      ∑ T ∈ hE.toFinset.powerset.filter (fun T : Finset β =>
          (G.restrict (T : Set β)).numComponentsB = 1 ∧ T.card + 1 = V(G).ncard),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (T.filter fun g => ∀ f ∈ hE.toFinset,
            (G.restrict ((insert f (T.erase g) : Finset β) : Set β)).numComponentsB = 1 →
              g ≤ f).card *
          X 1 ^ ((hE.toFinset \ T).filter fun g => ∀ f ∈ T,
            (G.restrict (((insert g T).erase f : Finset β) : Set β)).numComponentsB = 1 →
              g ≤ f).card := by
  have hr : G.rank E(G) + 1 = V(G).ncard := by
    have h5 := numComponents_restrict_le_ncard hV E(G)
    rw [restrict_self, hc] at h5
    rw [rank_edgeSet, hc]
    omega
  have hfilter : (hE.toFinset.powerset.filter fun T : Finset β =>
      G.rank (T : Set β) = G.rank E(G) ∧ T.card = G.rank E(G)) =
      hE.toFinset.powerset.filter (fun T : Finset β =>
        (G.restrict (T : Set β)).numComponentsB = 1 ∧ T.card + 1 = V(G).ncard) := by
    apply Finset.filter_congr
    intro T _
    rw [rank_eq_rank_edgeSet_iff_of_connected hV hc]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, by omega⟩
    · rintro ⟨a, b⟩
      exact ⟨a, by omega⟩
  rw [tuttePolynomial_eq_sum_activities hV hE]
  apply Finset.sum_congr hfilter
  intro T _
  congr 2
  · exact congrArg Finset.card (Finset.filter_congr fun g _ => forall₂_congr fun f _ => by
      rw [rank_eq_rank_edgeSet_iff_of_connected hV hc])
  · exact congrArg Finset.card (Finset.filter_congr fun g _ => forall₂_congr fun f _ => by
      rw [rank_eq_rank_edgeSet_iff_of_connected hV hc])

end GraphRank

end Graph
