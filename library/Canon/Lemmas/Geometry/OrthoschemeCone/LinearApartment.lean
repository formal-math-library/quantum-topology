/-
Apartments of the lattice of subspaces.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.Apartment
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module

/-!
# Two chains of subspaces share an apartment

Two chains of subspaces of a finite-dimensional space are spanned by subsets of one basis. The
spans of the subsets of such a basis form an apartment in the lattice of subspaces, in which
meets and joins are the intersections and unions of the subsets.

## Main results

* `Submodule.exists_adapted_set`: one basis for two chains.
* `Geometry.OrthoschemeCone.exists_subspace_apartment`: the apartment through two chains.
-/

open Set Module

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Two chains of subspaces of `U` are spanned by subsets of one basis of `U`. -/
theorem exists_adapted_set (U : Submodule K V) {C D : Set (Submodule K V)}
    (hC : IsChain (· ≤ ·) C) (hD : IsChain (· ≤ ·) D) (hCU : ∀ x ∈ C, x ≤ U)
    (hDU : ∀ x ∈ D, x ≤ U) :
    ∃ s : Set V, LinearIndepOn K id s ∧ span K s = U ∧
      ∀ x ∈ C ∪ D, ∃ t ⊆ s, span K t = x := by
  induction hn : finrank K U using Nat.strong_induction_on generalizing U C D with
  | _ n ih =>
  rcases eq_or_ne U ⊥ with rfl | hU
  · refine ⟨∅, linearIndepOn_empty K id, span_empty, fun x hx => ⟨∅, subset_rfl, ?_⟩⟩
    rw [span_empty]
    exact (le_bot_iff.1 (hx.elim (hCU x) (hDU x))).symm
  obtain ⟨M₀, hM₀, hM₀C⟩ : ∃ M₀ < U, ∀ x ∈ C, x ≠ U → x ≤ M₀ := by
    rcases (C \ {U}).eq_empty_or_nonempty with h | h
    · exact ⟨⊥, bot_lt_iff_ne_bot.2 hU, fun x hx hxU => absurd h (Nonempty.ne_empty ⟨x, hx, hxU⟩)⟩
    · obtain ⟨m, hm, hmax⟩ := wellFounded_gt.has_min (C \ {U}) h
      refine ⟨m, lt_of_le_of_ne (hCU m hm.1) hm.2, fun x hx hxU => ?_⟩
      by_contra hle
      rcases hC.total hx hm.1 with h' | h'
      · exact hle h'
      · exact hmax x ⟨hx, hxU⟩ (lt_of_le_of_ne h' fun e => hle e.ge)
  obtain ⟨M, ⟨hM₀M, hMU⟩, hmax⟩ :=
    wellFounded_gt.has_min {M : Submodule K V | M₀ ≤ M ∧ M < U} ⟨M₀, le_rfl, hM₀⟩
  obtain ⟨G, hG, hGmin⟩ := wellFounded_lt.has_min {x ∈ insert U D | ¬ x ≤ M}
    ⟨U, mem_insert _ _, hMU.not_ge⟩
  obtain ⟨e, heG, heM⟩ := SetLike.not_le_iff_exists.1 hG.2
  have heU : e ∈ U := (hG.1.elim (fun h => h.le) (hDU G)) heG
  have hsup : M ⊔ span K {e} = U := by
    have hlt : M < M ⊔ span K {e} := lt_of_le_of_ne le_sup_left fun h =>
      heM (h ▸ mem_sup_right (mem_span_singleton_self e))
    refine (sup_le hMU.le ((span_singleton_le_iff_mem e U).2 heU)).eq_or_lt.resolve_right fun h => ?_
    exact hmax _ ⟨hM₀M.trans le_sup_left, h⟩ hlt
  have hD' : IsChain (· ≤ ·) ((· ⊓ M) '' D) := fun _ hx _ hy _ => by
    obtain ⟨x, hx', rfl⟩ := hx
    obtain ⟨y, hy', rfl⟩ := hy
    exact (hD.total hx' hy').imp (inf_le_inf_right M) (inf_le_inf_right M)
  obtain ⟨s, hs, hspan, hst⟩ := ih _ (hn ▸ finrank_lt_finrank_of_lt hMU) M
    (C := C \ {U}) (hC.mono sdiff_subset) hD' (fun x hx => (hM₀C x hx.1 hx.2).trans hM₀M)
    (by rintro _ ⟨x, -, rfl⟩; exact inf_le_right) rfl
  have hes : LinearIndepOn K id (insert e s) := hs.id_insert (by rwa [hspan])
  have hins : span K (insert e s) = U := by rw [span_insert, hspan, sup_comm, hsup]
  refine ⟨insert e s, hes, hins, fun x hx => ?_⟩
  rcases eq_or_ne x U with rfl | hxU
  · exact ⟨_, subset_rfl, hins⟩
  rcases hx with hx | hx
  · obtain ⟨t, ht, htx⟩ := hst x (.inl ⟨hx, hxU⟩)
    exact ⟨t, ht.trans (subset_insert _ _), htx⟩
  obtain ⟨t, ht, htx⟩ := hst (x ⊓ M) (.inr ⟨x, hx, rfl⟩)
  by_cases hxM : x ≤ M
  · exact ⟨t, ht.trans (subset_insert _ _), by rw [htx, inf_eq_left.2 hxM]⟩
  have hGx : G ≤ x := by
    rcases hG.1 with rfl | hGD
    · exact absurd (lt_of_le_of_ne (hDU x hx) hxU) (hGmin x ⟨mem_insert_of_mem _ hx, hxM⟩)
    rcases hD.total hGD hx with h | h
    · exact h
    · exact (h.eq_or_lt.resolve_right fun h' => hGmin x ⟨mem_insert_of_mem _ hx, hxM⟩ h').ge
  refine ⟨insert e t, insert_subset_insert ht, ?_⟩
  rw [span_insert, htx, inf_comm,
    ← sup_inf_assoc_of_le M ((span_singleton_le_iff_mem e x).2 (hGx heG)), sup_comm _ M, hsup,
    inf_eq_right.2 (hDU x hx)]

end Submodule

namespace Geometry.OrthoschemeCone

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {N : ℕ}

/-- The dimension as a grading of the lattice of subspaces. -/
noncomputable abbrev subspaceRank (W : Submodule K V) : ℕ := finrank K W

theorem strictMono_subspaceRank : StrictMono (subspaceRank : Submodule K V → ℕ) :=
  fun _ _ h => Submodule.finrank_lt_finrank_of_lt h

/-- **Two chains of subspaces share an apartment**, in which intersections and sums are those of
the sets of places. -/
theorem exists_subspace_apartment (hV : finrank K V = N) {C D : Set (Submodule K V)}
    (hC : IsChain (· ≤ ·) C) (hD : IsChain (· ≤ ·) D) :
    ∃ β : Finset (Fin N) → Submodule K V, IsApartment subspaceRank ⊥ ⊤ β ∧ C ∪ D ⊆ range β ∧
      (∀ A B, β (A ∩ B) = β A ⊓ β B) ∧ ∀ A B, β (A ∪ B) = β A ⊔ β B := by
  classical
  obtain ⟨s, hs, hspan, hst⟩ := Submodule.exists_adapted_set ⊤ hC hD (fun _ _ => le_top)
    fun _ _ => le_top
  let bs := Basis.mk hs (by rw [range_comp']; simp [hspan])
  have : Fintype s := FiniteDimensional.fintypeBasisIndex bs
  have hcard : Fintype.card s = N := by rw [← hV, finrank_eq_card_basis bs]
  let e : Fin N → V := fun m => ((Fintype.equivFinOfCardEq hcard).symm m : V)
  have he : LinearIndependent K e := hs.linearIndependent.comp _ (Equiv.injective _)
  set β : Finset (Fin N) → Submodule K V := fun B => Submodule.span K (e '' B)
  have hinter : ∀ A B, β (A ∩ B) = β A ⊓ β B := fun A B => by
    simp only [β, Finsupp.span_image_eq_map_linearCombination, Finset.coe_inter,
      ← Submodule.map_inf _ he, Finsupp.supported_inter]
  have hmem : ∀ {B m}, e m ∈ β B → m ∈ B := fun {B m} hm =>
    Finset.mem_coe.1 <| by_contra fun h => he.notMem_span_image h hm
  refine ⟨β, ⟨fun A B => ⟨fun h m hm => ?_, fun h => Submodule.span_mono (image_mono h)⟩,
    fun B => ?_, by simp [β], ?_⟩, fun x hx => ?_, hinter, fun A B => ?_⟩
  · exact hmem (h (Submodule.subset_span (mem_image_of_mem e hm)))
  · have hB : LinearIndependent K fun x : B => e x := he.comp _ Subtype.val_injective
    have := finrank_span_eq_card hB
    rwa [show range (fun x : B => e x) = e '' B by ext y; simp, Fintype.card_coe] at this
  · simp only [β, Finset.coe_univ, image_univ, e]
    rw [show (fun m => (((Fintype.equivFinOfCardEq hcard).symm m : s) : V)) =
      Subtype.val ∘ (Fintype.equivFinOfCardEq hcard).symm from rfl,
      (Fintype.equivFinOfCardEq hcard).symm.surjective.range_comp, Subtype.range_coe, hspan]
  · obtain ⟨t, ht, rfl⟩ := hst x hx
    refine ⟨Finset.univ.filter fun m => e m ∈ t, congrArg (Submodule.span K) ?_⟩
    ext y
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨m, hm, h⟩ => h ▸ hm, fun hy => ⟨Fintype.equivFinOfCardEq hcard ⟨y, ht hy⟩, ?_⟩⟩
    simp [e, hy]
  · simp only [β, Finset.coe_union, image_union, Submodule.span_union]

end Geometry.OrthoschemeCone
