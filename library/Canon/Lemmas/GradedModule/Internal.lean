import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module

/-!
# Internal direct sums: reindexing, change of carrier type, products

Lemmas on `DirectSum.IsInternal` that Mathlib does not state: invariance under reindexing by
an equivalence, dependence on the underlying sets only, the product of two internal direct
sums, and the trivial decomposition of a trivial group.
-/

open DirectSum

namespace GradedModule

variable {ι κ M N : Type*} [DecidableEq ι] [DecidableEq κ] [AddCommMonoid M] [AddCommMonoid N]

section Congr

variable {S S' : Type*} [SetLike S M] [AddSubmonoidClass S M] [SetLike S' M]
  [AddSubmonoidClass S' M]

/-- Two families of additive submonoids with the same underlying sets: the direct sums are
identified, compatibly with the maps to the ambient monoid. -/
theorem isInternal_of_coe_eq {ℳ : ι → S} {ℳ' : ι → S'} (h : ∀ i, (ℳ i : Set M) = ℳ' i)
    (hℳ : IsInternal ℳ) : IsInternal ℳ' := by
  let u : ∀ i, ℳ i ≃+ ℳ' i := fun i =>
    { toFun := fun x => ⟨x.1, (Set.ext_iff.1 (h i) x.1).1 x.2⟩
      invFun := fun x => ⟨x.1, (Set.ext_iff.1 (h i) x.1).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have key : (DirectSum.coeAddMonoidHom ℳ') =
      (DirectSum.coeAddMonoidHom ℳ).comp (DirectSum.congrAddEquiv u).symm.toAddMonoidHom := by
    ext i x
    simp [u, DirectSum.congrAddEquiv]
  rw [IsInternal, key]
  exact hℳ.comp (DirectSum.congrAddEquiv u).symm.bijective

end Congr

section Reindex

variable {S : Type*} [SetLike S M] [AddSubmonoidClass S M]

/-- An internal direct sum stays internal after reindexing along an equivalence. -/
theorem isInternal_comp_equiv {ℳ : ι → S} (e : κ ≃ ι) (hℳ : IsInternal ℳ) :
    IsInternal (fun k => ℳ (e k)) := by
  have key : (DirectSum.coeAddMonoidHom ℳ) =
      (DirectSum.coeAddMonoidHom fun k => ℳ (e k)).comp
        (DirectSum.equivCongrLeft e.symm).toAddMonoidHom := by
    ext i x
    obtain ⟨k, rfl⟩ := e.surjective i
    have := DirectSum.equivCongrLeft_of (β := fun i => ℳ i) e.symm k x
    simp only [Equiv.symm_symm] at this
    simp [this]
  rw [IsInternal]
  have h2 : Function.Bijective ((DirectSum.coeAddMonoidHom fun k => ℳ (e k)) ∘
      (DirectSum.equivCongrLeft (β := fun i => ℳ i) e.symm)) := by
    have := hℳ
    rw [IsInternal, key] at this
    exact this
  exact (Function.Bijective.of_comp_iff _ (DirectSum.equivCongrLeft e.symm).bijective).1 h2

end Reindex

section AddSubgroup

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A family of additive subgroups of an abelian group is an internal direct sum exactly when
it is independent and spans the group. -/
theorem isInternal_addSubgroup_iff (ℳ : ι → AddSubgroup G) :
    IsInternal ℳ ↔ iSupIndep ℳ ∧ iSup ℳ = ⊤ := by
  have h1 : IsInternal ℳ ↔ IsInternal (fun i => AddSubgroup.toIntSubmodule (ℳ i)) :=
    ⟨isInternal_of_coe_eq fun _ => rfl, isInternal_of_coe_eq fun _ => rfl⟩
  rw [h1, isInternal_submodule_iff_iSupIndep_and_iSup_eq_top,
    ← iSupIndep_map_orderIso_iff (AddSubgroup.toIntSubmodule : AddSubgroup G ≃o _)]
  refine and_congr Iff.rfl ?_
  rw [← OrderIso.map_iSup, ← OrderIso.map_top (AddSubgroup.toIntSubmodule : AddSubgroup G ≃o _),
    (OrderIso.injective _).eq_iff]

/-- The componentwise product of two internal direct sums of additive subgroups is an
internal direct sum of the product group. -/
theorem isInternal_prod {ℳ : ι → AddSubgroup G} {𝒩 : ι → AddSubgroup H}
    (hℳ : IsInternal ℳ) (h𝒩 : IsInternal 𝒩) :
    IsInternal (fun i => (ℳ i).prod (𝒩 i)) := by
  rw [isInternal_addSubgroup_iff] at hℳ h𝒩 ⊢
  obtain ⟨hℳi, hℳt⟩ := hℳ
  obtain ⟨h𝒩i, h𝒩t⟩ := h𝒩
  constructor
  · intro i
    rw [disjoint_iff_inf_le]
    rintro ⟨m, n⟩ ⟨hi, hsup⟩
    have hle : (⨆ j, ⨆ (_ : j ≠ i), (ℳ j).prod (𝒩 j)) ≤
        (⨆ j, ⨆ (_ : j ≠ i), ℳ j).prod (⨆ j, ⨆ (_ : j ≠ i), 𝒩 j) :=
      iSup₂_le fun j hj => AddSubgroup.prod_mono
        (le_iSup₂ (f := fun j (_ : j ≠ i) => ℳ j) j hj)
        (le_iSup₂ (f := fun j (_ : j ≠ i) => 𝒩 j) j hj)
    have h' := hle hsup
    have hm : m = 0 := by
      have := (hℳi i).le_bot (show m ∈ ℳ i ⊓ ⨆ j, ⨆ (_ : j ≠ i), ℳ j from ⟨hi.1, h'.1⟩)
      simpa using this
    have hn : n = 0 := by
      have := (h𝒩i i).le_bot (show n ∈ 𝒩 i ⊓ ⨆ j, ⨆ (_ : j ≠ i), 𝒩 j from ⟨hi.2, h'.2⟩)
      simpa using this
    simp [hm, hn]
  · rw [eq_top_iff]
    rintro ⟨m, n⟩ -
    have h1 : (m, (0 : H)) ∈ ⨆ i, (ℳ i).prod (𝒩 i) := by
      have hm : m ∈ ⨆ i, ℳ i := hℳt ▸ AddSubgroup.mem_top m
      have : (⨆ i, ℳ i).map (AddMonoidHom.inl G H) ≤ ⨆ i, (ℳ i).prod (𝒩 i) := by
        rw [AddSubgroup.map_iSup]
        refine iSup_mono fun i => ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hx, (𝒩 i).zero_mem⟩
      exact this ⟨m, hm, rfl⟩
    have h2 : ((0 : G), n) ∈ ⨆ i, (ℳ i).prod (𝒩 i) := by
      have hn : n ∈ ⨆ i, 𝒩 i := h𝒩t ▸ AddSubgroup.mem_top n
      have : (⨆ i, 𝒩 i).map (AddMonoidHom.inr G H) ≤ ⨆ i, (ℳ i).prod (𝒩 i) := by
        rw [AddSubgroup.map_iSup]
        refine iSup_mono fun i => ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(ℳ i).zero_mem, hx⟩
      exact this ⟨n, hn, rfl⟩
    have := add_mem h1 h2
    simpa using this

/-- The constant family `⊥` is an internal direct sum of a trivial group. -/
theorem isInternal_bot_of_subsingleton [Subsingleton G] :
    IsInternal (fun _ : ι => (⊥ : AddSubgroup G)) := by
  rw [isInternal_addSubgroup_iff]
  refine ⟨fun i => by simp, Subsingleton.elim _ _⟩

end AddSubgroup

end GradedModule
