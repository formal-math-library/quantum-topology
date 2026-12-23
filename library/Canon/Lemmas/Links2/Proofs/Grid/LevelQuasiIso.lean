/-
Chain maps that are bijective on the homology of every level and the official filtered
quasi-isomorphisms.
-/
import Canon.Grid.FilteredQuasiIsoModTwo
import Canon.Lemmas.Grid.FilteredQuasiIso
import Canon.Lemmas.GridConcordance.Invariance.LevelQuasiIso
import Mathlib.Data.Rat.Floor

/-!
# Filtered quasi-isomorphisms with integer levels

`GridConcordance.IsLevelQuasiIso` is about complexes with levels indexed by the integers and asks
for a bijection on the homology of every level in every degree.  The official
`Grid.IsFilteredQuasiIsoModTwo` is about modules over `F₂[U₁, …, Uₙ]` with levels indexed by
families of rational numbers and asks for a bijection on the homology of every level.  For integer
levels that are sums of their homogeneous parts the two agree.

## Main statements

* `Published2.Links.GridFiltration.isLevelQuasiIso_iff_isFilteredQuasiIso`: over any ring.
* `Published2.Links.GridFiltration.isLevelQuasiIso_iff_isFilteredQuasiIsoModTwo`: over
  `F₂[U₁, …, Uₙ]`.
-/

open GridConcordance (IsLevelQuasiIso)

universe u v w

namespace Published2.Links.GridFiltration

section Sums

variable {A : Type*} [AddCommGroup A]

/-- An element of a sum of subgroups is a finite sum of elements of them. -/
theorem exists_sum_eq {K : ℤ → AddSubgroup A} {a : A} (ha : a ∈ ⨆ e, K e) :
    ∃ f : ℤ →₀ A, (∀ e, f e ∈ K e) ∧ ∀ F : Finset ℤ, f.support ⊆ F → ∑ e ∈ F, f e = a := by
  have ha' : a ∈ ⨆ e, AddSubgroup.toIntSubmodule (K e) := by
    rw [← OrderIso.map_iSup]
    exact ha
  obtain ⟨f, hf, h⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 ha'
  exact ⟨f, hf, fun F hF => (f.sum_of_support_subset hF (fun _ x => x) fun _ _ => rfl).symm.trans h⟩

/-- Equal finite sums of elements of independent subgroups have equal terms. -/
theorem eq_of_sum_eq {K : ℤ → AddSubgroup A} (hK : iSupIndep K) {F : Finset ℤ} {f g : ℤ → A}
    (hf : ∀ e, f e ∈ K e) (hg : ∀ e, g e ∈ K e) (h : ∑ e ∈ F, f e = ∑ e ∈ F, g e) :
    ∀ e ∈ F, f e = g e :=
  (iSupIndep_iff_finsetSum_eq_imp_eq fun e => AddSubgroup.toIntSubmodule (K e)).1
    ((iSupIndep_map_orderIso_iff (AddSubgroup.toIntSubmodule : AddSubgroup A ≃o _)).2 hK) F f g
    (fun e _ => ⟨hf e, hg e⟩) h

end Sums

variable {R : Type u} [CommRing R] {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] {gA : ℤ → AddSubgroup A} {LA : ℤ → Submodule R A} {dA : A →ₗ[R] A}
  {gB : ℤ → AddSubgroup B} {LB : ℤ → Submodule R B} {dB : B →ₗ[R] B}

/-- **Filtered quasi-isomorphisms of complexes with integer levels.**  The levels are sums of their
homogeneous parts and the differentials lower the degree by one. -/
theorem isLevelQuasiIso_iff_isFilteredQuasiIso (hgA : iSupIndep gA) (hgB : iSupIndep gB)
    (hLA : ∀ s, (LA s).toAddSubgroup ≤ ⨆ e, (LA s).toAddSubgroup ⊓ gA e)
    (hLB : ∀ s, (LB s).toAddSubgroup ≤ ⨆ e, (LB s).toAddSubgroup ⊓ gB e)
    (hdA : ∀ e, ∀ a ∈ gA e, dA a ∈ gA (e - 1)) (hdB : ∀ e, ∀ b ∈ gB e, dB b ∈ gB (e - 1))
    (φ : A →ₗ[R] B) :
    IsLevelQuasiIso gA (fun s => (LA s).toAddSubgroup) dA.toAddMonoidHom gB
        (fun s => (LB s).toAddSubgroup) dB.toAddMonoidHom φ.toAddMonoidHom ↔
      Grid.IsFilteredQuasiIso gA (fun s : Unit → ℚ => LA ⌊s ()⌋) dA gB
        (fun s : Unit → ℚ => LB ⌊s ()⌋) dB φ := by
  constructor
  · intro h
    refine ⟨h.map_grade, fun s => h.map_level _, h.map_d, fun s => ⟨?_, ?_⟩⟩
    · rintro a ha hda ⟨b, hb, hdb⟩
      obtain ⟨f, hf, hfa⟩ := exists_sum_eq (hLA _ ha)
      obtain ⟨f', hf', hfb⟩ := exists_sum_eq (hLB _ hb)
      let F : Finset ℤ := f.support ∪ f'.support.map (Equiv.subRight 1).toEmbedding
      have ha' : ∑ e ∈ F, f e = a := hfa F Finset.subset_union_left
      have hb' : ∑ e ∈ F, f' (e + 1) = b := by
        refine (Finset.sum_map F (Equiv.addRight 1).toEmbedding f').symm.trans (hfb _ ?_)
        intro e he
        exact Finset.mem_map.2 ⟨e - 1, Finset.mem_union_right _ (Finset.mem_map.2 ⟨e, he, rfl⟩),
          sub_add_cancel e 1⟩
      have h0 : ∀ e ∈ F, dA (f e) = 0 := by
        refine eq_of_sum_eq (hgA.comp (sub_left_injective (b := (1 : ℤ))))
          (fun e => hdA e _ (hf e).2) (fun e => zero_mem _) ?_
        rw [← map_sum, ha', hda, Finset.sum_const_zero]
      have h1 : ∀ e ∈ F, dB (f' (e + 1)) = φ (f e) := by
        refine eq_of_sum_eq hgB (fun e => ?_) (fun e => h.map_grade e _ (hf e).2) ?_
        · have := hdB _ _ (hf' (e + 1)).2
          rwa [add_sub_cancel_right] at this
        · rw [← map_sum φ, ← map_sum dB, ha', hb', hdb]
      have h2 : a ∈ (LA ⌊s ()⌋).map dA := by
        rw [← ha']
        refine sum_mem fun e he => ?_
        obtain ⟨a', ha', -, hda'⟩ := h.injective _ e (f e) (hf e).1 (hf e).2 (h0 e he)
          ⟨f' (e + 1), (hf' _).1, (hf' _).2, h1 e he⟩
        exact ⟨a', ha', hda'⟩
      exact h2
    · intro b hb hdb
      obtain ⟨f, hf, hfb⟩ := exists_sum_eq (hLB _ hb)
      have hb' := hfb _ subset_rfl
      have h0 : ∀ e ∈ f.support, dB (f e) = 0 := by
        refine eq_of_sum_eq (hgB.comp (sub_left_injective (b := (1 : ℤ))))
          (fun e => hdB e _ (hf e).2) (fun e => zero_mem _) ?_
        rw [← map_sum, hb', hdb, Finset.sum_const_zero]
      have h1 : ∀ e : f.support, ∃ a ∈ LA ⌊s ()⌋, dA a = 0 ∧
          ∃ b' ∈ LB ⌊s ()⌋, dB b' = φ a - f e := fun e => by
        obtain ⟨a, ha, -, hda, b', hb', -, hdb'⟩ :=
          h.surjective _ e (f e) (hf e).1 (hf e).2 (h0 e e.2)
        exact ⟨a, ha, hda, b', hb', hdb'⟩
      choose u hu hdu v hv hdv using h1
      refine ⟨∑ e, u e, sum_mem fun e _ => hu e, ?_, ∑ e, v e, sum_mem fun e _ => hv e, ?_⟩
      · rw [map_sum]
        exact Finset.sum_eq_zero fun e _ => hdu e
      · rw [map_sum, map_sum, ← hb', ← Finset.sum_coe_sort f.support fun e => f e,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => hdv e
  · rintro ⟨hg, hl, hd, h⟩
    have hfl : ∀ s : ℤ, ⌊((s : ℤ) : ℚ)⌋ = s := fun s => Int.floor_intCast s
    refine IsLevelQuasiIso.of_inhomogeneous hgA hgB hLA hLB hdA hdB hg ?_ hd ?_ ?_
    · intro s a ha
      have := hl (fun _ => s) a
      simp only [hfl] at this
      exact this ha
    · intro s
      have := (h fun _ => s).1
      simp only [hfl] at this
      exact this
    · intro s
      have := (h fun _ => s).2
      simp only [hfl] at this
      exact this

/-- **Filtered quasi-isomorphisms over `F₂[U₁, …, Uₙ]`.**  For filtered complexes whose levels are
indexed by the integers, the chain maps that are bijective on the homology of every level in every
degree are the official filtered quasi-isomorphisms. -/
theorem isLevelQuasiIso_iff_isFilteredQuasiIsoModTwo {σ : Type w} {A B : Type v} [AddCommGroup A]
    [Module (MvPolynomial σ (ZMod 2)) A] [AddCommGroup B] [Module (MvPolynomial σ (ZMod 2)) B]
    {g : σ → Unit → ℚ} {gA : ℤ → AddSubgroup A} {LA : ℤ → Submodule (MvPolynomial σ (ZMod 2)) A}
    {dA : A →ₗ[MvPolynomial σ (ZMod 2)] A} {gB : ℤ → AddSubgroup B}
    {LB : ℤ → Submodule (MvPolynomial σ (ZMod 2)) B} {dB : B →ₗ[MvPolynomial σ (ZMod 2)] B}
    (hA : Grid.IsFilteredComplex g gA (fun s => LA ⌊s ()⌋) dA)
    (hB : Grid.IsFilteredComplex g gB (fun s => LB ⌊s ()⌋) dB)
    (φ : A →ₗ[MvPolynomial σ (ZMod 2)] B) :
    IsLevelQuasiIso gA (fun s => (LA s).toAddSubgroup) dA.toAddMonoidHom gB
        (fun s => (LB s).toAddSubgroup) dB.toAddMonoidHom φ.toAddMonoidHom ↔
      Grid.IsFilteredQuasiIsoModTwo gA (fun s : Unit → ℚ => LA ⌊s ()⌋) dA gB
        (fun s : Unit → ℚ => LB ⌊s ()⌋) dB φ := by
  refine (isLevelQuasiIso_iff_isFilteredQuasiIso hA.grade_isInternal.addSubgroup_iSupIndep
    hB.grade_isInternal.addSubgroup_iSupIndep (fun s => ?_) (fun s => ?_) hA.d_mem_grade
    hB.d_mem_grade φ).trans ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩, fun h => ?_⟩
  · simpa only [Int.floor_intCast] using hA.level_le_iSup_inf_grade fun _ => s
  · simpa only [Int.floor_intCast] using hB.level_le_iSup_inf_grade fun _ => s
  · exact (Grid.isFilteredQuasiIso_iff_bijective φ h.1 h.2.1 h.2.2.1).1 h
  · exact (Grid.isFilteredQuasiIso_iff_bijective φ h.map_grade h.map_level h.map_d).2 h.bijective

end Published2.Links.GridFiltration
