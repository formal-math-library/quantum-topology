/-
Starring a face with one tetrahedron over it in a list of tetrahedra.
-/
import Canon.Lemmas.Export.Knot.PatternComplexes
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.StarList
import Canon.SimplicialComplex.Stellar

/-!
# Starring a face of a list of tetrahedra

A list of tetrahedra on the labels `1, …, n` generates a simplicial complex.  The list
`LowDimensionalTopology.starList P f w` replaces every tetrahedron over `f` by the tetrahedra on the new label
`n + 1`, the label `w` and the labels of `f` but one.

## Main results

* `generated_starList_eq_iff`: this is the stellar subdivision of the complex on `f` exactly when
  `f` is empty or the only tetrahedron over `f`, if any, has `w` as its fourth label.
* `generated_starList`: it is the stellar subdivision at a lone face, where the proofs use it.
-/

open Finset
open Manifold3 (IsTetrahedronList)
open Export.ArcPatternTest (complexOf)
open LowDimensionalTopology (starList IsLoneFace mem_starList toFinset_starMember)

namespace Published2.Links.StarList

variable {P : ℕ × List (List ℕ)} {f s : Finset ℕ} {w : ℕ}

/-- The simplicial complex that a list of tetrahedra generates. -/
def generated (P : ℕ × List (List ℕ)) : PreAbstractSimplicialComplex ℕ :=
  complexOf {s | ∃ M ∈ P.2, M.toFinset = s}

/-- The faces are the nonempty sets of labels of one tetrahedron. -/
theorem mem_generated : s ∈ (generated P).faces ↔ s.Nonempty ∧ ∃ M ∈ P.2, s ⊆ M.toFinset := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨M, hM, rfl⟩, h⟩
    exact ⟨M, hM, h⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨_, ⟨M, hM, rfl⟩, h⟩

/-- The new label is not one of the old ones. -/
theorem notMem_of_mem (hP : IsTetrahedronList P) {M : List ℕ} (hM : M ∈ P.2) :
    P.1 + 1 ∉ M.toFinset := fun h => by
  have := ((hP M hM).2.2 _ (List.mem_toFinset.1 h)).2
  omega

/-- The faces of the complex of the new list. -/
theorem mem_generated_starList : s ∈ (generated (starList P f w)).faces ↔ s.Nonempty ∧
    ((∃ M ∈ P.2, ¬ f ⊆ M.toFinset ∧ s ⊆ M.toFinset) ∨ (∃ M ∈ P.2, f ⊆ M.toFinset) ∧
      ∃ a ∈ f, s ⊆ insert (P.1 + 1) (insert w (f.erase a))) := by
  rw [mem_generated]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨M', hM', hs⟩
    rcases mem_starList.1 hM' with ⟨hM, hf⟩ | ⟨h, a, ha, rfl⟩
    · exact Or.inl ⟨M', hM, hf, hs⟩
    · exact Or.inr ⟨h, a, ha, by rwa [toFinset_starMember] at hs⟩
  · rintro (⟨M, hM, hf, hs⟩ | ⟨h, a, ha, hs⟩)
    · exact ⟨M, mem_starList.2 (Or.inl ⟨hM, hf⟩), hs⟩
    · exact ⟨_, mem_starList.2 (Or.inr ⟨h, a, ha, rfl⟩), by rwa [toFinset_starMember]⟩

/-- **Starring a list of tetrahedra and stellar subdivision.**  For every list of tetrahedra on the
labels `1, …, n`, every set `f` of labels and every label `w` other than `n + 1`, the starred list
generates the stellar subdivision on `f` with the new vertex `n + 1` exactly when `f` is empty or
every tetrahedron of the list that contains `f` consists of `f` and the further label `w`. -/
theorem generated_starList_eq_iff (hP : IsTetrahedronList P) (f : Finset ℕ) (hwn : w ≠ P.1 + 1) :
    generated (starList P f w) = (generated P).stellarSubdivisionB f (P.1 + 1) ↔
      f = ∅ ∨ ∀ M ∈ P.2, f ⊆ M.toFinset → w ∉ f ∧ M.toFinset = insert w f := by
  have hcard : ∀ M ∈ P.2, M.toFinset.card = 4 := fun M hM =>
    (List.toFinset_card_of_nodup (hP M hM).2.1).trans (hP M hM).1
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hne M hM hfM => ?_
    have hf : P.1 + 1 ∉ f := fun hf => notMem_of_mem hP hM (hfM hf)
    have hface : ∀ a ∈ f, insert (P.1 + 1) (insert w (f.erase a)) ∈
        ((generated P).stellarSubdivisionB f (P.1 + 1)).faces := fun a ha => by
      rw [← h, mem_generated_starList]
      exact ⟨insert_nonempty _ _, Or.inr ⟨⟨M, hM, hfM⟩, a, ha, Subset.refl _⟩⟩
    have hw : w ∉ f := fun hw => by
      have h' := hface w hw
      rw [insert_erase hw] at h'
      rcases h' with ⟨-, h'⟩ | ⟨-, h', -⟩
      · exact h' (subset_insert _ _)
      · exact h' (by rw [erase_insert hf])
    refine ⟨hw, ?_⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
    -- the tetrahedron lies in `insert w f`
    have hM1 : M.toFinset ⊆ insert w f := by
      have hx' : insert (P.1 + 1) (M.toFinset.erase x) ∈ (generated (starList P f w)).faces := by
        rw [h]
        have he : (insert (P.1 + 1) (M.toFinset.erase x)).erase (P.1 + 1) = M.toFinset.erase x :=
          erase_insert fun h' => notMem_of_mem hP hM (mem_of_mem_erase h')
        refine Or.inr ⟨mem_insert_self _ _, fun h' => ?_, ?_⟩
        · exact notMem_erase x M.toFinset (he ▸ h' hx)
        · rw [he, mem_generated]
          exact ⟨⟨x, mem_union_right _ hx⟩, M, hM, union_subset (erase_subset _ _) hfM⟩
      obtain ⟨-, ⟨M', hM', -, h'⟩ | ⟨-, y, -, h'⟩⟩ := mem_generated_starList.1 hx'
      · exact absurd (h' (mem_insert_self _ _)) (notMem_of_mem hP hM')
      · intro v hv
        rcases eq_or_ne v x with rfl | hvx
        · exact mem_insert_of_mem hx
        · refine insert_subset_insert _ (erase_subset y f) ((mem_insert.1 (h'
            (mem_insert_of_mem (mem_erase.2 ⟨hvx, hv⟩)))).resolve_left ?_)
          rintro rfl
          exact notMem_of_mem hP hM hv
    -- and `insert w f` in a tetrahedron
    obtain ⟨M', hM', h'⟩ : ∃ M' ∈ P.2, insert w f ⊆ M'.toFinset := by
      rcases hface x hx with ⟨h', -⟩ | ⟨-, -, h'⟩
      · obtain ⟨-, M', hM', h'⟩ := mem_generated.1 h'
        exact absurd (h' (mem_insert_self _ _)) (notMem_of_mem hP hM')
      · obtain ⟨-, M', hM', h'⟩ := mem_generated.1 h'
        refine ⟨M', hM', insert_subset (h' (mem_union_left _ ?_))
          (subset_union_right.trans h')⟩
        exact mem_erase.2 ⟨hwn, mem_insert_of_mem (mem_insert_self _ _)⟩
    refine subset_antisymm hM1 (h'.trans (eq_of_subset_of_card_le (hM1.trans h') ?_).superset)
    rw [hcard M hM, hcard M' hM']
  · intro h
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
    rw [mem_generated_starList]
    constructor
    · rintro ⟨hs, ⟨M, hM, hfM, hsM⟩ | ⟨⟨M, hM, hfM⟩, a, ha, hsa⟩⟩
      · exact Or.inl ⟨mem_generated.2 ⟨hs, M, hM, hsM⟩, fun hfs => hfM (hfs.trans hsM)⟩
      · obtain ⟨hw, he⟩ := (h.resolve_left (ne_empty_of_mem ha)) M hM hfM
        have ha' : a ∉ s.erase (P.1 + 1) := fun h' => by
          have := hsa (mem_of_mem_erase h')
          simp only [mem_insert, mem_erase, ne_eq, not_true_eq_false, false_and, or_false] at this
          rcases this with rfl | rfl
          · exact notMem_erase _ _ h'
          · exact hw ha
        have hs' : s.erase (P.1 + 1) ⊆ M.toFinset := by
          rw [he]
          exact (subset_insert_iff.1 hsa).trans (insert_subset_insert _ (erase_subset _ _))
        by_cases hn : P.1 + 1 ∈ s
        · exact Or.inr ⟨hn, fun h' => ha' (h' ha), mem_generated.2
            ⟨⟨a, mem_union_right _ ha⟩, M, hM, union_subset hs' hfM⟩⟩
        · rw [erase_eq_of_notMem hn] at hs' ha'
          exact Or.inl ⟨mem_generated.2 ⟨hs, M, hM, hs'⟩, fun h' => ha' (h' ha)⟩
    · rintro (⟨hs, hfs⟩ | ⟨hn, hfs, hs⟩)
      · obtain ⟨hne, M, hM, hsM⟩ := mem_generated.1 hs
        refine ⟨hne, or_iff_not_imp_left.2 fun h' => ?_⟩
        have hfM : f ⊆ M.toFinset := by_contra fun hfM => h' ⟨M, hM, hfM, hsM⟩
        obtain ⟨a, ha, has⟩ := not_subset.1 hfs
        refine ⟨⟨M, hM, hfM⟩, a, ha, fun v hv => mem_insert_of_mem ?_⟩
        have hv' := hsM hv
        rw [((h.resolve_left (ne_empty_of_mem ha)) M hM hfM).2] at hv'
        exact mem_insert.2 ((mem_insert.1 hv').imp_right fun hvf =>
          mem_erase.2 ⟨fun e => has (e ▸ hv), hvf⟩)
      · obtain ⟨-, M, hM, hsM⟩ := mem_generated.1 hs
        have hfM := subset_union_right.trans hsM
        obtain ⟨a, ha, has⟩ := not_subset.1 hfs
        refine ⟨⟨_, hn⟩, Or.inr ⟨⟨M, hM, hfM⟩, a, ha, subset_insert_iff.2 fun v hv => ?_⟩⟩
        have hv' := hsM (mem_union_left _ hv)
        rw [((h.resolve_left (ne_empty_of_mem ha)) M hM hfM).2] at hv'
        exact mem_insert.2 ((mem_insert.1 hv').imp_right fun hvf =>
          mem_erase.2 ⟨fun e => has (e ▸ hv), hvf⟩)

/-- **Starring a lone face.**  For a face of a list of tetrahedra with one tetrahedron over it, the
starred list generates the stellar subdivision on that face. -/
theorem generated_starList (hP : IsTetrahedronList P) (hf : IsLoneFace P f w) :
    generated (starList P f w) = (generated P).stellarSubdivisionB f (P.1 + 1) := by
  refine (generated_starList_eq_iff hP f fun e => ?_).2
    (Or.inr fun M hM hfM => ⟨hf.notMem, hf.member_eq M hM hfM⟩)
  have := (hf.label_le hP (mem_insert_self w f)).2
  omega

end Published2.Links.StarList
