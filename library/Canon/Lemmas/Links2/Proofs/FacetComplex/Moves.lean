import Canon.Lemmas.Links2.Proofs.FacetComplex.Star
import Canon.Published2.StellarMove.Basic
import Mathlib.Data.Nat.BitIndices

/-!
# Stellar moves of lists of facets

The proofs make stellar moves on the list of the facets of a complex on natural numbers, by
computation: a face is starred at a new vertex, or such a starring is undone.  These are the
official stellar moves of the complex.  The computation also succeeds for some simplices that are in
neither of the two complexes, and then it changes nothing.

## Main results

* `takes_or_eq_of_apply`: a move of the proofs is an official one or changes nothing.
* `takes_iff`: on lists of facets the moves of the proofs are exactly the official ones.
* `takes_weld_iff`: the undoing of a starring is exactly the official weld.
* `takes_iff_kernel`, `takes_weld_iff_kernel`: the same for the versions that the kernel evaluates.
-/

open Canon.FacetComplex

namespace Published2.Links.FacetComplex

/-! ### Facets of a stellar subdivision -/

section Complex

variable {K : PreAbstractSimplicialComplex ℕ} {s t : Finset ℕ} {a i : ℕ}

theorem mem_vertices_of_mem (hs : s ∈ K.faces) (hi : i ∈ s) : i ∈ K.vertices :=
  (K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)

/-- If a vertex of `s` in a face that contains `s` is replaced by the new vertex `a`, the result is
a face of the stellar subdivision. -/
theorem insert_erase_mem_stellarSubdivisionB (ha : a ∉ K.vertices) (ht : t ∈ K.faces) (hst : s ⊆ t)
    (hi : i ∈ s) : insert a (t.erase i) ∈ (K.stellarSubdivisionB s a).faces := by
  have h : a ∉ t.erase i := fun h => ha (mem_vertices_of_mem ht (Finset.mem_of_mem_erase h))
  refine Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩ <;> rw [Finset.erase_insert h]
  · exact fun h => Finset.notMem_erase i t (h hi)
  · rwa [Finset.erase_union_of_mem hi, Finset.union_eq_left.2 hst]

theorem mem_vertices_stellarSubdivisionB (ha : a ∉ K.vertices) (hs : s ∈ K.faces) :
    a ∈ (K.stellarSubdivisionB s a).vertices := by
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hs).1
  exact mem_vertices_of_mem (insert_erase_mem_stellarSubdivisionB ha hs subset_rfl hi)
    (Finset.mem_insert_self _ _)

/-- Nothing changes if a complex is subdivided on a simplex that it does not contain. -/
theorem stellarSubdivisionB_of_notMem (hs : s.Nonempty) (h : s ∉ K.faces) :
    K.stellarSubdivisionB s a = K := by
  ext t
  refine ⟨fun ht => ?_, fun ht => Or.inl ⟨ht, fun hst => h ((K.isRelLowerSet_faces ht).2 hst hs)⟩⟩
  obtain ht | ⟨-, -, ht⟩ := ht
  · exact ht.1
  · exact absurd ((K.isRelLowerSet_faces ht).2 Finset.subset_union_right hs) h

/-- The facets of a stellar subdivision at the new vertex `a`: in a facet of `K` that contains `s`
one vertex of `s` is replaced by `a`. -/
theorem maximal_stellarSubdivisionB_iff {u : Finset ℕ} (ha : a ∉ K.vertices) (hau : a ∈ u) :
    Maximal (· ∈ (K.stellarSubdivisionB s a).faces) u ↔
      ∃ t, Maximal (· ∈ K.faces) t ∧ s ⊆ t ∧ ∃ i ∈ s, insert a (t.erase i) = u := by
  have ha' : ∀ {t}, t ∈ K.faces → a ∉ t := fun ht h => ha (mem_vertices_of_mem ht h)
  have hnew := fun {t i} => insert_erase_mem_stellarSubdivisionB (s := s) (t := t) (i := i) ha
  constructor
  · rintro ⟨hu | ⟨-, hsu, hu⟩, hmax⟩
    · exact absurd hau (ha' hu.1)
    obtain ⟨i, hi, hiu⟩ := Finset.not_subset.1 hsu
    have hst : s ⊆ u.erase a ∪ s := Finset.subset_union_right
    refine ⟨_, ⟨hu, fun t ht hut => ?_⟩, hst, i, hi, ?_⟩
    · have h := hmax (hnew ht (hst.trans hut) hi) (show u ⊆ _ by have := ha' hu; grind)
      have := ha' ht
      intro j hj
      grind
    · refine Finset.Subset.antisymm (hmax (hnew hu hst hi) ?_) ?_ <;> grind
  · rintro ⟨t, ⟨ht, hmax⟩, hst, i, hi, rfl⟩
    refine ⟨hnew ht hst hi, fun v hv htv => ?_⟩
    obtain hv | ⟨-, hsv, hv⟩ := hv
    · exact absurd (htv (Finset.mem_insert_self _ _)) (ha' hv.1)
    · have h1 := ha' ht
      have h2 : v.erase a ∪ s ⊆ t := hmax hv (show t ⊆ _ by intro j hj; grind)
      intro j hj
      grind

end Complex

/-! ### Lists of facets -/

variable {N w : ℕ} {σ L : List ℕ} {K : PreAbstractSimplicialComplex ℕ}

/-- The set of the vertices of a facet, which the proofs write as a number. -/
def vertexSet (t : ℕ) : Finset ℕ := t.bitIndices.toFinset

@[simp]
theorem mem_vertexSet {t i : ℕ} : i ∈ vertexSet t ↔ t.testBit i := by
  rw [vertexSet, List.mem_toFinset, Nat.mem_bitIndices]

theorem vertexSet_injective : Function.Injective vertexSet := fun s t h =>
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 (by rw [← mem_vertexSet, h, mem_vertexSet])

/-- The members of a list of facets are the facets of its complex. -/
theorem mem_iff_maximal (hL : ∀ t ∈ L, Maximal (· ∈ (complexOf L).faces) (vertexSet t)) {t : ℕ} :
    t ∈ L ↔ Maximal (· ∈ (complexOf L).faces) (vertexSet t) := by
  refine ⟨hL t, fun h => ?_⟩
  obtain ⟨-, u, hu, htu⟩ := h.1
  have htu' : vertexSet t ⊆ vertexSet u := fun i hi => mem_vertexSet.2 (htu i hi)
  rwa [vertexSet_injective (htu'.antisymm (h.2 (hL u hu).1 htu'))]

/-- The vertices of the complex of a list of facets are the vertices of the facets. -/
theorem mem_vertices_complexOf {v : ℕ} : v ∈ (complexOf L).vertices ↔ ∃ t ∈ L, t.testBit v := by
  change {v} ∈ (complexOf L).faces ↔ _
  simp [mem_complexOf]

/-- What the proofs check before they star a face. -/
theorem canStar_iff : canStar N w σ L = true ↔
    w < N ∧ (∀ i ∈ σ, i < N) ∧ w ∉ σ ∧ σ.Nodup ∧ σ ≠ [] ∧ w ∉ (complexOf L).vertices := by
  simp only [canStar, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, bne_iff_ne,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, mem_vertices_complexOf, not_exists, not_and,
    Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, fun i hi => (h2 i hi).1, fun h => (h2 w h).2 rfl, h3, h4, h5⟩
  · rintro ⟨h1, h2, h2', h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, fun i hi => ⟨h2 i hi, fun h => h2' (h ▸ hi)⟩⟩, h3⟩, h4⟩, h5⟩

/-- The vertices of a facet in which the vertex `w` is replaced by those of `σ`. -/
theorem vertexSet_collapse {u : ℕ} (hu : u.testBit w) :
    vertexSet ((u ^^^ 2 ^ w) ||| maskOf σ) = (vertexSet u).erase w ∪ σ.toFinset := by
  ext i
  rw [mem_vertexSet, Nat.testBit_lor, Bool.or_eq_true, testBit_maskOf, Nat.testBit_xor,
    Nat.testBit_two_pow, Finset.mem_union, Finset.mem_erase, mem_vertexSet, List.mem_toFinset]
  refine or_congr_left ?_
  obtain rfl | h := eq_or_ne i w
  · simp [hu]
  · simp [h, h.symm]

/-- The vertices of a facet in which the vertex `i` is replaced by the new vertex `w`. -/
theorem vertexSet_replace {t i : ℕ} (hi : t.testBit i) :
    vertexSet ((t ^^^ 2 ^ i) ||| 2 ^ w) = insert w ((vertexSet t).erase i) := by
  ext j
  rw [mem_vertexSet, Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_xor, Nat.testBit_two_pow,
    Nat.testBit_two_pow, Finset.mem_insert, Finset.mem_erase, mem_vertexSet, decide_eq_true_iff,
    or_comm, eq_comm (a := w)]
  refine or_congr_right ?_
  obtain rfl | h := eq_or_ne j i
  · simp [hi]
  · simp [h, h.symm]

/-! ### The undoing of a starring -/

section Weld

variable (hL : ∀ t ∈ L, Maximal (· ∈ (complexOf L).faces) (vertexSet t)) (hs : σ.toFinset ∈ K.faces)
  (hw : w ∉ K.vertices) (hS : complexOf L = K.stellarSubdivisionB σ.toFinset w)
include hL hS

/-- The facets without the new vertex are faces of the complex before the subdivision, and do not
contain the simplex. -/
theorem mem_faces_of_notMem {t : ℕ} (ht : t ∈ L) (htw : ¬ t.testBit w) :
    vertexSet t ∈ K.faces ∧ ¬ σ.toFinset ⊆ vertexSet t := by
  obtain h | h : vertexSet t ∈ (K.stellarSubdivisionB σ.toFinset w).faces := hS ▸ (hL t ht).1
  · exact h
  · exact absurd (mem_vertexSet.1 h.1) htw

include hw

/-- The facets at the new vertex of a stellar subdivision. -/
theorem mem_iff_exists_insert {u : ℕ} (hu : u.testBit w) : u ∈ L ↔
    ∃ t, Maximal (· ∈ K.faces) t ∧ σ.toFinset ⊆ t ∧
      ∃ i ∈ σ.toFinset, insert w (t.erase i) = vertexSet u := by
  rw [mem_iff_maximal hL, hS, maximal_stellarSubdivisionB_iff hw (mem_vertexSet.2 hu)]

include hs

/-- The proofs find the facets that have been subdivided. -/
theorem mem_collapsed_iff {t : ℕ} : t ∈ collapsed w σ L ↔
    Maximal (· ∈ K.faces) (vertexSet t) ∧ σ.toFinset ⊆ vertexSet t := by
  have hw' : ∀ {t}, t ∈ K.faces → w ∉ t := fun ht h => hw (mem_vertices_of_mem ht h)
  simp only [collapsed, List.mem_dedup, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, huw⟩, rfl⟩
    obtain ⟨t, ht, hst, i, hi, hit⟩ := (mem_iff_exists_insert hL hw hS huw).1 hu
    have : vertexSet ((u ^^^ 2 ^ w) ||| maskOf σ) = t := by
      have := hw' ht.1
      rw [vertexSet_collapse huw, ← hit]
      grind
    exact this ▸ ⟨ht, hst⟩
  · rintro ⟨ht, hst⟩
    obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hs).1
    have hu := vertexSet_replace (w := w) (mem_vertexSet.1 (hst hi))
    have huw := mem_vertexSet.1 (hu ▸ Finset.mem_insert_self w _)
    refine ⟨_, ⟨(mem_iff_exists_insert hL hw hS huw).2 ⟨_, ht, hst, i, hi, hu.symm⟩, huw⟩,
      vertexSet_injective ?_⟩
    have := hw' ht.1
    rw [vertexSet_collapse huw, hu]
    grind

/-- Starring these facets again gives the facets at the new vertex. -/
theorem mem_star_collapsed_iff {u : ℕ} :
    u ∈ star w σ (collapsed w σ L) ↔ u ∈ L ∧ u.testBit w := by
  simp only [mem_star, mem_collapsed_iff hL hs hw hS]
  constructor
  · rintro ⟨t, ⟨ht, hst⟩, ⟨-, i, hi, rfl⟩ | ⟨h, -⟩⟩
    · have hi' := List.mem_toFinset.2 hi
      have hu := vertexSet_replace (w := w) (mem_vertexSet.1 (hst hi'))
      have huw := mem_vertexSet.1 (hu ▸ Finset.mem_insert_self w _)
      exact ⟨(mem_iff_exists_insert hL hw hS huw).2 ⟨_, ht, hst, i, hi', hu.symm⟩, huw⟩
    · exact absurd (fun i hi => mem_vertexSet.1 (hst (List.mem_toFinset.2 hi))) h
  · rintro ⟨hu, huw⟩
    obtain ⟨t, ht, hst, i, hi, hit⟩ := (mem_iff_exists_insert hL hw hS huw).1 hu
    have hwt : w ∉ t := fun h => hw (mem_vertices_of_mem ht.1 h)
    have h : vertexSet ((u ^^^ 2 ^ w) ||| maskOf σ) = t := by
      rw [vertexSet_collapse huw, ← hit]
      grind
    have hσ : ∀ j ∈ σ, ((u ^^^ 2 ^ w) ||| maskOf σ).testBit j := fun j hj =>
      mem_vertexSet.1 (h ▸ hst (List.mem_toFinset.2 hj))
    refine ⟨_, by rw [h]; exact ⟨ht, hst⟩, Or.inl ⟨hσ, i, List.mem_toFinset.1 hi, ?_⟩⟩
    exact vertexSet_injective (by rw [vertexSet_replace (hσ i (List.mem_toFinset.1 hi)), h, hit])

/-- The facets that the proofs find are those of the complex before the subdivision. -/
theorem complexOf_collapsed_append :
    complexOf (collapsed w σ L ++ L.filter fun t => !t.testBit w) = K := by
  ext v
  constructor
  · rintro ⟨hv, t, ht, hvt⟩
    have hvt' : v ⊆ vertexSet t := fun i hi => mem_vertexSet.2 (hvt i hi)
    obtain ht | ht := List.mem_append.1 ht
    · exact (K.isRelLowerSet_faces ((mem_collapsed_iff hL hs hw hS).1 ht).1.1).2 hvt' hv
    · obtain ⟨ht, htw⟩ := List.mem_filter.1 ht
      exact (K.isRelLowerSet_faces (mem_faces_of_notMem hL hS ht (by simpa using htw)).1).2 hvt' hv
  · intro hv
    have hwv : w ∉ v := fun h => hw (mem_vertices_of_mem hv h)
    obtain ⟨u, hu, hvu, h⟩ : ∃ u ∈ L, v ⊆ vertexSet u ∪ σ.toFinset ∧
        (u.testBit w ∨ v ⊆ vertexSet u) := by
      by_cases hσv : σ.toFinset ⊆ v
      · obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hs).1
        obtain ⟨-, u, hu, h⟩ : insert w (v.erase i) ∈ (complexOf L).faces :=
          hS ▸ insert_erase_mem_stellarSubdivisionB hw hv hσv hi
        refine ⟨u, hu, fun j hj => ?_, Or.inl (h w (Finset.mem_insert_self _ _))⟩
        have := h j
        grind [mem_vertexSet]
      · obtain ⟨-, u, hu, h⟩ : v ∈ (complexOf L).faces := hS ▸ Or.inl ⟨hv, hσv⟩
        have h' : v ⊆ vertexSet u := fun i hi => mem_vertexSet.2 (h i hi)
        exact ⟨u, hu, h'.trans Finset.subset_union_left, Or.inr h'⟩
    refine ⟨(K.isRelLowerSet_faces hv).1, ?_⟩
    by_cases huw : u.testBit w
    · refine ⟨(u ^^^ 2 ^ w) ||| maskOf σ, ?_, fun i hi => ?_⟩
      · simp only [collapsed, List.mem_append, List.mem_dedup, List.mem_map, List.mem_filter]
        exact Or.inl ⟨u, ⟨hu, huw⟩, rfl⟩
      · rw [← mem_vertexSet, vertexSet_collapse huw]
        have := hvu hi
        grind
    · exact ⟨u, List.mem_append_right _ (List.mem_filter.2 ⟨hu, by simpa using huw⟩),
        fun i hi => mem_vertexSet.1 (h.resolve_left huw hi)⟩

end Weld

/-- **The undoing of a starring is the official weld**: for a list of facets and a simplex whose
vertices are listed once, the computation gives a complex that contains the simplex exactly when the
official weld can be made, and then it gives the result of the weld. -/
theorem takes_weld_iff (hL : ∀ t ∈ L, Maximal (· ∈ (complexOf L).faces) (vertexSet t))
    (hN : ∀ v ∈ (complexOf L).vertices, v < N) (hσN : ∀ i ∈ σ, i < N) (hσ : σ.Nodup) :
    (StellarMove.Move.weld σ.toFinset w).Takes (complexOf L) K ↔
      σ.toFinset ∈ K.faces ∧ ∃ L', unstar N w σ L = some L' ∧ complexOf L' = K := by
  constructor
  · rintro ⟨hs, hw, hS⟩
    refine ⟨hs, _, if_pos ?_, complexOf_collapsed_append hL hs hw hS⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨canStar_iff.2 ⟨hN w (hS ▸ mem_vertices_stellarSubdivisionB hw hs), hσN,
      fun h => hw (mem_vertices_of_mem hs (List.mem_toFinset.2 h)), hσ, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro rfl
      exact (K.isRelLowerSet_faces hs).1.ne_empty rfl
    · rwa [complexOf_collapsed_append hL hs hw hS]
    · simp only [List.all_eq_true, List.mem_filter, Bool.not_eq_true', bne_iff_ne, ne_eq,
        land_eq_left_iff, testBit_maskOf]
      exact fun t ht h => (mem_faces_of_notMem hL hS ht.1 (by simp [ht.2])).2 fun i hi =>
        mem_vertexSet.2 (h i (List.mem_toFinset.1 hi))
    all_goals simp only [List.all_eq_true, List.contains_iff_mem, List.mem_filter,
      mem_star_collapsed_iff hL hs hw hS, imp_self, implies_true]
  · rintro ⟨hs, L', h, rfl⟩
    obtain ⟨h1, h2⟩ := unstar_spec h
    refine ⟨hs, (canStar_iff.1 h1).2.2.2.2.2, ?_⟩
    rw [← complexOf_star]
    ext s
    simp only [complexOf, h2]

/-- The same for the version that the kernel evaluates. -/
theorem takes_weld_iff_kernel (hL : ∀ t ∈ L, Maximal (· ∈ (complexOf L).faces) (vertexSet t))
    (hN : ∀ v ∈ (complexOf L).vertices, v < N) (hσN : ∀ i ∈ σ, i < N) (hσ : σ.Nodup) :
    (StellarMove.Move.weld σ.toFinset w).Takes (complexOf L) K ↔
      σ.toFinset ∈ K.faces ∧ ∃ L', Kernel.unstar N w σ L = some L' ∧ complexOf L' = K := by
  simp only [Kernel.unstar_eq, takes_weld_iff hL hN hσN hσ]

/-! ### Moves -/

/-- The official move of a move of the proofs, in which the vertices of the simplex are listed. -/
def toMove : Canon.FacetComplex.Move → StellarMove.Move ℕ
  | .up w σ => .subdivide σ.toFinset w
  | .down w σ => .weld σ.toFinset w

/-- **A move of the proofs is the official stellar move**, or it does not change the complex. -/
theorem takes_or_eq_of_apply {m : Canon.FacetComplex.Move} {L' : List ℕ}
    (h : m.apply N L = some L') :
    (toMove m).Takes (complexOf L) (complexOf L') ∨ complexOf L = complexOf L' := by
  have key : ∀ {w σ L L'}, canStar N w σ L = true →
      complexOf L' = (complexOf L).stellarSubdivisionB σ.toFinset w →
      (StellarMove.Move.subdivide σ.toFinset w).Takes (complexOf L) (complexOf L') ∨
        complexOf L = complexOf L' := fun {w σ L L'} hc h => by
    obtain ⟨-, -, -, -, hne, hw⟩ := canStar_iff.1 hc
    by_cases hσ : σ.toFinset ∈ (complexOf L).faces
    · exact Or.inl ⟨hσ, hw, h⟩
    · have hne' := (List.toFinset_nonempty_iff σ).2 hne
      exact Or.inr (by rw [h, stellarSubdivisionB_of_notMem hne' hσ])
  cases m with
  | up w σ =>
    obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
    obtain rfl := Option.some_inj.1 h
    exact key hc (complexOf_star w σ L)
  | down w σ =>
    obtain ⟨hc, h⟩ := unstar_spec h
    refine (key (L' := L) hc ?_).imp_right Eq.symm
    rw [← complexOf_star]
    ext s
    simp only [complexOf, h]

/-- **The stellar moves of lists of facets are the official ones**: if all vertices are less than
`N`, then an official move takes the complex of the list to `K` exactly when `K` is another complex
and the computation of this move succeeds and gives `K`. -/
theorem takes_iff (hL : ∀ t ∈ L, Maximal (· ∈ (complexOf L).faces) (vertexSet t))
    (hN : ∀ v, v ∈ (complexOf L).vertices ∨ v ∈ K.vertices → v < N) {M : StellarMove.Move ℕ} :
    M.Takes (complexOf L) K ↔ complexOf L ≠ K ∧
      ∃ m L', toMove m = M ∧ m.apply N L = some L' ∧ complexOf L' = K := by
  constructor
  · intro h
    cases M with
    | subdivide s a =>
      obtain ⟨hs, ha, rfl⟩ := h
      have ha' := mem_vertices_stellarSubdivisionB ha hs
      refine ⟨fun h => ha (h ▸ ha'), .up a s.toList, _, by rw [toMove, Finset.toList_toFinset],
        if_pos (canStar_iff.2 ⟨hN a (Or.inr ha'), fun i hi => hN i (Or.inl ?_), ?_, s.nodup_toList,
          ?_, ha⟩), by rw [complexOf_star, Finset.toList_toFinset]⟩
      · exact mem_vertices_of_mem hs (Finset.mem_toList.1 hi)
      · exact fun h => ha (mem_vertices_of_mem hs (Finset.mem_toList.1 h))
      · exact fun h => ((complexOf L).isRelLowerSet_faces hs).1.ne_empty (Finset.toList_eq_nil.1 h)
    | weld s a =>
      have hs : s ∈ K.faces := h.1
      have ha' := mem_vertices_stellarSubdivisionB h.2.1 hs
      refine ⟨fun h' => h.2.1 (h' ▸ h.2.2 ▸ ha'), .down a s.toList, ?_⟩
      rw [← s.toList_toFinset] at h
      obtain ⟨-, L', h, hK⟩ := (takes_weld_iff hL (fun v hv => hN v (Or.inl hv))
        (fun i hi => hN i (Or.inr (mem_vertices_of_mem hs (Finset.mem_toList.1 hi))))
        s.nodup_toList).1 h
      exact ⟨L', by rw [toMove, Finset.toList_toFinset], h, hK⟩
  · rintro ⟨hne, m, L', rfl, h, rfl⟩
    exact (takes_or_eq_of_apply h).resolve_right hne

/-- The same for the version that the kernel evaluates. -/
theorem takes_iff_kernel (hL : ∀ t ∈ L, Maximal (· ∈ (complexOf L).faces) (vertexSet t))
    (hN : ∀ v, v ∈ (complexOf L).vertices ∨ v ∈ K.vertices → v < N) {M : StellarMove.Move ℕ} :
    M.Takes (complexOf L) K ↔ complexOf L ≠ K ∧
      ∃ m L', toMove m = M ∧ Kernel.applyMove N m L = some L' ∧ complexOf L' = K := by
  simp only [Kernel.applyMove_eq, takes_iff hL hN]

end Published2.Links.FacetComplex
