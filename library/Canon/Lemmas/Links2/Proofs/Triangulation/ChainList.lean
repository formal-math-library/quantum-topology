/-
The listed chains of faces of tetrahedra and the official barycentric subdivision.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.ChainList

/-!
# Listed chains of faces and the barycentric subdivision

The list `NormalSurfaces.Retriangulate.chainList` of the proofs subdivides cells that meet in faces:
its tetrahedra are the chains of a cell, a side, an edge and a corner, with a number for each face.
The cells may be any polytopes with three sides at each corner.  When they are the tetrahedra of a
simplicial complex, the numbers name the faces of the complex, each face once, and the listed
tetrahedra are those of the official barycentric subdivision `DefectTQFT.barycentricSubdivision`.

## Main results

* `Published2.Links.Triangulation.bijOn_labelledFace`: the numbers name the faces.
* `Published2.Links.Triangulation.mem_barycentricSubdivision_iff`: the simplices of the official
  subdivision are the faces of the listed tetrahedra.
-/

open NormalSurfaces.Retriangulate DefectTQFT

namespace Published2.Links.Triangulation

/-- The tetrahedra of a list as cells: each is listed by its corners, with the label of the corner
as its key and the labels of the other three corners as the numbers of the sides opposite them. -/
def simplexCells (L : List (List ℕ)) : List (List (List ℕ × List ℕ)) :=
  L.map fun l => l.map fun a => ([a], l.erase a)

/-- The face with the number `n` among the chains of faces, as a set of corners. -/
def labelledFace (L : List (List ℕ)) (n : ℕ) : Finset ℕ :=
  ((allFaces (simplexCells L)).getD (n - 1) []).toFinset.image List.headI

variable {L : List (List ℕ)}

/-- The sides at a corner are those opposite the other corners. -/
private abbrev sides (p : {l // l ∈ L}) (j : {a // a ∈ p.1.toFinset}) :
    Finset {a // a ∈ p.1.toFinset} :=
  Finset.univ.erase j

/-- The corners as points of the line; only that they are different is used. -/
private abbrev corner (p : {l // l ∈ L}) (j : {a // a ∈ p.1.toFinset}) : ℝ :=
  (j : ℕ)

/-- The tetrahedra of a list are listed as cells in the sense of the proofs. -/
private theorem isCellListing_simplexCells (hL : ∀ l ∈ L, l.length = 4 ∧ l.Nodup) :
    IsCellListing (sides (L := L)) corner (fun _ => LinearMap.id) (simplexCells L)
      (fun key => (key.headI : ℝ)) (fun _ i => i) := by
  have hlist (l : List ℕ) (hl : l ∈ L) :
      IsListedCell (sides (L := L)) corner (fun _ => LinearMap.id)
        (fun key => (key.headI : ℝ)) (fun _ i => i) ⟨l, hl⟩ (l.map fun a => ([a], l.erase a)) := by
    have h (a : ℕ) (ha : a ∈ l) :
        IsCornerEntry (sides (L := L)) corner (fun _ => LinearMap.id)
          (fun key => (key.headI : ℝ)) (fun _ i => i) ⟨l, hl⟩ ⟨a, List.mem_toFinset.2 ha⟩
          ([a], l.erase a) := by
      refine ⟨rfl, by rw [List.length_erase_of_mem ha, (hL l hl).1], (hL l hl).2.erase a, ?_⟩
      ext b
      simp [(hL l hl).2.mem_erase_iff]
    constructor
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      exact ⟨_, h a ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨_, List.mem_map_of_mem (List.mem_toFinset.1 ha), h a (List.mem_toFinset.1 ha)⟩
  refine ⟨fun p => Subtype.val_injective, fun cell hcell => ?_,
    fun p => ⟨_, List.mem_map_of_mem p.2, hlist p.1 p.2⟩, fun k hk k' hk' e => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hcell
    exact ⟨⟨l, hl⟩, hlist l hl⟩
  · have hkey : ∀ key ∈ allKeys (simplexCells L), key = [key.headI] := by
      intro key hkey
      simp only [allKeys, simplexCells, List.mem_flatMap, List.mem_map] at hkey
      obtain ⟨_, ⟨l, -, rfl⟩, hkey⟩ := hkey
      obtain ⟨_, hc, rfl⟩ := hkey
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hc
      rfl
    rw [hkey k hk, hkey k' hk', Nat.cast_injective e]

/-- The corners of a tetrahedron that are opposite none of the sides in `S`. -/
private def rest (p : {l // l ∈ L}) (S : Finset {a // a ∈ p.1.toFinset}) : Finset ℕ :=
  Sᶜ.image Subtype.val

/-- A listed face that is the intersection of the sides in `S`. -/
private theorem image_headI_eq {p : {l // l ∈ L}} {S : Finset {a // a ∈ p.1.toFinset}}
    {C : Finset (List ℕ)}
    (h : C.image (fun key => (key.headI : ℝ)) =
      faceSet (sides (L := L)) corner (fun _ => LinearMap.id) p S) :
    C.image List.headI = rest p S := by
  refine Finset.image_injective (Nat.cast_injective (R := ℝ)) ?_
  rw [Finset.image_image, rest, Finset.image_image]
  refine h.trans (congrArg (Finset.image _) ?_)
  ext j
  simp only [NormalSurfaces.faceCorners, Finset.mem_filter, Finset.subset_erase, Finset.mem_univ,
    Finset.subset_univ, Finset.mem_compl, true_and]

/-- The corners opposite none of some sides at one corner are a face. -/
private theorem rest_mem {K : PreAbstractSimplicialComplex ℕ}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L, s ⊆ l.toFinset) {p : {l // l ∈ L}}
    {j : {a // a ∈ p.1.toFinset}} {S : Finset {a // a ∈ p.1.toFinset}} (h : S ⊆ sides p j) :
    rest p S ∈ K.faces := by
  refine (hK _).2 ⟨⟨j, Finset.mem_image_of_mem _ (Finset.mem_compl.2 fun hj => ?_)⟩, p.1, p.2,
    fun a ha => ?_⟩
  · exact Finset.notMem_erase j _ (h hj)
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    exact b.2

/-- The number of a listed face names it. -/
private theorem labelledFace_idxOf {C : List (List ℕ)} (hC : C ∈ allFaces (simplexCells L)) :
    labelledFace L ((allFaces (simplexCells L)).idxOf C + 1) = C.toFinset.image List.headI := by
  simp [labelledFace, List.getElem_idxOf, List.idxOf_lt_length_iff.2 hC]

/-- The numbers of the tetrahedra name the faces in a flag of a listed tetrahedron. -/
private theorem exists_rest (hL : ∀ l ∈ L, l.length = 4 ∧ l.Nodup) {t : List ℕ}
    (ht : t ∈ (chainList (simplexCells L)).2) :
    ∃ (p : {l // l ∈ L}) (j : {a // a ∈ p.1.toFinset})
      (S : Fin 4 → Finset {a // a ∈ p.1.toFinset}), (∀ i, S i ⊆ sides p j) ∧ Monotone S ∧
        ∀ n ∈ t, n ∈ Set.Icc 1 (chainList (simplexCells L)).1 ∧
          ∃ i, labelledFace L n = rest p (S i) := by
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 ht
  obtain ⟨p, j, S, hS, hmono, hlen, himg⟩ := (isCellListing_simplexCells hL).exists_flag hF
  refine ⟨p, j, S, fun i => (hS i).1, fun i i' h => hmono i i' h, fun n hn => ?_⟩
  obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hn
  have hC' : C ∈ allFaces (simplexCells L) := mem_allFaces.2 ⟨F, hF, hC⟩
  refine ⟨⟨Nat.succ_pos _, List.idxOf_lt_length_iff.2 hC'⟩, ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
  refine ⟨⟨i, hlen ▸ hi⟩, ?_⟩
  rw [labelledFace_idxOf hC']
  refine image_headI_eq ?_
  rw [← himg, List.getD_eq_getElem _ _ hi]

/-- **The listed tetrahedra are those of the official barycentric subdivision**: let `K` be the
complex of the tetrahedra in the list `L`.  The simplices of its barycentric subdivision are the
nonempty subsets of the tetrahedra in the list of the chains of faces, read as sets of faces. -/
theorem mem_barycentricSubdivision_iff (hL : ∀ l ∈ L, l.length = 4 ∧ l.Nodup)
    {K : PreAbstractSimplicialComplex ℕ}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L, s ⊆ l.toFinset) (c : Finset (Finset ℕ)) :
    c ∈ (barycentricSubdivision K).faces ↔
      c.Nonempty ∧ ∃ t ∈ (chainList (simplexCells L)).2, c ⊆ t.toFinset.image (labelledFace L) := by
  classical
  refine and_congr_right fun hc => ⟨fun ⟨hcK, hchain⟩ => ?_, fun ⟨t, ht, hct⟩ => ?_⟩
  · obtain ⟨t, ht, hmax⟩ := c.exists_max_image Finset.card hc
    obtain ⟨m, hm, hmin⟩ := c.exists_min_image Finset.card hc
    have hsub (s : Finset ℕ) (hs : s ∈ c) : m ⊆ s ∧ s ⊆ t :=
      ⟨(hchain.total hm hs).elim id fun h => (Finset.eq_of_subset_of_card_le h (hmin s hs)).ge,
        (hchain.total hs ht).elim id fun h => (Finset.eq_of_subset_of_card_le h (hmax s hs)).ge⟩
    obtain ⟨-, l, hl, htl⟩ := (hK t).1 (hcK t ht)
    obtain ⟨⟨j, hj⟩, -⟩ := (hK m).1 (hcK m hm)
    let co (s : Finset ℕ) : Finset {a // a ∈ l.toFinset} := {i | (i : ℕ) ∉ s}
    obtain ⟨F, hF, h⟩ := (isCellListing_simplexCells hL).exists_flag_of_chain (p := ⟨l, hl⟩)
      (j := ⟨j, htl ((hsub m hm).2 hj)⟩) (𝒮 := c.image co) (by
        simp only [Finset.forall_mem_image]
        intro s hs i hi
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩
        rintro rfl
        exact (Finset.mem_filter.1 hi).2 ((hsub s hs).1 hj)) (by
        simp only [Finset.forall_mem_image]
        have hco {s s' : Finset ℕ} (h : s ⊆ s') : co s' ⊆ co s := fun i hi =>
          Finset.mem_filter.2 ⟨Finset.mem_univ i, fun hs => (Finset.mem_filter.1 hi).2 (h hs)⟩
        exact fun s hs s' hs' => (hchain.total hs hs').symm.imp hco hco)
    refine ⟨_, List.mem_map_of_mem hF, fun s hs => ?_⟩
    obtain ⟨C, hC, hCs⟩ := h _ (Finset.mem_image_of_mem co hs)
    refine Finset.mem_image.2 ⟨_, List.mem_toFinset.2 (List.mem_map_of_mem hC), ?_⟩
    rw [labelledFace_idxOf (mem_allFaces.2 ⟨F, hF, hC⟩), image_headI_eq hCs]
    ext a
    simp only [rest, co, Finset.mem_image, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, not_not]
    exact ⟨fun ⟨i, hi, hia⟩ => hia ▸ hi, fun ha => ⟨⟨a, htl ((hsub s hs).2 ha)⟩, ha, rfl⟩⟩
  · obtain ⟨p, j, S, hS, hmono, hp⟩ := exists_rest hL ht
    have key (s : Finset ℕ) (hs : s ∈ c) : ∃ i, s = rest p (S i) := by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (hct hs)
      exact (hp n (List.mem_toFinset.1 hn)).2
    refine ⟨fun s hs => ?_, fun s hs s' hs' _ => ?_⟩
    · obtain ⟨i, rfl⟩ := key s hs
      exact rest_mem hK (hS i)
    · obtain ⟨i, rfl⟩ := key s hs
      obtain ⟨i', rfl⟩ := key s' hs'
      rcases le_total i i' with h | h
      · exact Or.inr (Finset.image_subset_image (Finset.compl_subset_compl.2 (hmono h)))
      · exact Or.inl (Finset.image_subset_image (Finset.compl_subset_compl.2 (hmono h)))

/-- **The numbers name the faces**: the numbers that occur in the list of the chains of faces name
the faces of the complex of the tetrahedra in the list `L`, and each face has one number. -/
theorem bijOn_labelledFace (hL : ∀ l ∈ L, l.length = 4 ∧ l.Nodup)
    {K : PreAbstractSimplicialComplex ℕ}
    (hK : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L, s ⊆ l.toFinset) :
    Set.BijOn (labelledFace L) (Set.Icc 1 (chainList (simplexCells L)).1) K.faces := by
  classical
  obtain ⟨hinj, hface⟩ := (isCellListing_simplexCells hL).labelFace_spec
  have hcast (n : ℕ) (hn : n ∈ Set.Icc 1 (chainList (simplexCells L)).1) :
      IsCellListing.labelFace (simplexCells L) (fun key => (key.headI : ℝ))
        ⟨n, Nat.lt_succ_of_le hn.2⟩ = ((allFaces (simplexCells L)).getD (n - 1) []).toFinset.image
          fun key => (key.headI : ℝ) := if_neg (Nat.one_le_iff_ne_zero.1 hn.1)
  refine ⟨fun n hn => ?_, fun n hn n' hn' e => ?_, fun s hs => ?_⟩
  · obtain ⟨p, S, ⟨j, hj⟩, h⟩ := hface ⟨n, Nat.lt_succ_of_le hn.2⟩ (Nat.one_le_iff_ne_zero.1 hn.1)
    rw [labelledFace, image_headI_eq ((hcast n hn).symm.trans h.symm)]
    exact rest_mem hK hj
  · refine congrArg Fin.val (hinj ((hcast n hn).trans (Eq.trans ?_ (hcast n' hn').symm)))
    have := congrArg (Finset.image (Nat.cast : ℕ → ℝ)) e
    rwa [labelledFace, labelledFace, Finset.image_image, Finset.image_image] at this
  · obtain ⟨-, t, ht, hst⟩ := (mem_barycentricSubdivision_iff hL hK {s}).1
      ⟨Finset.singleton_nonempty s, by simpa using hs, by simp⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (hst (Finset.mem_singleton_self s))
    obtain ⟨_, _, _, _, _, h⟩ := exists_rest hL ht
    exact ⟨n, (h n (List.mem_toFinset.1 hn)).1, rfl⟩

end Published2.Links.Triangulation
