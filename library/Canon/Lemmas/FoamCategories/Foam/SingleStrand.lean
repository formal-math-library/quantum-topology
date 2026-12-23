/-
The endomorphisms of a single `1`-strand, and zips.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.OneStrand
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# Foams on one and on two strands

In degree zero only the multiples of the identity are endomorphisms of the straight strand `1`;
and the zip and the unzip of two facets are not zero.

* `FoamCat.NFoamDiagrams.exists_smul_id_of_mem_deg`: degree zero.
* `FoamCat.NFoamDiagrams.foam_zip_ne_zero`, `FoamCat.NFoamDiagrams.foam_unzip_ne_zero`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Finsupp

namespace FoamCat

namespace NFoamDiagrams

open SymModel FoamTwoCategory

/-- **The endomorphisms of degree zero of a strand `1` are the scalars.** -/
theorem exists_smul_id_of_mem_deg {k : Type u} [CommRing k] {n : ℕ} (a : NFoamDiagrams k n)
    (ha : eraseObject (label a) = some [1]) (η : 𝟙 a ⟶ 𝟙 a)
    (hη : η ∈ Grading.deg (𝟙 a) (𝟙 a) 0) : ∃ c : k, η = c • 𝟙 (𝟙 a) := by
  obtain ⟨m, hm, hd, e⟩ := (Hom₂.mem_degree_iff (gdeg := FoamGen.degree) (f := η)).1 hη
  have hm' : m ∈ cellsBetween (𝟙 a) (𝟙 a) := hm
  simp only [cellsBetween, word_id, ha] at hm'
  obtain ⟨c, rfl⟩ := exists_smul_one_of_mem_cells hm' hd
  refine ⟨c, ?_⟩
  rw [← foam_one, ← foam_smul c (one_mem_cells _ _), foam_eq_mk (f := 𝟙 a) (g := 𝟙 a) hm]
  exact e.symm

/-- The labels of an object are not zero. -/
theorem ne_zero_of_eraseObject_pair {n : ℕ} {o : FoamObject n} {a b : ℕ}
    (h : eraseObject o = some [a, b]) : a ≠ 0 ∧ b ≠ 0 := by
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.1 h
  have hm : ∀ x ∈ [a, b], x ≠ 0 := fun x hx => by
    rw [← hl] at hx
    simpa using (List.mem_filter.1 hx).2
  exact ⟨hm a (by simp), hm b (by simp)⟩

variable {k : Type u} [Field k] [CharZero k] {n : ℕ} {x : NFoamDiagrams k n} {a b : ℕ}

/-- **A zip is not zero.** -/
theorem foam_zip_ne_zero (hab : a + b ≤ n) (hx : eraseObject (label x) = some [a, b])
    (f g : x ⟶ x) (hf : word f = []) (hg : word g = [.split 0 a, .merge 0]) :
    foam f g (pieceCell k [] (.zip a b) []) ≠ 0 := by
  obtain ⟨ha, hb⟩ : a ≠ 0 ∧ b ≠ 0 := ne_zero_of_eraseObject_pair hx
  have hA := card_band (n := n) (h := 0) (a := a) (by omega)
  have hB := card_band (n := n) (h := a) (a := b) (by omega)
  have hd : Disjoint (band n 0 a) (band n a b) := by simpa using disjoint_band (h := 0) hab
  have hne : band n 0 a ≠ ∅ ∧ band n a b ≠ ∅ :=
    ⟨fun e => ha (by rw [← hA, e, Finset.card_empty]),
      fun e => hb (by rw [← hB, e, Finset.card_empty])⟩
  refine foam_ne_zero_of_value ?_ (x := fun i : Fin n => ((i : ℕ) : k))
    (fun i j h => Fin.ext (Nat.cast_injective h)) (c := [band n 0 a, band n a b])
    (c' := [band n 0 a, band n a b]) (s := pathOf [[] ++ [band n 0 a, band n a b] ++ []]) ?_ ?_ ?_
  · have h := pieceCell_zip_mem (k := k) [] a b [] hab
    simp only [List.nil_append, List.append_nil, eraseZeros, List.filter_cons, List.filter_nil,
      ne_eq, ha, hb, decide_not, decide_false, Bool.not_false, if_true, splitWord, mergeWord,
      or_self, if_false, List.length_nil, List.singleton_append] at h
    simp only [cellsBetween, hf, hg, hx]
    exact h
  · exact ⟨_, hx, by simp [Colours, hA, hB]⟩
  · rw [hf]
    exact ⟨rfl, by simp [pathOf, hne.1, hne.2]⟩
  · have h := stateOp_zip (fun i : Fin n => ((i : ℕ) : k)) (L := []) (R := []) (CL := [])
      (CR := []) rfl (A := band n 0 a) (B := band n a b)
    rw [hA, hB] at h
    rw [h, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.single_ne_zero.2
      (discriminant_ne_zero _ (fun i j h => Fin.ext (Nat.cast_injective h)) hd.symm)

/-- **An unzip is not zero.** -/
theorem foam_unzip_ne_zero (hab : a + b ≤ n) (hx : eraseObject (label x) = some [a, b])
    (f g : x ⟶ x) (hf : word f = []) (hg : word g = [.split 0 a, .merge 0]) :
    foam g f (pieceCell k [] (.unzip a b) []) ≠ 0 := by
  obtain ⟨ha, hb⟩ : a ≠ 0 ∧ b ≠ 0 := ne_zero_of_eraseObject_pair hx
  have hA := card_band (n := n) (h := 0) (a := a) (by omega)
  have hB := card_band (n := n) (h := a) (a := b) (by omega)
  have hd : Disjoint (band n 0 a) (band n a b) := by simpa using disjoint_band (h := 0) hab
  have hne : band n 0 a ≠ ∅ ∧ band n a b ≠ ∅ :=
    ⟨fun e => ha (by rw [← hA, e, Finset.card_empty]),
      fun e => hb (by rw [← hB, e, Finset.card_empty])⟩
  refine foam_ne_zero_of_value ?_ (x := fun i : Fin n => ((i : ℕ) : k))
    (fun i j h => Fin.ext (Nat.cast_injective h)) (c := [band n 0 a, band n a b])
    (c' := [band n 0 a, band n a b])
    (s := pathOf [[] ++ [band n 0 a, band n a b] ++ [], [] ++ [band n 0 a ∪ band n a b] ++ [],
      [] ++ [band n 0 a, band n a b] ++ []]) ?_ ?_ ?_
  · have h := pieceCell_unzip_mem (k := k) [] a b [] hab
    simp only [List.nil_append, List.append_nil, eraseZeros, List.filter_cons, List.filter_nil,
      ne_eq, ha, hb, decide_not, decide_false, Bool.not_false, if_true, splitWord, mergeWord,
      or_self, if_false, List.length_nil, List.singleton_append] at h
    simp only [cellsBetween, hf, hg, hx]
    exact h
  · exact ⟨_, hx, by simp [Colours, hA, hB]⟩
  · rw [hg, show [WebStep.split 0 a, WebStep.merge 0] =
        splitWord ([] : List ℕ) a b ++ mergeWord [] a b by simp [splitWord, mergeWord, ha, hb]]
    refine isPath_pathOf_append (U := [[] ++ [band n 0 a, band n a b] ++ []])
      (a := [] ++ [band n 0 a ∪ band n a b] ++ []) ?_ ?_
    · refine (isPath_splitWord [] rfl (by rw [Finset.card_union_of_disjoint hd, hA, hB]) _ _).2
        ⟨band n 0 a, Finset.mem_powersetCard.2 ⟨Finset.subset_union_left, hA⟩, ?_, ?_⟩ <;>
        simp [Finset.union_sdiff_cancel_left hd, visible, pathOf, hne.1, hne.2]
    · have h := (isPath_mergeWord [] (CL := []) (CR := []) rfl (band n 0 a) (band n a b) _ _).2
        ⟨hd, rfl, rfl⟩
      simpa [hA, hB, visible, hne.1, hne.2] using h
  · have h := stateOp_unzip (fun i : Fin n => ((i : ℕ) : k)) (L := []) (R := []) (CL := [])
      (CR := []) rfl hd hd rfl rfl
    rw [hA, hB, if_pos rfl] at h
    rw [h]
    exact Finsupp.single_ne_zero.2 one_ne_zero

end NFoamDiagrams

end FoamCat
