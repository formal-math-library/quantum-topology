/-
The length of alternating products in an amalgam.
-/
import Canon.Lemmas.GroupTheory.PushoutAlternating

/-!
# The length of alternating products in an amalgam

An alternating product of letters outside the base has at most as many letters as any product of
letters of the factors equal to it.  So an element whose powers are alternating products of
unbounded length is conjugate into no factor.

## Main results

* `Monoid.PushoutI.length_le_of_listProd_eq`
* `Monoid.PushoutI.exists_list_eq`
* `Monoid.PushoutI.not_forall_conj_pow_mem_range`
-/

open Function Monoid

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H]
  {φ : ∀ i, H →* G i}

/-- An alternating product is at most as long as any product of letters equal to it. -/
theorem length_le_of_listProd_eq (hφ : ∀ i, Injective (φ i)) {L : List (Σ i, G i)}
    (hchain : L.IsChain fun x y => x.1 ≠ y.1) (hred : ∀ g ∈ L, g.2 ∉ (φ g.1).range)
    {K : List (Σ i, G i)}
    (h : (L.map fun g => of (φ := φ) g.1 g.2).prod = (K.map fun g => of (φ := φ) g.1 g.2).prod) :
    L.length ≤ K.length := by
  classical
  induction K generalizing L with
  | nil =>
    rcases L with - | ⟨g, L⟩
    · exact le_rfl
    · exact absurd ⟨1, by rw [map_one, h]; simp⟩
        (listProd_notMem_range_base hφ (List.cons_ne_nil g L) hchain hred)
  | cons k K ih =>
    obtain ⟨i, x⟩ := k
    have h' : of (φ := φ) i x⁻¹ * (L.map fun g => of (φ := φ) g.1 g.2).prod =
        (K.map fun g => of (φ := φ) g.1 g.2).prod := by
      rw [h, List.map_cons, List.prod_cons, map_inv, inv_mul_cancel_left]
    rcases L with - | ⟨⟨j, y⟩, L⟩
    · exact Nat.zero_le _
    rw [List.map_cons, List.prod_cons, ← mul_assoc] at h'
    obtain ⟨hhead, htail⟩ := List.isChain_cons.1 hchain
    have htailred : ∀ g ∈ L, g.2 ∉ (φ g.1).range := fun g hg =>
      hred g (List.mem_cons_of_mem _ hg)
    by_cases hij : i = j
    · obtain rfl := hij
      rw [← map_mul] at h'
      by_cases hbase : x⁻¹ * y ∈ (φ i).range
      · obtain ⟨d, hd⟩ := hbase
        rcases L with - | ⟨⟨l, z⟩, L⟩
        · simp
        have := ih (L := ⟨l, φ l d * z⟩ :: L) ?_ ?_ ?_
        · simp only [List.length_cons] at this ⊢
          omega
        · exact List.isChain_cons.2 (List.isChain_cons.1 htail)
        · intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact fun hmem => htailred ⟨l, z⟩ List.mem_cons_self
              ((Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.2 ⟨d, rfl⟩)).1 hmem)
          · exact htailred g (List.mem_cons_of_mem _ hg)
        · rw [← h', ← hd, of_apply_eq_base]
          simp [of_apply_eq_base, mul_assoc]
      · have := ih (L := ⟨i, x⁻¹ * y⟩ :: L) (List.isChain_cons.2 ⟨hhead, htail⟩) (fun g hg => by
          rcases List.mem_cons.1 hg with rfl | hg
          exacts [hbase, htailred g hg]) (by simpa using h')
        simp only [List.length_cons] at this ⊢
        omega
    · by_cases hbase : x⁻¹ ∈ (φ i).range
      · obtain ⟨d, hd⟩ := hbase
        have := ih (L := ⟨j, φ j d * y⟩ :: L) (List.isChain_cons.2 ⟨hhead, htail⟩) (fun g hg => by
          rcases List.mem_cons.1 hg with rfl | hg
          · exact fun hmem => hred ⟨j, y⟩ List.mem_cons_self
              ((Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.2 ⟨d, rfl⟩)).1 hmem)
          · exact htailred g hg) (by
            rw [← h', ← hd, of_apply_eq_base]
            simp [of_apply_eq_base])
        simp only [List.length_cons] at this ⊢
        omega
      · have := ih (L := ⟨i, x⁻¹⟩ :: ⟨j, y⟩ :: L) (List.isChain_cons.2 ⟨fun g hg => by
            cases hg; exact hij, hchain⟩) (fun g hg => by
          rcases List.mem_cons.1 hg with rfl | hg
          exacts [hbase, hred g hg]) (by rw [← h']; simp [mul_assoc])
        simp only [List.length_cons] at this ⊢
        omega

/-- Every element is a product of letters of the factors, if there is a factor. -/
theorem exists_list_eq [Nonempty ι] (z : PushoutI φ) :
    ∃ K : List (Σ i, G i), (K.map fun g => of (φ := φ) g.1 g.2).prod = z := by
  induction z using PushoutI.induction_on with
  | of i g => exact ⟨[⟨i, g⟩], by simp⟩
  | base h => exact ⟨[⟨Classical.arbitrary ι, φ _ h⟩], by simp [of_apply_eq_base]⟩
  | mul x y hx hy =>
    obtain ⟨K, rfl⟩ := hx
    obtain ⟨K', rfl⟩ := hy
    exact ⟨K ++ K', by simp⟩

/-- **An element with long powers is conjugate into no factor.** -/
theorem not_forall_conj_pow_mem_range [Nonempty ι] (hφ : ∀ i, Injective (φ i)) {w : PushoutI φ}
    (hw : ∀ n : ℕ, ∃ L : List (Σ i, G i), n ≤ L.length ∧
      (L.IsChain fun x y => x.1 ≠ y.1) ∧ (∀ g ∈ L, g.2 ∉ (φ g.1).range) ∧
      ∃ m : ℕ, (L.map fun g => of (φ := φ) g.1 g.2).prod = w ^ m)
    (h : PushoutI φ) (i : ι) : h * w * h⁻¹ ∉ (of (φ := φ) i).range := by
  rintro ⟨x, hx⟩
  obtain ⟨K, hK⟩ := exists_list_eq h⁻¹
  obtain ⟨K', hK'⟩ := exists_list_eq h
  obtain ⟨L, hlen, hchain, hred, m, hL⟩ := hw (K.length + K'.length + 2)
  have := length_le_of_listProd_eq hφ hchain hred (K := K ++ ⟨i, x ^ m⟩ :: K') (by
    rw [hL, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hK, hK',
      map_pow, hx, conj_pow]
    simp [mul_assoc])
  simp only [List.length_append, List.length_cons] at this
  omega

end Monoid.PushoutI
