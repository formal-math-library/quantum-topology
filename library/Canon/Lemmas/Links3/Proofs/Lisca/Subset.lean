import Canon.Lemmas.Knot.SliceRibbon.Lisca.Standard
import Canon.Published3.Lisca.Subset

/-!
# Configurations as subsets of the diagonal lattice

The proof of Lisca's theorem works with tables of integers, whose rows and columns are numbered by
finite sets `R` and `C` of natural numbers.  The rows of a table are the vectors of a subset of the
diagonal lattice `𝐃ⁿ`, for any numberings of the rows and of the columns from `1` to `n`.
-/

namespace Published3.Links.LiscaSubset

open Finset Matrix Knot.SliceRibbon

variable {n : ℕ} {v : ℕ → ℕ → ℤ} {R C : Finset ℕ}

/-- The rows of a table as vectors of the lattice `𝐃ⁿ`, with the rows and the columns numbered by
`ρ` and `γ`. -/
def vectors (v : ℕ → ℕ → ℤ) (ρ : Fin n ≃ R) (γ : Fin n ≃ C) (i j : Fin n) : ℤ :=
  v (ρ i) (γ j)

variable (ρ : Fin n ≃ R) (γ : Fin n ≃ C)

/-- The dot product of two vectors is the product of the rows. -/
theorem vectors_dotProduct (i j : Fin n) :
    vectors v ρ γ i ⬝ᵥ vectors v ρ γ j = Lisca.ip v C (ρ i) (ρ j) :=
  (γ.sum_comp fun k => v (ρ i) k * v (ρ j) k).trans
    (Finset.sum_coe_sort C fun k => v (ρ i) k * v (ρ j) k)

/-- The excess is Lisca's invariant `I(S)`. -/
theorem configExcess_eq : Lisca.configExcess v R C = Published3.Lisca.excess (vectors v ρ γ) := by
  simp only [Lisca.configExcess, Published3.Lisca.excess, vectors_dotProduct]
  exact ((ρ.sum_comp fun r => Lisca.ip v C r r - 3).trans
    (Finset.sum_coe_sort R fun r => Lisca.ip v C r r - 3)).symm

/-- Two vectors are linked when they have a basis vector in common. -/
private theorem isLinked_iff (v w : Fin n → ℤ) :
    Published3.Lisca.IsLinked v w ↔ ∃ i, v i ≠ 0 ∧ w i ≠ 0 := by
  constructor
  · rintro ⟨e, he, hv, hw⟩
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.mp hv)
    refine ⟨i, left_ne_zero_of_mul hi, fun h => hw ?_⟩
    have h1 : 0 < e i * e i := mul_self_pos.2 (right_ne_zero_of_mul hi)
    have h2 : e i * e i + ∑ k ∈ univ.erase i, e k * e k = 1 :=
      (add_sum_erase univ (fun k => e k * e k) (mem_univ i)).trans (neg_inj.1 he)
    have h3 : ∀ k ∈ univ.erase i, 0 ≤ e k * e k := fun k _ => mul_self_nonneg _
    have h4 := (sum_eq_zero_iff_of_nonneg h3).1 (by linarith [sum_nonneg h3])
    rw [neg_eq_zero]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · rw [hk, h, zero_mul]
    · rw [mul_self_eq_zero.1 (h4 k (mem_erase.2 ⟨hk, mem_univ k⟩)), mul_zero]
  · rintro ⟨i, hv, hw⟩
    exact ⟨Pi.single i 1, by simp, by simpa using hv, by simpa using hw⟩

/-- Rows are linked when they share a column. -/
private theorem isLinked_vectors_iff (i j : Fin n) :
    Published3.Lisca.IsLinked (vectors v ρ γ i) (vectors v ρ γ j) ↔
      ∃ k ∈ C, v (ρ i) k ≠ 0 ∧ v (ρ j) k ≠ 0 := by
  rw [isLinked_iff]
  constructor
  · rintro ⟨k, h⟩
    exact ⟨γ k, (γ k).2, h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨γ.symm ⟨k, hk⟩, by simpa [vectors] using h⟩

/-- For tables without zero rows the two notions of irreducibility agree. -/
theorem irreducible_iff (h0 : ∀ r ∈ R, ∃ k ∈ C, v r k ≠ 0) :
    Lisca.Irreducible v R C ↔ Published3.Lisca.IsIrreducible (Set.range (vectors v ρ γ)) := by
  constructor
  · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    classical
    let T : Finset ℕ := R.filter fun r => ∀ hr : r ∈ R, Relation.ReflTransGen
      (fun a b => b ∈ Set.range (vectors v ρ γ) ∧ Published3.Lisca.IsLinked a b)
      (vectors v ρ γ i) (vectors v ρ γ (ρ.symm ⟨r, hr⟩))
    have hT : T = R := by
      refine h T (filter_subset _ _) ⟨ρ i, mem_filter.2 ⟨(ρ i).2, fun _ => ?_⟩⟩ ?_
      · rw [Subtype.coe_eta, Equiv.symm_apply_apply]
      · intro r hr s hs k hk hrk hsk
        rw [mem_filter] at hr ⊢
        refine ⟨hs, fun _ => (hr.2 hr.1).tail ⟨⟨_, rfl⟩, (isLinked_vectors_iff ρ γ _ _).2 ?_⟩⟩
        exact ⟨k, hk, by simpa using hrk, by simpa using hsk⟩
    have hj := (mem_filter.1 (hT.symm ▸ (ρ j).2 : (ρ j : ℕ) ∈ T)).2 (ρ j).2
    rwa [Subtype.coe_eta, Equiv.symm_apply_apply] at hj
  · rintro h T hT ⟨r, hr⟩ hcl
    refine hT.antisymm fun s hs => ?_
    have key : ∀ x, Relation.ReflTransGen
        (fun a b => b ∈ Set.range (vectors v ρ γ) ∧ Published3.Lisca.IsLinked a b)
        (vectors v ρ γ (ρ.symm ⟨r, hT hr⟩)) x →
        x ∈ Set.range (vectors v ρ γ) ∧ ∀ i, vectors v ρ γ i = x → (ρ i : ℕ) ∈ T := by
      intro x hx
      induction hx with
      | refl =>
        refine ⟨⟨_, rfl⟩, fun i hi => ?_⟩
        obtain ⟨k, hk, hrk⟩ := h0 r (hT hr)
        have hik := congrFun hi (γ.symm ⟨k, hk⟩)
        simp only [vectors, Equiv.apply_symm_apply] at hik
        exact hcl r hr _ (ρ i).2 k hk hrk (hik ▸ hrk)
      | tail _ hab ih =>
        refine ⟨hab.1, fun i hi => ?_⟩
        obtain ⟨⟨j, rfl⟩, hT'⟩ := ih
        obtain ⟨k, hk, h1, h2⟩ := (isLinked_vectors_iff ρ γ j i).1 (hi ▸ hab.2)
        exact hcl _ (hT' j rfl) _ (ρ i).2 k hk h1 h2
    have := (key _ (h _ ⟨_, rfl⟩ _ ⟨ρ.symm ⟨s, hs⟩, rfl⟩)).2 _ rfl
    rwa [Equiv.apply_symm_apply] at this

/-- In general they differ for the tables of zeros with several rows, as these are one and the same
vector. -/
theorem isIrreducible_iff : Published3.Lisca.IsIrreducible (Set.range (vectors v ρ γ)) ↔
    Lisca.Irreducible v R C ∨ ∀ r ∈ R, ∀ k ∈ C, v r k = 0 := by
  by_cases h0 : ∀ r ∈ R, ∃ k ∈ C, v r k ≠ 0
  · rw [← irreducible_iff ρ γ h0, iff_self_or]
    rintro h T hT ⟨r, hr⟩ -
    obtain ⟨k, hk, hrk⟩ := h0 r (hT hr)
    exact absurd (h r (hT hr) k hk) hrk
  push Not at h0
  obtain ⟨r, hr, hr0⟩ := h0
  constructor
  · refine fun h => .inr fun s hs k hk => ?_
    rcases (h _ ⟨ρ.symm ⟨r, hr⟩, rfl⟩ _ ⟨ρ.symm ⟨s, hs⟩, rfl⟩).cases_head with
      he | ⟨_, ⟨⟨i, rfl⟩, hx⟩, -⟩
    · have := congrFun he (γ.symm ⟨k, hk⟩)
      simp only [vectors, Equiv.apply_symm_apply] at this
      exact this ▸ hr0 k hk
    · obtain ⟨k, hk, hrk, -⟩ := (isLinked_vectors_iff ρ γ _ i).1 hx
      rw [Equiv.apply_symm_apply] at hrk
      exact absurd (hr0 k hk) hrk
  · intro h
    have hz : ∀ i, vectors v ρ γ i = 0 := by
      refine fun i => funext fun j => ?_
      rcases h with h | h
      · have hR : {r} = R := h {r} (singleton_subset_iff.2 hr) (singleton_nonempty r)
          fun s hs _ _ k hk hsk => absurd (hr0 k hk) (mem_singleton.1 hs ▸ hsk)
        have hi : (ρ i : ℕ) = r := mem_singleton.1 (hR ▸ (ρ i).2)
        exact (congrArg (v · (γ j)) hi).trans (hr0 _ (γ j).2)
      · exact h _ (ρ i).2 _ (γ j).2
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hz i, hz j]

/-- A list of the rows of a configuration runs along its only path when the vectors in this order
form a standard subset. -/
theorem isStd_iff (h : Lisca.IsConfig v R C) :
    Lisca.IsStd v R C (List.ofFn fun i => (ρ i : ℕ)) ↔
      Published3.Lisca.IsStandardSubset (vectors v ρ γ) := by
  constructor
  · intro hZ
    obtain ⟨b, hb⟩ := Lisca.eq_range'_of_isChain hZ.nodup
      (hZ.chain.imp fun _ _ ha => ha.imp And.left And.left)
    rw [List.length_ofFn] at hb
    have hρ : (∀ i, (ρ i : ℕ) = b + i) ∨ ∀ i, (ρ i : ℕ) = b + (n - 1 - i) := by
      refine hb.imp (fun e i => ?_) fun e i => ?_ <;>
        have := List.getElem_of_eq e (i := i) (by simp) <;> simpa using this
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩ <;> rw [vectors_dotProduct]
    · exact neg_le_neg (h.two_le _ (ρ i).2)
    · have := List.isChain_iff_getElem.1 hZ.chain i (by simp [hij])
      simp only [List.getElem_ofFn, hij, Fin.eta] at this
      rw [this.spec.2.2.2.1, neg_neg]
    · rw [h.ip_eq_zero _ (ρ i).2 _ (ρ j).2, neg_zero] <;>
        rcases hρ with hρ | hρ <;> rw [hρ i, hρ j] <;> omega
  · intro hS
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_ofFn] at hi
      have h1 := hS.neighbour ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      rw [vectors_dotProduct] at h1
      rw [List.getElem_ofFn, List.getElem_ofFn]
      rcases h.ip_cases (ρ ⟨i, by omega⟩).2 (ρ ⟨i + 1, hi⟩).2 (fun e => by
        have := ρ.injective (Subtype.ext e)
        simp at this) with h2 | h2
      · omega
      · exact h2.2
    · exact List.nodup_ofFn.2 (Subtype.val_injective.comp ρ.injective)
    · ext r
      rw [List.mem_toFinset, List.mem_ofFn]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (ρ i).2, fun hr => ⟨ρ.symm ⟨r, hr⟩, by simp⟩⟩

end Published3.Links.LiscaSubset
