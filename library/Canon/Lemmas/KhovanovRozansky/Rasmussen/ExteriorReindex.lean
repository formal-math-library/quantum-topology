import Canon.Lemmas.KhovanovRozansky.Rasmussen.KoszulIdentities

/-!
# The exterior operators in another order of the index set

The exterior multiplication `wedge a` and the contraction `contract b` are written on the
coefficients of an element of the exterior algebra in the basis of the subsets of a linearly
ordered index set. A bijection `σ` of the index set onto a second linearly ordered set changes
these coefficients by the signs of the permutations that sort the images of the subsets, and
carries the two operators of the first order to those of the second. Changing the sign of some
basis vectors is the diagonal change of coefficients by the parity of the number of these
vectors in a subset.

## Main results

* `KhovanovRozansky.Rasmussen.exteriorReindex`: the change of coefficients.
* `KhovanovRozansky.Rasmussen.exteriorReindex_wedge`,
  `KhovanovRozansky.Rasmussen.exteriorReindex_contract`: it carries the exterior multiplication
  and the contraction to those of the reindexed vector and covector.
* `KhovanovRozansky.Rasmussen.wedge_twist`, `KhovanovRozansky.Rasmussen.contract_twist`: the
  diagonal change of signs carries them to those of the vector and the covector with opposite
  entries on the chosen indices.
-/

namespace KhovanovRozansky

namespace Rasmussen

section Reindex

variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {A : Type*} [CommRing A] (σ : ι ≃ κ)

/-- The number of pairs of elements of `J` whose order `σ` reverses. -/
def inversions (J : Finset ι) : ℕ :=
  ((J ×ˢ J).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- The pairs that `σ` reverses in `J`: those that avoid `r`, those that end at `r` and those
that begin at `r`. -/
theorem inversions_eq_add_erase (r : ι) (J : Finset ι) (hr : r ∈ J) :
    inversions σ J =
      inversions σ (J.erase r) + (J.filter fun s => s < r ∧ σ r < σ s).card +
        (J.filter fun s => r < s ∧ σ s < σ r).card := by
  classical
  have key : ∀ K : Finset ι, inversions σ K =
      ∑ x ∈ K, ∑ y ∈ K, if x < y ∧ σ y < σ x then 1 else 0 := by
    intro K
    rw [inversions, Finset.card_filter, Finset.sum_product]
  rw [key, key, Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase J _ hr]
  have h1 : ∀ x ∈ J.erase r, (∑ y ∈ J, if x < y ∧ σ y < σ x then 1 else 0) =
      (if x < r ∧ σ r < σ x then 1 else 0) +
        ∑ y ∈ J.erase r, if x < y ∧ σ y < σ x then 1 else 0 := by
    intro x _
    rw [← Finset.add_sum_erase J _ hr]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.add_sum_erase J
    (fun s => if s < r ∧ σ r < σ s then 1 else 0) hr]
  simp only [lt_self_iff_false, false_and, if_false, zero_add]
  ring

/-- C-REORDER-1.  The sign of the position of `σ r` in the image of `J`, against the sign of
the position of `r` in `J`: the parity of the number of elements of `J` that `σ` moves to the
other side of `r`.  (Both for `r ∈ J`, used with `J.erase r`, and for `r ∉ J`, used with
`insert r J`.) -/
theorem koszulSign_map_mul (r : ι) (J : Finset ι) (hr : r ∈ J) :
    (koszulSign (σ r) (J.map σ.toEmbedding) : A) * koszulSign r J =
      (-1) ^ inversions σ J * (-1) ^ inversions σ (J.erase r) := by
  classical
  have hmap : ((J.map σ.toEmbedding).filter (· < σ r)).card =
      (J.filter fun s => σ s < σ r).card := by
    rw [Finset.filter_map, Finset.card_map]
    rfl
  have h1 : (J.filter fun s => σ s < σ r).card =
      (J.filter fun s => s < r ∧ σ s < σ r).card +
        (J.filter fun s => r < s ∧ σ s < σ r).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun s => s < r),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    · exact Finset.filter_congr fun s _ => and_comm
    · refine Finset.filter_congr fun s _ => ?_
      constructor
      · rintro ⟨h, h'⟩
        refine ⟨lt_of_le_of_ne (not_lt.1 h') ?_, h⟩
        rintro rfl
        exact lt_irrefl _ h
      · rintro ⟨h, h'⟩
        exact ⟨h', not_lt.2 h.le⟩
  have h2 : (J.filter fun s => s < r).card =
      (J.filter fun s => s < r ∧ σ s < σ r).card +
        (J.filter fun s => s < r ∧ σ r < σ s).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun s => σ s < σ r),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    refine Finset.filter_congr fun s _ => ?_
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, lt_of_le_of_ne (not_lt.1 h') ?_⟩
      intro he
      exact h.ne (σ.injective he).symm
    · rintro ⟨h, h'⟩
      exact ⟨h, not_lt.2 h'.le⟩
  have sq : ∀ n : ℕ, ((-1 : A) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]
    simp
  rw [koszulSign, koszulSign, hmap, h1, h2, inversions_eq_add_erase σ r J hr]
  simp only [pow_add]
  linear_combination
    ((-1 : A) ^ (J.filter fun s => r < s ∧ σ s < σ r).card *
        (-1) ^ (J.filter fun s => s < r ∧ σ r < σ s).card) *
      sq (J.filter fun s => s < r ∧ σ s < σ r).card -
    ((-1 : A) ^ (J.filter fun s => r < s ∧ σ s < σ r).card *
        (-1) ^ (J.filter fun s => s < r ∧ σ r < σ s).card) *
      sq (inversions σ (J.erase r))

/-- The sign of an index is its own inverse. -/
theorem koszulSign_mul_self (r : ι) (J : Finset ι) :
    (koszulSign r J : A) * koszulSign r J = 1 := by
  rw [koszulSign, ← mul_pow]
  simp

/-- The sign of the position of `σ r` in the image of `J`, against the sign of the position of
`r` in `J`, for an index `r` outside `J`. -/
theorem koszulSign_map_mul_of_notMem (r : ι) (J : Finset ι) (hr : r ∉ J) :
    (koszulSign (σ r) (J.map σ.toEmbedding) : A) * koszulSign r J =
      (-1) ^ inversions σ (insert r J) * (-1) ^ inversions σ J := by
  have h := koszulSign_map_mul (A := A) σ r (insert r J) (Finset.mem_insert_self r J)
  rwa [Finset.erase_insert hr, koszulSign_insert_of_not_lt (lt_irrefl r), Finset.map_insert,
    Equiv.toEmbedding_apply, koszulSign_insert_of_not_lt (lt_irrefl (σ r))] at h

/-- The coefficients of an element of the exterior algebra in the basis of another order of the
index set: the coefficient at the image of `J` is the coefficient at `J` times the sign of the
permutation that sorts the image of `J`. -/
def exteriorReindex : (Finset ι → A) ≃ₗ[A] (Finset κ → A) where
  toFun y I := (-1) ^ inversions σ (I.map σ.symm.toEmbedding) * y (I.map σ.symm.toEmbedding)
  invFun z J := (-1) ^ inversions σ J * z (J.map σ.toEmbedding)
  map_add' y y' := by
    funext I
    simp [mul_add]
  map_smul' c y := by
    funext I
    simp [mul_left_comm]
  left_inv y := by
    funext J
    have hJ : (J.map σ.toEmbedding).map σ.symm.toEmbedding = J := by simp [Finset.map_map]
    simp only [hJ]
    rw [← mul_assoc, ← mul_pow]
    simp
  right_inv z := by
    funext I
    have hI : (I.map σ.symm.toEmbedding).map σ.toEmbedding = I := by simp [Finset.map_map]
    simp only [hI]
    rw [← mul_assoc, ← mul_pow]
    simp

/-- The coefficients of the reindexed element. -/
theorem exteriorReindex_apply (y : Finset ι → A) (I : Finset κ) :
    exteriorReindex σ y I =
      (-1) ^ inversions σ (I.map σ.symm.toEmbedding) * y (I.map σ.symm.toEmbedding) :=
  rfl

/-- C-REORDER-2.  Reindexing carries the exterior multiplication by `a` to the exterior
multiplication by the reindexed vector. -/
theorem exteriorReindex_wedge (a : ι → A) (y : Finset ι → A) :
    exteriorReindex σ (wedge a y) = wedge (fun r => a (σ.symm r)) (exteriorReindex σ y) := by
  funext I
  simp only [exteriorReindex_apply, wedge_apply, Finset.mul_sum]
  refine Finset.sum_equiv σ (fun r => by simp) fun r hr => ?_
  have h := koszulSign_map_mul (A := A) σ r _ hr
  have hI : (I.map σ.symm.toEmbedding).map σ.toEmbedding = I := by simp [Finset.map_map]
  rw [hI] at h
  have hF : ((-1 : A) ^ inversions σ ((I.map σ.symm.toEmbedding).erase r)) *
      (-1) ^ inversions σ ((I.map σ.symm.toEmbedding).erase r) = 1 := by
    rw [← mul_pow]
    simp
  have hK := koszulSign_mul_self (A := A) r (I.map σ.symm.toEmbedding)
  have he : (I.erase (σ r)).map σ.symm.toEmbedding = (I.map σ.symm.toEmbedding).erase r := by
    rw [Finset.map_erase]
    simp
  rw [he, Equiv.symm_apply_apply]
  linear_combination (a r * y ((I.map σ.symm.toEmbedding).erase r)) *
    (-(koszulSign r (I.map σ.symm.toEmbedding) *
          (-1) ^ inversions σ ((I.map σ.symm.toEmbedding).erase r)) * h -
      (-1) ^ inversions σ (I.map σ.symm.toEmbedding) *
          koszulSign r (I.map σ.symm.toEmbedding) * hF +
      koszulSign (σ r) I * (-1) ^ inversions σ ((I.map σ.symm.toEmbedding).erase r) * hK)

/-- C-REORDER-3.  Reindexing carries the contraction with `b` to the contraction with the
reindexed covector. -/
theorem exteriorReindex_contract [Fintype ι] [Fintype κ] (b : ι → A) (y : Finset ι → A) :
    exteriorReindex σ (contract b y) =
      contract (fun r => b (σ.symm r)) (exteriorReindex σ y) := by
  funext I
  simp only [exteriorReindex_apply, contract_coeff, Finset.mul_sum]
  refine Finset.sum_equiv σ (fun r => by simp) fun r hr => ?_
  have hr' : r ∉ I.map σ.symm.toEmbedding := Finset.mem_compl.1 hr
  have h := koszulSign_map_mul_of_notMem (A := A) σ r _ hr'
  have hI : (I.map σ.symm.toEmbedding).map σ.toEmbedding = I := by simp [Finset.map_map]
  rw [hI] at h
  have hF : ((-1 : A) ^ inversions σ (insert r (I.map σ.symm.toEmbedding))) *
      (-1) ^ inversions σ (insert r (I.map σ.symm.toEmbedding)) = 1 := by
    rw [← mul_pow]
    simp
  have hK := koszulSign_mul_self (A := A) r (I.map σ.symm.toEmbedding)
  have he : (insert (σ r) I).map σ.symm.toEmbedding = insert r (I.map σ.symm.toEmbedding) := by
    rw [Finset.map_insert]
    simp
  rw [he, Equiv.symm_apply_apply]
  linear_combination (b r * y (insert r (I.map σ.symm.toEmbedding))) *
    (-(koszulSign r (I.map σ.symm.toEmbedding) *
          (-1) ^ inversions σ (insert r (I.map σ.symm.toEmbedding))) * h -
      (-1) ^ inversions σ (I.map σ.symm.toEmbedding) *
          koszulSign r (I.map σ.symm.toEmbedding) * hF +
      koszulSign (σ r) I * (-1) ^ inversions σ (insert r (I.map σ.symm.toEmbedding)) * hK)

/-- C-TWIST-1.  Changing the sign of the coefficients at the sets that meet `s` in an odd number
of elements carries the exterior multiplication by `a` to the exterior multiplication by the
vector with the opposite entries on `s`. -/
theorem wedge_twist (s : Finset ι) (a : ι → A) (y : Finset ι → A) :
    wedge a (fun I => (-1) ^ (I ∩ s).card * y I) =
      fun I => (-1) ^ (I ∩ s).card * wedge (fun r => if r ∈ s then -a r else a r) y I := by
  funext I
  simp only [wedge_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  by_cases hrs : r ∈ s
  · have hc : (I ∩ s).card = (I.erase r ∩ s).card + 1 := by
      rw [Finset.erase_inter, Finset.card_erase_add_one (Finset.mem_inter.2 ⟨hr, hrs⟩)]
    rw [if_pos hrs, hc, pow_succ]
    ring
  · have hc : I.erase r ∩ s = I ∩ s := by
      rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun h => hrs (Finset.mem_inter.1 h).2]
    rw [if_neg hrs, hc]
    ring

/-- C-TWIST-2.  The same for the contraction. -/
theorem contract_twist [Fintype ι] (s : Finset ι) (b : ι → A) (y : Finset ι → A) :
    contract b (fun I => (-1) ^ (I ∩ s).card * y I) =
      fun I => (-1) ^ (I ∩ s).card * contract (fun r => if r ∈ s then -b r else b r) y I := by
  funext I
  simp only [contract_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ∉ I := Finset.mem_compl.1 hr
  by_cases hrs : r ∈ s
  · have hc : (insert r I ∩ s).card = (I ∩ s).card + 1 := by
      rw [Finset.insert_inter_of_mem hrs,
        Finset.card_insert_of_notMem fun h => hr' (Finset.mem_inter.1 h).1]
    rw [if_pos hrs, hc, pow_succ]
    ring
  · rw [if_neg hrs, Finset.insert_inter_of_notMem hrs]
    ring

end Reindex

end Rasmussen

end KhovanovRozansky
