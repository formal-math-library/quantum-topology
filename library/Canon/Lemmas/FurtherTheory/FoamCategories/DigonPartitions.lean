/-
The digon is a sum of shifted identities.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.SchurBlisters
import Canon.Lemmas.FoamCategories.Comparison.DigonSum

/-!
# The decomposition of a digon

Over every commutative ring the digon with the edges `a` and `b` is the sum of shifted identity webs
over the partitions in the box of `b` rows and `a` columns. The caps of the summands carry the Schur
function of a partition on the front edge, their cups that of the dual of its complement on the back
edge; these have complementary exponents, so that the caps and cups are dual to each other.

* `FurtherTheory.partExp_union`: the exponents of a partition and of the dual of its complement.
* `FurtherTheory.schurCup_mul_schurCap_eq`: the cups are dual to the caps.
* `FurtherTheory.nonempty_digon_iso`: the decomposition in `nFoam`.
-/

universe u

open PresentedBicategory

namespace FurtherTheory

open FoamCat FoamHomogeneous

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The exponents of a partition. -/
def partExp {r : ℕ} (β : Fin r → ℕ) : List ℕ := List.ofFn fun i => β i + i.rev

/-- A partition has as many exponents as rows. -/
@[simp]
theorem length_partExp {r : ℕ} (β : Fin r → ℕ) : (partExp β).length = r := by simp [partExp]

/-- The exponents of a partition decrease strictly. -/
theorem partExp_pairwise {r : ℕ} {β : Fin r → ℕ} (h : Antitone β) :
    (partExp β).Pairwise (· > ·) := by
  rw [partExp, List.pairwise_ofFn]
  intro i j hij
  have h₁ := h hij.le
  have h₂ := Fin.lt_def.1 hij
  simp only [Fin.val_rev]
  omega

/-- The Schur function of a partition has its exponents. -/
theorem schurSheet_partExp {r w : ℕ} {β : Fin r → ℕ} (h : Antitone β) (hw : ∀ i, β i ≤ w)
    (L R : List ℕ) : schurSheet k L (partExp β) R =
      facetDecor k L r R (columnSchur k r (colLengths β w)) := by
  have key : ∀ (l : List ℕ) (hl : r = l.length), l.Pairwise (· > ·) →
      (∀ i : Fin l.length, expPart l i = β (i.cast hl.symm)) → schurSheet k L l R =
        facetDecor k L r R (columnSchur k r (colLengths β w)) := by
    rintro l rfl hp he
    obtain rfl : expPart l = β := funext he
    rw [schurSheet, columnSchur_colLengths_congr _ (expPart_le hp) hw]
  refine key _ (length_partExp β).symm (partExp_pairwise h) fun i => ?_
  have hi : (i : ℕ) < r := by simpa using i.2
  have e : (partExp β)[(i : ℕ)] = β ⟨i, hi⟩ + (r - (i + 1)) := by simp [partExp]
  have hl := length_partExp β
  rw [expPart, Fin.getElem_fin, e]
  change _ = β ⟨i, hi⟩
  omega

/-- In an upward closed set of indices the last ones come first. -/
theorem lt_card_filter_iff {b : ℕ} {p : Fin b → Prop} [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p i → p j) (i : Fin b) :
    (i : ℕ) < (Finset.univ.filter p).card ↔ p i.rev := by
  constructor
  · intro hi
    by_contra h
    have := Finset.card_le_card (s := Finset.univ.filter p) (t := Finset.Ioi i.rev) fun j hj =>
      Finset.mem_Ioi.2 (not_le.1 fun hle => h (hp _ _ hle (Finset.mem_filter.1 hj).2))
    rw [Fin.card_Ioi, Fin.val_rev] at this
    omega
  · intro h
    have := Finset.card_le_card (s := Finset.Ici i.rev) (t := Finset.univ.filter p) fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hp _ _ (Finset.mem_Ici.1 hj) h⟩
    rw [Fin.card_Ici, Fin.val_rev] at this
    omega

/-- The dual of the complement of a partition with parts at most `a`. -/
def dualPart {b : ℕ} (a : ℕ) (α : Fin b → ℕ) (j : Fin a) : ℕ :=
  (Finset.univ.filter fun i => (j : ℕ) < a - α i).card

section Dual

variable {a b : ℕ} {α : Fin b → ℕ}

/-- The dual of the complement is a partition. -/
theorem dualPart_antitone : Antitone (dualPart a α) := fun p q hpq =>
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (Fin.le_def.1 hpq).trans_lt hi

/-- The parts of the dual are at most the number of rows. -/
theorem dualPart_le (j : Fin a) : dualPart a α j ≤ b :=
  (Finset.card_le_univ _).trans (by simp)

/-- The columns of the dual are the rows of the complement. -/
theorem colLengths_dualPart (h : Antitone α) :
    colLengths (dualPart a α) b = fun i => a - α i.rev := by
  funext i
  have key (j : Fin a) : (i : ℕ) < dualPart a α j ↔ (j : ℕ) < a - α i.rev :=
    lt_card_filter_iff (p := fun i => (j : ℕ) < a - α i) (fun p q hpq hp => by
      have := h hpq
      omega) i
  simp only [colLengths, key, Fin.card_filter_val_lt, Nat.sub_le, min_eq_right]

/-- The exponents of a partition and those of the dual of its complement are different. -/
theorem partExp_disjoint (h : Antitone α) (h' : ∀ i, α i ≤ a) :
    (partExp (dualPart a α)).Disjoint (partExp α) := by
  intro x hx hx'
  simp only [partExp, List.mem_ofFn] at hx hx'
  obtain ⟨j, rfl⟩ := hx
  obtain ⟨i, hi⟩ := hx'
  have key := lt_card_filter_iff (p := fun i => (j : ℕ) < a - α i) (fun p q hpq hp => by
      have := h hpq
      omega) i.rev
  rw [Fin.rev_rev] at key
  change _ < dualPart a α j ↔ _ at key
  have := h' i
  simp only [Fin.val_rev] at hi key
  omega

/-- A partition has as many exponents as rows. -/
theorem card_partExp (h : Antitone α) : (partExp α).toFinset.card = b := by
  rw [List.toFinset_card_of_nodup ((partExp_pairwise h).imp fun h => ne_of_gt h), length_partExp]

/-- The exponents of a partition and those of the dual of its complement are the numbers below
`a + b`. -/
theorem partExp_union (h : Antitone α) (h' : ∀ i, α i ≤ a) :
    (partExp (dualPart a α)).toFinset ∪ (partExp α).toFinset = Finset.range (a + b) := by
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · simp only [partExp, Finset.mem_union, List.mem_toFinset, List.mem_ofFn, Fin.val_rev] at hx
    rw [Finset.mem_range]
    rcases hx with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · have := dualPart_le (α := α) j
      omega
    · have := h' i
      omega
  · rw [Finset.card_union_of_disjoint
        (List.disjoint_toFinset_iff_disjoint.2 (partExp_disjoint h h')),
      card_partExp dualPart_antitone, card_partExp h, Finset.card_range]

/-- A partition of the box whose exponents avoid those of the dual of `β` is `β`. -/
theorem eq_of_disjoint {β : Fin b → ℕ} (h : Antitone α) (h' : ∀ i, α i ≤ a) (hβ : Antitone β)
    (hβ' : ∀ i, β i ≤ a) (hd : (partExp (dualPart a β)).Disjoint (partExp α)) : α = β := by
  have hs : (partExp α).toFinset = (partExp β).toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_partExp h, card_partExp hβ])
    have hx' := (partExp_union h h').subset (Finset.mem_union_right _ hx)
    rw [← partExp_union hβ hβ', Finset.mem_union] at hx'
    exact hx'.resolve_left fun h₀ => hd (List.mem_toFinset.1 h₀) (List.mem_toFinset.1 hx)
  have hl : partExp α = partExp β := (partExp_pairwise h).eq_of_mem_iff (partExp_pairwise hβ)
    fun x => by rw [← List.mem_toFinset, hs, List.mem_toFinset]
  funext i
  exact Nat.add_right_cancel (congrFun (List.ofFn_injective hl) i)

end Dual

section Digon

/-- A Schur function with the exponents `0, …, r - 1` is `1`. -/
theorem schurSheet_eq_one {l : List ℕ} (h : l.Pairwise (· > ·)) (hl : ∀ x ∈ l, x < l.length)
    (L R : List ℕ) : schurSheet k L l R = 1 := by
  have h₀ (i : Fin l.length) : expPart l i ≤ 0 := by
    have h₁ := getElem_add_le_of_pairwise h (Nat.zero_le i) i.2
    have h₂ := hl _ (List.getElem_mem (Nat.zero_lt_of_lt i.2))
    simp only [expPart, Fin.getElem_fin]
    omega
  rw [schurSheet, columnSchur_colLengths _ _ (Nat.zero_le _) h₀, columnSchur_of_isEmpty,
    facetDecor_one]

variable (k) (L : List ℕ) (a b : ℕ) (R : List ℕ)

/-- The cap of a digon with the Schur function of `α` on its front edge. -/
noncomputable def schurCap (α : Fin b → ℕ) : FoamCell k :=
  whisk k (mergeWord L a b) (splitWord L a b)
      (facetDecor k (L ++ [a]) b R (columnSchur k b (colLengths α a))) *
    pieceCell k L (.cap a b) R

/-- The cup of a digon that is dual to `schurCap`: its back edge has the Schur function of the dual
of the complement of `α`. -/
noncomputable def schurCup (α : Fin b → ℕ) : FoamCell k :=
  ((-1 : k) ^ (b * a - ∑ i, α i)) • (pieceCell k L (.cup a b) R *
    whisk k (mergeWord L a b) (splitWord L a b)
      (facetDecor k L a (b :: R) (columnSchur k a fun i : Fin b => a - α i.rev)))

variable {k L a b R}

/-- Decorated cups and caps are foams. -/
theorem schurCupCap_mem (h : a + b ≤ n) (α : Fin b → ℕ) :
    schurCap k L a b R α ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R)))
        (mergeWord L a b ++ splitWord L a b) [] ∧
      schurCup k L a b R α ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R))) []
        (mergeWord L a b ++ splitWord L a b) := by
  refine ⟨mul_mem_cells (digonDecor_mem ?_) (pieceCell_cap_mem L a b R h), Submodule.smul_mem _ _
    (mul_mem_cells (pieceCell_cup_mem L a b R h) (digonDecor_mem ?_))⟩
  · simpa using facetDecor_mem (k := k) (n := n) (L ++ [a]) b R _
  · simpa using facetDecor_mem (k := k) (n := n) L a (b :: R) _

/-- The identity of a digon is the sum over the partitions of the box. -/
theorem sum_schurCap_mul_schurCup (h : a + b ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) (mergeWord L a b ++ splitWord L a b)
      (mergeWord L a b ++ splitWord L a b) 1
      (∑ α ∈ boxPartitions b a, schurCap k L a b R (fun i => α i) *
        schurCup k L a b R fun i => α i) := by
  refine FoamEq.of_rel_sub ?_ (one_mem_cells _ _) (Submodule.sum_mem _ fun α _ =>
    mul_mem_cells (schurCupCap_mem h _).1 (schurCupCap_mem h _).2)
  simp only [foamRel, Set.mem_union]
  refine .inl (.inl (.inr (.inr (.inl ⟨L, a, b, R, rfl, rfl, rfl, ?_⟩))))
  simp [boxSum, placed, schurCap, schurCup, mul_assoc]

/-- Cups and caps pair to a blister of Schur functions. -/
theorem schurCup_mul_schurCap {α β : Fin b → ℕ} (hα : Antitone α) (hα' : ∀ i, α i ≤ a)
    (hβ : Antitone β) : schurCup k L a b R β * schurCap k L a b R α =
      ((-1 : k) ^ (b * a - ∑ i, β i)) •
        schurBlister k L (partExp (dualPart a β)) (partExp α) R := by
  rw [schurBlister, length_partExp, length_partExp, schurSheet_partExp hα hα',
    schurSheet_partExp dualPart_antitone dualPart_le, colLengths_dualPart hβ]
  simp [schurCup, schurCap, blisterFoam, mul_assoc]

/-- A partition of a box is a decreasing function. -/
theorem antitone_of_mem_boxPartitions {α : Fin b → Fin (a + 1)} (hα : α ∈ boxPartitions b a) :
    Antitone fun i => (α i : ℕ) := fun i j hij => (Finset.mem_filter.1 hα).2 i j hij

/-- The cup and the cap of two partitions pair to zero, and those of one to a sign. -/
theorem schurCup_mul_schurCap_sign (h : a + b ≤ n) {α β : Fin b → Fin (a + 1)}
    (hα : α ∈ boxPartitions b a) (hβ : β ∈ boxPartitions b a) :
    ∃ ε : k, ε * ε = 1 ∧ FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
      (schurCup k L a b R (fun i => β i) * schurCap k L a b R fun i => α i)
      (if α = β then ε • 1 else 0) := by
  have hα₁ := antitone_of_mem_boxPartitions hα
  have hβ₁ := antitone_of_mem_boxPartitions hβ
  have hα₂ (i) : (α i : ℕ) ≤ a := Nat.lt_succ_iff.1 (α i).2
  have hβ₂ (i) : (β i : ℕ) ≤ a := Nat.lt_succ_iff.1 (β i).2
  have key := schurBlister_merge (k := k) (n := n) L
    (partExp_pairwise (dualPart_antitone (a := a) (α := fun i => (β i : ℕ))))
    (partExp_pairwise hα₁) R (by simpa using h)
  rw [schurCup_mul_schurCap hα₁ hα₂ hβ₁]
  simp only [length_partExp] at key
  have hs : ((-1 : k) ^ (b * a - ∑ i, (β i : ℕ))) * (-1) ^ (b * a - ∑ i, (β i : ℕ)) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  split_ifs with hab
  · subst hab
    obtain ⟨m, h₁, h₂, h₃, ε, hε, e⟩ := key.2 (partExp_disjoint hα₁ hα₂)
    have hm : schurSheet k L m R = 1 := schurSheet_eq_one h₁ (fun x hx => by
      rw [h₂, ← Finset.mem_range, ← partExp_union hα₁ hα₂, Finset.mem_union, List.mem_toFinset,
        List.mem_toFinset]
      exact (h₃ x).1 hx) L R
    refine ⟨(-1) ^ (b * a - ∑ i, (α i : ℕ)) * ε, by rw [mul_mul_mul_comm, hs, hε, one_mul], ?_⟩
    rw [mul_smul, ← hm]
    exact e.smul _
  · refine ⟨1, one_mul 1, ?_⟩
    have h₀ := (key.1 fun hd => hab (funext fun i => Fin.ext
      (congrFun (eq_of_disjoint hα₁ hα₂ hβ₁ hβ₂ hd) i))).smul ((-1) ^ (b * a - ∑ i, (β i : ℕ)))
    rwa [smul_zero] at h₀

/-- **The cups are dual to the caps**: by the decomposition of the identity the signs are `1`. -/
theorem schurCup_mul_schurCap_eq (h : a + b ≤ n) {α β : Fin b → Fin (a + 1)}
    (hα : α ∈ boxPartitions b a) (hβ : β ∈ boxPartitions b a) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
      (schurCup k L a b R (fun i => β i) * schurCap k L a b R fun i => α i)
      (if α = β then 1 else 0) := by
  obtain ⟨ε, hε, e⟩ := schurCup_mul_schurCap_sign (k := k) (L := L) (R := R) h hα hβ
  split_ifs at e ⊢ with hab
  · subst hab
    have hC (γ : Fin b → ℕ) := (schurCupCap_mem (k := k) (L := L) (R := R) h γ).1
    have hD (γ : Fin b → ℕ) := (schurCupCap_mem (k := k) (L := L) (R := R) h γ).2
    have e₁ := (FoamEq.mul_left (hD fun i => α i)
      ((sum_schurCap_mul_schurCup (k := k) (L := L) (R := R) h).mul_right (hC fun i => α i)))
    rw [one_mul, Finset.sum_mul, Finset.mul_sum] at e₁
    have e₂ : ∀ γ ∈ boxPartitions b a, FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
        (schurCup k L a b R (fun i => α i) * (schurCap k L a b R (fun i => γ i) *
          schurCup k L a b R (fun i => γ i) * schurCap k L a b R fun i => α i))
        (if γ = α then 1 else 0) := fun γ hγ => by
      have hm := mul_mem_cells (hD fun i => γ i) (hC fun i => α i)
      obtain ⟨ε', -, e'⟩ := schurCup_mul_schurCap_sign (k := k) (L := L) (R := R) h hγ hα
      have e₃ := e'.mul_right hm
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ (schurCup k L a b R fun i => γ i)]
      split_ifs at e₃ ⊢ with hγα
      · subst hγα
        have e₄ := (e.mul_right hm).trans (.of_eq (by rw [smul_mul_assoc, one_mul]))
        refine e₄.trans ((e.smul ε).trans (.of_eq ?_))
        rw [smul_smul, hε, one_smul]
      · rwa [zero_mul] at e₃
    refine e₁.trans ((FoamEq.sum _ e₂).trans (.of_eq ?_))
    rw [Finset.sum_ite_eq', if_pos hα]
  · exact e

/-- The degrees of the decorated cups and caps. -/
theorem isDeg_schurCupCap {α : Fin b → ℕ} (h' : ∀ i, α i ≤ a) :
    IsDeg (schurCap k L a b R α) (2 * ∑ i, (α i : ℤ) - a * b) ∧
      IsDeg (schurCup k L a b R α) (a * b - 2 * ∑ i, (α i : ℤ)) := by
  constructor
  · refine of_eq (isDeg_mul (isDeg_whisk _ _ (isDeg_facetDecor (L ++ [a]) b R
      (isWeightedHomogeneous_columnSchur b _))) (isDeg_pieceCell L (.cap a b) R)) ?_
    rw [FoamHomogeneous.sum_colLengths α h']
    simp [FoamGen.degree]
    ring
  · refine of_eq (isDeg_smul _ (isDeg_mul (isDeg_pieceCell L (.cup a b) R)
      (isDeg_whisk _ _ (isDeg_facetDecor L a (b :: R)
        (isWeightedHomogeneous_columnSchur a _))))) ?_
    have hs : ∑ i : Fin b, ((a - α i.rev : ℕ) : ℤ) = b * a - ∑ i, (α i : ℤ) := by
      rw [← Equiv.sum_comp Fin.revPerm fun i => (α i : ℤ)]
      simp [Nat.cast_sub (h' _)]
    rw [hs]
    simp [FoamGen.degree]
    ring

end Digon

open CategoryTheory CategoryTheory.Bicategory FoamTwoCategory

/-- **The digon relation** over every commutative ring: in `nFoam` the digon with the edges `a` and
`b` is the sum of identity webs over the partitions `α` in the box of `b` rows and `a` columns,
shifted by `a * b - 2 * |α|`. -/
theorem nonempty_digon_iso {L R : List ℕ} {a b : ℕ} (hn : a + b ≤ n) (x : NFoamDiagrams k n)
    (h : eraseObject (label x) = some (eraseZeros (L ++ [a + b] ++ R))) (g : x ⟶ x)
    (hg : word g = mergeWord L a b ++ splitWord L a b) :
    let o : NFoam k n := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : o ⟶ o) ≅
      (⟨boxPartitions b a, fun α => Shifted.shift (𝟙 x) (a * b - 2 * ∑ i, (α.1 i : ℤ))⟩ :
        o ⟶ o)) := by
  intro o
  classical
  let M : o ⟶ o := Shifted.oneSum (Shifted.shift g 0)
  let N : o ⟶ o := ⟨boxPartitions b a, fun α => Shifted.shift (𝟙 x) (a * b - 2 * ∑ i, (α.1 i : ℤ))⟩
  have hC (α : Fin b → ℕ) : schurCap k L a b R α ∈ cellsBetween g (𝟙 x) := by
    rw [cellsBetween, hg, word_id, h]; exact (schurCupCap_mem hn α).1
  have hD (α : Fin b → ℕ) : schurCup k L a b R α ∈ cellsBetween (𝟙 x) g := by
    rw [cellsBetween, hg, word_id, h]; exact (schurCupCap_mem hn α).2
  have hd (α : boxPartitions b a) := isDeg_schurCupCap (k := k) (L := L) (R := R)
    (α := fun i => (α.1 i : ℕ)) fun i => Nat.lt_succ_iff.1 (α.1 i).2
  let P : M ⟶ N := fun _ (α : boxPartitions b a) =>
    ⟨foam g (𝟙 x) (schurCap k L a b R fun i => α.1 i), NFoamDiagrams.foam_mem_deg
      (of_eq (hd α).1 (by simp [M, N])).mem⟩
  let Q : N ⟶ M := fun (α : boxPartitions b a) _ =>
    ⟨foam (𝟙 x) g (schurCup k L a b R fun i => α.1 i), NFoamDiagrams.foam_mem_deg
      (of_eq (hd α).2 (by simp [M, N])).mem⟩
  have hP : FoamRep P fun _ (α : boxPartitions b a) => schurCap k L a b R fun i => α.1 i :=
    fun _ _ => ⟨hC _, rfl⟩
  have hQ : FoamRep Q fun (α : boxPartitions b a) _ => schurCup k L a b R fun i => α.1 i :=
    fun _ _ => ⟨hD _, rfl⟩
  refine ⟨⟨P, Q, (hP.comp hQ).ext (foamRep_id M) fun _ _ => ?_,
    (hQ.comp hP).ext (foamRep_id N) fun β α => ?_⟩⟩
  · show FoamEq k n (eraseObject (label x)) (word g) (word g) _ _
    rw [h, hg]
    have e := (sum_schurCap_mul_schurCup (k := k) (n := n) (L := L) (R := R) hn).symm
    rw [← Finset.sum_coe_sort] at e
    simpa [oneMat, M, N] using e
  · show FoamEq k n (eraseObject (label x)) (word (𝟙 x)) (word (𝟙 x)) _ _
    rw [h, word_id]
    have e := schurCup_mul_schurCap_eq (k := k) (n := n) (L := L) (R := R) hn α.2 β.2
    convert e using 1
    · simp [M]
    · simp [oneMat, eq_comm]

end FurtherTheory
