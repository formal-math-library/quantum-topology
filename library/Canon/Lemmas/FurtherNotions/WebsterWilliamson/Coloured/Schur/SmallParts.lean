import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Exponents

/-!
# Combinations of Schur functions with small parts

Let a ring act on a group `N`, and let `G` be a map to `N`. For variables in the ring, we consider
the combinations of their Schur functions with coefficients in the image of `G`. In one more
variable, they are combinations of powers of this variable. Subgroups of `N` that do not meet the
combinations with small parts stay like this, and the highest coefficients for such subgroups give
an exact sequence.

For classes on the varieties of partial flags over a matrix of rank `ρ`, the subgroups are the
classes with support where some columns of the matrix vanish.

## Main definitions

* `WebsterWilliamson.Schur.schurSum G c x`: the combinations of Schur functions.
* `WebsterWilliamson.Schur.smallSchur G c ρ x`: those of the partitions with some part less than
  `ρ`.

## Main results

* `WebsterWilliamson.Schur.eq_zero_of_mem_smallSchur`: one more variable.
* `WebsterWilliamson.Schur.last_eq_of_pow_smul_eq`: the highest coefficients.
-/

open Polynomial JacobiTrudi Finset

noncomputable section

namespace WebsterWilliamson.Schur

variable {n c ρ : ℕ} {S N M₀ : Type*} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup M₀]

/-- The elements of a ring that preserve a subgroup of a module. -/
def preserving (S : Type*) [CommRing S] [Module S N] (Q : AddSubgroup N) : Subring S where
  carrier := {s | ∀ v ∈ Q, s • v ∈ Q}
  mul_mem' ha hb v hv := by rw [mul_smul]; exact ha _ (hb v hv)
  one_mem' v hv := by rwa [one_smul]
  add_mem' ha hb v hv := by rw [add_smul]; exact add_mem (ha v hv) (hb v hv)
  zero_mem' v _ := by rw [zero_smul]; exact zero_mem Q
  neg_mem' ha v hv := by rw [neg_smul]; exact neg_mem (ha v hv)

variable (G : M₀ →+ N)

/-- The combinations of the Schur functions of the partitions in a rectangle. -/
def schurSum (c : ℕ) (x : Fin n → S) : (Box n c → M₀) →+ N where
  toFun f := ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • G (f b)
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

/-- The combinations of the Schur functions of the partitions with some part less than `ρ`. -/
def smallSchur (c ρ : ℕ) (x : Fin n → S) : AddSubgroup N :=
  (AddSubgroup.pi {b : Box n c | ∀ j, ρ ≤ (b.1 j : ℕ)} fun _ ↦ ⊥).map (schurSum G c x)

variable {G} {x : Fin n → S}

theorem mem_smallSchur {v : N} : v ∈ smallSchur G c ρ x ↔
    ∃ f : Box n c → M₀, (∀ b, (∀ j, ρ ≤ (b.1 j : ℕ)) → f b = 0) ∧ schurSum G c x f = v := by
  simp [smallSchur, AddSubgroup.mem_pi]

theorem schurSum_single (b : Box n c) (y : M₀) :
    schurSum G c x (Pi.single b y) = jtDet (completeHom x) (fun j ↦ b.1 j) • G y := by
  classical
  refine (Finset.sum_eq_single b (fun b' _ hb ↦ ?_) (by simp)).trans ?_
  · rw [Pi.single_eq_of_ne hb, map_zero, smul_zero]
  · rw [Pi.single_eq_same]

theorem jtDet_smul_mem_smallSchur {b : Box n c} {j : Fin n} (hb : (b.1 j : ℕ) < ρ) (y : M₀) :
    jtDet (completeHom x) (fun j ↦ b.1 j) • G y ∈ smallSchur G c ρ x := by
  classical
  refine mem_smallSchur.2 ⟨Pi.single b y, fun b' hb' ↦ Pi.single_eq_of_ne ?_ _, schurSum_single b y⟩
  rintro rfl
  exact (hb' j).not_gt hb

section Step

variable {x : Fin (n + 1) → S} (hn : n < c) {Q : AddSubgroup N}
  (hQ : ∀ k, ∀ v ∈ Q, completeHom (fun j ↦ x (Fin.castSucc j)) k • v ∈ Q) (hG : ∀ y, G y ∈ Q)

include hQ hn hG

/-- A combination of Schur functions of all variables as a combination of powers of the last
one. -/
theorem exists_schurSum_eq (f : Box (n + 1) c → M₀) : ∃ t : Fin (c - n) → N, (∀ e, t e ∈ Q) ∧
    schurSum G c x f = ∑ e : Fin (c - n), x (Fin.last n) ^ (e : ℕ) • t e ∧
      ∀ e : Fin (c - n), (∀ b, (e : ℕ) < b.1 0 → f b = 0) →
        t e = schurSum G c (fun j ↦ x (Fin.castSucc j))
          (∑ b with (b.1 0 : ℕ) = e, Pi.single (tail hn b) (f b)) := by
  classical
  choose P hP hP' hP'' using fun b : Box (n + 1) c ↦ exists_eval₂_eq_jtDet x
    (A := preserving S Q) hQ (b := fun j ↦ b.1 j) b.2
  refine ⟨fun e ↦ ∑ b, ((P b).coeff e : S) • G (f b), fun e ↦ sum_mem fun b _ ↦
    ((P b).coeff e).2 _ (hG _), ?_, fun e he ↦ ?_⟩
  · simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hP'', eval₂_eq_sum_range' _ (n := c - n) (by have := hP b; omega), Finset.sum_range,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← mul_smul, mul_comm]
    rfl
  · simp only [map_sum, schurSum_single]
    rw [← Finset.sum_filter_add_sum_filter_not univ fun b : Box (n + 1) c ↦ (b.1 0 : ℕ) = e,
      Finset.sum_eq_zero (s := univ.filter fun b : Box (n + 1) c ↦ ¬ (b.1 0 : ℕ) = e), add_zero]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← (Finset.mem_filter.1 hb).2]
      exact congrArg (· • G (f b)) (hP' b)
    · intro b hb
      obtain hb | hb := lt_or_gt_of_ne (Finset.mem_filter.1 hb).2
      · rw [coeff_eq_zero_of_natDegree_lt ((hP b).trans_lt hb)]
        exact zero_smul _ _
      · rw [he b hb, map_zero, smul_zero]

variable (hu : ∀ t : Fin (c - n) → N, (∀ e, t e ∈ Q) →
    ∑ e : Fin (c - n), x (Fin.last n) ^ (e : ℕ) • t e = 0 → ∀ e, t e = 0)

include hu

/-- Let a subgroup have no combinations of Schur functions with small parts. If such a combination
in one more variable is a combination of powers of this variable with coefficients in the subgroup,
then it only contains small powers. -/
theorem eq_zero_of_mem_smallSchur
    (hS : Function.Injective (schurSum G c fun j ↦ x (Fin.castSucc j))) {E : Type*} [AddCommGroup E]
    {φ : E →+ N} (hφ : ∀ u, φ u ∈ Q)
    (h₀ : ∀ u, φ u ∈ smallSchur G c ρ (fun j ↦ x (Fin.castSucc j)) → u = 0) {v : Fin (c - n) → E}
    (hv : ∑ e : Fin (c - n), x (Fin.last n) ^ (e : ℕ) • φ (v e) ∈ smallSchur G c ρ x)
    (e : Fin (c - n)) (he : ρ ≤ e) : v e = 0 := by
  classical
  obtain ⟨f, hf, hf'⟩ := mem_smallSchur.1 hv
  obtain ⟨t, ht, hft, htop⟩ := exists_schurSum_eq hn hQ hG f
  have hvt (e : Fin (c - n)) : φ (v e) = t e := sub_eq_zero.1 <|
    hu (fun e ↦ φ (v e) - t e) (fun e ↦ sub_mem (hφ _) (ht e))
      (by simp only [smul_sub, Finset.sum_sub_distrib, ← hft, hf', sub_self]) e
  suffices key : ∀ d : ℕ, ∀ e : Fin (c - n), ρ ≤ e → c - n ≤ e + d →
      v e = 0 ∧ ∀ b : Box (n + 1) c, (b.1 0 : ℕ) = e → f b = 0 from
    (key (c - n) e he (Nat.le_add_left ..)).1
  intro d
  induction d with
  | zero => exact fun e _ he ↦ absurd e.isLt he.not_gt
  | succ d ih =>
    intro e he hd
    have h₁ := htop e fun b hb ↦
      (ih ⟨b.1 0, by omega⟩ (he.trans hb.le) (by simp only; omega)).2 b rfl
    have h₂ : v e = 0 := by
      refine h₀ _ ?_
      rw [hvt, h₁, map_sum]
      refine sum_mem fun b hb ↦ ?_
      rw [schurSum_single]
      by_cases hb' : ∀ j, ρ ≤ (b.1 j : ℕ)
      · rw [hf b hb', map_zero, smul_zero]
        exact zero_mem _
      · obtain ⟨j, hj⟩ := not_forall.1 hb'
        obtain ⟨j, rfl⟩ : ∃ j', Fin.succ j' = j := Fin.exists_succ_eq.2 fun h ↦ hj (by
          rw [h, (Finset.mem_filter.1 hb).2]
          exact he)
        exact jtDet_smul_mem_smallSchur (b := tail hn b) (j := j) (not_le.1 hj) _
    refine ⟨h₂, fun b hb ↦ ?_⟩
    have h₃ : ∑ b with (b.1 0 : ℕ) = e, Pi.single (tail hn b) (f b) = 0 := hS (by
      rw [← h₁, ← hvt, h₂, map_zero, map_zero])
    have h₄ := congrFun h₃ (tail hn b)
    rw [Finset.sum_apply, Finset.sum_eq_single b (fun b' hb' hne ↦ ?_) (by simp [hb]),
      Pi.single_eq_same] at h₄
    · exact h₄
    · refine Pi.single_eq_of_ne (fun h ↦ hne (Subtype.ext (funext fun j ↦
        Fin.cases (Fin.ext ?_) (fun j ↦ Fin.ext ?_) j))) _
      · exact (Finset.mem_filter.1 hb').2.trans hb.symm
      · exact congrArg (fun b : Box n c ↦ (b.1 j : ℕ)) h.symm

end Step

section Exact

variable {x : Fin (n + 1) → S} (hn : n < c)

/-- Leave out the largest possible first part. -/
theorem sum_single_tail (f : Box (n + 1) c → M₀) :
    ∑ b with (b.1 0 : ℕ) = c - n - 1, Pi.single (tail hn b) (f b) = raise hn f := by
  classical
  funext b
  have hl (b : Box (n + 1) c) : (b.1 0 : ℕ) = c - n - 1 ↔ b.1 0 = Fin.last _ := by
    rw [Fin.ext_iff, Fin.val_last]
    omega
  rw [Finset.sum_apply, raise]
  split_ifs with hb
  · rw [Finset.sum_eq_single (consTop hn b hb) (fun b' hb' hne ↦ ?_) fun h ↦ (h ?_).elim]
    · exact Pi.single_eq_same (M := fun _ : Box n c ↦ M₀) b _
    · refine Pi.single_eq_of_ne (fun h ↦ hne ?_) _
      subst h
      exact (consTop_tail hn ((hl b').1 (Finset.mem_filter.1 hb').2)).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hl _).2 rfl⟩
  · refine Finset.sum_eq_zero fun b' _ ↦ Pi.single_eq_of_ne ?_ _
    rintro rfl
    exact hb (tail_ne_last hn b')

/-- The partitions with the largest possible first part, in terms of exponents. -/
theorem exists_sum_exponentDet_eq {f : Box n c → M₀}
    (hf : ∀ b : Box n c, ∀ j, b.1 j = Fin.last _ → f b = 0) : ∃ g, raise hn g = f ∧
      ∑ b : Box n c, exponentDet (completeHom x) (Fin.cons (c - 1) fun j ↦ b.1 j + top j) •
        G (f b) = schurSum G c x g := by
  classical
  refine ⟨fun b ↦ if b.1 0 = Fin.last _ then f (tail hn b) else 0, funext fun b ↦ ?_, ?_⟩
  · rw [raise]
    split_ifs with hb hb'
    · rfl
    · exact (hb' rfl).elim
    · obtain ⟨j, hj⟩ := not_forall_not.1 hb
      exact (hf b j hj).symm
  · change _ = ∑ b : Box (n + 1) c, jtDet (completeHom x) (fun j ↦ b.1 j) •
      G (if b.1 0 = Fin.last _ then f (tail hn b) else 0)
    simp only [apply_ite G, map_zero, smul_ite, smul_zero, ← Finset.sum_filter]
    refine (Finset.sum_of_injOn (tail hn) (fun b hb b' hb' h ↦ ?_) (fun _ _ ↦ by simp)
      (fun b _ hb ↦ ?_) fun b hb ↦ ?_).symm
    · have h₁ := consTop_tail hn (b := b) (by simpa using hb)
      have h₂ := consTop_tail hn (b := b') (by simpa using hb')
      rw [← h₁, ← h₂]
      simp only [h]
    · by_cases h : ∀ j, b.1 j ≠ Fin.last _
      · exact (hb ⟨consTop hn b h, by simp [consTop], rfl⟩).elim
      · obtain ⟨j, hj⟩ := not_forall_not.1 h
        rw [hf b j hj, map_zero, smul_zero]
    · rw [← exponentDet_add_top]
      refine congrArg (exponentDet _ · • _) (funext fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j)
      · have := congrArg Fin.val (Finset.mem_filter.1 hb).2
        simp only [top, Fin.cons_zero, this, Fin.val_last, Fin.val_zero]
        omega
      · simp only [top, Fin.cons_succ, tail, Fin.val_succ]
        omega

variable {Q Q' : AddSubgroup N}
  (hQ : ∀ k, ∀ v ∈ Q, completeHom (fun j ↦ x (Fin.castSucc j)) k • v ∈ Q) (hG : ∀ y, G y ∈ Q)
  (hQ' : ∀ k, ∀ v ∈ Q', completeHom x k • v ∈ Q') (hG' : ∀ y, G y ∈ Q')
  (hu : ∀ t : Fin (c - n) → N, (∀ e, t e ∈ Q) →
    ∑ e : Fin (c - n), x (Fin.last n) ^ (e : ℕ) • t e = 0 → ∀ e, t e = 0)
  (hu' : ∀ t : Fin (n + 1) → N, (∀ e, t e ∈ Q') →
    ∑ e : Fin (n + 1), x (Fin.last n) ^ (e : ℕ) • t e = 0 → ∀ e, t e = 0)

include hQ' hG' in
/-- The product of a power of the last variable with a combination of Schur functions of the
others. -/
theorem exists_pow_smul_schurSum_eq (i : ℕ) (f : Box n c → M₀) : ∃ t : Fin (n + 1) → N,
    (∀ e, t e ∈ Q') ∧ x (Fin.last n) ^ i • schurSum G c (fun j ↦ x (Fin.castSucc j)) f =
      ∑ e : Fin (n + 1), x (Fin.last n) ^ (e : ℕ) • t e ∧ t (Fin.last n) =
        ∑ b : Box n c, exponentDet (completeHom x) (Fin.cons i fun j ↦ b.1 j + top j) •
          G (f b) := by
  choose P hP hP' hP'' using fun b : Box n c ↦ exists_eval₂_eq_pow_mul_jtDet x
    (A := preserving S Q') hQ' i fun j ↦ b.1 j
  refine ⟨fun e ↦ ∑ b, ((P b).coeff e : S) • G (f b), fun e ↦ sum_mem fun b _ ↦
    ((P b).coeff e).2 _ (hG' _), ?_, ?_⟩
  · simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine (Finset.smul_sum ..).trans (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [← mul_smul, ← hP'', eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hP b)), Finset.sum_range,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← mul_smul, mul_comm]
    rfl
  · exact Finset.sum_congr rfl fun b _ ↦ congrArg (· • _) (hP' b)

include hn in
/-- If one of the exponents is small, then so is some part of the partition. -/
theorem sum_exponentDet_mem_smallSchur {i : ℕ} (hi : i < ρ) (hc : i < c) (f : Box n c → M₀) :
    ∑ b : Box n c, exponentDet (completeHom x) (Fin.cons i fun j ↦ b.1 j + top j) • G (f b) ∈
      smallSchur G c ρ x := by
  refine sum_mem fun b _ ↦ ?_
  obtain h | ⟨u, b', hb', h⟩ := exponentDet_eq (completeHom x) (c := c)
    (a := (Fin.cons i fun j ↦ b.1 j + top j : Fin (n + 1) → ℕ)) fun j ↦ by
      refine Fin.cases hc (fun j ↦ ?_) j
      simp only [Fin.cons_succ, top]
      omega
  · rw [h, zero_smul]
    exact zero_mem _
  · obtain ⟨j, hj⟩ := hb' 0
    rw [h, Units.smul_def, smul_assoc]
    exact zsmul_mem (jtDet_smul_mem_smallSchur (hj.trans_lt hi) _) _

include hn hQ hG hQ' hG' hu hu'

/-- Let a subgroup have no combinations of Schur functions with small parts. Take the highest
coefficient of a product with a power of the last variable for the symmetric functions of all
variables, and then the highest one for those of the other variables. This gives the element of the
subgroup back, if the other terms are small powers with coefficients in the subgroup. -/
theorem last_eq_of_pow_smul_eq (hρ : ρ < c)
    {E E' : Type*} [AddCommGroup E] [AddCommGroup E'] {φ : E →+ N} {φ' : E' →+ N}
    (hφ : ∀ u, ∃ f, schurSum G c (fun j ↦ x (Fin.castSucc j)) f = φ u) (hφQ : ∀ u, φ u ∈ Q)
    (hφQ' : ∀ u, φ' u ∈ Q')
    (h₀ : ∀ u, φ u ∈ smallSchur G c ρ (fun j ↦ x (Fin.castSucc j)) → u = 0)
    {y : E} {f : Box n c → M₀} (hf : ∀ b : Box n c, ∀ j, b.1 j = Fin.last _ → f b = 0)
    (hy : schurSum G c (fun j ↦ x (Fin.castSucc j)) f = φ y) {w : Fin (n + 1) → E'} {v : Fin ρ → E}
    (hw : x (Fin.last n) ^ (c - 1) • φ y = ∑ e : Fin (n + 1), x (Fin.last n) ^ (e : ℕ) • φ' (w e) +
      ∑ i : Fin ρ, x (Fin.last n) ^ (i : ℕ) • φ (v i)) {d : Fin (c - n) → E}
    (hd : φ' (w (Fin.last n)) = ∑ e : Fin (c - n), x (Fin.last n) ^ (e : ℕ) • φ (d e)) :
    d ⟨c - n - 1, by omega⟩ = y := by
  classical
  obtain ⟨g, hg, hg'⟩ := exists_sum_exponentDet_eq (x := x) (G := G) hn hf
  obtain ⟨t, ht, hft, htop⟩ := exists_pow_smul_schurSum_eq hQ' hG' (c - 1) f
  choose f' hf' using fun i ↦ hφ (v i)
  choose t' ht' hft' htop' using fun i : Fin ρ ↦ exists_pow_smul_schurSum_eq hQ' hG' i (f' i)
  -- the highest coefficients over all variables
  have h₁ : schurSum G c x g - ∑ i, t' i (Fin.last n) = φ' (w (Fin.last n)) := by
    refine sub_eq_zero.1 (.trans ?_ (hu' (fun e ↦ t e - φ' (w e) - ∑ i, t' i e)
      (fun e ↦ sub_mem (sub_mem (ht e) (hφQ' _)) (sum_mem fun i _ ↦ ht' i e)) ?_ (Fin.last n)))
    · rw [htop, hg']
      abel
    · simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
      rw [← hft, hy, hw, Finset.sum_comm (s := univ (α := Fin (n + 1)))]
      simp only [← hft', hf']
      abel
  obtain ⟨s, hs, hs'⟩ := mem_smallSchur.1 <| sum_mem fun i (_ : i ∈ univ) ↦ (htop' i).symm ▸
    sum_exponentDet_mem_smallSchur hn i.isLt (i.isLt.trans hρ) (f' i)
  -- the highest coefficient over the other variables
  obtain ⟨r, hr, hfr, hrtop⟩ := exists_schurSum_eq hn hQ hG (g - s)
  have h₂ := hu (fun e ↦ φ (d e) - r e) (fun e ↦ sub_mem (hφQ _) (hr e)) (by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← hd, ← hfr, map_sub, hs', h₁, sub_self]) ⟨c - n - 1, by omega⟩
  have h₃ := hrtop ⟨c - n - 1, by omega⟩ fun b hb ↦ absurd hb (by simp only; omega)
  rw [sum_single_tail] at h₃
  refine (sub_eq_zero.1 (h₀ _ ?_)).symm
  rw [map_sub, ← hy, sub_eq_zero.1 h₂, h₃, ← map_sub, ← hg]
  refine mem_smallSchur.2 ⟨raise hn s, fun b hb ↦ ?_, congrArg _ ?_⟩
  · rw [raise]
    split_ifs with hl
    · refine hs _ fun j ↦ Fin.cases ?_ hb j
      change ρ ≤ c - (n + 1)
      obtain rfl | hn' := Nat.eq_zero_or_pos n
      · omega
      · have h₁ := hb ⟨0, hn'⟩
        have h₂ := Fin.val_ne_of_ne (hl ⟨0, hn'⟩)
        rw [Fin.val_last] at h₂
        omega
    · rfl
  · funext b
    simp only [Pi.sub_apply, raise]
    split_ifs <;> simp

end Exact

end WebsterWilliamson.Schur
