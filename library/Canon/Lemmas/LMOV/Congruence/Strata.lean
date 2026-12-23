/-
The strata of the Hecke algebra on two bundles, and the parts on their minimal cosets.
-/
import Canon.Lemmas.LMOV.Congruence.Juxtaposition

/-!
# Strata of two bundles

A permutation of two bundles of `m + 1` strands lies in the stratum `k` when it sends the first
bundle onto the first `m + 1 - k` strands of the first bundle and the first `k` strands of the
second one.

* `LMOV.Congruence.proj`: the part on the permutations in a stratum; it commutes with the right
  multiplication by elements on the two bundles.
* `LMOV.Congruence.average`: the Casimir average of the part over both bundles.
* `LMOV.Congruence.sum_average_add_proj`: with weights whose parabolic Casimir sums are `1`, the
  averages and the parts in the two extreme strata add up to the identity.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Finset

variable {R : Type*} [CommRing R] (s : Rˣ) {m : ℕ}

/-- Whether a strand belongs to the first bundle. -/
def side (i : Fin (m + 1 + m + 1)) : Bool := decide (i.val < m + 1)

/-- Whether a strand belongs to the image of the first bundle in the stratum `k`. -/
def inStratum (k : ℕ) (i : Fin (m + 1 + m + 1)) : Bool :=
  decide (i.val + k < m + 1 ∨ m + 1 ≤ i.val ∧ i.val < m + 1 + k)

/-- The permutation sends the first bundle onto the image set of the stratum `k`. -/
def IsStratum (k : ℕ) (v : Equiv.Perm (Fin (m + 1 + m + 1))) : Prop :=
  ∀ a, inStratum k (v a) = side a

instance (k : ℕ) (v : Equiv.Perm (Fin (m + 1 + m + 1))) : Decidable (IsStratum k v) := by
  unfold IsStratum
  infer_instance

theorem hasIntervalFibres_side : HasIntervalFibres (side (m := m)) := fun a b c hab hbc h => by
  simp only [side, decide_eq_decide, Fin.le_def] at *
  omega

theorem side_castSucc {i : Fin (m + 1 + m)} (hi : i.val ≠ m) :
    side (m := m) i.castSucc = side i.succ := by
  simp only [side, decide_eq_decide, Fin.val_castSucc, Fin.val_succ]
  omega

theorem inStratum_zero (i : Fin (m + 1 + m + 1)) : inStratum 0 i = side i := by
  simp only [inStratum, side, decide_eq_decide]
  omega

theorem inStratum_top (i : Fin (m + 1 + m + 1)) : inStratum (m + 1) i = !side i := by
  simp only [inStratum, side, ← decide_not, decide_eq_decide]
  omega

/-- A set of points from `lo` on that is closed downwards is an interval. -/
theorem mem_iff_lt_card {N : ℕ} {t : Finset (Fin N)} {lo : ℕ} (h : ∀ b ∈ t, lo ≤ b.val)
    (hdown : ∀ b ∈ t, ∀ c : Fin N, lo ≤ c.val → c ≤ b → c ∈ t) (b : Fin N) :
    b ∈ t ↔ lo ≤ b.val ∧ b.val < lo + t.card := by
  have hle : ∀ b ∈ t, b.val < lo + t.card := fun b hb => by
    have hsub : Finset.Ico lo (b.val + 1) ⊆ t.map Fin.valEmbedding := fun c hc => by
      rw [Finset.mem_Ico] at hc
      exact Finset.mem_map.2 ⟨⟨c, by omega⟩, hdown b hb _ hc.1 (Fin.le_def.2 (by simp; omega)),
        rfl⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico, Finset.card_map] at this
    have := h b hb
    omega
  have heq : t.map Fin.valEmbedding = Finset.Ico lo (lo + t.card) :=
    Finset.eq_of_subset_of_card_le (fun c hc => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hc
      exact Finset.mem_Ico.2 ⟨h b hb, hle b hb⟩)
      (by rw [Nat.card_Ico, Finset.card_map]; omega)
  rw [← Finset.mem_map' Fin.valEmbedding, heq, Finset.mem_Ico]
  rfl

/-- The strands that stay in the first bundle. -/
def stay (v : Equiv.Perm (Fin (m + 1 + m + 1))) : Finset (Fin (m + 1 + m + 1)) :=
  univ.filter fun b => side b = true ∧ side (v⁻¹ b) = true

theorem card_filter_side :
    (univ.filter fun b : Fin (m + 1 + m + 1) => side (m := m) b = true).card = m + 1 := by
  simp only [side, decide_eq_true_eq, Fin.card_filter_val_lt]
  omega

theorem card_stay_of_isStratum {k : ℕ} (hk : k ≤ m + 1) {v : Equiv.Perm (Fin (m + 1 + m + 1))}
    (h : IsStratum k v) : (stay v).card + k = m + 1 := by
  have e : stay v = univ.filter fun b : Fin (m + 1 + m + 1) => b.val < m + 1 - k := by
    ext b
    have hb := h (v⁻¹ b)
    rw [show v (v⁻¹ b) = b from v.apply_symm_apply b] at hb
    simp only [stay, mem_filter, mem_univ, true_and, ← hb]
    simp only [side, inStratum, decide_eq_true_eq]
    omega
  rw [e, Fin.card_filter_val_lt]
  omega

theorem stay_mul {x v : Equiv.Perm (Fin (m + 1 + m + 1))}
    (hx : x ∈ colourStab (side (m := m))) : (stay (x * v)).card = (stay v).card := by
  have hx' := mem_colourStab.1 hx
  refine Finset.card_nbij' (fun b => x⁻¹ b) (fun b => x b) ?_ ?_ (fun b _ => x.apply_symm_apply b)
    fun b _ => x.symm_apply_apply b
  · intro b hb
    simp only [stay, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, mul_inv_rev,
      Equiv.Perm.mul_apply] at hb ⊢
    refine ⟨?_, hb.2⟩
    rw [← hx' (x⁻¹ b), show x (x⁻¹ b) = b from x.apply_symm_apply b]
    exact hb.1
  · intro b hb
    simp only [stay, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, mul_inv_rev,
      Equiv.Perm.mul_apply, hx'] at hb ⊢
    rw [show x⁻¹ (x b) = b from x.symm_apply_apply b]
    exact hb

theorem IsStratum.eq {j k : ℕ} (hj : j ≤ m + 1) (hk : k ≤ m + 1)
    {v : Equiv.Perm (Fin (m + 1 + m + 1))} (h : IsStratum j v) (h' : IsStratum k v) : j = k := by
  have := card_stay_of_isStratum hj h
  have := card_stay_of_isStratum hk h'
  omega

/-- A permutation whose inverse increases on both bundles lies in a stratum. -/
theorem exists_isStratum {v : Equiv.Perm (Fin (m + 1 + m + 1))}
    (hv : ∀ a b, side (m := m) a = side b → a < b → v⁻¹ a < v⁻¹ b) :
    ∃ k ≤ m + 1, IsStratum k v := by
  let T := univ.filter fun b => side (m := m) b = false ∧ side (v⁻¹ b) = true
  have hmono : ∀ {b c : Fin (m + 1 + m + 1)}, side c = side b → c ≤ b →
      side (v⁻¹ b) = true → side (v⁻¹ c) = true := fun {b c} hs hcb hb => by
    rcases eq_or_lt_of_le hcb with rfl | hlt
    · exact hb
    · have := hv c b hs hlt
      simp only [side, decide_eq_true_eq, Fin.lt_def] at hb this ⊢
      omega
  have hS := fun b => mem_iff_lt_card (t := stay v) (lo := 0) (fun _ _ => Nat.zero_le _)
    (fun b hb c _ hcb => by
      simp only [stay, mem_filter, mem_univ, true_and] at hb ⊢
      have hs : side c = true := by
        simp only [side, decide_eq_true_eq, Fin.le_def] at hb hcb ⊢
        omega
      exact ⟨hs, hmono (hs.trans hb.1.symm) hcb hb.2⟩) b
  have hT := fun b => mem_iff_lt_card (t := T) (lo := m + 1)
    (fun b hb => by
      simp only [T, mem_filter, mem_univ, true_and, side, decide_eq_false_iff_not] at hb
      omega)
    (fun b hb c hc hcb => by
      simp only [T, mem_filter, mem_univ, true_and] at hb ⊢
      have hs : side c = false := by
        simp only [side, decide_eq_false_iff_not]
        omega
      exact ⟨hs, hmono (hs.trans hb.1.symm) hcb hb.2⟩) b
  have hsum : (stay v).card + T.card = m + 1 := by
    have e : (univ.filter fun b => side (v⁻¹ b) = true).card = m + 1 := by
      refine Eq.trans ?_ (card_filter_side (m := m))
      exact Finset.card_nbij' (fun b => v⁻¹ b) (fun b => v b) (fun b hb => by simpa using hb)
        (fun b hb => by simpa using hb) (fun b _ => v.apply_symm_apply b)
        fun b _ => v.symm_apply_apply b
    refine Eq.trans ?_ e
    rw [← card_filter_add_card_filter_not
      (s := univ.filter fun b => side (v⁻¹ b) = true) (fun b => side (m := m) b = true)]
    congr 1 <;> refine congrArg Finset.card ?_ <;> ext b <;>
      simp [stay, T, and_comm, Bool.not_eq_true]
  refine ⟨T.card, by omega, fun a => ?_⟩
  have h₁ := hS (v a)
  have h₂ := hT (v a)
  generalize (stay v).card = A at h₁ hsum
  generalize T.card = B at h₂ hsum ⊢
  simp only [stay, T, mem_filter, mem_univ, true_and,
    show v⁻¹ (v a) = a from v.symm_apply_apply a] at h₁ h₂
  simp only [side, inStratum, decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide]
    at h₁ h₂ ⊢
  omega

/-- The image set of the stratum is fixed on each side by the permutations that preserve it. -/
def stratumColour (k : ℕ) (i : Fin (m + 1 + m + 1)) : Bool × Bool := (side i, inStratum k i)

theorem colourStab_stratumColour (k : ℕ) :
    colourStab (stratumColour (m := m) k) = (colourStab (side (m := m))).filter
      fun x => ∀ a, inStratum k (x a) = inStratum k a := by
  ext x
  simp [mem_colourStab, stratumColour, Prod.ext_iff, forall_and]

/-- The weights whose Casimir sums over the parabolic subgroup of a stratum are `1`. -/
theorem exists_parabolic_eq_one {k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hh : ∀ c < m, ∃ h : Hk s (c + 1), casimir s h = 1) :
    ∃ h : Hk s (m + 1 + m + 1), ∑ x ∈ colourStab (stratumColour (m := m) k),
      permCross s x * h * permCross s x⁻¹ = 1 := by
  obtain ⟨p, hp⟩ := exists_sum_two_blocks_eq_one s (k := m + 1 - k) (by omega) (by omega) hh
  obtain ⟨q, hq⟩ := exists_sum_two_blocks_eq_one s hk hkm hh
  have h₀ : 0 + (m + 1) ≤ m + 1 + m + 1 := by omega
  have h₁ : m + 1 + (m + 1) ≤ m + 1 + m + 1 := le_rfl
  refine ⟨slot _ _ _ 0 p * slot _ _ _ (m + 1) q, ?_⟩
  rw [colourStab_stratumColour, sum_filter,
    show (side (m := m)) = fun i => decide (i.val < m + 1) from rfl, sum_colourStab_juxt,
    ← sum_filter]
  have e : (univ.filter fun x : Equiv.Perm (Fin (m + 1)) × Equiv.Perm (Fin (m + 1)) =>
      ∀ i, inStratum (m := m) k (juxt x.1 x.2 i) = inStratum k i) =
      colourStab (fun i : Fin (m + 1) => decide (i.val < m + 1 - k)) ×ˢ
        colourStab (fun i : Fin (m + 1) => decide (i.val < k)) := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_colourStab]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun a => ?_⟩
      · have := h (Fin.castAdd (m + 1) a)
        simp only [juxt_castAdd, inStratum, Fin.val_castAdd, decide_eq_decide] at this ⊢
        omega
      · have := h (Fin.natAdd (m + 1) a)
        simp only [juxt_natAdd, inStratum, Fin.val_natAdd, decide_eq_decide] at this ⊢
        omega
    · intro h
      refine forall_blocks (fun a => ?_) fun a => ?_
      · have := h.1 a
        simp only [juxt_castAdd, inStratum, Fin.val_castAdd, decide_eq_decide] at this ⊢
        omega
      · have := h.2 a
        simp only [juxt_natAdd, inStratum, Fin.val_natAdd, decide_eq_decide] at this ⊢
        omega
  rw [e, sum_product]
  simp only [juxt_conj]
  rw [← Finset.sum_mul_sum, ← slot_sum s h₀, ← slot_sum s h₁, hp, hq, slot_one s h₀,
    slot_one s h₁, one_mul]

section Projection

variable (bas : Module.Basis (Equiv.Perm (Fin (m + 1 + m + 1))) R (Hk s (m + 1 + m + 1)))

/-- The part on the permutations in the stratum `k`. -/
def proj (k : ℕ) : Hk s (m + 1 + m + 1) →ₗ[R] Hk s (m + 1 + m + 1) :=
  bas.constr R fun v => if IsStratum k v then bas v else 0

variable {s} {bas} (hbas : ∀ v, bas v = permCross s v)

include hbas in
theorem proj_permCross (k : ℕ) (v : Equiv.Perm (Fin (m + 1 + m + 1))) :
    proj s bas k (permCross s v) = if IsStratum k v then permCross s v else 0 := by
  rw [← hbas, proj, Module.Basis.constr_basis]

/-- The algebra of the crossings inside the bundles. -/
def blockAlg : Subalgebra R (Hk s (m + 1 + m + 1)) :=
  Algebra.adjoin R {x | ∃ i : Fin (m + 1 + m), i.val ≠ m ∧ x = permCross s (adjSwap i)}

include hbas in
theorem proj_mul_of_mem (k : ℕ) {c : Hk s (m + 1 + m + 1)} (hc : c ∈ blockAlg (s := s) (m := m))
    (y : Hk s (m + 1 + m + 1)) : proj s bas k (y * c) = proj s bas k y * c := by
  induction hc using Algebra.adjoin_induction generalizing y with
  | mem c hc =>
    obtain ⟨i, hi, rfl⟩ := hc
    suffices H : ∀ v, proj s bas k (bas v * permCross s (adjSwap i)) =
        proj s bas k (bas v) * permCross s (adjSwap i) by
      rw [← bas.sum_repr y]
      simp only [sum_mul, map_sum, smul_mul_assoc, map_smul, H]
    intro v
    have hiff : IsStratum k (v * adjSwap i) ↔ IsStratum k v := by
      have hs := mem_colourStab.1 (adjSwap_mem_colourStab (side_castSucc hi))
      constructor
      · intro h a
        have := h (adjSwap i a)
        simpa [hs] using this
      · intro h a
        rw [Equiv.Perm.mul_apply, h, hs]
    rw [hbas, proj_permCross hbas]
    rcases lt_trichotomy (v i.castSucc) (v i.succ) with h | h | h
    · rw [permCross_mul_adjSwap_of_lt s h, proj_permCross hbas]
      by_cases hv : IsStratum k v
      · rw [if_pos hv, if_pos (hiff.2 hv), permCross_mul_adjSwap_of_lt s h]
      · rw [if_neg hv, if_neg (mt hiff.1 hv), zero_mul]
    · simp [Fin.ext_iff] at h
    · rw [permCross_mul_adjSwap_of_gt s h, map_add, map_smul, proj_permCross hbas,
        proj_permCross hbas]
      by_cases hv : IsStratum k v
      · rw [if_pos hv, if_pos (hiff.2 hv), permCross_mul_adjSwap_of_gt s h]
      · rw [if_neg hv, if_neg (mt hiff.1 hv), zero_mul, smul_zero, add_zero]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_smul_comm, mul_one, mul_one, map_smul]
  | add x z _ _ hx hz => rw [mul_add, mul_add, map_add, hx, hz]
  | mul x z _ _ hx hz => rw [← mul_assoc, hz, hx, mul_assoc]

include hbas in
theorem proj_adjSwap_mul (k : ℕ) {i : Fin (m + 1 + m)}
    (hi : inStratum (m := m) k i.castSucc = inStratum k i.succ) (y : Hk s (m + 1 + m + 1)) :
    proj s bas k (permCross s (adjSwap i) * y) = permCross s (adjSwap i) * proj s bas k y := by
  suffices H : ∀ v, proj s bas k (permCross s (adjSwap i) * bas v) =
      permCross s (adjSwap i) * proj s bas k (bas v) by
    rw [← bas.sum_repr y]
    simp only [mul_sum, map_sum, mul_smul_comm, map_smul, H]
  intro v
  have hiff : IsStratum k (adjSwap i * v) ↔ IsStratum k v := by
    have hs := mem_colourStab.1 (adjSwap_mem_colourStab hi)
    simp [IsStratum, hs]
  rw [hbas, proj_permCross hbas]
  rcases lt_trichotomy (v⁻¹ i.castSucc) (v⁻¹ i.succ) with h | h | h
  · rw [permCross_adjSwap_mul_of_lt s h, proj_permCross hbas]
    by_cases hv : IsStratum k v
    · rw [if_pos hv, if_pos (hiff.2 hv), permCross_adjSwap_mul_of_lt s h]
    · rw [if_neg hv, if_neg (mt hiff.1 hv), mul_zero]
  · simp [Fin.ext_iff] at h
  · rw [permCross_adjSwap_mul_of_gt s h, map_add, map_smul, proj_permCross hbas,
      proj_permCross hbas]
    by_cases hv : IsStratum k v
    · rw [if_pos hv, if_pos (hiff.2 hv), permCross_adjSwap_mul_of_gt s h]
    · rw [if_neg hv, if_neg (mt hiff.1 hv), mul_zero, smul_zero, add_zero]

variable (s bas) in
/-- The Casimir average over both bundles of the part in a stratum, with a weight. -/
def average (k : ℕ) (h : Hk s (m + 1 + m + 1)) :
    Hk s (m + 1 + m + 1) →ₗ[R] Hk s (m + 1 + m + 1) :=
  ∑ x ∈ colourStab (side (m := m)), (LinearMap.mulLeft R (permCross s x * h)).comp
    ((proj s bas k).comp (LinearMap.mulLeft R (permCross s x⁻¹)))

theorem average_apply (k : ℕ) (h y : Hk s (m + 1 + m + 1)) :
    average s bas k h y = ∑ x ∈ colourStab (side (m := m)),
      permCross s x * h * proj s bas k (permCross s x⁻¹ * y) := by
  simp [average, mul_assoc]

theorem average_adjSwap_mul (k : ℕ) (h : Hk s (m + 1 + m + 1)) {i : Fin (m + 1 + m)}
    (hi : i.val ≠ m) (y : Hk s (m + 1 + m + 1)) :
    average s bas k h (permCross s (adjSwap i) * y) =
      permCross s (adjSwap i) * average s bas k h y := by
  have e := sum_permCross_commute s
    (LinearMap.mk₂ R (fun p q : Hk s (m + 1 + m + 1) => p * h * proj s bas k (q * y))
      (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp [add_mul, mul_add]) fun _ _ _ => by simp)
    side (side_castSucc hi)
  simp only [LinearMap.mk₂_apply] at e
  rw [average_apply, average_apply, mul_sum]
  simp only [← mul_assoc] at e ⊢
  exact e.symm

include hbas in
/-- The average at a shortest left coset representative. -/
theorem average_permCross {j k : ℕ} (hj : j ≤ m + 1) (hk : k ≤ m + 1)
    {h : Hk s (m + 1 + m + 1)} (hh : ∑ x ∈ colourStab (stratumColour (m := m) k),
      permCross s x * h * permCross s x⁻¹ = 1) {v : Equiv.Perm (Fin (m + 1 + m + 1))}
    (hv : ∀ a b, side (m := m) a = side b → a < b → v⁻¹ a < v⁻¹ b) (hjv : IsStratum j v) :
    average s bas k h (permCross s v) = if j = k then permCross s v else 0 := by
  rw [average_apply]
  have e : ∀ x ∈ colourStab (side (m := m)),
      permCross s x * h * proj s bas k (permCross s x⁻¹ * permCross s v) =
        if IsStratum k (x⁻¹ * v) then
          permCross s x * h * permCross s x⁻¹ * permCross s v else 0 := fun x hx => by
    rw [permCross_mul_colourStab s hasIntervalFibres_side hv (inv_mem_colourStab hx),
      proj_permCross hbas]
    split_ifs
    · rw [mul_assoc (permCross s x * h),
        permCross_mul_colourStab s hasIntervalFibres_side hv (inv_mem_colourStab hx)]
    · rw [mul_zero]
  rw [sum_congr rfl e]
  split_ifs with hjk
  · subst hjk
    rw [← sum_filter, ← sum_mul]
    convert one_mul _
    rw [← hh, colourStab_stratumColour]
    refine sum_congr (filter_congr fun x _ => ?_) fun _ _ => rfl
    constructor
    · intro h' a
      have h₁ := h' (v⁻¹ (x a))
      have h₂ := hjv (v⁻¹ (x a))
      rw [Equiv.Perm.mul_apply, show v (v⁻¹ (x a)) = x a from v.apply_symm_apply _,
        show x⁻¹ (x a) = a from x.symm_apply_apply a] at h₁
      rw [show v (v⁻¹ (x a)) = x a from v.apply_symm_apply _] at h₂
      exact h₂.trans h₁.symm
    · intro h' a
      have h₁ := h' (x⁻¹ (v a))
      rw [show x (x⁻¹ (v a)) = v a from x.apply_symm_apply _] at h₁
      rw [Equiv.Perm.mul_apply, ← h₁, hjv]
  · refine sum_eq_zero fun x hx => if_neg fun h' => hjk ?_
    have h₁ := card_stay_of_isStratum hk h'
    have h₂ := card_stay_of_isStratum hj hjv
    rw [stay_mul (inv_mem_colourStab hx)] at h₁
    omega

/-- Increasing at adjacent strands of one bundle means increasing on the bundle. -/
theorem increasing_of_adjacent {v : Equiv.Perm (Fin (m + 1 + m + 1))}
    (h : ∀ i : Fin (m + 1 + m), i.val ≠ m → v i.castSucc < v i.succ)
    (a b : Fin (m + 1 + m + 1)) (hs : side (m := m) a = side b) (hab : a < b) : v a < v b := by
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + 1 + d := ⟨b.val - a.val - 1, by omega⟩
  induction d generalizing b with
  | zero =>
    have hi : a.val < m + 1 + m := by omega
    have := h ⟨a.val, hi⟩ (by simp only [side, decide_eq_decide] at hs; simp; omega)
    rwa [show (⟨a.val, hi⟩ : Fin (m + 1 + m)).castSucc = a from rfl,
      show (⟨a.val, hi⟩ : Fin (m + 1 + m)).succ = b from Fin.ext (by simp; omega)] at this
  | succ d ih =>
    have hi : a.val + 1 + d < m + 1 + m := by omega
    let i : Fin (m + 1 + m) := ⟨a.val + 1 + d, hi⟩
    have h₁ : v a < v i.castSucc := by
      refine ih _ ?_ ?_ rfl
      · simp only [side, decide_eq_decide, i, Fin.val_castSucc] at hs ⊢
        omega
      · simp [Fin.lt_def, i]; omega
    have h₂ := h i (by simp only [side, decide_eq_decide] at hs; simp [i]; omega)
    rw [show i.succ = b from Fin.ext (by simp [i]; omega)] at h₂
    exact h₁.trans h₂

include hbas in
/-- **The averages and the extreme parts add up to the identity.** -/
theorem sum_average_add_proj (hP : ℕ → Hk s (m + 1 + m + 1))
    (hh : ∀ k ∈ Finset.Icc 1 m, ∑ x ∈ colourStab (stratumColour (m := m) k),
      permCross s x * hP k * permCross s x⁻¹ = 1) (y : Hk s (m + 1 + m + 1)) :
    ∑ k ∈ Finset.Icc 1 m, average s bas k (hP k) y + proj s bas 0 y + proj s bas (m + 1) y =
      y := by
  let L := (∑ k ∈ Finset.Icc 1 m, average s bas k (hP k)) + proj s bas 0 + proj s bas (m + 1)
  suffices ∀ v, L (permCross s v) = permCross s v by
    have e := LinearMap.congr_fun (bas.ext (f₁ := L) (f₂ := LinearMap.id)
      fun v => by rw [hbas]; exact this v) y
    simpa [L] using e
  intro v
  induction hn : invCount v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hdesc : ∃ i : Fin (m + 1 + m), i.val ≠ m ∧ v⁻¹ i.succ < v⁻¹ i.castSucc
  · obtain ⟨i, hi, hlt⟩ := hdesc
    have := invCount_adjSwap_mul_of_gt hlt
    have e₁ := permCross_adjSwap_mul_of_lt s (v := adjSwap i * v) (i := i)
      (by simpa [mul_inv_rev] using hlt)
    rw [adjSwap_mul_cancel_left] at e₁
    have h₀ : inStratum (m := m) 0 i.castSucc = inStratum 0 i.succ := by
      rw [inStratum_zero, inStratum_zero, side_castSucc hi]
    have h₁ : inStratum (m := m) (m + 1) i.castSucc = inStratum (m + 1) i.succ := by
      rw [inStratum_top, inStratum_top, side_castSucc hi]
    have hL : L (permCross s (adjSwap i) * permCross s (adjSwap i * v)) =
        permCross s (adjSwap i) * L (permCross s (adjSwap i * v)) := by
      simp only [L, LinearMap.add_apply, LinearMap.sum_apply, average_adjSwap_mul _ _ hi,
        proj_adjSwap_mul hbas _ h₀, proj_adjSwap_mul hbas _ h₁, mul_add, mul_sum]
    rw [← e₁, hL, ih (invCount (adjSwap i * v)) (by omega) _ rfl]
  push Not at hdesc
  have hv := increasing_of_adjacent (v := v⁻¹) fun i hi => lt_of_le_of_ne (hdesc i hi)
    fun e => by simpa [Fin.ext_iff] using v⁻¹.injective e
  obtain ⟨j, hj, hjv⟩ := exists_isStratum hv
  simp only [L, LinearMap.add_apply, LinearMap.sum_apply]
  rw [sum_congr rfl fun k hk => average_permCross hbas hj
      (by have := (Finset.mem_Icc.1 hk).2; omega) (hh k hk) hv hjv, sum_ite_eq,
    proj_permCross hbas, proj_permCross hbas]
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · rw [if_neg (by simp), if_pos hjv,
      if_neg fun h' => absurd (hjv.eq hj le_rfl h') (by omega)]
    simp
  rcases eq_or_lt_of_le hj with rfl | hjm
  · rw [if_neg (by simp), if_neg fun h' => absurd (hjv.eq hj (Nat.zero_le _) h') (by omega),
      if_pos hjv]
    simp
  · rw [if_pos (Finset.mem_Icc.2 ⟨hj₀, by omega⟩),
      if_neg fun h' => absurd (hjv.eq hj (Nat.zero_le _) h') (by omega),
      if_neg fun h' => absurd (hjv.eq hj le_rfl h') (by omega)]
    simp

end Projection

end LMOV.Congruence

end
