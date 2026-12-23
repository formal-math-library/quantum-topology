/-
Two permutations side by side.
-/
import Canon.Lemmas.LMOV.Congruence.PermCrossing
import Mathlib.GroupTheory.Perm.Finite

/-!
# Juxtaposed permutations

* `LMOV.Congruence.slot_mul_slot_permCross`: crossings along two permutations on two bundles are
  the crossings along their juxtaposition.
* `LMOV.Congruence.sum_colourStab_juxt`: the permutations that preserve two blocks are the
  juxtapositions.
* `LMOV.Congruence.exists_sum_two_blocks_eq_one`: the Casimir sum over the permutations that
  preserve two blocks takes the value `1` when the Casimir sums of both blocks do.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Finset

variable {R : Type*} [CommRing R] (s : Rˣ) {a b : ℕ}

/-- Two permutations side by side. -/
def juxt (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1))) :
    Equiv.Perm (Fin (a + 1 + b + 1)) :=
  (finSumFinEquiv : Fin (a + 1) ⊕ Fin (b + 1) ≃ _).permCongr (Equiv.Perm.sumCongr u v)

/-- A property of all points follows from the property on both blocks. -/
theorem forall_blocks {p : Fin (a + 1 + b + 1) → Prop} (h₀ : ∀ j, p (Fin.castAdd (b + 1) j))
    (h₁ : ∀ j : Fin (b + 1), p (Fin.natAdd (a + 1) j)) (i : Fin (a + 1 + b + 1)) : p i :=
  Fin.addCases (m := a + 1) (n := b + 1) (motive := p) h₀ h₁ i

theorem juxt_castAdd (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1)))
    (i : Fin (a + 1)) : juxt u v (Fin.castAdd (b + 1) i) = Fin.castAdd (b + 1) (u i) := by
  simp [juxt, Equiv.permCongr_apply]

theorem juxt_natAdd (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1)))
    (i : Fin (b + 1)) : juxt u v (Fin.natAdd (a + 1) i) = Fin.natAdd (a + 1) (v i) := by
  simp [juxt, Equiv.permCongr_apply]

theorem juxt_mul (u u' : Equiv.Perm (Fin (a + 1))) (v v' : Equiv.Perm (Fin (b + 1))) :
    juxt (u * u') (v * v') = juxt u v * juxt u' v' := by
  refine Equiv.ext (forall_blocks (fun j => ?_) fun j => ?_) <;>
    simp [juxt_castAdd, juxt_natAdd]

theorem juxt_one : juxt (1 : Equiv.Perm (Fin (a + 1))) (1 : Equiv.Perm (Fin (b + 1))) = 1 := by
  refine Equiv.ext (forall_blocks (fun j => ?_) fun j => ?_) <;>
    simp [juxt_castAdd, juxt_natAdd]

theorem juxt_inv (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1))) :
    (juxt u v)⁻¹ = juxt u⁻¹ v⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← juxt_mul, mul_inv_cancel, mul_inv_cancel, juxt_one])

theorem juxt_adjSwap_one (i : Fin a) :
    juxt (adjSwap i) (1 : Equiv.Perm (Fin (b + 1))) =
      adjSwap (⟨i, by omega⟩ : Fin (a + 1 + b)) := by
  refine Equiv.ext (forall_blocks (fun p => Fin.ext ?_) fun p => Fin.ext ?_)
  · simp [juxt_castAdd, adjSwap_val]
  · simp only [juxt_natAdd, adjSwap_val, Fin.val_natAdd, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega

theorem juxt_one_adjSwap (i : Fin b) :
    juxt (1 : Equiv.Perm (Fin (a + 1))) (adjSwap i) =
      adjSwap (⟨a + 1 + i, by omega⟩ : Fin (a + 1 + b)) := by
  refine Equiv.ext (forall_blocks (fun p => Fin.ext ?_) fun p => Fin.ext ?_)
  · simp only [juxt_castAdd, adjSwap_val, Fin.val_castAdd, Equiv.Perm.coe_one, id_eq]
    split_ifs <;> omega
  · simp only [juxt_natAdd, adjSwap_val, Fin.val_natAdd]
    split_ifs <;> omega

/-- A slot of a crossing is a crossing. -/
theorem slot_permCross_adjSwap {N p : ℕ} (h : p + (a + 1) ≤ N + 1) (i : Fin a) :
    slot _ _ (N + 1) p (permCross s (adjSwap i)) =
      permCross s (adjSwap (⟨p + i, by omega⟩ : Fin N)) := by
  rw [permCross, permCross, invCount_adjSwap, invCount_adjSwap, pow_one, permT, permT,
    permBraid_adjSwap (braidRel_genT _), permBraid_adjSwap (braidRel_genT _), slot_of_le _ _ h,
    map_smul, map_smul]
  congr 1
  exact (slot_of_le _ _ h _).symm.trans (slot_T _ _ h i)

theorem slot_mul {N p l : ℕ} (h : p + l ≤ N) (x y : Hk s l) :
    slot _ _ N p (x * y) = slot _ _ N p x * slot _ _ N p y := by
  simp only [slot_of_le _ _ h, map_mul]

theorem slot_one {N p l : ℕ} (h : p + l ≤ N) :
    slot _ _ N p (1 : Hk s l) = (1 : Hk s N) := by
  simp only [slot_of_le _ _ h, map_one]

theorem slot_sum {N p l : ℕ} (h : p + l ≤ N) {ι : Type*} (t : Finset ι) (g : ι → Hk s l) :
    slot _ _ N p (∑ x ∈ t, g x) = ∑ x ∈ t, slot _ _ N p (g x) := by
  simp only [slot_of_le _ _ h, map_sum]

/-- **The crossings along two permutations on two bundles** are the crossings along their
juxtaposition. -/
theorem slot_mul_slot_permCross (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1))) :
    slot _ _ (a + 1 + b + 1) 0 (permCross s u) *
        slot _ _ (a + 1 + b + 1) (a + 1) (permCross s v) = permCross s (juxt u v) := by
  have h₀ : 0 + (a + 1) ≤ a + 1 + b + 1 := by omega
  have h₁ : a + 1 + (b + 1) ≤ a + 1 + b + 1 := le_rfl
  induction hu : invCount u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
  by_cases hu1 : u = 1
  · subst hu1
    rw [permCross_one, slot_one s h₀, one_mul]
    clear hu ih
    induction hv : invCount v using Nat.strong_induction_on generalizing v with
    | _ n ih =>
    by_cases hv1 : v = 1
    · rw [hv1, permCross_one, slot_one s h₁, juxt_one, permCross_one]
    obtain ⟨i, hi⟩ := exists_descent_of_ne_one (mt inv_eq_one.1 hv1)
    have hlt := invCount_adjSwap_mul_of_gt hi
    have e₁ := permCross_adjSwap_mul_of_lt s (v := adjSwap i * v) (i := i)
      (by simpa [mul_inv_rev] using hi)
    rw [adjSwap_mul_cancel_left] at e₁
    rw [← e₁, slot_mul s h₁, ih (invCount (adjSwap i * v)) (by omega) _ rfl,
      slot_permCross_adjSwap s h₁,
      permCross_adjSwap_mul_of_lt s, ← juxt_one_adjSwap, ← juxt_mul, one_mul,
      adjSwap_mul_cancel_left]
    rw [juxt_inv,
      show (⟨a + 1 + i, _⟩ : Fin (a + 1 + b)).castSucc = Fin.natAdd (a + 1) i.castSucc from rfl,
      show (⟨a + 1 + i, _⟩ : Fin (a + 1 + b)).succ = Fin.natAdd (a + 1) i.succ from
        Fin.ext (by simp [Nat.add_assoc]), juxt_natAdd, juxt_natAdd]
    exact (Fin.natAdd_lt_natAdd_iff _).2 (by simpa [mul_inv_rev] using hi)
  obtain ⟨i, hi⟩ := exists_descent_of_ne_one (mt inv_eq_one.1 hu1)
  have hlt := invCount_adjSwap_mul_of_gt hi
  have e₁ := permCross_adjSwap_mul_of_lt s (v := adjSwap i * u) (i := i)
    (by simpa [mul_inv_rev] using hi)
  rw [adjSwap_mul_cancel_left] at e₁
  rw [← e₁, slot_mul s h₀, mul_assoc, ih (invCount (adjSwap i * u)) (by omega) _ rfl,
    slot_permCross_adjSwap s h₀,
    permCross_adjSwap_mul_of_lt s]
  · congr 1
    rw [show (⟨0 + i, _⟩ : Fin (a + 1 + b)) = ⟨i, by omega⟩ from Fin.ext (Nat.zero_add _),
      ← juxt_adjSwap_one, ← juxt_mul, one_mul, adjSwap_mul_cancel_left]
  rw [juxt_inv,
    show (⟨0 + i, _⟩ : Fin (a + 1 + b)).castSucc = Fin.castAdd (b + 1) i.castSucc from
      Fin.ext (by simp),
    show (⟨0 + i, _⟩ : Fin (a + 1 + b)).succ = Fin.castAdd (b + 1) i.succ from
      Fin.ext (by simp), juxt_castAdd, juxt_castAdd]
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd, ← Fin.lt_def]
  simpa [mul_inv_rev] using hi

theorem juxt_mem_colourStab (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1))) :
    juxt u v ∈ colourStab (fun i => decide (i.val < a + 1)) := by
  refine mem_colourStab.2 (forall_blocks (fun j => ?_) fun j => ?_)
  · simp [juxt_castAdd]
    omega
  · simp [juxt_natAdd]
    omega

/-- The permutations that preserve two blocks are the juxtapositions. -/
theorem sum_colourStab_juxt {M : Type*} [AddCommMonoid M]
    (g : Equiv.Perm (Fin (a + 1 + b + 1)) → M) :
    ∑ x ∈ colourStab (fun i : Fin (a + 1 + b + 1) => decide (i.val < a + 1)), g x =
      ∑ p : Equiv.Perm (Fin (a + 1)) × Equiv.Perm (Fin (b + 1)), g (juxt p.1 p.2) := by
  refine (Finset.sum_bij (fun p _ => juxt p.1 p.2) ?_ ?_ ?_ ?_).symm
  · intro p _
    exact juxt_mem_colourStab p.1 p.2
  · intro p _ q _ h
    refine Prod.ext (Equiv.ext fun j => ?_) (Equiv.ext fun j => ?_)
    · have e := Equiv.congr_fun h (Fin.castAdd (b + 1) j)
      rw [juxt_castAdd, juxt_castAdd] at e
      exact Fin.castAdd_injective _ _ e
    · have e := Equiv.congr_fun h (Fin.natAdd (a + 1) j)
      rw [juxt_natAdd, juxt_natAdd] at e
      exact Fin.natAdd_injective _ _ e
  rotate_left
  · intro p _
    rfl
  · intro x hx
    let e := (finSumFinEquiv : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (a + 1 + (b + 1)))
    have hmaps : Set.MapsTo (e.symm.permCongr x) (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨j, rfl⟩
      have hj := mem_colourStab.1 hx (Fin.castAdd (b + 1) j)
      simp only [Fin.val_castAdd, j.isLt, decide_true, decide_eq_true_eq] at hj
      refine ⟨⟨_, hj⟩, ?_⟩
      change _ = e.symm (x (e (Sum.inl j)))
      rw [Equiv.eq_symm_apply]
      exact Fin.ext rfl
    obtain ⟨p, hp⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    refine ⟨p, mem_univ _, ?_⟩
    change e.permCongr (Equiv.Perm.sumCongrHom _ _ p) = x
    rw [hp]
    exact Equiv.ext fun i => by simp [Equiv.permCongr_apply]

/-- Conjugation of a product of slots by a juxtaposition. -/
theorem juxt_conj (u : Equiv.Perm (Fin (a + 1))) (v : Equiv.Perm (Fin (b + 1)))
    (x : Hk s (a + 1)) (y : Hk s (b + 1)) :
    permCross s (juxt u v) * (slot _ _ _ 0 x * slot _ _ _ (a + 1) y) *
        permCross s (juxt u v)⁻¹ =
      slot _ _ (a + 1 + b + 1) 0 (permCross s u * x * permCross s u⁻¹) *
        slot _ _ (a + 1 + b + 1) (a + 1) (permCross s v * y * permCross s v⁻¹) := by
  have h₀ : 0 + (a + 1) ≤ a + 1 + b + 1 := by omega
  have h₁ : a + 1 + (b + 1) ≤ a + 1 + b + 1 := le_rfl
  have hc : ∀ (p : Hk s (a + 1)) (q : Hk s (b + 1)),
      Commute (slot _ _ (a + 1 + b + 1) 0 p) (slot _ _ (a + 1 + b + 1) (a + 1) q) :=
    fun p q => commute_slot _ _ (le_of_eq (Nat.zero_add _)) p q
  rw [juxt_inv, ← slot_mul_slot_permCross, ← slot_mul_slot_permCross, slot_mul s h₀,
    slot_mul s h₀, slot_mul s h₁, slot_mul s h₁]
  simp only [mul_assoc]
  rw [← mul_assoc (slot _ _ _ (a + 1) (permCross s v)), ← (hc x (permCross s v)).eq,
    mul_assoc, ← mul_assoc (slot _ _ _ (a + 1) y), ← (hc (permCross s u⁻¹) y).eq, mul_assoc,
    ← mul_assoc (slot _ _ _ (a + 1) (permCross s v)), ← (hc _ (permCross s v)).eq, mul_assoc]

/-- The Casimir sum over the permutations that preserve two blocks takes the value `1` when the
Casimir sums of both blocks do. -/
theorem exists_sum_two_blocks_eq_one {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hh : ∀ c < m, ∃ h : Hk s (c + 1), casimir s h = 1) :
    ∃ h : Hk s (m + 1), ∑ x ∈ colourStab (fun i : Fin (m + 1) => decide (i.val < k)),
      permCross s x * h * permCross s x⁻¹ = 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = a + 1 + b := ⟨m - (a + 1), by omega⟩
  obtain ⟨x, hx⟩ := hh a (by omega)
  obtain ⟨y, hy⟩ := hh b (by omega)
  have h₀ : 0 + (a + 1) ≤ a + 1 + b + 1 := by omega
  have h₁ : a + 1 + (b + 1) ≤ a + 1 + b + 1 := le_rfl
  refine ⟨slot _ _ _ 0 x * slot _ _ _ (a + 1) y, ?_⟩
  rw [sum_colourStab_juxt, Fintype.sum_prod_type]
  simp only [juxt_conj]
  rw [← Finset.sum_mul_sum, ← slot_sum s h₀, ← slot_sum s h₁]
  change slot _ _ _ 0 (casimir s x) * slot _ _ _ (a + 1) (casimir s y) = 1
  rw [hx, hy, slot_one s h₀, slot_one s h₁, one_mul]

end LMOV.Congruence

end
