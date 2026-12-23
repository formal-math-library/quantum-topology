/-
Closing vectors of products of modules `V_n` by caps.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Triangle

/-!
# Closing vectors by caps

The entries of a cap of two equal modules `V_n` and of a vector in the product of three are known
up to one entry each.  A vector in a product of three, closed by a map and two caps, has as its
value the product of the four extreme entries and a quotient of quantum factorials.

## Main definitions

* `FurtherTheory.QuantumSixJ.capTab`: the entries of a cap.
* `FurtherTheory.QuantumSixJ.slice`: entries of a vector.

## Main results

* `FurtherTheory.QuantumSixJ.closeUp_eq`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB Finset

open scoped Kronecker

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {q : kˣ} {n a b m : ℕ}

/-- The entries of a cap. -/
def capTab (c : vermaQuotient q n ⊗ vermaQuotient q n ⟶ 𝟙_ (WeightModuleB q)) (i j : ℤ) : k :=
  ext₂ (fun i' j' => c.1 () (i', j')) i j

/-- The entries of a cap vanish unless the weights add up to `0`. -/
theorem capTab_eq_zero (c : vermaQuotient q n ⊗ vermaQuotient q n ⟶ 𝟙_ (WeightModuleB q)) {i j : ℤ}
    (h : i + j ≠ n) : capTab c i j = 0 := by
  by_contra h0
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.imp exists_fin_eq exists_fin_eq
    (not_imp_comm.1 (ext₂_of_not _) h0)
  rw [capTab, ext₂_val] at h0
  have hw : (0 : ℤ) = ((n : ℤ) - 2 * ((i : ℕ) : ℤ)) + ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) := hom_wt c h0
  omega

/-- The entries of a cap. -/
theorem capTab_sub (c : vermaQuotient q n ⊗ vermaQuotient q n ⟶ 𝟙_ (WeightModuleB q)) {i : ℕ}
    (hi : i ≤ n) : capTab c i (n - i) =
      (-1) ^ i * ((q ^ ((i : ℤ) * (i - 1) - n * i) : kˣ) : k) * capTab c 0 n := by
  have h1 := geom (q := q) (u := fun i : ℕ => capTab c i (n - i)) (n := n) (-n) 1
    (fun i hi => ?_) hi
  · rw [show (i : ℤ) * (i - 1) - n * i = -n * i + 1 * (i * (i - 1)) by ring]
    simpa using h1
  · have h := congrFun (congrFun (hom_mul_F c) ()) (⟨i, by omega⟩, ⟨n - i - 1, by omega⟩)
    have e : ((𝟙_ (WeightModuleB q)).F * c.1) () (⟨i, by omega⟩, ⟨n - i - 1, by omega⟩) = 0 := by
      change ((0 : Matrix Unit Unit k) * c.1) () _ = 0
      rw [Matrix.zero_mul]
      rfl
    have e2 := (sum_tensor_F (q := q) (fun i' j' => c.1 () (i', j')) ⟨i, by omega⟩
      ⟨n - i - 1, by omega⟩).symm.trans (Matrix.mul_apply.symm.trans (h.trans e))
    have e3 : ((n - i - 1 : ℕ) : ℤ) = n - i - 1 := by omega
    simp only [e3, sub_add_cancel] at e2
    rw [show (n : ℤ) - ((i + 1 : ℕ) : ℤ) = n - i - 1 by push_cast; ring, Nat.cast_succ,
      show -(n : ℤ) + 2 * 1 * i = 2 * i - n by ring]
    exact eq_neg_of_add_eq_zero_left e2

/-- A sum of products with one non-zero term. -/
theorem sum_mul_eq_ext (g h : Fin (n + 1) → k) (i : ℤ)
    (h₀ : ∀ j : Fin (n + 1), i ≠ (j : ℕ) → g j * h j = 0) : ∑ j, g j * h j = ext g i * ext h i := by
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · obtain ⟨j, hj⟩ := exists_fin_eq hi
    rw [Finset.sum_eq_single j (fun l _ hl => h₀ l fun e => hl (Fin.ext (by omega))) (by simp),
      ext_eq g j hj, ext_eq h j hj]
  · rw [ext_of_not g hi, zero_mul]
    exact Finset.sum_eq_zero fun j _ => h₀ j fun e => hi (by omega)

/-- The entries of a vector with two legs of the same colour. -/
theorem vector_sub (v : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q n ⊗ vermaQuotient q n) {i : ℕ}
    (hi : i ≤ n) : ext₂ (fun i' j' => v.1 (i', j') ()) i (n - i) =
      (-1) ^ i * ((q ^ ((n : ℤ) * i - i * (i + 1)) : kˣ) : k) *
        ext₂ (fun i' j' => v.1 (i', j') ()) 0 n := by
  have h1 := geom (q := q) (u := fun i : ℕ => ext₂ (fun i' j' => v.1 (i', j') ()) i (n - i))
    (n := n) (n - 2) (-1) (fun i hi => ?_) hi
  · rw [show (n : ℤ) * i - i * (i + 1) = (n - 2) * i + -1 * (i * (i - 1)) by ring]
    simpa using h1
  · have h := congrFun (congrFun (hom_mul_F v) (⟨i + 1, by omega⟩, ⟨n - i, by omega⟩)) ()
    have e : (v.1 * (𝟙_ (WeightModuleB q)).F) (⟨i + 1, by omega⟩, ⟨n - i, by omega⟩) () = 0 := by
      change (v.1 * (0 : Matrix Unit Unit k)) _ () = 0
      rw [Matrix.mul_zero]
      rfl
    have e2 := e.symm.trans (h.trans (Matrix.mul_apply.trans
      (sum_F_tensor (q := q) (fun i' j' => v.1 (i', j') ()) ⟨i + 1, by omega⟩ ⟨n - i, by omega⟩)))
    have e3 : ((n - i : ℕ) : ℤ) = n - i := by omega
    simp only [e3, Nat.cast_succ, add_sub_cancel_right] at e2
    rw [show (n : ℤ) - ((i + 1 : ℕ) : ℤ) = n - i - 1 by push_cast; ring, Nat.cast_succ,
      eq_of_zero_eq_add_zpow_mul e2]
    congr 4
    ring

/-- **A loop**: a vector with two legs closed by a cap. -/
theorem sum_cap_vector (c : vermaQuotient q n ⊗ vermaQuotient q n ⟶ 𝟙_ (WeightModuleB q))
    (v : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q n ⊗ vermaQuotient q n) :
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), c.1 () (i, j) * v.1 (i, j) () =
      ((q ^ (-(n : ℤ)) : kˣ) : k) * qInt q (n + 1) * (capTab c 0 n *
        ext₂ (fun i' j' => v.1 (i', j') ()) 0 n) := by
  have h (i : Fin (n + 1)) : ∑ j, c.1 () (i, j) * v.1 (i, j) () =
      ((q ^ (-(2 * ((i : ℕ) : ℤ))) : kˣ) : k) * (capTab c 0 n *
        ext₂ (fun i' j' => v.1 (i', j') ()) 0 n) := by
    refine (sum_mul_eq_ext (fun j => c.1 () (i, j)) (fun j => v.1 (i, j) ()) (n - (i : ℕ))
      fun j hj => ?_).trans ?_
    · have := capTab_eq_zero c (i := (i : ℕ)) (j := (j : ℕ)) (by omega)
      rw [capTab, ext₂_val] at this
      rw [this, zero_mul]
    · have h1 := capTab_sub c (i := i) (by omega)
      have h2 := vector_sub v (i := i) (by omega)
      simp only [capTab, ext₂, ext_val] at h1 h2 ⊢
      rw [h1, h2]
      have e : ((-1 : k) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; simp
      rw [show -(2 * ((i : ℕ) : ℤ)) = ((i : ℕ) * ((i : ℕ) - 1) - n * (i : ℕ)) +
        (n * (i : ℕ) - (i : ℕ) * ((i : ℕ) + 1)) by ring, val_zpow_add]
      linear_combination (((q ^ (((i : ℕ) : ℤ) * ((i : ℕ) - 1) - n * (i : ℕ)) : kˣ) : k) *
        ((q ^ ((n : ℤ) * (i : ℕ) - (i : ℕ) * ((i : ℕ) + 1)) : kˣ) : k) *
        (ext (fun j' => ext (fun i' => c.1 () (i', j')) 0) n *
          ext (fun j' => ext (fun i' => v.1 (i', j') ()) 0) n)) * e
  refine (Finset.sum_congr rfl fun i _ => h i).trans ?_
  rw [← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ((q ^ (-(2 * (i : ℤ))) : kˣ) : k)) (n + 1),
    ← Nat.cast_succ, qInt_natCast, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← val_zpow_add]
  congr 2
  push_cast
  ring

/-- The entries of a vector with three legs at the highest weight of the first. -/
def slice (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q a ⊗ (vermaQuotient q b ⊗ vermaQuotient q m))
    (i j : ℤ) : k :=
  ext₂ (fun i' j' => f.1 ((0 : Fin (a + 1)), (i', j')) ()) i j

/-- The entries of a slice along its line. -/
theorem slice_sub
    (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q a ⊗ (vermaQuotient q b ⊗ vermaQuotient q m))
    {r s i : ℕ} (hb : r + s = b) (hm : s ≤ m) (hi : i ≤ s) :
    slice f (r + i) (m - i) =
      (-1) ^ i * ((q ^ ((i : ℤ) * (s - r) - i * (i + 1)) : kˣ) : k) * slice f r m := by
  have h1 := geom (q := q) (u := fun i : ℕ => slice f (r + i) (m - i)) (n := s) (s - r - 2) (-1)
    (fun i hi => ?_) hi
  · rw [show (i : ℤ) * (s - r) - i * (i + 1) = (s - r - 2) * i + -1 * (i * (i - 1)) by ring]
    simpa using h1
  · have h := congrFun (congrFun (hom_mul_F f)
      ((0 : Fin (a + 1)), (⟨r + i + 1, by omega⟩, ⟨m - i, by omega⟩))) ()
    have e : (f.1 * (𝟙_ (WeightModuleB q)).F)
        ((0 : Fin (a + 1)), (⟨r + i + 1, by omega⟩, ⟨m - i, by omega⟩)) () = 0 := by
      change (f.1 * (0 : Matrix Unit Unit k)) _ () = 0
      rw [Matrix.mul_zero]
      rfl
    have e2 := e.symm.trans (h.trans (Matrix.mul_apply.trans (sum_kronecker_left _ _ _
      (fun i' p => f.1 (i', p) ()) (0 : Fin (a + 1))
        ((⟨r + i + 1, by omega⟩, ⟨m - i, by omega⟩) : Fin (b + 1) × Fin (m + 1)))))
    have e3 := sum_F_mul (q := q) (fun i' : Fin (a + 1) => f.1 (i',
      ((⟨r + i + 1, by omega⟩, ⟨m - i, by omega⟩) : Fin (b + 1) × Fin (m + 1))) ()) 0
    rw [ext_of_not _ (by simp)] at e3
    have e4 := sum_F_tensor (q := q) (fun i' j' => f.1 ((0 : Fin (a + 1)), (i', j')) ())
      (⟨r + i + 1, by omega⟩ : Fin (b + 1)) (⟨m - i, by omega⟩ : Fin (m + 1))
    have e5 := e2.trans (congrArg₂ (· + ·) e3 (congrArg (_ * ·) e4))
    rw [zero_add, eq_comm, mul_eq_zero_iff_left (Units.ne_zero _)] at e5
    have e6 : ((m - i : ℕ) : ℤ) = m - i := by omega
    simp only [e6, Nat.cast_succ, Nat.cast_add, add_sub_cancel_right] at e5
    have e7 := eq_of_zero_eq_add_zpow_mul e5.symm
    simp only [slice]
    rw [show (m : ℤ) - ((i + 1 : ℕ) : ℤ) = m - i - 1 by push_cast; ring, Nat.cast_succ,
      ← add_assoc, e7]
    congr 4
    rw [← hb]
    push_cast
    ring

/-- The entries of a slice vanish unless the weights add up to `0`. -/
theorem slice_wt
    (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q a ⊗ (vermaQuotient q b ⊗ vermaQuotient q m))
    {i : Fin (b + 1)} {j : Fin (m + 1)} (h : f.1 ((0 : Fin (a + 1)), (i, j)) () ≠ 0) :
    2 * (((i : ℕ) : ℤ) + (j : ℕ)) = a + b + m := by
  have hw : ((a : ℤ) - 2 * (((0 : Fin (a + 1)) : ℕ) : ℤ)) + (((b : ℤ) - 2 * ((i : ℕ) : ℤ)) +
    ((m : ℤ) - 2 * ((j : ℕ) : ℤ))) = 0 := hom_wt f h
  simp only [Fin.val_zero] at hw
  omega

/-- The extreme entry of a vector partly closed by a map and a cap. -/
theorem close_entry (c : vermaQuotient q b ⊗ vermaQuotient q b ⟶ 𝟙_ (WeightModuleB q))
    (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q a ⊗ (vermaQuotient q b ⊗ vermaQuotient q m))
    (t : vermaQuotient q m ⟶ vermaQuotient q b ⊗ vermaQuotient q a) {ab ac bc : ℕ}
    (ha : ab + ac = a) (hb : ab + bc = b) (hm : bc + ac = m) :
    ext₂ (fun i' j' => (f ≫ vermaQuotient q a ◁ (vermaQuotient q b ◁ t ≫
      capBefore c (vermaQuotient q a))).1 (i', j') ()) 0 a =
      ∑ i ∈ range (bc + 1), capTab c (ab + i) (b - (ab + i)) *
        (tab t (bc - i) a (m - i) * slice f (ab + i) (m - i)) := by
  have h (i : Fin (b + 1)) : ∑ j : Fin (b + 1), c.1 () (i, j) * ∑ l : Fin (m + 1),
      t.1 (j, Fin.last a) l * f.1 ((0 : Fin (a + 1)), (i, l)) () =
      capTab c (i : ℕ) (b - (i : ℕ)) * (tab t (b - (i : ℕ)) a (m + ab - (i : ℕ)) *
        slice f (i : ℕ) (m + ab - (i : ℕ))) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin (b + 1), (b : ℤ) - (i : ℕ) = (j : ℕ) := exists_fin_eq (by omega)
    rw [Finset.sum_eq_single j]
    · refine (congrArg (_ * ·) (sum_mul_eq_ext (fun l => t.1 (j, Fin.last a) l)
        (fun l => f.1 ((0 : Fin (a + 1)), (i, l)) ()) (m + ab - (i : ℕ)) fun l hl => ?_)).trans ?_
      · by_contra h0
        have := slice_wt f (right_ne_zero_of_mul h0)
        omega
      · have ha' : (a : ℤ) = ((Fin.last a : Fin (a + 1)) : ℕ) := rfl
        rw [ha', hj]
        simp only [capTab, slice, tab, ext₂, ext_val]
    · intro j' _ hj'
      have := capTab_eq_zero c (i := (i : ℕ)) (j := (j' : ℕ)) fun e => hj' (Fin.ext (by omega))
      rw [capTab, ext₂_val] at this
      rw [this, zero_mul]
    · simp
  have e : ext₂ (fun i' j' => (f ≫ vermaQuotient q a ◁ (vermaQuotient q b ◁ t ≫
      capBefore c (vermaQuotient q a))).1 (i', j') ()) 0 a = ∑ i : Fin (b + 1), ∑ j : Fin (b + 1),
      c.1 () (i, j) * ∑ l : Fin (m + 1), t.1 (j, Fin.last a) l *
        f.1 ((0 : Fin (a + 1)), (i, l)) () := by
    have h1 := ext₂_val (fun i' j' => (f ≫ vermaQuotient q a ◁ (vermaQuotient q b ◁ t ≫
      capBefore c (vermaQuotient q a))).1 (i', j') ()) (0 : Fin (a + 1)) (Fin.last a)
    exact h1.trans (comp_whiskerLeft_cap_val c f t (0 : Fin (a + 1)) (Fin.last a))
  rw [e, Finset.sum_congr rfl fun i _ => h i, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    capTab c i (b - i) * (tab t (b - i) a (m + ab - i) * slice f i (m + ab - i))) (b + 1),
    show b + 1 = ab + (bc + 1) by omega, Finset.sum_range_add, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_add, show (b : ℤ) - (ab + i) = bc - i by omega,
      show (m : ℤ) + ab - (ab + i) = m - i by ring]
  · intro i hi
    have := mem_range.1 hi
    rw [slice, ext₂_of_not _ (by omega)]
    ring

/-- The sum for the extreme entry of a vector partly closed by a map and a cap. -/
theorem sum_close (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0) {T : ℤ → ℤ → ℤ → k} {ab ac bc : ℕ}
    (hT : IsTable q (bc + ab) (ab + ac) (bc + ac) T) :
    ∑ i ∈ range (bc + 1), (-1) ^ (ab + i) * ((q ^ (((ab : ℤ) + i) * (ab + i - 1) -
        (ab + bc) * (ab + i)) : kˣ) : k) * (T (bc - i) (ab + ac) (bc + ac - i) *
          ((-1) ^ i * ((q ^ ((i : ℤ) * (bc - ab) - i * (i + 1)) : kˣ) : k))) =
      (-1) ^ ab * ((q ^ (-((ab : ℤ) + bc) - 2 * (ab * bc)) : kˣ) : k) *
        (fac q ac * fac q (ab + bc + ac + 1) * (ifac q (bc + ac) * ifac q (ab + ac + 1))) *
          T bc (ab + ac) (bc + ac) := by
  have e1 := fac_mul_ifac hq (Int.natCast_nonneg ab)
  have e2 := fac_mul_ifac hq (Int.natCast_nonneg bc)
  have h (i : ℕ) (hi : i ∈ range (bc + 1)) : (-1) ^ (ab + i) *
        ((q ^ (((ab : ℤ) + i) * (ab + i - 1) - (ab + bc) * (ab + i)) : kˣ) : k) *
        (T (bc - i) (ab + ac) (bc + ac - i) *
          ((-1) ^ i * ((q ^ ((i : ℤ) * (bc - ab) - i * (i + 1)) : kˣ) : k))) =
      (-1) ^ ab * ((q ^ (-(ab : ℤ) - ab * bc) : kˣ) : k) * (fac q bc * ifac q ab *
        ifac q (bc + ac)) * T bc (ab + ac) (bc + ac) *
        (((q ^ (-((i : ℤ) * ((bc + ac : ℕ) + ab + 2 - bc))) : kˣ) : k) *
          (fac q (ab + i) * fac q ((bc + ac : ℕ) - i) * (ifac q i * ifac q (bc - i)))) := by
    rw [hT.second hq (by have := mem_range.1 hi; omega : i ≤ bc)]
    have e3 : ((-1 : k) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    have e4 : ((q ^ (((ab : ℤ) + i) * (ab + i - 1) - (ab + bc) * (ab + i)) : kˣ) : k) *
        ((q ^ (-((i : ℤ) * (ab + ac))) : kˣ) : k) *
        ((q ^ ((i : ℤ) * (bc - ab) - i * (i + 1)) : kˣ) : k) =
        ((q ^ (-(ab : ℤ) - ab * bc) : kˣ) : k) *
          ((q ^ (-((i : ℤ) * ((bc + ac : ℕ) + ab + 2 - bc))) : kˣ) : k) := by
      simp only [← val_zpow_add]
      congr 2
      push_cast
      ring
    rw [Nat.cast_add bc ac] at e4 ⊢
    calc
      _ = ((-1) ^ i * (-1) ^ i) * (((q ^ (((ab : ℤ) + i) * (ab + i - 1) - (ab + bc) * (ab + i)) :
          kˣ) : k) * ((q ^ (-((i : ℤ) * (ab + ac))) : kˣ) : k) *
          ((q ^ ((i : ℤ) * (bc - ab) - i * (i + 1)) : kˣ) : k)) * ((-1) ^ ab * (fac q bc *
          ifac q ab * ifac q (bc + ac)) * T bc (ab + ac) (bc + ac) *
          (fac q (ab + i) * fac q (bc + ac - i) * (ifac q i * ifac q (bc - i)))) := by
        rw [pow_add]; ring
      _ = _ := by rw [e3, e4]; ring
  rw [sum_congr rfl h, ← mul_sum, sum_fac_one hq (e := bc + ac) (b := ab) (m := bc) (n := bc)
    (by push_cast; omega) le_rfl]
  have e5 : ((q ^ (-(ab : ℤ) - ab * bc) : kˣ) : k) * ((q ^ (-((bc : ℤ) * (ab + 1))) : kˣ) : k) =
      ((q ^ (-((ab : ℤ) + bc) - 2 * (ab * bc)) : kˣ) : k) := by
    rw [← val_zpow_add]
    congr 2
    ring
  rw [← e5, show ((bc + ac : ℕ) : ℤ) - bc = ac by push_cast; ring,
    show ((bc + ac : ℕ) : ℤ) + ab + 1 - bc = ab + ac + 1 by push_cast; ring,
    show ((bc + ac : ℕ) : ℤ) + ab + 1 = ab + bc + ac + 1 by push_cast; ring]
  calc
    _ = (fac q ab * ifac q ab) * (fac q bc * ifac q bc) * ((-1) ^ ab *
        (((q ^ (-(ab : ℤ) - ab * bc) : kˣ) : k) * ((q ^ (-((bc : ℤ) * (ab + 1))) : kˣ) : k)) *
        (fac q ac * fac q (ab + bc + ac + 1) * (ifac q (bc + ac) * ifac q (ab + ac + 1))) *
          T bc (ab + ac) (bc + ac)) := by ring
    _ = _ := by rw [e1, e2]; ring

/-- **The value of a closed vector**: two extreme entries times a theta factor. -/
theorem closeUp_eq (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)
    (cA : vermaQuotient q a ⊗ vermaQuotient q a ⟶ 𝟙_ (WeightModuleB q))
    (cB : vermaQuotient q b ⊗ vermaQuotient q b ⟶ 𝟙_ (WeightModuleB q))
    (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q a ⊗ (vermaQuotient q b ⊗ vermaQuotient q m))
    (t : vermaQuotient q m ⟶ vermaQuotient q b ⊗ vermaQuotient q a) {ab ac bc : ℕ}
    (ha : ab + ac = a) (hb : ab + bc = b) (hm : bc + ac = m) :
    (closeUp cA cB f t).1 () () =
      (-1) ^ ab * ((q ^ (-(a : ℤ) - b - 2 * (ab * bc)) : kˣ) : k) *
        (fac q ac * fac q (ab + bc + ac + 1) * (ifac q m * ifac q a)) *
          (capTab cA 0 a * capTab cB 0 b * slice f ab m * tab t bc a m) := by
  have hT : IsTable q (bc + ab) (ab + ac) (bc + ac) (tab t) := by
    have h := isTable_tab t
    generalize tab t = T at h ⊢
    rwa [← ha, ← hb, ← hm, add_comm ab bc] at h
  have h1 : ∀ i ∈ range (bc + 1), capTab cB (ab + i) (b - (ab + i)) *
      (tab t (bc - i) a (m - i) * slice f (ab + i) (m - i)) =
      (-1) ^ (ab + i) * ((q ^ (((ab : ℤ) + i) * (ab + i - 1) - (ab + bc) * (ab + i)) : kˣ) : k) *
        (tab t (bc - i) (ab + ac) (bc + ac - i) *
          ((-1) ^ i * ((q ^ ((i : ℤ) * (bc - ab) - i * (i + 1)) : kˣ) : k))) *
        (capTab cB 0 b * slice f ab m) := by
    intro i hi
    have hi' := mem_range.1 hi
    have h2 := capTab_sub cB (i := ab + i) (by omega)
    rw [Nat.cast_add] at h2
    rw [h2, slice_sub f hb (by omega) (by omega : i ≤ bc), show (a : ℤ) = ab + ac by omega,
      show (b : ℤ) = ab + bc by omega, show (m : ℤ) = bc + ac by omega]
    ring
  rw [closeUp_val]
  refine (sum_cap_vector cA _).trans ?_
  rw [close_entry cB f t ha hb hm, sum_congr rfl h1, ← sum_mul, sum_close hq hT]
  have e1 := ifac_sub_one hq (a + 1)
  rw [add_sub_cancel_right] at e1
  rw [e1, show -(a : ℤ) - b - 2 * (ab * bc) = -a + (-(ab + bc) - 2 * (ab * bc)) by omega,
    val_zpow_add, show (a : ℤ) = ab + ac by omega, show (b : ℤ) = ab + bc by omega,
    show (m : ℤ) = bc + ac by omega]
  ring

end FurtherTheory.QuantumSixJ
