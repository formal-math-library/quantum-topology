/-
The Jucys–Murphy elements of the Birman–Wenzl–Murakami algebras commute.
-/
import Canon.Lemmas.BMW.MinusForm
import Canon.Published3.BMW.JucysMurphy
import Canon.Published3.Braid.JucysMurphy

/-!
# The Jucys–Murphy elements of the Birman–Wenzl–Murakami algebras

## Main results

* `Published3.BWMAlgebra.commute_jucysMurphy_of_lt`, `commute_jucysMurphy_of_succ_lt`: the element
  of a strand commutes with the generators that do not move the strand.
* `Published3.BWMAlgebra.commute_jucysMurphy`: the elements commute with each other.
* `Published3.BWMAlgebra.one_sub_smul_jucysMurphy`: their relation to braids.
-/

namespace Published3.BWMAlgebra

open _root_.BWMAlgebra

variable {R : Type*} [CommRing R]

/-- The computation for three strands: if `a`, `b` are the crossings and `e`, `f` the cups over caps
of neighbouring pairs of strands, and `x` commutes with `b` and `f`, then the element made from `x`
by the recursion with `a` and then with `b` commutes with `a` and `e`. -/
theorem commute_of_relations {A : Type*} [Ring A] [Algebra R A] {l l' z : R} {a b e f x : A}
    (hl : l' * l = 1) (hab : a * b * a = b * a * b) (hbaf : b * a * f = e * f)
    (habe : a * b * e = f * e) (heba : e * b * a = e * f) (hfab : f * a * b = f * e)
    (hb : b * b = 1 - z • b + (z * l') • f) (hfaf : f * a * f = l • f) (hebe : e * b * e = l • e)
    (hbf : b * f = l' • f) (hfb : f * b = l' • f) (hae : a * e = l' • e) (hxb : x * b = b * x)
    (hxf : x * f = f * x) :
    Commute (b * (a * x * a + a * (1 - e)) * b + b * (1 - f)) a ∧
      Commute (b * (a * x * a + a * (1 - e)) * b + b * (1 - f)) e := by
  have h0 : b * (a * x * a + a * (1 - e)) * b + b * (1 - f) =
      b * a * x * a * b + b * a * b - l' • (b * e * b) + b - l' • f := by
    rw [mul_sub, mul_sub, hae, hbf, mul_one, mul_one]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    abel
  have h1 : a * (b * a * b) = b * a - z • (b * a * b) + (z * l') • (e * f) := by
    calc a * (b * a * b) = a * b * a * b := by simp only [mul_assoc]
      _ = b * a * (b * b) := by rw [hab]; simp only [mul_assoc]
      _ = b * a - z • (b * a * b) + (z * l') • (b * a * f) := by
        rw [hb, mul_add, mul_sub, mul_one, mul_smul_comm, mul_smul_comm]
      _ = _ := by rw [hbaf]
  have h2 : b * a * b * a = a * b - z • (b * a * b) + (z * l') • (f * e) := by
    calc b * a * b * a = b * (a * b * a) := by simp only [mul_assoc]
      _ = b * b * (a * b) := by rw [hab]; simp only [mul_assoc]
      _ = a * b - z • (b * (a * b)) + (z * l') • (f * (a * b)) := by
        rw [hb, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hfab]
  have h3 : a * (b * e * b) = f * a - z • (f * e) + z • f := by
    calc a * (b * e * b) = a * b * e * b := by simp only [mul_assoc]
      _ = f * a * (b * b) := by rw [habe, ← hfab]; simp only [mul_assoc]
      _ = f * a - z • (f * a * b) + (z * l') • (f * a * f) := by
        rw [hb, mul_add, mul_sub, mul_one, mul_smul_comm, mul_smul_comm]
      _ = _ := by rw [hfab, hfaf, smul_smul, mul_assoc, hl, mul_one]
  have h4 : b * e * b * a = a * f - z • (e * f) + z • f := by
    calc b * e * b * a = b * (e * b * a) := by simp only [mul_assoc]
      _ = b * b * (a * f) := by rw [heba, ← hbaf]; simp only [mul_assoc]
      _ = a * f - z • (b * (a * f)) + (z * l') • (f * (a * f)) := by
        rw [hb, add_mul, sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc]
      _ = _ := by rw [← mul_assoc, ← mul_assoc, hbaf, hfaf, smul_smul, mul_assoc, hl, mul_one]
  have h5 : a * (b * a * x * a * b) = b * a * x * a * b * a := by
    calc a * (b * a * x * a * b) = a * b * a * x * a * b := by simp only [mul_assoc]
      _ = b * a * (b * x) * (a * b) := by rw [hab]; simp only [mul_assoc]
      _ = b * a * x * (b * a * b) := by rw [← hxb]; simp only [mul_assoc]
      _ = _ := by rw [← hab]; simp only [mul_assoc]
  have h6 : e * (b * a * x * a * b) = b * a * x * a * b * e := by
    calc e * (b * a * x * a * b) = e * b * a * x * a * b := by simp only [mul_assoc]
      _ = e * (f * x) * a * b := by rw [heba]; simp only [mul_assoc]
      _ = e * x * (f * a * b) := by rw [← hxf]; simp only [mul_assoc]
      _ = e * (x * f) * e := by rw [hfab]; simp only [mul_assoc]
      _ = e * f * x * e := by rw [hxf]; simp only [mul_assoc]
      _ = b * a * (f * x) * e := by rw [← hbaf]; simp only [mul_assoc]
      _ = b * a * x * (f * e) := by rw [← hxf]; simp only [mul_assoc]
      _ = _ := by rw [← habe]; simp only [mul_assoc]
  have h7 : e * (b * a * b) = l' • (e * f) := by
    calc e * (b * a * b) = e * b * a * b := by simp only [mul_assoc]
      _ = e * (f * b) := by rw [heba, mul_assoc]
      _ = _ := by rw [hfb, mul_smul_comm]
  have h8 : b * a * b * e = l' • (f * e) := by
    calc b * a * b * e = b * (a * b * e) := by simp only [mul_assoc]
      _ = b * f * e := by rw [habe, mul_assoc]
      _ = _ := by rw [hbf, smul_mul_assoc]
  have h9 : e * (b * e * b) = l • (e * b) := by
    rw [← mul_assoc, ← mul_assoc, hebe, smul_mul_assoc]
  have h10 : b * e * b * e = l • (b * e) := by
    rw [mul_assoc, mul_assoc, ← mul_assoc e, hebe, mul_smul_comm]
  rw [h0]
  constructor
  · rw [commute_iff_eq]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3, h4,
      h5]
    module
  · rw [commute_iff_eq]
    simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, h6, h7, h8, h9,
      h10, smul_smul, hl, one_smul]
    module

variable (lam : Rˣ) (δ z : R) {n : ℕ}

/-- The element of the first strand. -/
theorem jucysMurphy_zero : jucysMurphy lam δ z (0 : Fin (n + 1)) = 0 :=
  rfl

/-- The element of the next strand. -/
theorem jucysMurphy_succ (i : Fin n) : jucysMurphy lam δ z i.succ =
    g lam δ z (n := n + 1) i * jucysMurphy lam δ z i.castSucc * g lam δ z (n := n + 1) i +
      g lam δ z (n := n + 1) i * (1 - e lam δ z (n := n + 1) i) :=
  rfl

/-- The element of a strand commutes with the generators of the strands after it. -/
theorem commute_jucysMurphy_of_lt (k : Fin (n + 1)) : ∀ i : Fin n, (k : ℕ) < i →
    Commute (jucysMurphy lam δ z k) (g lam δ z (n := n + 1) i) ∧
      Commute (jucysMurphy lam δ z k) (e lam δ z (n := n + 1) i) := by
  have r := relations lam δ z (n := n + 1)
  induction k using Fin.induction with
  | zero => exact fun i _ => ⟨Commute.zero_left _, Commute.zero_left _⟩
  | succ k ih =>
    intro i hi
    have hd : 2 ≤ Nat.dist k i := by
      rw [Fin.val_succ] at hi
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    have hd' : 2 ≤ Nat.dist i k := by rwa [Nat.dist_comm]
    have h := ih i (by rw [Fin.val_succ] at hi; rw [Fin.val_castSucc]; omega)
    have hgg : Commute (g lam δ z (n := n + 1) k : BWMAlgebra R lam δ z (n + 1))
      (g lam δ z (n := n + 1) i) := r.g_comm_of_dist k i hd
    have hge : Commute (g lam δ z (n := n + 1) k : BWMAlgebra R lam δ z (n + 1))
      (e lam δ z (n := n + 1) i) := r.g_e_comm k i hd
    have heg : Commute (e lam δ z (n := n + 1) k) (g lam δ z (n := n + 1) i) :=
      (r.g_e_comm i k hd').symm
    have hee : Commute (e lam δ z (n := n + 1) k) (e lam δ z (n := n + 1) i) :=
      r.e_comm_of_dist k i hd
    rw [jucysMurphy_succ]
    exact ⟨((hgg.mul_left h.1).mul_left hgg).add_left
        (hgg.mul_left ((Commute.one_left _).sub_left heg)),
      ((hge.mul_left h.2).mul_left hge).add_left
        (hge.mul_left ((Commute.one_left _).sub_left hee))⟩

/-- The element of a strand commutes with the generators of the strands before it. -/
theorem commute_jucysMurphy_of_succ_lt (k : Fin (n + 1)) : ∀ i : Fin n, (i : ℕ) + 1 < k →
    Commute (jucysMurphy lam δ z k) (g lam δ z (n := n + 1) i) ∧
      Commute (jucysMurphy lam δ z k) (e lam δ z (n := n + 1) i) := by
  have r := relations lam δ z (n := n + 1)
  induction k using Fin.induction with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rw [Fin.val_succ, Nat.add_lt_add_iff_right] at hi
    rw [jucysMurphy_succ]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · have hd : 2 ≤ Nat.dist i k := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      have hd' : 2 ≤ Nat.dist k i := by rwa [Nat.dist_comm]
      have hx := ih i h
      have hgg : Commute (g lam δ z (n := n + 1) k : BWMAlgebra R lam δ z (n + 1))
        (g lam δ z (n := n + 1) i) := r.g_comm_of_dist k i hd'
      have hge : Commute (g lam δ z (n := n + 1) k : BWMAlgebra R lam δ z (n + 1))
        (e lam δ z (n := n + 1) i) := r.g_e_comm k i hd'
      have heg : Commute (e lam δ z (n := n + 1) k) (g lam δ z (n := n + 1) i) :=
        (r.g_e_comm i k hd).symm
      have hee : Commute (e lam δ z (n := n + 1) k) (e lam δ z (n := n + 1) i) :=
        r.e_comm_of_dist k i hd'
      exact ⟨((hgg.mul_left hx.1).mul_left hgg).add_left
          (hgg.mul_left ((Commute.one_left _).sub_left heg)),
        ((hge.mul_left hx.2).mul_left hge).add_left
          (hge.mul_left ((Commute.one_left _).sub_left hee))⟩
    · have hk : k.castSucc = i.succ := Fin.ext h.symm
      have hd : Nat.dist i k = 1 := by
        rw [Nat.dist_eq_sub_of_le (by omega)]
        omega
      have hd' : Nat.dist k i = 1 := by rwa [Nat.dist_comm]
      have hx := commute_jucysMurphy_of_lt lam δ z i.castSucc k hi
      rw [hk, jucysMurphy_succ]
      exact commute_of_relations lam.inv_mul (r.braid i k h) (r.g_g_e k i hd') (r.g_g_e i k hd)
        (r.e_g_g i k hd) (r.e_g_g k i hd') (g_mul_g lam δ z (n := n + 1) k) (r.e_g_e k i hd')
        (r.e_g_e i k hd) (r.g_mul_e k) (r.e_mul_g k) (r.g_mul_e i) hx.1 hx.2

/-- The Jucys–Murphy elements commute with each other. -/
theorem commute_jucysMurphy (j k : Fin n) :
    Commute (jucysMurphy lam δ z j) (jucysMurphy lam δ z k) := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    wlog h : j < k generalizing j k
    · rcases eq_or_lt_of_not_gt h with h | h
      · exact h ▸ Commute.refl _
      · exact (this k j h).symm
    induction j using Fin.induction with
    | zero => exact Commute.zero_left _
    | succ j ih =>
      have hj := commute_jucysMurphy_of_succ_lt lam δ z k j h
      have hx := ih (lt_trans Fin.castSucc_lt_succ h)
      rw [jucysMurphy_succ]
      exact ((hj.1.symm.mul_left hx).mul_left hj.1.symm).add_left
        (hj.1.symm.mul_left ((Commute.one_left _).sub_left hj.2.symm))

/-- For `x` the element of the strand `k`, the braid in which the strand `k` runs once around the
strands before it acts as `1 - z x`. -/
theorem one_sub_smul_jucysMurphy (k : Fin n) :
    1 - z • jucysMurphy lam δ z k = ofBraid lam δ z n (Braid.jucysMurphy k) := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    induction k using Fin.induction with
    | zero =>
      rw [jucysMurphy_zero, smul_zero, sub_zero]
      exact (congrArg Units.val
        ((congrArg _ (mul_one 1)).trans (map_one (ofBraid lam δ z (n + 1))))).symm
    | succ k ih =>
      have hb : Braid.jucysMurphy k.succ = _root_.Braid.BraidGroup.σ (n := n + 1) k *
          Braid.jucysMurphy k.castSucc * _root_.Braid.BraidGroup.σ (n := n + 1) k := by
        rw [Braid.jucysMurphy, Braid.jucysMurphy, Fin.val_succ, Garside.descRun_succ,
          Garside.ascRun_succ, Nat.zero_add, Fin.val_castSucc]
        rw [_root_.Braid.BraidGroup.σNat_val (n := n + 1) k]
        group
      have hs := congrArg (fun x => (g lam δ z (n := n + 1) k : BWMAlgebra R lam δ z (n + 1)) * x)
        ((relations lam δ z (n := n + 1)).skein k)
      simp only [mul_sub, Units.mul_inv, mul_smul_comm, mul_one] at hs
      have hσ : ofBraid lam δ z (n + 1) (_root_.Braid.BraidGroup.σ (n := n + 1) k) =
          g lam δ z (n := n + 1) k := _root_.Braid.BraidGroup.lift_σ _ _ _ _
      rw [hb, map_mul, map_mul, Units.val_mul, Units.val_mul, ← ih, jucysMurphy_succ, hσ]
      simp only [mul_sub, sub_mul, mul_one, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc]
      linear_combination (norm := module) -hs

end Published3.BWMAlgebra
