/-
The vector representations of types B, C and D satisfy the relations of the classical quotients.
-/
import Canon.Hopf.FRT.Classical.VectorRep
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.ClassicalPresented
import Canon.Lemmas.Hopf.FRT.GaugeRep
import Canon.Lemmas.Hopf.FRT.VectorNatural
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical
import Canon.Lemmas.Hopf.FRT.VectorStepSymmetries
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# The gauged vector representations of types B, C, D

Conjugated by `gauge`, the matrices of the generators in a vector representation `π` are multiples
of the half turned symmetries of the vector braiding. So the gauged coefficients of `π` satisfy
the relations of the braiding, the cup and the cap, and they multiply a form that kills the
relations by `1`, as the commutator of the two generators of a simple root shows.

## Main results

* `ClassicalSeries.IsVectorRepresentation.map_K`: the action of the whole torus.
* `ClassicalSeries.IsVectorRepresentation.intertwines_gauge`: the metric relations.
* `ClassicalSeries.IsVectorRepresentation.formScalar_eq_one`: the form is fixed.
* `ClassicalSeries.IsVectorRepresentation.intertwines_classicalRel`: all the relations hold.
-/

open scoped TensorProduct

open Finset Matrix QuantumGroup QuantumGroup.VectorRep Bialgebra.FRT Coalgebra

universe u

namespace BMW

variable {k : Type u} [Field k] {N : ℕ}

/-- A half turned pair of entries as a pair of matrix units. -/
theorem pairEntry_rev {r s r' s' : ℕ} {u v : Fin N} (w : k) (hr : r = v) (hs : s = u)
    (hr' : r' + u + 1 = N) (hs' : s' + v + 1 = N) (x y : Fin N) :
    pairEntry r s r' s' w x.rev y.rev = twoEntry v.rev u.rev u v w x y := by
  have h1 : ∀ (z : Fin N), ((x.rev : ℕ) = z ↔ x = z.rev) := fun z => by
    simp only [Fin.ext_iff, Fin.val_rev]; omega
  have h2 : ∀ (z : Fin N), ((y.rev : ℕ) = z ↔ y = z.rev) := fun z => by
    simp only [Fin.ext_iff, Fin.val_rev]; omega
  have h3 : ((x.rev : ℕ) = r' ↔ x = u) := by simp only [Fin.ext_iff, Fin.val_rev]; omega
  have h4 : ((y.rev : ℕ) = s' ↔ y = v) := by simp only [Fin.ext_iff, Fin.val_rev]; omega
  simp only [pairEntry, twoEntry, hr, hs, h1, h2, h3, h4, ← ite_and]

/-- A conjugated pair of matrix units as a multiple of another one with the same support. -/
theorem gauged_twoEntry {g : Fin N → k} {u v : Fin N} {w w₀ s : k}
    (h₁ : (g u)⁻¹ * g v = s * w₀) (h₂ : (g v.rev)⁻¹ * g u.rev * w = s) (x y : Fin N) :
    (g x)⁻¹ * g y * twoEntry u v v.rev u.rev w x y = s * twoEntry v.rev u.rev u v w₀ x y := by
  simp only [twoEntry, ← ite_and, mul_add]
  rw [add_comm (s * _)]
  congr 1
  · split_ifs with h
    · rw [h.1, h.2, mul_one, h₁]
    · simp
  · split_ifs with h
    · rw [h.1, h.2, h₂, mul_one]
    · simp

end BMW

namespace ClassicalSeries

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ} {t : kˣ}

/-- A power of `q = t ^ scale` as a power of `t`. -/
theorem scale_zpow (e : ℤ) :
    ((t ^ S.scale : kˣ) : k) ^ e = ((t ^ ((S.scale : ℤ) * e) : kˣ) : k) := by
  rw [← Units.val_zpow_eq_zpow_val, ← zpow_natCast t S.scale, ← zpow_mul]

/-- The gauge on the first `n` indices. -/
theorem gauge_of_lt (hS : S ≠ A) {a : Fin (S.dim n)} (ha : (a : ℕ) < n) :
    S.gauge n t a = ((t ^ S.rhoExponent n a : kˣ) : k) := by
  rw [gauge, if_pos]
  have := two_mul_le_dim (n := n) hS
  omega

/-- The gauge on the other indices is `1`. -/
theorem gauge_of_le (hS : S ≠ A) {a : Fin (S.dim n)} (ha : n ≤ (a : ℕ)) :
    S.gauge n t a = 1 := by
  rw [gauge]
  split_ifs with h
  · rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · simp only [dim] at h
      rw [show B.rhoExponent n a = 0 by simp only [rhoExponent]; split_ifs <;> omega]
      simp
    all_goals (simp only [dim] at h; omega)
  · rfl

/-- The exponents of the gauge drop by `scale` along the chain. -/
theorem rhoExponent_sub (hS : S ≠ A) {a b : Fin (S.dim n)} (hab : (a : ℕ) = b + 1)
    (ha : (a : ℕ) < n) : S.rhoExponent n b - S.rhoExponent n a = (S.scale : ℤ) := by
  rcases eq_B_or_C_or_D hS with rfl | rfl | rfl <;>
    simp only [rhoExponent, scale] <;> split_ifs <;> omega

/-- The quotient of two neighbouring values of the gauge. -/
theorem gauge_chain (hS : S ≠ A) {a b : Fin (S.dim n)} (hab : (a : ℕ) = b + 1) (ha : (a : ℕ) < n) :
    (S.gauge n t a)⁻¹ * S.gauge n t b = ((t ^ S.scale : kˣ) : k) ∧
      (S.gauge n t b)⁻¹ * S.gauge n t a = ((t ^ S.scale : kˣ) : k)⁻¹ := by
  rw [gauge_of_lt hS ha, gauge_of_lt hS (show (b : ℕ) < n by omega)]
  have e := rhoExponent_sub hS hab ha
  constructor
  · rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_neg, ← zpow_add,
      show -S.rhoExponent n a + S.rhoExponent n b = (S.scale : ℤ) by omega, zpow_natCast]
  · rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← zpow_neg, ← zpow_add,
      ← Units.val_inv_eq_inv_val,
      show -S.rhoExponent n b + S.rhoExponent n a = -(S.scale : ℤ) by omega, zpow_neg,
      zpow_natCast]

/-- The weights of a step are those of a simple root of the chain. -/
theorem rootWeightPairing_of_lt (hS : S ≠ A) {i : Fin (S.rank n)} (hi : (i : ℕ) + 1 < n) {m : ℕ}
    (hm : m + 4 + 2 * i = S.dim n) (a : Fin (S.dim n)) :
    (S.scale : ℤ) * BMW.shiftExp i (m + 4) (BMW.stepExp m) a.rev =
      S.rootWeightPairing n i a := by
  have := a.isLt
  rw [rootWeightPairing, simpleRoot_dotProduct_of_lt hi]
  congr 1
  simp only [vectorWeight, BMW.shiftExp, BMW.stepExp, Fin.val_rev, ne_eq, hS, not_false_eq_true,
    true_and]
  split_ifs <;> omega

/-- The weights of the short root of type B. -/
theorem rootWeightPairing_B {i : Fin (B.rank n)} (hi : (i : ℕ) + 1 = n) (a : Fin (B.dim n)) :
    (B.scale : ℤ) * BMW.shiftExp i 3 BMW.shortExp a.rev = B.rootWeightPairing n i a := by
  have hN : B.dim n = 2 * n + 1 := rfl
  have := a.isLt
  rw [rootWeightPairing, simpleRoot_dotProduct_last (Or.inl rfl) hi, if_pos rfl, one_mul]
  congr 1
  simp only [vectorWeight, BMW.shiftExp, BMW.shortExp, Fin.val_rev, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and]
  split_ifs <;> omega

/-- The weights of the long root of type C. -/
theorem rootWeightPairing_C {i : Fin (C.rank n)} (hi : (i : ℕ) + 1 = n) (a : Fin (C.dim n)) :
    (C.scale : ℤ) * BMW.shiftExp i 2 BMW.longExp a.rev = C.rootWeightPairing n i a := by
  have hN : C.dim n = 2 * n := rfl
  have := a.isLt
  rw [rootWeightPairing, simpleRoot_dotProduct_last (Or.inr rfl) hi, if_neg (by decide)]
  congr 1
  simp only [vectorWeight, BMW.shiftExp, BMW.longExp, Fin.val_rev, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and]
  split_ifs <;> omega

/-- The weights of the fork of type D. -/
theorem rootWeightPairing_D {i : Fin (D.rank n)} (hn : 2 ≤ n) (hi : (i : ℕ) + 1 = n)
    (a : Fin (D.dim n)) :
    (D.scale : ℤ) * BMW.shiftExp ((i : ℕ) - 1) 4 BMW.forkExp a.rev =
      D.rootWeightPairing n i a := by
  have hN : D.dim n = 2 * n := rfl
  have := a.isLt
  rw [rootWeightPairing, simpleRoot_dotProduct_fork rfl hi hn]
  congr 1
  simp only [vectorWeight, BMW.shiftExp, BMW.forkExp, Fin.val_rev, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and]
  split_ifs <;> omega

variable (hS : S ≠ A) (hn : S.minParam ≤ n) {d : BMW.Datum k k (Fin (S.dim n))}
  (hd : BMW.IsVector S.formParity (S.dim n) ((t ^ S.scale : kˣ) : k) d)

include hS hn hd in
/-- The gauged matrices of a simple root are symmetries of the vector braiding. -/
theorem isSymmetry_gauged (i : Fin (S.rank n)) :
    d.IsSymmetry (fun x y => rescale (S.gauge n t) (S.vectorE n t i) x y)
        (fun _ => 1) (fun a => ((t ^ S.rootWeightPairing n i a : kˣ) : k)) ∧
      d.IsSymmetry (fun x y => rescale (S.gauge n t) (S.vectorF n t i) x y)
        (fun a => ((t ^ (-S.rootWeightPairing n i a) : kˣ) : k)) (fun _ => 1) := by
  have hq : ((t ^ S.scale : kˣ) : k) ≠ 0 := Units.ne_zero _
  have hz : ((t ^ S.scale : kˣ) : k) ^ 2 - 1 ≠ 0 := by
    have h := d.hz
    rwa [hd.q_eq] at h
  have hN := two_mul_le_dim (n := n) hS
  have hil := lt_of_rankIndex hS i
  set q : k := ((t ^ S.scale : kˣ) : k) with hqdef
  have pos : ∀ {j m : ℕ} {f : ℕ → ℤ}
      (_ : ∀ a : Fin (S.dim n),
        (S.scale : ℤ) * BMW.shiftExp j m f a.rev = S.rootWeightPairing n i a)
      (a : Fin (S.dim n)),
      q ^ BMW.shiftExp j m f a.rev = ((t ^ S.rootWeightPairing n i a : kˣ) : k) := fun h a => by
    rw [hqdef, scale_zpow, h a]
  have neg : ∀ {j m : ℕ} {f : ℕ → ℤ}
      (_ : ∀ a : Fin (S.dim n),
        (S.scale : ℤ) * BMW.shiftExp j m f a.rev = S.rootWeightPairing n i a)
      (a : Fin (S.dim n)), q ^ BMW.shiftExp j m (fun x => -f x) a.rev =
        ((t ^ (-S.rootWeightPairing n i a) : kˣ) : k) := fun h a => by
    rw [hqdef, scale_zpow, ← h a]
    congr 2
    simp only [BMW.shiftExp]
    split_ifs <;> simp
  have zero : ∀ (j m : ℕ) (a : Fin (S.dim n)),
      q ^ BMW.shiftExp j m (fun _ => 0) a.rev = 1 := fun j m a => by
    simp [BMW.shiftExp]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hil) with hi | hi
  · have ha : (i : ℕ) + 1 < S.dim n := by omega
    set a : Fin (S.dim n) := ⟨i + 1, ha⟩ with hadef
    set b : Fin (S.dim n) := ⟨i, by omega⟩ with hbdef
    obtain ⟨g₁, g₂⟩ := gauge_chain (t := t) hS (show (a : ℕ) = b + 1 from rfl) hi
    have gb : S.gauge n t b.rev = 1 :=
      gauge_of_le hS (by simp only [hbdef, Fin.val_rev]; omega)
    have ga : S.gauge n t a.rev = 1 :=
      gauge_of_le hS (by simp only [hadef, Fin.val_rev]; omega)
    obtain ⟨m, hm⟩ : ∃ m, m + 4 + 2 * (i : ℕ) = S.dim n :=
      ⟨S.dim n - 4 - 2 * i, by omega⟩
    have hε : S.formParity = 1 ∨ 2 ∣ m :=
      (formParity_eq_one_or_two_dvd hS n).imp id fun h => by omega
    have hwt := rootWeightPairing_of_lt hS hi hm
    refine ⟨?_, ?_⟩
    · convert (BMW.symmetry_halfTurn_shift (r := 0) (s := 1) (r' := m + 2) (s' := m + 3)
        (w := -q) (f := BMW.stepExp m) (g := fun _ => 0) hq hz
        (hε.imp id fun h => by omega) (by omega) (by omega) (by omega) (by omega)
        (BMW.step_raise_base hq hz hε) i hm hd).smul (-1 : k) using 1
      · funext x y
        rw [vectorE_of_lt hS hi (show (a : ℕ) = i + 1 from rfl) (show (b : ℕ) = i from rfl),
          rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
          BMW.pairEntry_rev (u := a) (v := b) _ (by simp [hbdef]) (by simp [hadef, add_comm])
            (by simp [hadef]; omega) (by simp [hbdef]; omega)]
        refine BMW.gauged_twoEntry ?_ ?_ x y
        · rw [g₁]; ring
        · rw [gb, ga]; simp
      · exact (funext (zero _ _)).symm
      · exact (funext (pos hwt)).symm
    · convert (BMW.symmetry_halfTurn_shift (r := 1) (s := 0) (r' := m + 3) (s' := m + 2)
        (w := -q⁻¹) (f := fun _ => 0) (g := fun x => -BMW.stepExp m x) hq hz
        (hε.imp id fun h => by omega) (by omega) (by omega) (by omega) (by omega)
        (BMW.step_lower_base hq hz hε) i hm hd).smul (-1 : k) using 1
      · funext x y
        rw [vectorF_of_lt hS hi (show (a : ℕ) = i + 1 from rfl) (show (b : ℕ) = i from rfl),
          rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
          BMW.pairEntry_rev (u := b) (v := a) _ (by simp [hadef, add_comm]) (by simp [hbdef])
            (by simp [hbdef]; omega) (by simp [hadef]; omega)]
        refine BMW.gauged_twoEntry ?_ ?_ x y
        · rw [g₂]; ring
        · rw [gb, ga]; simp
      · exact (funext (neg hwt)).symm
      · exact (funext (zero _ _)).symm
  · rcases eq_B_or_C_or_D hS with rfl | rfl | rfl
    · have hN' : B.dim n = 2 * n + 1 := rfl
      have hi' : (i : ℕ) + 1 = n := hi
      set a : Fin (B.dim n) := ⟨n, by omega⟩ with hadef
      set b : Fin (B.dim n) := ⟨i, by omega⟩ with hbdef
      have ga : B.gauge n t a = 1 := gauge_of_le hS le_rfl
      have gb : B.gauge n t b = (t : k) := by
        rw [gauge_of_lt hS (show (b : ℕ) < n by simp [hbdef]; omega)]
        rw [show B.rhoExponent n b = 1 by simp only [rhoExponent, hbdef]; split_ifs; omega,
          zpow_one]
      have gb' : B.gauge n t b.rev = 1 :=
        gauge_of_le hS (by simp only [hbdef, Fin.val_rev]; omega)
      have ga' : B.gauge n t a.rev = 1 :=
        gauge_of_le hS (by simp only [hadef, Fin.val_rev]; omega)
      have hm : 3 + 2 * (i : ℕ) = B.dim n := by omega
      have hwt := rootWeightPairing_B (n := n) (i := i) hi'
      refine ⟨?_, ?_⟩
      · convert (BMW.symmetry_halfTurn_shift (r := 0) (s := 1) (r' := 1) (s' := 2)
          (w := -1) (f := BMW.shortExp) (g := fun _ => 0) hq hz
          (Or.inl rfl) (by omega) (by omega) (by omega) (by omega)
          (BMW.short_raise_base hq hz) i hm hd).smul (-(t : k)) using 1
        · funext x y
          rw [vectorE_B hi' (show (a : ℕ) = n from rfl) (show (b : ℕ) = i from rfl),
            rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
            BMW.pairEntry_rev (u := a) (v := b) _ (by simp [hbdef]) (by simp [hadef]; omega)
              (by simp [hadef]; omega) (by simp [hbdef]; omega)]
          refine BMW.gauged_twoEntry ?_ ?_ x y
          · rw [ga, gb]; simp
          · rw [gb', ga']; simp
        · exact (funext (zero _ _)).symm
        · exact (funext (pos hwt)).symm
      · convert (BMW.symmetry_halfTurn_shift (r := 1) (s := 0) (r' := 2) (s' := 1)
          (w := -1) (f := fun _ => 0) (g := fun x => -BMW.shortExp x) hq hz
          (Or.inl rfl) (by omega) (by omega) (by omega) (by omega)
          (BMW.short_lower_base hq hz) i hm hd).smul
            (((t : k) + ↑t⁻¹) * -(↑t⁻¹ : k)) using 1
        · funext x y
          rw [vectorF_B hi' (show (a : ℕ) = n from rfl) (show (b : ℕ) = i from rfl),
            rescale_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm _
              ((t : k) + _), rootPair, Matrix.of_apply,
            BMW.pairEntry_rev (u := b) (v := a) _ (by simp [hadef]; omega) (by simp [hbdef])
              (by simp [hbdef]; omega) (by simp [hadef]; omega), mul_assoc ((t : k) + _)]
          congr 1
          refine BMW.gauged_twoEntry ?_ ?_ x y
          · rw [ga, gb]; simp
          · rw [gb', ga']; simp
        · exact (funext (neg hwt)).symm
        · exact (funext (zero _ _)).symm
    · have hN' : C.dim n = 2 * n := rfl
      have hi' : (i : ℕ) + 1 = n := hi
      set a : Fin (C.dim n) := ⟨n, by omega⟩ with hadef
      set b : Fin (C.dim n) := ⟨i, by omega⟩ with hbdef
      have hba : b.rev = a := by simp only [hadef, hbdef, Fin.ext_iff, Fin.val_rev]; omega
      have hab : a.rev = b := by rw [← hba, Fin.rev_rev]
      have ga : C.gauge n t a = 1 := gauge_of_le hS le_rfl
      have gb : C.gauge n t b = (t : k) := by
        rw [gauge_of_lt hS (show (b : ℕ) < n by simp [hbdef]; omega)]
        rw [show C.rhoExponent n b = 1 by simp only [rhoExponent, hbdef]; split_ifs; omega,
          zpow_one]
      have hm : 2 + 2 * (i : ℕ) = C.dim n := by omega
      have hwt := rootWeightPairing_C (n := n) (i := i) hi'
      refine ⟨?_, ?_⟩
      · convert (BMW.symmetry_halfTurn_shift (r := 0) (s := 1) (r' := 0) (s' := 1)
          (w := 0) (f := BMW.longExp) (g := fun _ => 0) hq hz
          (Or.inr (dvd_refl 2)) (by omega) (by omega) (by omega) (by omega)
          (BMW.long_raise_base hq hz) i hm hd).smul (t : k) using 1
        · funext x y
          rw [vectorE_C hi' (show (a : ℕ) = n from rfl) (show (b : ℕ) = i from rfl),
            rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
            BMW.pairEntry_rev (u := a) (v := b) _ (by simp [hbdef]) (by simp [hadef]; omega)
              (by simp [hadef]; omega) (by simp [hbdef]; omega), hba, hab]
          simp only [BMW.twoEntry, ← ite_and]
          split_ifs with h <;> simp_all
        · exact (funext (zero _ _)).symm
        · exact (funext (pos hwt)).symm
      · convert (BMW.symmetry_halfTurn_shift (r := 1) (s := 0) (r' := 1) (s' := 0)
          (w := 0) (f := fun _ => 0) (g := fun x => -BMW.longExp x) hq hz
          (Or.inr (dvd_refl 2)) (by omega) (by omega) (by omega) (by omega)
          (BMW.long_lower_base hq hz) i hm hd).smul ((t : k)⁻¹) using 1
        · funext x y
          rw [vectorF_C hi' (show (a : ℕ) = n from rfl) (show (b : ℕ) = i from rfl),
            rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
            BMW.pairEntry_rev (u := b) (v := a) _ (by simp [hadef]; omega) (by simp [hbdef])
              (by simp [hbdef]; omega) (by simp [hadef]; omega), hba, hab]
          simp only [BMW.twoEntry, ← ite_and]
          split_ifs with h <;> simp_all
        · exact (funext (neg hwt)).symm
        · exact (funext (zero _ _)).symm
    · have hN' : D.dim n = 2 * n := rfl
      have hi' : (i : ℕ) + 1 = n := hi
      have h2n : 2 ≤ n := hn
      set a : Fin (D.dim n) := ⟨n, by omega⟩ with hadef
      set b : Fin (D.dim n) := ⟨i - 1, by omega⟩ with hbdef
      have ga : D.gauge n t a = 1 := gauge_of_le hS le_rfl
      have gb : D.gauge n t b = ((t ^ D.scale : kˣ) : k) := by
        rw [gauge_of_lt hS (show (b : ℕ) < n by simp [hbdef]; omega)]
        rw [show D.rhoExponent n b = 1 by simp only [rhoExponent, hbdef]; split_ifs <;> omega]
        simp [scale]
      have gb' : D.gauge n t b.rev = 1 :=
        gauge_of_le hS (by simp only [hbdef, Fin.val_rev]; omega)
      have ga' : D.gauge n t a.rev = 1 := by
        rw [gauge_of_lt hS (by simp only [hadef, Fin.val_rev]; omega)]
        rw [show D.rhoExponent n a.rev = 0 by
          simp only [rhoExponent, hadef, Fin.val_rev]; split_ifs <;> omega]
        simp
      have hm : 4 + 2 * ((i : ℕ) - 1) = D.dim n := by omega
      have hwt := rootWeightPairing_D (n := n) (i := i) h2n hi'
      have hb : (b : ℕ) + 1 = i := by simp [hbdef]; omega
      refine ⟨?_, ?_⟩
      · convert (BMW.symmetry_halfTurn_shift (r := 0) (s := 2) (r' := 1) (s' := 3)
          (w := -q) (f := BMW.forkExp) (g := fun _ => 0) hq hz
          (Or.inl rfl) (by omega) (by omega) (by omega) (by omega)
          (BMW.fork_raise_base hq hz) ((i : ℕ) - 1) hm hd).smul (-1 : k) using 1
        · funext x y
          rw [vectorE_D h2n hi' (show (a : ℕ) = n from rfl) hb,
            rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
            BMW.pairEntry_rev (u := a) (v := b) _ (by simp [hbdef]) (by simp [hadef]; omega)
              (by simp [hadef]; omega) (by simp [hbdef]; omega)]
          refine BMW.gauged_twoEntry ?_ ?_ x y
          · rw [ga, gb, hqdef]; simp
          · rw [gb', ga']; simp
        · exact (funext (zero _ _)).symm
        · exact (funext (pos hwt)).symm
      · convert (BMW.symmetry_halfTurn_shift (r := 2) (s := 0) (r' := 3) (s' := 1)
          (w := -q⁻¹) (f := fun _ => 0) (g := fun x => -BMW.forkExp x) hq hz
          (Or.inl rfl) (by omega) (by omega) (by omega) (by omega)
          (BMW.fork_lower_base hq hz) ((i : ℕ) - 1) hm hd).smul (-1 : k) using 1
        · funext x y
          rw [vectorF_D h2n hi' (show (a : ℕ) = n from rfl) hb,
            rescale_apply, smul_eq_mul, rootPair, Matrix.of_apply,
            BMW.pairEntry_rev (u := b) (v := a) _ (by simp [hadef]; omega) (by simp [hbdef])
              (by simp [hbdef]; omega) (by simp [hadef]; omega)]
          refine BMW.gauged_twoEntry ?_ ?_ x y
          · rw [ga, gb, hqdef]; simp
          · rw [gb', ga']; simp
        · exact (funext (neg hwt)).symm
        · exact (funext (zero _ _)).symm

namespace IsVectorRepresentation

variable {π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
  Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
  (hπ : S.IsVectorRepresentation n t π)
include hπ

/-- The action of the whole torus. -/
theorem map_K (μ : Fin (S.rank n) →₀ ℤ) :
    π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)) μ) =
      diagonal fun a => ((t ^ ∑ i, μ i * S.rootWeightPairing n i a : kˣ) : k) := by
  let T : (Fin (S.rank n) →₀ ℤ) → Matrix (Fin (S.dim n)) (Fin (S.dim n)) k := fun μ =>
    diagonal fun a => ((t ^ ∑ i, μ i * S.rootWeightPairing n i a : kˣ) : k)
  have hT : ∀ μ ν, T (μ + ν) = T μ * T ν := fun μ ν => by
    simp only [T, diagonal_mul_diagonal, ← Units.val_mul, ← zpow_add, Finsupp.add_apply, add_mul,
      Finset.sum_add_distrib]
  have hT0 : T 0 = 1 := by simp [T]
  have hroot : ∀ i, π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
      (Finsupp.single i 1)) = T (Finsupp.single i 1) := fun i => by
    refine ((hπ i).1).trans ?_
    simp [T, Finsupp.single_apply, ite_mul]
  have hneg : ∀ i, π (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
      (-Finsupp.single i 1)) = T (-Finsupp.single i 1) := fun i => by
    refine (hπ.map_K_neg i).trans ?_
    simp [T, Finsupp.single_apply, ite_mul]
  show _ = T μ
  induction μ using Finsupp.induction_linear with
  | zero => rw [Uq.K_zero, _root_.map_one, hT0]
  | add μ ν hμ hν => rw [← Uq.K_mul_K, map_mul, hμ, hν, hT]
  | single i m =>
    induction m using Int.induction_on with
    | zero => rw [Finsupp.single_zero, Uq.K_zero, _root_.map_one, hT0]
    | succ m hm => rw [Finsupp.single_add, ← Uq.K_mul_K, map_mul, hm, hroot, hT]
    | pred m hm =>
      rw [sub_eq_add_neg, Finsupp.single_add, ← Uq.K_mul_K, map_mul, hm,
        Finsupp.single_neg i (1 : ℤ), hneg, hT]

include hS hn hd

/-- The gauged coefficients satisfy the relations of the braiding, the cup and the cap. -/
theorem intertwines_gauge {a b : ℕ}
    {m : Matrix (Fin b → Fin (S.dim n)) (Fin a → Fin (S.dim n)) k} (hm : d.MetricRel a b m) :
    Intertwines (rescale (S.gauge n t) (coordFun π)) m := by
  rw [← coordFun_rescaleRep (gauge_ne_zero S n t)]
  refine intertwines_coordFun_of_symmetry d
    (e := Sum.elim (Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)))
      (Uq.F k t (RootDatum.rootLattice (S.cartanDatum n))))
    (g := Sum.elim (fun i => Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
      ((RootDatum.rootLattice (S.cartanDatum n)).root i)) fun _ => 1)
    (h := Sum.elim (fun _ => 1) fun i => Uq.K k t (RootDatum.rootLattice (S.cartanDatum n))
      (-(RootDatum.rootLattice (S.cartanDatum n)).root i))
    (G := Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)))
    (E := Sum.elim
      (fun i x y => rescale (S.gauge n t) (S.vectorE n t i) x y)
      fun i x y => rescale (S.gauge n t) (S.vectorF n t i) x y)
    (Q := Sum.elim (fun i a => ((t ^ S.rootWeightPairing n i a : kˣ) : k)) fun _ _ => 1)
    (M := Sum.elim (fun _ _ => 1) fun i a => ((t ^ (-S.rootWeightPairing n i a) : kˣ) : k))
    (P := fun μ a => ((t ^ ∑ i, μ i * S.rootWeightPairing n i a : kˣ) : k))
    ?_ ?_ ?_ (fun μ => by simp [Uq.comul_apply]) (fun μ => by simp [Uq.counit_apply]) ?_ ?_ ?_
    (fun μ => by rw [rescaleRep_apply, map_K hπ, rescale_gauge_diagonal]) ?_
    (fun μ => hd.isDiagSymmetry fun a => ?_) m hm
  · rw [Set.Sum.elim_range]
    exact Uq.adjoin_generators
  · rintro (i | i) <;> simp [Uq.comul_apply]
  · rintro (i | i) <;> simp [Uq.counit_apply]
  · rintro (i | i)
    · exact congrArg (rescale (S.gauge n t)) (hπ i).2.1
    · exact congrArg (rescale (S.gauge n t)) (hπ i).2.2
  · rintro (i | i)
    · rw [rescaleRep_apply, Sum.elim_inl, (hπ i).1, rescale_gauge_diagonal, Sum.elim_inl]
    · simp
  · rintro (i | i)
    · simp
    · rw [rescaleRep_apply, Sum.elim_inr, hπ.map_K_neg, rescale_gauge_diagonal, Sum.elim_inr]
  · rintro (i | i)
    · exact (isSymmetry_gauged hS hn hd i).1
    · exact (isSymmetry_gauged hS hn hd i).2
  · rw [← Units.val_mul, ← zpow_add, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero fun i _ => ?_, zpow_zero, Units.val_one]
    simp only [← dot_rootTorus hS, dot, weight_rev, ← mul_add, ← Finset.sum_add_distrib,
      add_neg_cancel, Finset.sum_const_zero, mul_zero]

/-- The gauged coefficients multiply a form that kills the relations by `1`. -/
theorem formScalar_eq_one (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
    {f : List (Fin (S.dim n)) → k} (hf : d.KillsRelations (S.dim n) f)
    {J : Fin (S.dim n) → Fin (S.dim n)} (hJ : f (List.ofFn J) ≠ 0) :
    ∀ K : Fin (S.dim n) → Fin (S.dim n), ∑ I, f (List.ofFn I) •
        wordMatrix (rescale (S.gauge n t) (coordFun π)) (S.dim n) I K =
      f (List.ofFn K) • (1 : WithConv (Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[k] k))
    := by
  have hb : d.IsExteriorBounded (S.dim n) :=
    hd.isExteriorBounded (formParity_eq_one_or_two_dvd hS n) (q_sq (S := S) ht).2
  have hX := intertwines_gauge hS hn hd hπ .braid
  rw [← coordFun_rescaleRep (gauge_ne_zero S n t)] at hX ⊢
  set ρ := rescaleRep (gauge_ne_zero S n t) π with hρ
  obtain ⟨D', hD'⟩ := d.exists_formScalar hb hf hX
  have key : ∀ x K, ∑ I, f (List.ofFn I) * wordRep ρ (S.dim n) x I K =
      f (List.ofFn K) * D'.ofConv x := fun x K => by
    have := congrArg (fun φ : WithConv (Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₗ[k] k) =>
      φ.ofConv x) (hD' K)
    simpa [wordRep_apply] using this
  have hmul : ∀ x y, ∑ I, f (List.ofFn I) * wordRep ρ (S.dim n) (x * y) I J =
      f (List.ofFn J) * (D'.ofConv x * D'.ofConv y) := fun x y => by
    simp only [map_mul, Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, key]
    simp only [mul_right_comm _ (D'.ofConv x), ← Finset.sum_mul, key]
  have hK : ∀ μ, ρ (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)) μ) =
      diagonal fun a => ((t ^ ∑ i, μ i * S.rootWeightPairing n i a : kˣ) : k) := fun μ => by
    rw [hρ, rescaleRep_apply, map_K hπ, rescale_gauge_diagonal]
  have ht' : ∀ z : ℤ, t ^ z = 1 → z = 0 := fun z hz => by
    by_contra hne
    refine ht z.natAbs (Int.natAbs_pos.2 hne) ?_
    have h : t ^ z.natAbs = 1 := by
      rcases Int.natAbs_eq z with e | e
      · rw [← zpow_natCast t z.natAbs, ← e, hz]
      · rw [← zpow_natCast t z.natAbs, show (z.natAbs : ℤ) = -z by omega, zpow_neg, hz, inv_one]
    rw [pow_right_comm, h, one_pow]
  have hpz : ∀ e : Fin (S.dim n) → ℤ, ∏ p, t ^ e p = t ^ ∑ p, e p := fun e =>
    Finset.cons_induction (by simp) (fun a s ha ih => by simp [ha, ih, zpow_add]) Finset.univ
  have hz : ∀ i, ∑ p, S.rootWeightPairing n i (J p) = 0 := by
    intro i
    have e := congrArg (fun x => ∑ I, f (List.ofFn I) * wordRep ρ (S.dim n) x I J)
      (Uq.E_mul_F_sub (k := k) (q := t)
        (R := RootDatum.rootLattice (S.cartanDatum n)) i)
    simp only [map_sub, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, map_smul,
      Matrix.smul_apply, smul_eq_mul, mul_left_comm (f _), ← Finset.mul_sum, hmul] at e
    have hd' : (((t ^ (S.cartanDatum n).d i : kˣ) : k) -
        ((t ^ (S.cartanDatum n).d i)⁻¹ : kˣ)) ≠ 0 := by
      rw [sub_ne_zero, Ne, Units.val_inj, eq_inv_iff_mul_eq_one, ← pow_add]
      intro h
      have := ht' ((S.cartanDatum n).d i + (S.cartanDatum n).d i : ℕ) (by rw [zpow_natCast, h])
      have := (S.cartanDatum n).d_pos i
      omega
    have hval : ∀ μ : Fin (S.rank n) →₀ ℤ, ∑ I, f (List.ofFn I) *
        wordRep ρ (S.dim n) (Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)) μ) I J =
        f (List.ofFn J) *
          ((t ^ ∑ p, ∑ l, μ l * S.rootWeightPairing n l (J p) : kˣ) : k) := fun μ => by
      rw [wordRep_of_groupLike (by simp [Uq.comul_apply]) (by simp [Uq.counit_apply]) (hK μ),
        Finset.sum_eq_single J (fun I _ hI => by rw [diagonal_apply_ne _ hI, mul_zero]) (by simp),
        diagonal_apply_eq]
      simp only [← Units.coe_prod, hpz]
    rw [hval, hval, ← mul_sub, ← mul_sub,
      show ∀ a b c : k, a * (b * c) - c * (b * a) = 0 from fun a b c => by ring, eq_comm,
      mul_eq_zero, or_iff_right (inv_ne_zero hd'), mul_eq_zero, or_iff_right hJ, sub_eq_zero] at e
    have h := Units.val_inj.1 e
    rw [show (RootDatum.rootLattice (S.cartanDatum n)).root i = Finsupp.single i 1 from rfl] at h
    simp [Finsupp.single_apply, ite_mul] at h
    have := ht' _ ((zpow_add t _ _).trans (eq_inv_iff_mul_eq_one.1 h))
    omega
  refine formScalar_coordFun_eq_one d hb hf hX
    (e := Sum.elim (Uq.E k t (RootDatum.rootLattice (S.cartanDatum n)))
      (Uq.F k t (RootDatum.rootLattice (S.cartanDatum n))))
    (G := Uq.K k t (RootDatum.rootLattice (S.cartanDatum n)))
    ?_ (fun μ => by simp [Uq.comul_apply]) (fun μ => by simp [Uq.counit_apply]) hK ?_ ?_ hJ ?_
  · rw [Set.Sum.elim_range]
    exact Uq.adjoin_generators
  · rintro (i | i) <;> simp [Uq.counit_apply]
  · have hne : ∀ e : ℤ, e ≠ 0 → ((t ^ e : kˣ) : k) ≠ 1 := fun e he h =>
      he (ht' e (Units.ext (by simpa using h)))
    have hp : ∀ i, (RootDatum.rootLattice (S.cartanDatum n)).pairing i
        ((RootDatum.rootLattice (S.cartanDatum n)).root i) ≠ 0 := fun i => by
      rw [LatticeDatum.pairing_root, (S.cartanDatum n).cartan_diag]
      have := (S.cartanDatum n).d_pos i
      omega
    rintro (i | i)
    · exact ⟨_, _, hne _ (hp i), Uq.K_mul_E _ i⟩
    · exact ⟨_, _, hne _ (neg_ne_zero.2 (hp i)), Uq.K_mul_F _ i⟩
  · intro μ
    rw [← Units.coe_prod, hpz, Finset.sum_comm,
      Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hz, mul_zero], zpow_zero,
      Units.val_one]

/-- The gauged coefficients satisfy all the relations of the classical quotient. -/
theorem intertwines_classicalRel (ht : ∀ m : ℕ, 0 < m → (t ^ S.scale) ^ m ≠ 1)
    {f : List (Fin (S.dim n)) → k} (hf : d.KillsRelations (S.dim n) f) {a b : ℕ}
    {m : Matrix (Fin b → Fin (S.dim n)) (Fin a → Fin (S.dim n)) k} (hm : ClassicalRel d f a b m) :
    Intertwines (rescale (S.gauge n t) (coordFun π)) m := by
  cases hm with
  | metric h => exact intertwines_gauge hS hn hd hπ h
  | top _ =>
    rw [BMW.Datum.intertwines_formWord_iff]
    by_cases hJ : ∃ J : Fin (S.dim n) → Fin (S.dim n), f (List.ofFn J) ≠ 0
    · obtain ⟨J, hJ⟩ := hJ
      exact formScalar_eq_one hS hn hd hπ ht hf hJ
    · push Not at hJ
      simp [hJ]

end IsVectorRepresentation

end ClassicalSeries
