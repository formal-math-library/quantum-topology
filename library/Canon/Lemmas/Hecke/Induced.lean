import Canon.Lemmas.Hecke.Words
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# The Hecke algebra as a free module over the previous algebra of the tower

The algebra `H` with `m + 1` generators acts on the module `M0 m` of families of `m + 2` elements
of the algebra `H'` with `m` generators.  This gives a linear map `psi : H → M0 m`, inverse to
`Phi : v ↦ ∑ p, cw (m + 1) p * up m (v p)`: so `H` is a free right `H'`-module on the `m + 2`
words `cw (m + 1) p`, and the tower map `up m` is injective.
-/

namespace HeckeAlgebraB

namespace Induced

variable {R : Type*} [CommRing R] {a b : R}

/-- Raw action of the `j`-th generator on families indexed by `ℕ`. -/
def Lraw (m j : ℕ) : (ℕ → HeckeAlgebraB R a b (m + 1)) →ₗ[R] (ℕ → HeckeAlgebraB R a b (m + 1)) where
  toFun v q :=
    if q < j then gen m (j - 1) * v q
    else if q = j then a • v j + v (j + 1)
    else if q = j + 1 then b • v j
    else gen m j * v q
  map_add' v w := by
    funext q
    simp only [Pi.add_apply]
    split_ifs <;> simp [mul_add, smul_add, add_add_add_comm]
  map_smul' r v := by
    funext q
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_add, smul_comm r]

theorem Lraw_lt {m j q : ℕ} (h : q < j) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m j v q = gen m (j - 1) * v q := by
  simp [Lraw, h]

theorem Lraw_self (m j : ℕ) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m j v j = a • v j + v (j + 1) := by
  simp [Lraw]

theorem Lraw_succ (m j : ℕ) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m j v (j + 1) = b • v j := by
  simp [Lraw]

theorem Lraw_gt {m j q : ℕ} (h : j + 1 < q) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m j v q = gen m j * v q := by
  have h1 : ¬ q < j := by omega
  have h2 : ¬ q = j := by omega
  have h3 : ¬ q = j + 1 := by omega
  simp [Lraw, h1, h2, h3]

/-- Families supported on the first `m + 2` indices. -/
def M0 (m : ℕ) : Submodule R (ℕ → HeckeAlgebraB R a b (m + 1)) where
  carrier := {v | ∀ q, m + 2 ≤ q → v q = 0}
  add_mem' := by
    intro v w hv hw q hq
    simp [hv q hq, hw q hq]
  zero_mem' := by intro q _; rfl
  smul_mem' := by
    intro r v hv q hq
    simp [hv q hq]

theorem mem_M0 {m : ℕ} {v : ℕ → HeckeAlgebraB R a b (m + 1)} : v ∈ M0 m ↔ ∀ q, m + 2 ≤ q → v q = 0 := Iff.rfl

theorem Lraw_mem {m j : ℕ} (hj : j ≤ m) {v : ℕ → HeckeAlgebraB R a b (m + 1)} (hv : v ∈ M0 m) :
    Lraw m j v ∈ M0 m := by
  intro q hq
  rw [Lraw_gt (by omega), hv q hq, mul_zero]

theorem Lraw_quad {m j : ℕ} (hj : j ≤ m) {v : ℕ → HeckeAlgebraB R a b (m + 1)} (hv : v ∈ M0 m) :
    Lraw m j (Lraw m j v) = a • Lraw m j v + b • v := by
  funext q
  simp only [Pi.add_apply, Pi.smul_apply]
  rcases lt_trichotomy q j with h | rfl | h
  · rw [Lraw_lt h, Lraw_lt h, ← mul_assoc, gen_sq (by omega), add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul]
  · rw [Lraw_self, Lraw_succ]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [Nat.succ_eq_add_one, Lraw_succ, Lraw_succ, Lraw_self, smul_add, smul_smul, smul_smul,
        mul_comm]
    · rw [Lraw_gt h', Lraw_gt h']
      rcases eq_or_lt_of_le hj with rfl | hjm
      · rw [hv q (by omega)]; simp
      · rw [← mul_assoc, gen_sq hjm, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

theorem Lraw_comm {m i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ m) {v : ℕ → HeckeAlgebraB R a b (m + 1)}
    (hv : v ∈ M0 m) : Lraw m i (Lraw m j v) = Lraw m j (Lraw m i v) := by
  funext q
  rcases lt_trichotomy q i with h | rfl | h
  · rw [Lraw_lt h, Lraw_lt (by omega), Lraw_lt (by omega), Lraw_lt h, ← mul_assoc, ← mul_assoc,
      gen_comm (by omega) (by omega)]
  · rw [Lraw_self, Lraw_lt (by omega), Lraw_lt (by omega), Lraw_lt (by omega), Lraw_self,
      mul_add, mul_smul_comm]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [Nat.succ_eq_add_one, Lraw_succ, Lraw_lt (by omega), Lraw_lt (by omega), Lraw_succ,
        mul_smul_comm]
    · rcases lt_trichotomy q j with h2 | rfl | h2
      · rw [Lraw_gt h', Lraw_lt h2, Lraw_lt h2, Lraw_gt h', ← mul_assoc, ← mul_assoc,
          gen_comm (by omega) (by omega)]
      · rw [Lraw_gt h', Lraw_self, Lraw_self, Lraw_gt h', Lraw_gt (by omega), mul_add,
          mul_smul_comm]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with rfl | h2'
        · rw [Nat.succ_eq_add_one, Lraw_gt (by omega), Lraw_succ, Lraw_succ, Lraw_gt (by omega),
            mul_smul_comm]
        · rw [Lraw_gt (by omega), Lraw_gt h2', Lraw_gt h2', Lraw_gt (by omega)]
          rcases eq_or_lt_of_le hj with rfl | hjm
          · rw [hv q (by omega)]; simp
          · rw [← mul_assoc, ← mul_assoc, gen_comm hij hjm]

theorem Lraw_succ_lt (m i : ℕ) (w : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m (i + 1) w i = gen m i * w i := by
  rw [Lraw_lt (by omega), Nat.add_sub_cancel]

theorem Lraw_succ_succ (m i : ℕ) (w : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m (i + 1) w (i + 2) = b • w (i + 1) := Lraw_succ m (i + 1) w

theorem Lraw_add_two (m i : ℕ) (w : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Lraw m i w (i + 2) = gen m i * w (i + 2) := Lraw_gt (by omega) w

theorem Lraw_braid {m i : ℕ} (hi : i + 1 ≤ m) {v : ℕ → HeckeAlgebraB R a b (m + 1)} (hv : v ∈ M0 m) :
    Lraw m i (Lraw m (i + 1) (Lraw m i v)) = Lraw m (i + 1) (Lraw m i (Lraw m (i + 1) v)) := by
  have hs := gen_sq (R := R) (a := a) (b := b) (m := m) (i := i) (by omega)
  funext q
  rcases lt_trichotomy q i with h | rfl | h
  · rw [Lraw_lt h, Lraw_lt (by omega), Lraw_lt h, Lraw_lt (by omega), Lraw_lt h,
      Lraw_lt (by omega)]
    have hb := gen_braid (R := R) (a := a) (b := b) (m := m) (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hb
    rw [Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, hb]
  · simp only [Lraw_self, Lraw_succ, Lraw_succ_lt, Lraw_add_two]
    simp only [mul_add, mul_smul_comm, smul_add, smul_smul, ← mul_assoc, hs, add_mul,
      smul_mul_assoc, one_mul]
    rw [show q + 1 + 1 = q + 2 from rfl]
    abel
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · simp only [Nat.succ_eq_add_one, Lraw_self, Lraw_succ, Lraw_succ_lt, Lraw_add_two]
      simp only [mul_add, mul_smul_comm, smul_add, smul_smul, mul_comm b]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h') with rfl | h''
      · simp only [Nat.succ_eq_add_one, Lraw_succ, Lraw_succ_lt, Lraw_add_two]
        simp only [mul_smul_comm, smul_smul, mul_comm b]
      · rw [Lraw_gt h', Lraw_gt (by omega), Lraw_gt h', Lraw_gt (by omega), Lraw_gt h',
          Lraw_gt (by omega)]
        rcases eq_or_lt_of_le hi with rfl | him
        · rw [hv q (by omega)]; simp
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, gen_braid him]

/-- The action of the `j`-th generator on families supported on the first `m + 2` indices. -/
def Lop (m : ℕ) (j : Fin (m + 1)) : Module.End R (M0 (R := R) (a := a) (b := b) m) :=
  (Lraw m j).restrict (fun _ hv => Lraw_mem (Nat.le_of_lt_succ j.2) hv)

theorem Lop_coe (m : ℕ) (j : Fin (m + 1)) (v : M0 (R := R) (a := a) (b := b) m) :
    ((Lop m j v : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) = Lraw m j v := rfl

/-- The representation of the algebra with `m + 1` generators on families of `m + 2` elements
of the algebra with `m` generators. -/
def rho (m : ℕ) : HeckeAlgebraB R a b (m + 1 + 1) →ₐ[R]
    Module.End R (M0 (R := R) (a := a) (b := b) m) :=
  lift a b (n := m + 1 + 1) (fun j => Lop m j)
    (fun j => by
      ext v : 2
      have hj : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.2
      have := Lraw_quad hj v.2
      simp only [Module.End.mul_apply, Lop_coe, LinearMap.add_apply, LinearMap.smul_apply,
        Module.algebraMap_end_apply, Submodule.coe_add, Submodule.coe_smul]
      exact this)
    (fun i j h => by
      ext v : 2
      have hj : (j : ℕ) = i + 1 := h
      have hj' : (j : ℕ) ≤ m := Nat.le_of_lt_succ j.2
      have := Lraw_braid (i := i) (by omega) v.2
      simp only [Module.End.mul_apply, Lop_coe, hj]
      exact this)
    (fun i j h => by
      ext v : 2
      exact Lraw_comm h (Nat.le_of_lt_succ j.2) v.2)

/-- The representation sends the `j`-th generator to the slot operator `Lraw m j`. -/
theorem rho_gen {m j : ℕ} (hj : j ≤ m) (v : M0 (R := R) (a := a) (b := b) m) :
    ((rho m (gen (m + 1) j) v : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) = Lraw m j v := by
  rw [gen_of_lt (by omega)]
  simp only [rho, lift_T]
  rfl

/-- A finite sum is unchanged when two of its terms are redistributed. -/
theorem sum_eq_of_pair {A : Type*} [AddCommMonoid A] {s : Finset ℕ} {F G : ℕ → A} {j : ℕ}
    (hj : j ∈ s) (hj1 : j + 1 ∈ s) (h : ∀ q ∈ s, q ≠ j → q ≠ j + 1 → F q = G q)
    (h2 : F j + F (j + 1) = G j + G (j + 1)) : ∑ q ∈ s, F q = ∑ q ∈ s, G q := by
  rw [← Finset.add_sum_erase s F hj, ← Finset.add_sum_erase s G hj]
  have hj1' : j + 1 ∈ s.erase j := Finset.mem_erase.2 ⟨by omega, hj1⟩
  rw [← Finset.add_sum_erase _ F hj1', ← Finset.add_sum_erase _ G hj1', ← add_assoc, ← add_assoc,
    h2]
  congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  simp only [Finset.mem_erase] at hq
  exact h q hq.2.2 hq.2.1 hq.1

/-- The map `v ↦ ∑ p < m + 2, cw (m + 1) p * up m (v p)` from families to the algebra with
`m + 1` generators. -/
def Phi (m : ℕ) : (ℕ → HeckeAlgebraB R a b (m + 1)) →ₗ[R] HeckeAlgebraB R a b (m + 1 + 1) where
  toFun v := ∑ p ∈ Finset.range (m + 2), cw (m + 1) p * up m (v p)
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by simp [Finset.smul_sum]

/-- `Phi` applied to a family, unfolded. -/
theorem Phi_apply (m : ℕ) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Phi m v = ∑ p ∈ Finset.range (m + 2), cw (m + 1) p * up m (v p) := rfl

/-- `Phi` intertwines the slot operator `Lraw m j` with left multiplication by the `j`-th
generator. -/
theorem Phi_Lraw {m j : ℕ} (hj : j ≤ m) (v : ℕ → HeckeAlgebraB R a b (m + 1)) :
    Phi m (Lraw m j v) = gen (m + 1) j * Phi m v := by
  rw [Phi_apply, Phi_apply]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  refine sum_eq_of_pair (j := j) (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega))
    (fun q hq h1 h2 => ?_) ?_
  · have hq' : q < m + 2 := Finset.mem_range.1 hq
    rcases Nat.lt_or_ge q j with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [Lraw_lt h, Nat.add_sub_cancel, map_mul, up_gen (by omega), ← mul_assoc, ← mul_assoc,
        gen_succ_mul_cw (by omega) (by omega)]
    · rw [Lraw_gt (by omega), map_mul, up_gen (by omega), ← mul_assoc, ← mul_assoc,
        gen_mul_cw_of_lt (by omega)]
  · rw [Lraw_self, Lraw_succ, ← mul_assoc, ← mul_assoc, gen_mul_cw_self (by omega),
      gen_mul_cw_succ (by omega), map_add, map_smul, map_smul, mul_add, add_mul, mul_smul_comm,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    abel

/-- `Phi` intertwines the representation `rho` with left multiplication. -/
theorem Phi_rho (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1))
    (v : M0 (R := R) (a := a) (b := b) m) :
    Phi m ((rho m u v : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) = u * Phi m v := by
  induction u using induction_gen generalizing v with
  | h1 => simp
  | hadd x y hx hy => simp [hx, hy, add_mul]
  | hsmul r x hx => simp [hx]
  | hmul i hi x hx =>
    rw [map_mul, Module.End.mul_apply, rho_gen (by omega), Phi_Lraw (by omega), hx, mul_assoc]

/-- The family with `1` in the last slot. -/
def e0 (m : ℕ) : M0 (R := R) (a := a) (b := b) m :=
  ⟨Pi.single (m + 1) 1, fun q hq => by
    have : q ≠ m + 1 := by omega
    simp [this]⟩

/-- The coordinate map of the algebra with `m + 1` generators: `u ↦ u • e0`. -/
def psi (m : ℕ) : HeckeAlgebraB R a b (m + 1 + 1) →ₗ[R] M0 (R := R) (a := a) (b := b) m :=
  (LinearMap.applyₗ (e0 m)).comp (rho m).toLinearMap

/-- The coordinate map, unfolded. -/
theorem psi_apply (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1)) : psi m u = rho m u (e0 m) := rfl

/-- `Phi` sends the family with `1` in the last slot to `1`. -/
theorem Phi_e0 (m : ℕ) :
    Phi m ((e0 m : M0 (R := R) (a := a) (b := b) m) : ℕ → HeckeAlgebraB R a b (m + 1)) = 1 := by
  rw [Phi_apply, Finset.sum_eq_single (m + 1)]
  · simp [e0, cw_of_le]
  · intro q _ hq
    simp [e0, hq]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- Every element is recovered from its coordinates: `Phi (psi u) = u`. -/
theorem Phi_psi (m : ℕ) (u : HeckeAlgebraB R a b (m + 1 + 1)) :
    Phi m ((psi m u : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) = u := by
  rw [psi_apply, Phi_rho, Phi_e0, mul_one]

/-- A slot operator below the top moves the last slot by left multiplication. -/
theorem Lraw_single_last {m i : ℕ} (hi : i < m) (x : HeckeAlgebraB R a b (m + 1)) :
    Lraw m i (Pi.single (m + 1) x) = Pi.single (m + 1) (gen m i * x) := by
  funext q
  rcases eq_or_ne q (m + 1) with rfl | hq
  · rw [Lraw_gt (by omega), Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hq]
    rcases lt_trichotomy q i with h | rfl | h
    · rw [Lraw_lt h, Pi.single_eq_of_ne hq, mul_zero]
    · rw [Lraw_self, Pi.single_eq_of_ne hq, Pi.single_eq_of_ne (by omega), smul_zero, add_zero]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
      · rw [Nat.succ_eq_add_one, Lraw_succ, Pi.single_eq_of_ne (by omega), smul_zero]
      · rw [Lraw_gt h', Pi.single_eq_of_ne hq, mul_zero]

/-- The slot operator `Lraw m p` moves an entry from slot `p + 1` to slot `p`. -/
theorem Lraw_single_succ (m p : ℕ) (x : HeckeAlgebraB R a b (m + 1)) :
    Lraw m p (Pi.single (p + 1) x) = Pi.single p x := by
  funext q
  rcases lt_trichotomy q p with h | rfl | h
  · rw [Lraw_lt h, Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega), mul_zero]
  · rw [Lraw_self, Pi.single_eq_of_ne (by omega), Pi.single_eq_same, Pi.single_eq_same, smul_zero,
      zero_add]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h'
    · rw [Nat.succ_eq_add_one, Lraw_succ, Pi.single_eq_of_ne (by omega),
        Pi.single_eq_of_ne (by omega), smul_zero]
    · rw [Lraw_gt h', Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega), mul_zero]

/-- An element of the smaller algebra acts on the last slot by left multiplication. -/
theorem rho_up_e0 (m : ℕ) (h : HeckeAlgebraB R a b (m + 1)) :
    ((rho m (up m h) (e0 m) : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) =
      (Pi.single (m + 1) h : ℕ → HeckeAlgebraB R a b (m + 1)) := by
  induction h using induction_gen with
  | h1 => simp [e0]
  | hadd x y hx hy => simp [hx, hy, Pi.single_add]
  | hsmul r x hx => simp [hx, Pi.single_smul]
  | hmul i hi x hx =>
    rw [map_mul, map_mul, Module.End.mul_apply, up_gen hi, rho_gen (by omega), hx,
      Lraw_single_last hi]

/-- The word `cw (m + 1) p` moves an entry from the last slot to slot `p`. -/
theorem rho_cw_single {m p : ℕ} (hp : p ≤ m + 1) (w : M0 (R := R) (a := a) (b := b) m)
    (x : HeckeAlgebraB R a b (m + 1))
    (hw : (w : ℕ → HeckeAlgebraB R a b (m + 1)) =
      (Pi.single (m + 1) x : ℕ → HeckeAlgebraB R a b (m + 1))) :
    ((rho m (cw (m + 1) p) w : M0 m) : ℕ → HeckeAlgebraB R a b (m + 1)) =
      (Pi.single p x : ℕ → HeckeAlgebraB R a b (m + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = m + 1 - p := ⟨_, rfl⟩
  induction d generalizing p with
  | zero =>
    obtain rfl : p = m + 1 := by omega
    rw [cw_of_le (le_refl _), map_one]
    exact hw
  | succ d ih =>
    rw [cw_of_lt (by omega), map_mul, Module.End.mul_apply, rho_gen (by omega),
      ih (by omega) (by omega), Lraw_single_succ]

/-- A family supported on the first `m + 2` indices is recovered from its image:
`psi (Phi v) = v`. -/
theorem psi_Phi (m : ℕ) (v : M0 (R := R) (a := a) (b := b) m) :
    psi m (Phi m (v : ℕ → HeckeAlgebraB R a b (m + 1))) = v := by
  apply Subtype.ext
  rw [Phi_apply, map_sum, Submodule.coe_sum]
  have h1 : ∀ p ∈ Finset.range (m + 2),
      ((psi m (cw (m + 1) p * up m ((v : ℕ → HeckeAlgebraB R a b (m + 1)) p)) : M0 m) :
        ℕ → HeckeAlgebraB R a b (m + 1)) =
      (Pi.single p ((v : ℕ → HeckeAlgebraB R a b (m + 1)) p) : ℕ → HeckeAlgebraB R a b (m + 1)) := by
    intro p hp
    rw [psi_apply, map_mul, Module.End.mul_apply]
    exact rho_cw_single (by have := Finset.mem_range.1 hp; omega) _ _ (rho_up_e0 m _)
  rw [Finset.sum_congr rfl h1]
  funext q
  rw [Finset.sum_apply]
  by_cases hq : q < m + 2
  · rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp
      exact Pi.single_eq_of_ne (Ne.symm hp) _
    · intro h
      exact absurd (Finset.mem_range.2 hq) h
  · rw [v.2 q (by omega)]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.mem_range.1 hp
    exact Pi.single_eq_of_ne (by omega) _

/-- The Hecke algebra with `m + 1` generators is, as a module over the ground ring, the space of
families of `m + 2` elements of the algebra with `m` generators: the linear equivalence
`v ↦ ∑ p, cw (m + 1) p * up m (v p)`. -/
def equiv (m : ℕ) : M0 (R := R) (a := a) (b := b) m ≃ₗ[R] HeckeAlgebraB R a b (m + 1 + 1) where
  toFun v := Phi m (v : ℕ → HeckeAlgebraB R a b (m + 1))
  map_add' v w := by simp
  map_smul' r v := by simp
  invFun := psi m
  left_inv := psi_Phi m
  right_inv := Phi_psi m

/-- The one-step tower map of Hecke algebras is injective. -/
theorem up_injective (m : ℕ) :
    Function.Injective (up m : HeckeAlgebraB R a b (m + 1) → HeckeAlgebraB R a b (m + 1 + 1)) := by
  intro x y hxy
  have hx := rho_up_e0 m x
  have hy := rho_up_e0 m y
  rw [hxy, hy] at hx
  have := congrFun hx (m + 1)
  simpa using this.symm

/-- Induction principle along the tower: a property of elements of the algebra with `m + 1`
generators that holds for images `up x` and for products `up x * g * up y` with `g` the top
generator, and is closed under addition, holds everywhere. -/
theorem induction_up {m : ℕ} {P : HeckeAlgebraB R a b (m + 1 + 1) → Prop}
    (hup : ∀ x, P (up m x)) (hmid : ∀ x y, P (up m x * gen (m + 1) m * up m y))
    (hadd : ∀ x y, P x → P y → P (x + y)) (u : HeckeAlgebraB R a b (m + 1 + 1)) : P u := by
  rw [← Phi_psi m u, Phi_apply]
  refine Finset.sum_induction _ P hadd (by simpa using hup 0) (fun p hp => ?_)
  have hp' := Finset.mem_range.1 hp
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hp') with rfl | h
  · rw [cw_of_le (le_refl _), one_mul]
    exact hup _
  · rw [cw_succ_eq (by omega)]
    exact hmid _ _

end Induced

end HeckeAlgebraB
