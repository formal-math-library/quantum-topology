/-
The closure of the last strand by the cup and the cap of a braiding datum.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Generated

/-!
# Closing the last strand

For a braiding datum, `KazhdanWenzl.BraidDatum.close B m n f` closes the last strand of an array
`f` of degrees `m + 1` and `n + 1` by the cup and the cap. It is linear, commutes with
juxtaposition on the left and with composition by arrays on the other strands, and has the values
of the Markov closure on the identity, the crossing and the cup–cap.
-/

namespace KazhdanWenzl

open WordArray

universe u w

namespace BraidDatum

variable {k : Type u} [Field k] {P : TubaWenzl.Param k} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (B : BraidDatum P ι)

/-- The closure of the last strand of an array of degrees `m + 1` and `n + 1`. -/
def close (m n : ℕ) : Arr k ι →ₗ[k] Arr k ι where
  toFun f := comp (m + 2) (padL m B.C) (comp (n + 2) (padR (m + 1) (n + 1) f 1) (padL n B.D))
  map_add' f g := by rw [padR_add, add_comp, comp_add]
  map_smul' c f := by simp [padR_smul, smul_comp, comp_smul]

/-- The closure as a composite with the padded cup and cap. -/
theorem close_apply (m n : ℕ) (f : Arr k ι) :
    B.close m n f =
      comp (m + 2) (padL m B.C) (comp (n + 2) (padR (m + 1) (n + 1) f 1) (padL n B.D)) := rfl

/-- Closing lowers both degrees of an array by one. -/
theorem close_mem {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι (m + 1) (n + 1)) :
    B.close m n f ∈ space k ι m n := by
  have h1 : padR (m + 1) (n + 1) f 1 ∈ space k ι (m + 2) (n + 2) := padR_mem hf 1
  exact comp_mem (m := m) (padL_mem m B.C_mem) (comp_mem h1 (padL_mem n B.D_mem))

/-- Closing keeps the arrays of the system. -/
theorem close_mem_hom {m n : ℕ} {f : Arr k ι} (hf : f ∈ B.system.hom (m + 1) (n + 1)) :
    B.close m n f ∈ B.system.hom m n := by
  have h1 := B.system.kron_mem hf (B.system.one_mem 1)
  have h2 := B.system.kron_mem (B.system.one_mem m) B.C_mem_hom
  have h3 := B.system.kron_mem (B.system.one_mem n) B.D_mem_hom
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  have h := B.system.comp_mem h2 (B.system.comp_mem h1 h3)
  simpa only [close_apply, padL, padR] using h

/-- A strand added on the right closes to the loop. -/
theorem close_padR {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) :
    B.close m n (padR m n f 1) = P.d • f := by
  have h1 : padR (m + 1) (n + 1) (padR m n f 1) 1 = padR m n f 2 := padR_padR m n f 1 1
  have h2 : padL m B.C = kron m m (one k ι m) B.C := rfl
  rw [close_apply, h1, padR_comp_padL hf B.D_mem, h2, comp_kron, B.loop, one_comp hf, kron_smul,
    kron_one_zero hf]

/-- Closing commutes with juxtaposition on the left. -/
theorem close_kron {m n : ℕ} {f : Arr k ι} (hf : f ∈ space k ι m n) (s t : ℕ) (g : Arr k ι) :
    B.close (m + s) (n + t) (kron m n f g) = kron m n f (B.close s t g) := by
  have h1 : padR (m + s + 1) (n + t + 1) (kron m n f g) 1 =
      kron m n f (padR (s + 1) (t + 1) g 1) := by
    simp only [Nat.add_assoc, padR]
    exact kron_assoc m n (s + 1) (t + 1) f g _
  have h2 : ∀ (a b : ℕ) (h : Arr k ι),
      padL (a + b) h = kron a a (one k ι a) (padL b h) := fun a b h => (padL_padL a b h).symm
  rw [close_apply, close_apply, h1, h2 m s, h2 n t, show n + t + 2 = n + (t + 2) by omega,
    comp_kron, comp_one hf, show m + s + 2 = m + (s + 2) by omega, comp_kron, one_comp hf]

/-- Closing commutes with composition on the left by arrays on the other strands. -/
theorem close_comp_left {m n p : ℕ} {a : Arr k ι} (ha : a ∈ space k ι p m) (f : Arr k ι) :
    B.close p n (comp (m + 1) (padR p m a 1) f) = comp m a (B.close m n f) := by
  rw [close_apply, close_apply, ← comp_padR, show padR (p + 1) (m + 1) (padR p m a 1) 1 =
      padR p m a 2 from padR_padR p m a 1 1, comp_assoc, ← comp_assoc (p + 2) (m + 2),
    show padR p m a 2 = padR p m a (2 + 0) from rfl]
  have h1 : comp (p + 2) (padL p B.C) (padR p m a 2) = kron p m a B.C :=
    padL_comp_padR ha B.C_mem
  have h2 : kron p m a B.C = comp m a (padL m B.C) := by
    rw [← padR_comp_padL ha B.C_mem, padR_zero ha, Nat.add_zero]
  rw [h1, h2, comp_assoc]

/-- Closing commutes with composition on the right by arrays on the other strands. -/
theorem close_comp_right {m n p : ℕ} {b : Arr k ι} (hb : b ∈ space k ι n p) (f : Arr k ι) :
    B.close m p (comp (n + 1) f (padR n p b 1)) = comp n (B.close m n f) b := by
  have h1 : comp (p + 2) (padR n p b 2) (padL p B.D) = kron n p b B.D :=
    padR_comp_padL hb B.D_mem
  have h2 : kron n p b B.D = comp n (padL n B.D) b := by
    have h := padL_comp_padR hb B.D_mem
    rwa [padR_zero hb, eq_comm] at h
  rw [close_apply, close_apply, ← comp_padR, show padR (n + 1) (p + 1) (padR n p b 1) 1 =
      padR n p b 2 from padR_padR n p b 1 1, comp_assoc, h1, h2, ← comp_assoc (n + 2) n,
    ← comp_assoc (m + 2) n]

/-- The crossing of the last two strands closes to the curl. -/
theorem close_X (n : ℕ) :
    B.close (n + 1) (n + 1) (padL n B.X) = (P.r : k) • one k ι (n + 1) := by
  have h : B.close 1 1 B.X = (P.r : k) • one k ι 1 := by
    rw [close_apply]
    exact (comp_assoc 3 3 _ _ _).symm.trans B.C_X_D_left
  have h' := B.close_kron (one_mem n) 1 1 B.X
  rw [h, kron_smul, kron_one_one] at h'
  exact h'

/-- The cup–cap of the last two strands closes to the identity. -/
theorem close_cupCap (n : ℕ) :
    B.close (n + 1) (n + 1) (padL n B.cupCap) = one k ι (n + 1) := by
  have h : B.close 1 1 B.cupCap = one k ι 1 := by
    rw [close_apply]
    change comp 3 (padL 1 B.C) (comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.D)) = _
    rw [cupCap_left]
    simp only [comp_assoc]
    rw [B.snake₂, comp_one (padR_mem B.D_mem 1), B.snake₁]
  have h' := B.close_kron (one_mem n) 1 1 B.cupCap
  rw [h, kron_one_one] at h'
  exact h'

end BraidDatum

end KazhdanWenzl
