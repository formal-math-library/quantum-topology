import Canon.Lemmas.JonesApproximation.QueryWord
import Canon.Lemmas.Complexity.CircuitAcceptance.Circuit

/-!
# Writing the input of a circuit with NOT gates

A circuit `c` over a family of gates `G`, on `q` qubits, is run on a basis state `|x, 0, …, 0⟩`.
Here the same probabilities are obtained from a circuit run on the state `|0, …, 0⟩` of a larger
register of `q + e` qubits: the NOT gate (`JonesApproximation.notGate`) is added to the gates, and
the steps `JonesApproximation.reductionSteps G q c x` first apply it at the positions where `x`
has the bit `true` and then run the steps of `c` that fit into `q` qubits.

* `circuitMatrix_inputStepsFrom_apply`: the NOT gates at the positions given by a string of bits
  send a basis state to the basis state with these bits added modulo two.
* `circuitMatrix_filter_fit`: the steps of a circuit that fit into `q` qubits, on a register of
  `q + e` qubits, are the circuit on `q` qubits placed on the first `q` qubits.
* `measureProb_reductionSteps`: measuring the first `q` qubits after the steps
  `reductionSteps G q c x` on `|0, …, 0⟩` gives the probabilities of the circuit `c` on
  `|x, 0, …, 0⟩`.
-/

namespace JonesApproximation

open Quantum Quantum.Register Matrix

/-- The matrix on one qubit that exchanges the two basis states. -/
def notMatrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  mk2 0 1 1 0

/-- The entries of the matrix that exchanges the two basis states: `1` where the two bits
differ, `0` where they agree. -/
theorem notMatrix_apply (x y : Fin 1 → Bool) :
    notMatrix x y = if x 0 = !y 0 then 1 else 0 := by
  unfold notMatrix mk2
  cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy]

/-- The matrix that exchanges the two basis states is unitary. -/
theorem notMatrix_mem_unitaryGroup : notMatrix ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, notMatrix, mk2_conjTranspose,
    mk2_mul]
  simp [mk2_one]

/-- The NOT gate: the gate on one qubit that exchanges the two basis states. -/
def notGate : Quantum.Gate :=
  ⟨1, notMatrix, notMatrix_mem_unitaryGroup⟩

/-- The bit string `z` with the bit at the position `p` changed. -/
def flipBit {n : ℕ} (p : ℕ) (z : Fin n → Bool) : Fin n → Bool :=
  fun i => if (i : ℕ) = p then !z i else z i

/-- The bit string `z` with the bits of the list `x` added modulo two at the positions
`p, p + 1, …`. -/
def writeBits {n : ℕ} (p : ℕ) (x : List Bool) (z : Fin n → Bool) : Fin n → Bool :=
  fun i => if p ≤ (i : ℕ) then xor (z i) (x.getD ((i : ℕ) - p) false) else z i

/-- Adding no bits changes nothing. -/
theorem writeBits_nil {n : ℕ} (p : ℕ) (z : Fin n → Bool) : writeBits p [] z = z := by
  funext i
  simp [writeBits]

/-- Adding the bits of `b :: x` from the position `p` on: the bit at `p` is changed if `b` is
`true`, and the bits of `x` are added from the position `p + 1` on. -/
theorem writeBits_cons {n : ℕ} (p : ℕ) (b : Bool) (x : List Bool) (z : Fin n → Bool) :
    writeBits p (b :: x) z = writeBits (p + 1) x (if b then flipBit p z else z) := by
  funext i
  have hflip : ∀ hne : (i : ℕ) ≠ p, (if b then flipBit p z else z) i = z i := by
    intro hne
    cases b
    · rfl
    · simp [flipBit, hne]
  unfold writeBits
  by_cases h1 : p + 1 ≤ (i : ℕ)
  · have h2 : (i : ℕ) - p = ((i : ℕ) - (p + 1)) + 1 := by omega
    rw [if_pos (by omega), if_pos h1, h2, List.getD_cons_succ, hflip (by omega)]
  · rw [if_neg h1]
    by_cases h3 : (i : ℕ) = p
    · rw [if_pos (by omega), h3, Nat.sub_self, List.getD_cons_zero]
      cases b
      · simp
      · simp [flipBit, h3]
    · rw [if_neg (by omega), hflip h3]

/-- The NOT gate placed on the qubit `p` of a register sends the basis state of `z` to the basis
state of `z` with the bit at `p` changed. -/
theorem place_notMatrix_apply {n p : ℕ} (h : p + 1 ≤ n) (y z : Fin n → Bool) :
    place notMatrix n p h y z = if y = flipBit p z then 1 else 0 := by
  rw [place_apply, notMatrix_apply]
  have hw : ∀ u : Fin n → Bool, window h u 0 = u ⟨p, by omega⟩ := fun u => rfl
  rw [hw, hw]
  by_cases hyz : y = flipBit p z
  · subst hyz
    rw [if_pos rfl, if_pos, if_pos]
    · simp [flipBit]
    · intro i hi
      have : (i : ℕ) ≠ p := by omega
      simp [flipBit, this]
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exfalso
      apply hyz
      funext i
      by_cases hi : (i : ℕ) = p
      · have : i = ⟨p, by omega⟩ := Fin.ext hi
        rw [this]
        simp [flipBit, h2]
      · simp only [flipBit, if_neg hi]
        exact h1 i (by omega)
    · rfl
    · rfl

/-- A step of a circuit whose gate is known. -/
theorem stepMatrix_eq_of_eq {ι : Type*} (G : ι → Quantum.Gate) (n : ℕ) (g : ι) (p : ℕ)
    {γ : Quantum.Gate} (hg : G g = γ) :
    stepMatrix G n (g, p) = if h : p + γ.1 ≤ n then placeGate γ.2.1 n p h else 1 := by
  subst hg
  rfl

/-- **The input gates.** Let the gate of index `g` be the NOT gate. The circuit that applies it
at the positions `p, p + 1, …` where the string `x` has the bit `true` sends the basis state of
a bit string `z` to the basis state of `z` with the bits of `x` added modulo two from the
position `p` on, when these positions lie in the register. -/
theorem circuitMatrix_inputStepsFrom_apply {ι : Type*} (G : ι → Quantum.Gate) (n : ℕ) (g : ι)
    (hg : G g = notGate) (p : ℕ) (x : List Bool) (hp : p + x.length ≤ n)
    (y z : Fin n → Bool) :
    circuitMatrix G n (inputStepsFrom g p x) y z = if y = writeBits p x z then 1 else 0 := by
  induction x generalizing p z with
  | nil => rw [inputStepsFrom, circuitMatrix, writeBits_nil, Matrix.one_apply]
  | cons b x ih =>
    rw [List.length_cons] at hp
    rw [writeBits_cons]
    cases b
    · simp only [inputStepsFrom, Bool.false_eq_true, if_false]
      exact ih (p + 1) (by omega) z
    · simp only [inputStepsFrom, if_true, circuitMatrix]
      have hstep : stepMatrix G n (g, p) = place notMatrix n p (by omega) := by
        rw [stepMatrix_eq_of_eq G n g p hg, dif_pos (show p + notGate.1 ≤ n by
          change p + 1 ≤ n
          omega)]
        rfl
      rw [hstep, Matrix.mul_apply, Finset.sum_eq_single (flipBit p z)]
      · rw [place_notMatrix_apply, if_pos rfl, mul_one]
        exact ih (p + 1) (by omega) (flipBit p z)
      · intro w _ hw
        rw [place_notMatrix_apply, if_neg hw, mul_zero]
      · intro hne
        exact absurd (Finset.mem_univ _) hne

/-- The circuit of a list of steps whose gate indices are taken through a map `φ` is the
circuit over the gates `G (φ i)`. -/
theorem circuitMatrix_map_fst {ι κ : Type*} (G : κ → Quantum.Gate) (φ : ι → κ) (n : ℕ)
    (c : List (ι × ℕ)) :
    circuitMatrix G n (c.map fun s => (φ s.1, s.2)) = circuitMatrix (G ∘ φ) n c := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    rw [List.map_cons, circuitMatrix, circuitMatrix, ih]
    rfl

/-- **Circuits on the first qubits of a larger register.** The steps of a circuit that fit into
`q` qubits, read on a register of `q + e` qubits, give the circuit on `q` qubits placed on the
first `q` qubits. -/
theorem circuitMatrix_filter_fit {ι : Type*} (G : ι → Quantum.Gate) (q e : ℕ)
    (c : List (ι × ℕ)) :
    circuitMatrix G (q + e) (c.filter fun s => decide (s.2 + (G s.1).1 ≤ q)) =
      place (circuitMatrix G q c) (q + e) 0 (by omega) := by
  induction c with
  | nil =>
    rw [List.filter_nil, circuitMatrix, circuitMatrix, place_one]
  | cons s c ih =>
    by_cases hs : s.2 + (G s.1).1 ≤ q
    · rw [List.filter_cons_of_pos (by simpa using hs), circuitMatrix, circuitMatrix, ih,
        place_mul]
      congr 1
      unfold stepMatrix
      rw [dif_pos hs, dif_pos (by omega), placeGate_eq_place, placeGate_eq_place, place_place]
      have hcongr : ∀ (p p' : ℕ) (h : p + (G s.1).1 ≤ q + e) (h' : p' + (G s.1).1 ≤ q + e),
          p = p' → place (G s.1).2.1 (q + e) p h = place (G s.1).2.1 (q + e) p' h' := by
        intro p p' h h' hp
        subst hp
        rfl
      exact hcongr _ _ _ _ (zero_add _).symm
    · rw [List.filter_cons_of_neg (by simpa using hs), circuitMatrix, ih]
      unfold stepMatrix
      rw [dif_neg hs, Matrix.mul_one]

/-- **The reduction circuit.** Let `G` be a family of gates, to which the NOT gate is added with
the last index. On a register of `q + e` qubits, all in the state `0`, the steps
`reductionSteps G q c x` first write the string `x`, of length at most `q`, and then run the
steps of `c` that fit into `q` qubits; the first `q` qubits are then measured with the same
probabilities as the register of the circuit `c` on `q` qubits run on the input `x` padded
with zeros. -/
theorem measureProb_reductionSteps {K : ℕ} (G : Fin K → Quantum.Gate) (q e : ℕ)
    (c : List (Fin K × ℕ)) (x : List Bool) (hx : x.length ≤ q) (A : Set (Fin q → Bool)) :
    measureProb
        (circuitMatrix (Fin.snoc (α := fun _ => Quantum.Gate) G notGate) (q + e)
          (reductionSteps G q c x))
        (fun _ => false) {y | (fun i : Fin q => y (Fin.castAdd e i)) ∈ A} =
      measureProb (circuitMatrix G q c) (fun i => x.getD i false) A := by
  classical
  set G' : Fin (K + 1) → Quantum.Gate := Fin.snoc (α := fun _ => Quantum.Gate) G notGate
    with hG'
  have hlast : G' (Fin.last K) = notGate := Fin.snoc_last (α := fun _ => Quantum.Gate) notGate G
  have hcast : G' ∘ Fin.castSucc = G := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => Quantum.Gate) notGate G i
  have hq : 0 + q ≤ q + e := by omega
  set xt : Fin (q + e) → Bool := fun i => x.getD i false with hxt
  -- the circuit part
  have h2 : circuitMatrix G' (q + e)
      ((c.filter fun s => decide (s.2 + (G s.1).1 ≤ q)).map fun s => (s.1.castSucc, s.2)) =
      place (circuitMatrix G q c) (q + e) 0 hq := by
    rw [circuitMatrix_map_fst, hcast, circuitMatrix_filter_fit]
  -- the input part
  have h1 : ∀ y, circuitMatrix G' (q + e) (inputSteps (Fin.last K) x) y (fun _ => false) =
      if y = xt then 1 else 0 := by
    intro y
    rw [inputSteps, circuitMatrix_inputStepsFrom_apply G' (q + e) (Fin.last K) hlast 0 x
      (by omega)]
    have : writeBits 0 x (fun _ : Fin (q + e) => false) = xt := by
      funext i
      simp [writeBits, hxt]
    rw [this]
  have hcol : ∀ y, (place (circuitMatrix G q c) (q + e) 0 hq *
      circuitMatrix G' (q + e) (inputSteps (Fin.last K) x)) y (fun _ => false) =
      place (circuitMatrix G q c) (q + e) 0 hq y xt := by
    intro y
    rw [Matrix.mul_apply, Finset.sum_eq_single xt]
    · rw [h1, if_pos rfl, mul_one]
    · intro w _ hw
      rw [h1, if_neg hw, mul_zero]
    · intro hne
      exact absurd (Finset.mem_univ _) hne
  have hwin : ∀ y : Fin (q + e) → Bool, (fun i : Fin q => y (Fin.castAdd e i)) = window hq y := by
    intro y
    funext i
    simp only [window]
    congr 1
    ext
    simp
  have hwx : window hq xt = fun i : Fin q => x.getD i false := by
    funext i
    simp [window, hxt]
  unfold reductionSteps
  rw [Complexity.CircuitAcceptance.circuitMatrix_append_mul, h2]
  unfold measureProb
  have hterm : ∀ y : Fin (q + e) → Bool,
      Set.indicator {y : Fin (q + e) → Bool | (fun i : Fin q => y (Fin.castAdd e i)) ∈ A}
        (fun y => Complex.normSq ((place (circuitMatrix G q c) (q + e) 0 hq *
          circuitMatrix G' (q + e) (inputSteps (Fin.last K) x)) y fun _ => false)) y =
      if ∀ i : Fin (q + e), (i : ℕ) < 0 ∨ 0 + q ≤ (i : ℕ) → xt i = y i then
        A.indicator (fun u => Complex.normSq (circuitMatrix G q c u (window hq xt)))
          (window hq y)
      else 0 := by
    intro y
    have e1 : (∀ i : Fin (q + e), (i : ℕ) < 0 ∨ 0 + q ≤ (i : ℕ) → y i = xt i) ↔
        ∀ i : Fin (q + e), (i : ℕ) < 0 ∨ 0 + q ≤ (i : ℕ) → xt i = y i := by
      simp only [eq_comm]
    have hmem : y ∈ {y : Fin (q + e) → Bool | (fun i : Fin q => y (Fin.castAdd e i)) ∈ A} ↔
        window hq y ∈ A := by
      rw [← hwin]
      rfl
    rw [Set.indicator_apply, Set.indicator_apply, hcol, place_apply, if_congr e1 rfl rfl,
      if_congr hmem rfl rfl]
    by_cases hy : ∀ i : Fin (q + e), (i : ℕ) < 0 ∨ 0 + q ≤ (i : ℕ) → xt i = y i
    · rw [if_pos hy, if_pos hy]
    · rw [if_neg hy, if_neg hy]
      simp
  rw [Finset.sum_congr rfl fun y _ => hterm y, sum_agree hq]
  simp only [window_splice, hwx]

end JonesApproximation
