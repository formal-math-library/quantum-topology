import Canon.JonesApproximation
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.JonesApproximation.QueryWord

/-!
# The reduction of a quantum circuit to a braid word, as a list program

The reduction from a promise problem of bounded-error quantum polynomial time to the additive
approximation of the Jones polynomial of a plat closure sends an input string to the code of a
braid word. This file writes that function twice: once with natural numbers
(`JonesApproximation.reduction`), the form used by the mathematics, and once as a program on
lists in which every number is written in unary, as a list of units
(`JonesApproximation.reductionU`), the form computed in polynomial time. The two agree
(`JonesApproximation.reductionU_eq`).
-/

namespace JonesApproximation

open Complexity

/-! ### The reduction with natural numbers -/

/-- The accuracy asked of the block words of a circuit of `T` steps, for the parameter `k`. -/
def reductionAccuracy (k T : ℕ) : ℕ :=
  80 * k * (2 * T + 1)

/-- The word `P⁻¹ L P` of a list of steps, the block words `bw i m` and the word `lw m` being
taken at the accuracy `m` fixed by the number of steps. -/
def reductionWordNat {ι : Type*} (k : ℕ) (bw : ι → ℕ → List (ℕ × Bool))
    (lw : ℕ → List (ℕ × Bool)) (c : List (ι × ℕ)) : List (ℕ × Bool) :=
  queryWordNat (fun i => bw i (reductionAccuracy k c.length)) (lw (reductionAccuracy k c.length)) c

/-- The numbers that write a braid word on `2 * (2 * Q)` strands with letters written as
numbers: the number `2 * Q`, the number of letters, and for each letter its index and `1` or `0`
for its sign. -/
def wordNumbersNat (Q : ℕ) (W : List (ℕ × Bool)) : List ℕ :=
  [2 * Q, W.length] ++ W.flatMap fun a => [a.1, a.2.toNat]

/-- The code of a braid word on `2 * (2 * Q)` strands is the unary code of its numbers. -/
theorem wordCode_eq_unaryCode_wordNumbersNat (Q : ℕ) (W : List (Fin (2 * (2 * Q) - 1) × Bool)) :
    wordCode (2 * Q) W = wordCode.unaryCode (wordNumbersNat Q (natWord W)) := by
  simp [wordCode, wordNumbersNat, wordCode.wordNumbers, natWord, List.flatMap_map]

/-- A word with letters written as numbers below `n` is the list of numbers of a word on the
generators of indices below `n`. -/
theorem exists_natWord_eq {n : ℕ} (w : List (ℕ × Bool)) (h : ∀ a ∈ w, a.1 < n) :
    ∃ W : List (Fin n × Bool), natWord W = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨W, hW⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨(⟨a.1, h a List.mem_cons_self⟩, a.2) :: W, by simpa [natWord] using hW⟩

/-- The reduction: the input string `x` of length `n` is sent to the code of the braid word on
`4 * (q + 3)` strands, `q = n + a(n)`, that encodes the steps writing `x` followed by the steps
of the circuit `δ n` that fit into `q` qubits. -/
def reduction {K : ℕ} (k : ℕ) (G : Fin K → Quantum.Gate) (δ : ℕ → List (Fin K × ℕ))
    (a : Polynomial ℕ) (bw : Fin (K + 1) → ℕ → List (ℕ × Bool)) (lw : ℕ → List (ℕ × Bool))
    (x : List Bool) : List Bool :=
  wordCode.unaryCode (wordNumbersNat (x.length + a.eval x.length + 3)
    (reductionWordNat k bw lw
      (reductionSteps G (x.length + a.eval x.length) (δ x.length) x)))

/-! ### Numbers in unary -/

/-- A word with letters written as numbers, each number in unary. -/
def unaryWord (w : List (ℕ × Bool)) : List (List Unit × Bool) :=
  w.map fun a => (List.replicate a.1 (), a.2)

/-- A list of steps, each position in unary. -/
def unarySteps {ι : Type*} (c : List (ι × ℕ)) : List (ι × List Unit) :=
  c.map fun s => (s.1, List.replicate s.2 ())

/-- A list of units is determined by its length. -/
theorem replicate_length_unit (l : List Unit) : List.replicate l.length () = l :=
  (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm

/-- The shift of a word, on numbers in unary. -/
def shiftU (s : List Unit) (w : List (List Unit × Bool)) : List (List Unit × Bool) :=
  w.map fun a => (s ++ a.1, a.2)

/-- The shift on numbers in unary is the shift. -/
theorem shiftU_unaryWord (s : ℕ) (w : List (ℕ × Bool)) :
    shiftU (List.replicate s ()) (unaryWord w) = unaryWord (shiftNat s w) := by
  simp [shiftU, unaryWord, shiftNat, Function.comp_def]

/-- The inverse of a word, on numbers in unary. -/
def invU (w : List (List Unit × Bool)) : List (List Unit × Bool) :=
  (w.map fun a => (a.1, !a.2)).reverse

/-- The inverse on numbers in unary is the inverse. -/
theorem invU_unaryWord (w : List (ℕ × Bool)) : invU (unaryWord w) = unaryWord (invNat w) := by
  simp [invU, unaryWord, invNat, Function.comp_def]

/-- The word of a list of steps, on numbers in unary. -/
def stepsWordU {ι : Type*} (bw : ι → List (List Unit × Bool)) (c : List (ι × List Unit)) :
    List (List Unit × Bool) :=
  c.reverse.flatMap fun s => shiftU (s.2 ++ s.2 ++ s.2 ++ s.2) (bw s.1)

/-- The word of a list of steps on numbers in unary is the word of the steps. -/
theorem stepsWordU_unarySteps {ι : Type*} (bw : ι → List (ℕ × Bool)) (c : List (ι × ℕ)) :
    stepsWordU (fun i => unaryWord (bw i)) (unarySteps c) = unaryWord (stepsWordNat bw c) := by
  have h4 : ∀ p : ℕ, List.replicate p () ++ List.replicate p () ++ List.replicate p () ++
      List.replicate p () = List.replicate (4 * p) () := fun p => by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
    congr 1
    omega
  unfold stepsWordU unarySteps stepsWordNat
  rw [← List.map_reverse, List.flatMap_map]
  simp only [h4, shiftU_unaryWord]
  simp [unaryWord, List.map_flatMap]

/-- The word `P⁻¹ L P`, on numbers in unary. -/
def queryWordU {ι : Type*} (bw : ι → List (List Unit × Bool)) (lw : List (List Unit × Bool))
    (c : List (ι × List Unit)) : List (List Unit × Bool) :=
  invU (stepsWordU bw c) ++ (lw ++ stepsWordU bw c)

/-- The word `P⁻¹ L P` on numbers in unary is the word `P⁻¹ L P`. -/
theorem queryWordU_unarySteps {ι : Type*} (bw : ι → List (ℕ × Bool)) (lw : List (ℕ × Bool))
    (c : List (ι × ℕ)) :
    queryWordU (fun i => unaryWord (bw i)) (unaryWord lw) (unarySteps c) =
      unaryWord (queryWordNat bw lw c) := by
  unfold queryWordU queryWordNat
  rw [stepsWordU_unarySteps, invU_unaryWord]
  simp [unaryWord]

/-- One round of the program that lists the steps writing a string of bits: the state is the
position, in unary, and the steps so far. -/
def inputStepsBody {ι : Type*} (g : ι) (st : List Unit × List (ι × List Unit)) (b : Bool) :
    List Unit × List (ι × List Unit) :=
  (st.1 ++ [()], bif b then st.2 ++ [(g, st.1)] else st.2)

/-- The steps that apply the gate `g` at every position where the string `x` has the bit
`true`, on numbers in unary. -/
def inputStepsU {ι : Type*} (g : ι) (x : List Bool) : List (ι × List Unit) :=
  (x.foldl (inputStepsBody g) ([], [])).2

/-- The program that lists the steps writing a string of bits, started at any position with any
steps so far. -/
theorem foldl_inputStepsBody {ι : Type*} (g : ι) (x : List Bool) (p : ℕ)
    (acc : List (ι × List Unit)) :
    x.foldl (inputStepsBody g) (List.replicate p (), acc) =
      (List.replicate (p + x.length) (), acc ++ unarySteps (inputStepsFrom g p x)) := by
  induction x generalizing p acc with
  | nil => simp [inputStepsFrom, unarySteps]
  | cons b x ih =>
    have h : inputStepsBody g (List.replicate p (), acc) b =
        (List.replicate (p + 1) (), bif b then acc ++ [(g, List.replicate p ())] else acc) := by
      simp [inputStepsBody, List.replicate_succ']
    rw [List.foldl_cons, h, ih, inputStepsFrom]
    have hl : p + 1 + x.length = p + (b :: x).length := by rw [List.length_cons]; omega
    rw [hl]
    cases b <;> simp [unarySteps]

/-- The steps writing a string of bits on numbers in unary are the steps writing the string. -/
theorem inputStepsU_eq {ι : Type*} (g : ι) (x : List Bool) :
    inputStepsU g x = unarySteps (inputSteps g x) := by
  have h := foldl_inputStepsBody g x 0 []
  unfold inputStepsU inputSteps
  rw [show (([] : List Unit), ([] : List (ι × List Unit))) = (List.replicate 0 (), []) from rfl,
    h, List.nil_append]

/-- The comparison of two numbers in unary. -/
def fitsU (a b : List Unit) : Bool :=
  (a.drop b.length).isEmpty

/-- The comparison of two numbers in unary is the comparison of the numbers. -/
theorem fitsU_replicate (a b : ℕ) :
    fitsU (List.replicate a ()) (List.replicate b ()) = decide (a ≤ b) := by
  simp [fitsU, Nat.sub_eq_zero_iff_le]

/-- The steps of the reduction, on numbers in unary: `arity i` is the number of qubits of the
gate `i` and `q` the number of qubits of the register. -/
def reductionStepsU {K : ℕ} (arity : Fin K → List Unit) (q : List Unit)
    (c : List (Fin K × List Unit)) (x : List Bool) : List (Fin (K + 1) × List Unit) :=
  inputStepsU (Fin.last K) x ++
    (c.filter fun s => fitsU (s.2 ++ arity s.1) q).map fun s => (s.1.castSucc, s.2)

/-- The steps of the reduction on numbers in unary are the steps of the reduction. -/
theorem reductionStepsU_eq {K : ℕ} (G : Fin K → Quantum.Gate) (q : ℕ) (c : List (Fin K × ℕ))
    (x : List Bool) :
    reductionStepsU (fun i => List.replicate (G i).1 ()) (List.replicate q ()) (unarySteps c) x =
      unarySteps (reductionSteps G q c x) := by
  unfold reductionStepsU reductionSteps
  rw [inputStepsU_eq]
  simp only [unarySteps, List.map_append, List.map_map, List.filter_map]
  congr 2
  refine List.filter_congr fun s _ => ?_
  simp only [Function.comp_def, ← List.replicate_add, fitsU_replicate]

/-- The accuracy asked of the block words, in unary, for a list of steps. -/
def accuracyU {α : Type*} (k : ℕ) (c : List α) : List Unit :=
  ((c.map fun _ => ()) ++ (c.map fun _ => ()) ++ [()]).flatMap fun _ => List.replicate (80 * k) ()

/-- The accuracy in unary is the accuracy. -/
theorem accuracyU_eq {α : Type*} (k : ℕ) (c : List α) :
    accuracyU k c = List.replicate (reductionAccuracy k c.length) () := by
  refine List.eq_replicate_iff.2 ⟨?_, fun _ _ => rfl⟩
  simp only [accuracyU, reductionAccuracy, List.length_flatMap, List.length_replicate,
    List.map_const', List.sum_replicate, List.length_append, List.length_cons,
    List.length_nil, smul_eq_mul]
  ring

/-- The numbers that write a braid word, on numbers in unary: `q3` is the number of qubits. -/
def wordNumbersU (q3 : List Unit) (W : List (List Unit × Bool)) : List (List Unit) :=
  [q3 ++ q3, W.map fun _ => ()] ++ W.flatMap fun a => [a.1, bif a.2 then [()] else []]

/-- The numbers that write a braid word on numbers in unary are its numbers, in unary. -/
theorem wordNumbersU_unaryWord (Q : ℕ) (W : List (ℕ × Bool)) :
    wordNumbersU (List.replicate Q ()) (unaryWord W) =
      (wordNumbersNat Q W).map fun n => List.replicate n () := by
  have h : ∀ a : ℕ × Bool, (bif a.2 then [()] else []) = List.replicate a.2.toNat () := by
    rintro ⟨n, b⟩
    cases b <;> rfl
  simp only [wordNumbersU, wordNumbersNat, unaryWord, List.map_append, List.map_cons,
    List.map_nil, List.map_map, List.flatMap_map, List.map_flatMap, Function.comp_def, h,
    ← List.replicate_add, List.map_const']
  rw [two_mul]

/-- The unary code of a list of numbers in unary. -/
def unaryCodeU (l : List (List Unit)) : List Bool :=
  l.flatMap fun u => (u.map fun _ => true) ++ [false]

/-- The unary code of a list of numbers in unary is the unary code of the numbers. -/
theorem unaryCodeU_map (l : List ℕ) :
    unaryCodeU (l.map fun n => List.replicate n ()) = wordCode.unaryCode l := by
  simp [unaryCodeU, wordCode.unaryCode, List.flatMap_map]

/-! ### The reduction as a list program -/

/-- The reduction as a program on lists, every number in unary: `arity i` is the number of
qubits of the gate `i`, `stepsU` gives the circuit for an input length, `aU` the number of
further qubits, and `bwU i`, `lwU` give the block words at an accuracy. -/
def reductionU {K : ℕ} (k : ℕ) (arity : Fin K → List Unit)
    (stepsU : List Unit → List (Fin K × List Unit)) (aU : List Unit → List Unit)
    (bwU : Fin (K + 1) → List Unit → List (List Unit × Bool))
    (lwU : List Unit → List (List Unit × Bool)) (x : List Bool) : List Bool :=
  unaryCodeU (wordNumbersU ((x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()])
    (queryWordU
      (fun i => bwU i (accuracyU k (reductionStepsU arity
        ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x)))
      (lwU (accuracyU k (reductionStepsU arity
        ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x)))
      (reductionStepsU arity
        ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x)))

/-- The list program computes the reduction. -/
theorem reductionU_eq {K : ℕ} (k : ℕ) (G : Fin K → Quantum.Gate) (δ : ℕ → List (Fin K × ℕ))
    (a : Polynomial ℕ) (bw : Fin (K + 1) → ℕ → List (ℕ × Bool)) (lw : ℕ → List (ℕ × Bool))
    (x : List Bool) :
    reductionU k (fun i => List.replicate (G i).1 ()) (fun u => unarySteps (δ u.length))
        (fun u => List.replicate (a.eval u.length) ()) (fun i u => unaryWord (bw i u.length))
        (fun u => unaryWord (lw u.length)) x =
      reduction k G δ a bw lw x := by
  have hn : (x.map fun _ => ()) = List.replicate x.length () :=
    List.eq_replicate_iff.2 ⟨List.length_map _, fun _ _ => rfl⟩
  have hq : List.replicate x.length () ++ List.replicate (a.eval x.length) () =
      List.replicate (x.length + a.eval x.length) () := (List.replicate_add ..).symm
  have hq3 : List.replicate (x.length + a.eval x.length) () ++ [(), (), ()] =
      List.replicate (x.length + a.eval x.length + 3) () := by
    rw [List.replicate_add (x.length + a.eval x.length) 3]
    rfl
  unfold reductionU reduction reductionWordNat
  simp only [hn, List.length_replicate, hq, hq3, reductionStepsU_eq, accuracyU_eq]
  rw [queryWordU_unarySteps, wordNumbersU_unaryWord, unaryCodeU_map]
  simp [unarySteps]

/-! ### The list program is computed in polynomial time -/

section PolyTime

variable {γ : Type} [PCode γ]

/-- The shift of a word on numbers in unary is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_shiftU {s : γ → List Unit} {w : γ → List (List Unit × Bool)}
    (hs : PolyTime s) (hw : PolyTime w) : PolyTime fun c => shiftU (s c) (w c) := by
  unfold shiftU
  fun_prop

/-- The inverse of a word on numbers in unary is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_invU {w : γ → List (List Unit × Bool)} (hw : PolyTime w) :
    PolyTime fun c => invU (w c) := by
  unfold invU
  fun_prop

/-- The choice of a word in a finite family of words computed in polynomial time, by an index
computed in polynomial time. -/
theorem polyTime_family {n : ℕ} {β : Type} [PCode β] {f : γ → Fin n → β} {i : γ → Fin n}
    (hf : ∀ j, PolyTime fun c => f c j) (hi : PolyTime i) : PolyTime fun c => f c (i c) :=
  PolyTime.finCases (ι := Fin n) (fun b => b) (fun _ => rfl) (f := fun j c => f c j) hi hf

/-- The word of a list of steps on numbers in unary is computed in polynomial time. -/
theorem polyTime_stepsWordU {n : ℕ} {bw : γ → Fin n → List (List Unit × Bool)}
    {c : γ → List (Fin n × List Unit)} (hbw : ∀ j, PolyTime fun x => bw x j) (hc : PolyTime c) :
    PolyTime fun x => stepsWordU (bw x) (c x) := by
  have h : PolyTime fun p : γ × Fin n × List Unit => bw p.1 p.2.1 :=
    polyTime_family (f := fun (p : γ × Fin n × List Unit) j => bw p.1 j)
      (fun j => (hbw j).comp PolyTime.fst') (by fun_prop)
  have h₂ : PolyTime fun p : γ × Fin n × List Unit =>
      shiftU (p.2.2 ++ p.2.2 ++ p.2.2 ++ p.2.2) (bw p.1 p.2.1) :=
    polyTime_shiftU (by fun_prop) h
  exact PolyTime.flatMap h₂ (by fun_prop)

/-- The word `P⁻¹ L P` on numbers in unary is computed in polynomial time. -/
theorem polyTime_queryWordU {n : ℕ} {bw : γ → Fin n → List (List Unit × Bool)}
    {lw : γ → List (List Unit × Bool)} {c : γ → List (Fin n × List Unit)}
    (hbw : ∀ j, PolyTime fun x => bw x j) (hlw : PolyTime lw) (hc : PolyTime c) :
    PolyTime fun x => queryWordU (bw x) (lw x) (c x) := by
  have h := polyTime_stepsWordU hbw hc
  unfold queryWordU
  fun_prop

/-- A list whose members have size at most `B` has size at most its length times `B + 1`. -/
theorem size_le_length_mul {α : Type} [PCode α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, PCode.size a ≤ B) : PCode.size l ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [size_nil]
  | cons a l ih =>
    have h₁ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₂ := h a List.mem_cons_self
    rw [size_cons, List.length_cons, Nat.add_mul]
    omega

/-- The steps writing a string of bits on numbers in unary are computed in polynomial time. -/
theorem polyTime_inputStepsU {n : ℕ} (g : Fin n) : PolyTime (inputStepsU g) := by
  have hbody : PolyTime fun p : List Bool × (List Unit × List (Fin n × List Unit)) × Bool =>
      inputStepsBody g p.2.1 p.2.2 := by
    unfold inputStepsBody
    fun_prop
  have h := PolyTime.foldl (f := fun (_ : List Bool) st b => inputStepsBody g st b)
    (init := fun _ => (([] : List Unit), ([] : List (Fin n × List Unit)))) (l := fun x => x)
    hbody (polyTime_const _) polyTime_id (Polynomial.X + Polynomial.X * (Polynomial.X + 2)) (by
      intro x i hi
      have hfold := foldl_inputStepsBody g (x.take i) 0 []
      rw [show (List.replicate 0 (), ([] : List (Fin n × List Unit))) = ([], []) from rfl]
        at hfold
      have hlen : (x.take i).length = i := List.length_take_of_le hi
      rw [hfold, size_prod, List.nil_append, hlen, Nat.zero_add, size_replicate_unit]
      have hmem : ∀ s ∈ unarySteps (inputStepsFrom g 0 (x.take i)),
          PCode.size s ≤ x.length + 1 := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
        obtain ⟨-, -, h₃⟩ := le_and_lt_of_mem_inputStepsFrom g ht
        have h₁ : PCode.size t.1 = 1 := rfl
        have h₂ : PCode.size (t.1, List.replicate t.2 ()) = PCode.size t.1 + t.2 := by
          rw [size_prod, size_replicate_unit]
        omega
      have h₁ := size_le_length_mul _ _ hmem
      have h₂ : (unarySteps (inputStepsFrom g 0 (x.take i))).length ≤ x.length := by
        rw [unarySteps, List.length_map]
        exact (length_inputStepsFrom_le g 0 _).trans (hlen.le.trans hi)
      have h₃ := length_le_size x
      have h₄ := Nat.mul_le_mul_right (x.length + 1 + 1) h₂
      have h₅ : x.length * (x.length + 1 + 1) ≤ PCode.size x * (PCode.size x + 2) :=
        Nat.mul_le_mul h₃ (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega)
  unfold inputStepsU
  exact h.snd

/-- The comparison of two numbers in unary is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_fitsU {a b : γ → List Unit} (ha : PolyTime a) (hb : PolyTime b) :
    PolyTime fun c => fitsU (a c) (b c) := by
  have h : PolyTime fun c => List.replicate (b c).length () :=
    hb.congr fun c => (replicate_length_unit (b c)).symm
  unfold fitsU
  fun_prop

/-- The steps of the reduction on numbers in unary are computed in polynomial time. -/
theorem polyTime_reductionStepsU {K : ℕ} (arity : Fin K → List Unit) {q : γ → List Unit}
    {c : γ → List (Fin K × List Unit)} {x : γ → List Bool} (hq : PolyTime q) (hc : PolyTime c)
    (hx : PolyTime x) : PolyTime fun y => reductionStepsU arity (q y) (c y) (x y) := by
  have h₁ : PolyTime fun y => inputStepsU (Fin.last K) (x y) :=
    (polyTime_inputStepsU (Fin.last K)).comp hx
  have h₂ : PolyTime arity := PolyTime.of_fin arity
  have h₃ : PolyTime (Fin.castSucc : Fin K → Fin (K + 1)) := PolyTime.of_fin _
  unfold reductionStepsU
  fun_prop

/-- The accuracy in unary is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_accuracyU {α : Type} [PCode α] (k : ℕ) {c : γ → List α} (hc : PolyTime c) :
    PolyTime fun y => accuracyU k (c y) := by
  unfold accuracyU
  fun_prop

/-- The numbers that write a braid word, in unary, are computed in polynomial time. -/
@[fun_prop]
theorem polyTime_wordNumbersU {q : γ → List Unit} {W : γ → List (List Unit × Bool)}
    (hq : PolyTime q) (hW : PolyTime W) : PolyTime fun y => wordNumbersU (q y) (W y) := by
  unfold wordNumbersU
  fun_prop

/-- The unary code of a list of numbers in unary is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_unaryCodeU {l : γ → List (List Unit)} (hl : PolyTime l) :
    PolyTime fun y => unaryCodeU (l y) := by
  unfold unaryCodeU
  fun_prop

/-- The list program of the reduction is computed in polynomial time, when the circuit for an
input length, the number of further qubits and the block words at an accuracy are. -/
theorem polyTime_reductionU {K : ℕ} (k : ℕ) (arity : Fin K → List Unit)
    {stepsU : List Unit → List (Fin K × List Unit)} {aU : List Unit → List Unit}
    {bwU : Fin (K + 1) → List Unit → List (List Unit × Bool)}
    {lwU : List Unit → List (List Unit × Bool)} (hsteps : PolyTime stepsU) (ha : PolyTime aU)
    (hbw : ∀ i, PolyTime (bwU i)) (hlw : PolyTime lwU) :
    PolyTime (reductionU k arity stepsU aU bwU lwU) := by
  have hn : PolyTime fun x : List Bool => x.map fun _ => () := by fun_prop
  have hq : PolyTime fun x : List Bool => (x.map fun _ => ()) ++ aU (x.map fun _ => ()) := by
    fun_prop
  have hall : PolyTime fun x : List Bool => reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x :=
    polyTime_reductionStepsU arity hq (hsteps.comp hn) polyTime_id
  have hm : PolyTime fun x : List Bool => accuracyU k (reductionStepsU arity
      ((x.map fun _ => ()) ++ aU (x.map fun _ => ())) (stepsU (x.map fun _ => ())) x) :=
    polyTime_accuracyU k hall
  have hW := polyTime_queryWordU (fun i => (hbw i).comp hm) (hlw.comp hm) hall
  have hq3 : PolyTime fun x : List Bool =>
      (x.map fun _ => ()) ++ aU (x.map fun _ => ()) ++ [(), (), ()] := by fun_prop
  exact polyTime_unaryCodeU (polyTime_wordNumbersU hq3 hW)

end PolyTime

end JonesApproximation
