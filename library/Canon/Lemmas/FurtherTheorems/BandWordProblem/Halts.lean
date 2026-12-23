import Canon.Lemmas.Braid.BandCanonicalForm
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Machine
import Canon.Lemmas.FurtherTheorems.BandWordProblem.Main

/-!
# The complete programs

The two programs of the theorem: the prologue, the statement `main` and the output of the
left-canonical form, or of the answer to the question whether two words represent the same braid.
-/

namespace FurtherTheorems.BandWordProblem

open RAM Braid Braid.BraidGroup

variable {n : ℕ}

/-- The numbers that stand for a word in the input. -/
def inputEntries (W : List ((Fin n × Fin n) × Bool)) : List ℤ :=
  W.flatMap fun x => [((x.1.1 : ℕ) : ℤ) + 1, ((x.1.2 : ℕ) : ℤ) + 1, cond x.2 1 (-1)]

/-- The three numbers of a letter. -/
theorem getD_inputEntries {W : List ((Fin n × Fin n) × Bool)} {i : ℕ} (hi : i < W.length) :
    (inputEntries W).getD (i * 3) 0 = ((W[i].1.1 : ℕ) : ℤ) + 1 ∧
      (inputEntries W).getD (i * 3 + 1) 0 = ((W[i].1.2 : ℕ) : ℤ) + 1 ∧
      (inputEntries W).getD (i * 3 + 2) 0 = if W[i].2 then 1 else -1 := by
  induction W generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons x W ih =>
    have e : inputEntries (x :: W) = (((x.1.1 : ℕ) : ℤ) + 1) :: (((x.1.2 : ℕ) : ℤ) + 1) ::
        cond x.2 1 (-1) :: inputEntries W := by simp [inputEntries]
    rw [e]
    rcases i with _ | i
    · exact ⟨rfl, rfl, Bool.cond_eq_ite _ _ _⟩
    · have h := ih (i := i) (by simpa using hi)
      rw [show (i + 1) * 3 = i * 3 + 3 by ring]
      exact h

/-- The numbers for a word are not `0` and at most `n`. -/
theorem natAbs_getD_inputEntries (hn : 1 ≤ n) (W : List ((Fin n × Fin n) × Bool)) (i : ℕ) :
    ((inputEntries W).getD i 0).natAbs ≤ n := by
  rcases Nat.lt_or_ge i (inputEntries W).length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 (List.getElem_mem h)
    have h1 := x.1.1.isLt
    have h2 := x.1.2.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx | hx
    · omega
    · omega
    · rw [hx]
      cases x.2
      · exact hn
      · exact hn
  · rw [List.getD_eq_default _ _ h]
    exact Nat.zero_le n

/-- The prologue and the statement `main`, started on a memory that holds the letters of two words
`V` and `W` from the cell `h` on. -/
theorem exec_main {B h N K : ℕ} (hn2 : 2 ≤ n) {V W : List ((Fin n × Fin n) × Bool)} {m : ℕ → ℤ}
    (hN : N = V.length + W.length) (hh : 2 ≤ h) (hm : Bounded B m)
    (h0 : m 0 = (h : ℤ) + (3 * N : ℕ) - 1) (h1 : m 1 = (h : ℤ) + (3 * N : ℕ) - 1 + (3 * N + 41 : ℕ))
    (hn : m (3 * N + 40) = n) (hv : m (3 * N + 41) = V.length)
    (hW : ∀ i < 3 * N, m (h + i) = (inputEntries (V ++ W)).getD i 0)
    (hK : K = (N + 2) * (n + 2) ^ 2) (hB : 6 * N + 41 + h + 10 * K ≤ B) :
    ∃ m' t, Exec B (Code.seq (start h) (main.compile 23)) m t m' ∧
      t ≤ 200 * (N ^ 2 * n) + 15 * N + 36 ∧ ∃ (u : ℤ) (L : List (BraidGroup n)),
        Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n)
          ((bandMk n (FreeGroup.mk V))⁻¹ * bandMk n (FreeGroup.mk W)) u L ∧
        m' 3 = u ∧ m' 22 = L.length ∧ m' 21 = (2 + (formEntries L).length : ℕ) ∧
        m' 32 = (3 * N + 41 + h + 8 * K : ℕ) ∧ (formEntries L).length ≤ N * (2 * n + 1) ∧
        ∀ i < 2 + (formEntries L).length, m' (3 * N + 41 + h + 8 * K + i) =
          (u :: (L.length : ℤ) :: formEntries L).getD i 0 := by
  have hK' : K = N * n * n + 4 * (N * n) + 4 * N + 2 * (n * n) + 8 * n + 8 := by rw [hK]; ring
  obtain ⟨m₁, t₁, e₁, ht₁, a1, a2, a23, ap, ad⟩ := exec_start (B := B) (n := n) (v := V.length)
    (K := K) hh hm h0 h1 hn hv (by omega) (by omega) hK hB
  have hm₁ := e₁.bounded hm
  have hvalid := layout_valid (b := 3 * N + 41 + h) (K := K) (B := B) (by omega) (by omega)
  have hrep : Rep (layout (3 * N + 41 + h) K)
      ⟨fun v => m₁ (v + 1), fun r i => m₁ (3 * N + 41 + h + r * K + i)⟩ m₁ :=
    ⟨fun v _ => rfl, fun r hr => ap r hr, fun r _ i _ => rfl⟩
  have hword : HoldsWord ⟨fun v => m₁ (v + 1), fun r i => m₁ (3 * N + 41 + h + r * K + i)⟩ 0
      (V ++ W) := by
    intro i hi
    have hi' : i * 3 + 3 ≤ 3 * N := by rw [List.length_append] at hi; omega
    obtain ⟨g0, g1, g2⟩ := getD_inputEntries hi
    rw [← hW _ (by omega), ← ad _ (by omega)] at g0 g1 g2
    simp only [zero_mul, add_zero]
    exact ⟨g0, g1, g2⟩
  obtain ⟨s, t₂, hrun, ht₂, u, L, hL, h8, hlen, h20, h2, h21⟩ := main_spec (K := K) (B := B) hn2
    (s := ⟨fun v => m₁ (v + 1), fun r i => m₁ (3 * N + 41 + h + r * K + i)⟩) (V := V) (W := W) a1
    (by rw [← hN]; exact a2) a23 hword (by rw [← hN, ← hK]) (by rw [← hN, ← hK]; omega)
  rw [← hN] at ht₂ hlen
  obtain ⟨m₂, e₂, hrep₂⟩ := Run.exec hvalid hrun rfl m₁ hrep hm₁
  refine ⟨m₂, _, Exec.seq e₁ e₂, by omega, u, L, hL, ?_, ?_, ?_, ?_, hlen, fun i hi => ?_⟩
  · exact (hrep₂.var 2 (show 2 < 23 by norm_num)).trans h2
  · exact (hrep₂.var 21 (show 21 < 23 by norm_num)).trans h21
  · exact (hrep₂.var 20 (show 20 < 23 by norm_num)).trans h20
  · exact hrep₂.ptr 8 (show 8 < 10 by norm_num)
  · have h3 := h8 i (by rw [List.length_cons, List.length_cons]; omega)
    have h4 : N * (2 * n + 1) = 2 * (N * n) + N := by ring
    rw [zero_add] at h3
    rw [← h3]
    exact hrep₂.arr 8 (show 8 < 10 by norm_num) i (show i < K by omega)

/-- The cells that the programs need are polynomially many. -/
theorem cells_le_pow {N C : ℕ} (hn : 2 ≤ n) (hC : 12 ≤ C) :
    6 * N + 45 + 10 * ((N + 2) * (n + 2) ^ 2) ≤ (n + N) ^ C := by
  obtain ⟨x, hx⟩ : ∃ x, x = n + N := ⟨_, rfl⟩
  have hx2 : 2 ≤ x := by omega
  have h1 : (N + 2) * (n + 2) ^ 2 ≤ 2 * x * (2 * x) ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 2 * x * (2 * x) ^ 2 = 8 * x ^ 3 := by ring
  have h3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
  have h4 : x ^ 3 * 2 ^ 9 ≤ x ^ 3 * x ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx2 9)
  have h5 : x ^ 3 * x ^ 9 = x ^ 12 := by ring
  have h6 : x ^ 12 ≤ x ^ C := Nat.pow_le_pow_right (by omega) hC
  rw [← hx]
  omega

/-- The program that computes the left-canonical form. -/
def formProgram : List (Σ f, Instruction f) :=
  (Code.seq saveOne (Code.seq (Code.seq (start 2) (main.compile 23)) finishForm)).compile 0 ++
    [⟨_, Instruction.halt⟩]

/-- The program `formProgram` computes the left-canonical form of the braid of a word `W` within
`250 * (W.length ^ 2 * n + 1)` instructions. -/
theorem haltsWithin_formProgram (hn2 : 2 ≤ n) (W : List ((Fin n × Fin n) × Bool)) {m : ℕ → ℤ}
    (hm : ∀ a, m a = ((n : ℤ) :: (W.length : ℤ) :: inputEntries W).getD a 0) :
    ∃ (t : ℕ) (m' : ℕ → ℤ) (u : ℤ) (L : List (BraidGroup n)),
      HaltsWithin formProgram ((n + W.length) ^ 250) m t m' ∧ t ≤ 250 * (W.length ^ 2 * n + 1) ∧
      Garside.IsLeftCanonicalForm (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk W)) u
        L ∧
      ∀ a < 2 + (formEntries L).length, m' a = (u :: (L.length : ℤ) :: formEntries L).getD a 0 := by
  obtain ⟨N, hN⟩ : ∃ N, N = W.length := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (N + 2) * (n + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (n + N) ^ 250 := ⟨_, rfl⟩
  have hKB : 6 * N + 45 + 10 * K ≤ B := by
    rw [hK, hB]
    exact cells_le_pow hn2 (by norm_num)
  have hK' : K = N * n * n + 4 * (N * n) + 4 * N + 2 * (n * n) + 8 * n + 8 := by rw [hK]; ring
  have hmB : Bounded B m := by
    intro a
    rw [hm]
    rcases a with _ | _ | a
    · change ((n : ℕ) : ℤ).natAbs ≤ B
      omega
    · change ((W.length : ℕ) : ℤ).natAbs ≤ B
      omega
    · exact (natAbs_getD_inputEntries (by omega) W a).trans (by omega)
  rw [← hN, ← hB]
  obtain ⟨m₁, e₁, a0, a1, an, av, ar⟩ := exec_saveOne (B := B) (n := n) (N := N) (hm 0)
    ((hm 1).trans (by rw [hN]; rfl)) (by omega) (by omega)
  have hm₁ := e₁.bounded hmB
  obtain ⟨m₂, t₂, e₂, ht₂, u, L, hL, -, -, b21, b32, hlen, hout⟩ := exec_main (B := B) (h := 2) hn2
    (V := []) (W := W) (m := m₁) (N := N) (K := K) (by simp [hN]) le_rfl hm₁ (by rw [a0]; omega)
    (by rw [a1]; omega) an av (fun i hi => by
      rw [ar _ (by omega) (by omega), hm, add_comm 2 i]
      rfl) hK (by omega)
  have h1 : N * (2 * n + 1) = 2 * (N * n) + N := by ring
  obtain ⟨m₃, t₃, e₃, ht₃, hout'⟩ := exec_finishForm (B := B) (e₂.bounded hm₁) b21 b32 (by omega)
    (by omega)
  obtain ⟨hh, hb⟩ := (Exec.seq e₁ (Exec.seq e₂ e₃)).haltsIn hmB
  refine ⟨_, m₃, u, L, ⟨hh, hb⟩, ?_, ?_, fun a ha => (hout' a ha).trans (hout a ha)⟩
  · have h2 : N * n ≤ N ^ 2 * n := Nat.mul_le_mul_right n (Nat.le_self_pow two_ne_zero N)
    have h3 : N * 2 ≤ N * n := Nat.mul_le_mul_left _ hn2
    omega
  · rwa [← FreeGroup.one_eq_mk, map_one, inv_one, one_mul] at hL

/-- The answer to the question whether two words represent the same braid: the cell `0` becomes `1`
if both the exponent of `δ` and the number of factors are `0`, and `0` otherwise. -/
def finishEqual : Code :=
  Code.ite Cmp.eq (Sum.inr (3, false)) (Sum.inl 0)
    (Code.ite Cmp.eq (Sum.inr (22, false)) (Sum.inl 0)
      (Code.op Op.add (0, false) (Sum.inl 1) (Sum.inl 0))
      (Code.op Op.add (0, false) (Sum.inl 0) (Sum.inl 0)))
    (Code.op Op.add (0, false) (Sum.inl 0) (Sum.inl 0))

/-- The effect of `finishEqual`. -/
theorem exec_finishEqual {B : ℕ} (hB : 1 ≤ B) (m : ℕ → ℤ) :
    ∃ m' t, Exec B finishEqual m t m' ∧ t ≤ 5 ∧ m' 0 = if m 3 = 0 ∧ m 22 = 0 then 1 else 0 := by
  have o : ∀ v : ℤ, v.natAbs ≤ B → Exec B (Code.op Op.add (0, false) (Sum.inl v) (Sum.inl 0)) m 1
      (write m 0 v) := fun v hv =>
    Exec.op' rfl rfl (address_direct m 0) rfl (add_zero v) hv
  by_cases h3 : m 3 = 0
  · by_cases h22 : m 22 = 0
    · exact ⟨_, _, Exec.ite_true (value_direct m 3) rfl (decide_eq_true h3)
        (Exec.ite_true (value_direct m 22) rfl (decide_eq_true h22) (o 1 hB)), by norm_num,
          by rw [write_apply_same, if_pos ⟨h3, h22⟩]⟩
    · exact ⟨_, _, Exec.ite_true (value_direct m 3) rfl (decide_eq_true h3)
        (Exec.ite_false (value_direct m 22) rfl (decide_eq_false h22) (o 0 (Nat.zero_le B))),
          by norm_num, by rw [write_apply_same, if_neg fun h => h22 h.2]⟩
  · exact ⟨_, _, Exec.ite_false (value_direct m 3) rfl (decide_eq_false h3) (o 0 (Nat.zero_le B)),
      by norm_num, by rw [write_apply_same, if_neg fun h => h3 h.1]⟩

/-- The program that decides whether two words represent the same braid. -/
def equalProgram : List (Σ f, Instruction f) :=
  (Code.seq saveTwo (Code.seq (Code.seq (start 3) (main.compile 23)) finishEqual)).compile 0 ++
    [⟨_, Instruction.halt⟩]

/-- The program `equalProgram` decides whether two words `V` and `W` represent the same braid within
`250 * ((V.length + W.length) ^ 2 * n + 1)` instructions. -/
theorem haltsWithin_equalProgram (hn2 : 2 ≤ n) (V W : List ((Fin n × Fin n) × Bool)) {m : ℕ → ℤ}
    (hm : ∀ a, m a = ((n : ℤ) :: (V.length : ℤ) :: (W.length : ℤ) ::
      inputEntries (V ++ W)).getD a 0) :
    ∃ (t : ℕ) (m' : ℕ → ℤ),
      HaltsWithin equalProgram ((n + V.length + W.length) ^ 250) m t m' ∧
      t ≤ 250 * ((V.length + W.length) ^ 2 * n + 1) ∧ (m' 0 = 1 ∨ m' 0 = 0) ∧
      (m' 0 = 1 ↔ bandMk n (FreeGroup.mk V) = bandMk n (FreeGroup.mk W)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = V.length + W.length := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = (N + 2) * (n + 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (n + N) ^ 250 := ⟨_, rfl⟩
  have hKB : 6 * N + 45 + 10 * K ≤ B := by
    rw [hK, hB]
    exact cells_le_pow hn2 (by norm_num)
  have hK' : K = N * n * n + 4 * (N * n) + 4 * N + 2 * (n * n) + 8 * n + 8 := by rw [hK]; ring
  have hmB : Bounded B m := by
    intro a
    rw [hm]
    rcases a with _ | _ | _ | a
    · change ((n : ℕ) : ℤ).natAbs ≤ B
      omega
    · change ((V.length : ℕ) : ℤ).natAbs ≤ B
      omega
    · change ((W.length : ℕ) : ℤ).natAbs ≤ B
      omega
    · exact (natAbs_getD_inputEntries (by omega) (V ++ W) a).trans (by omega)
  rw [add_assoc, ← hN, ← hB]
  obtain ⟨m₁, e₁, a0, a1, an, av, ar⟩ := exec_saveTwo (B := B) hN (hm 0) (hm 1) (hm 2) (by omega)
    (by omega)
  have hm₁ := e₁.bounded hmB
  obtain ⟨m₂, t₂, e₂, ht₂, u, L, hL, b3, b22, -⟩ := exec_main (B := B) (h := 3) hn2
    (V := V) (W := W) (m := m₁) (N := N) (K := K) hN (by norm_num) hm₁ (by rw [a0]; omega)
    (by rw [a1]; omega) an av (fun i hi => by
      rw [ar _ (by omega) (by omega), hm, add_comm 3 i]
      rfl) hK (by omega)
  obtain ⟨m₃, t₃, e₃, ht₃, h0⟩ := exec_finishEqual (B := B) (by omega) m₂
  refine ⟨_, m₃, (Exec.seq e₁ (Exec.seq e₂ e₃)).haltsIn hmB, ?_, ?_, ?_⟩
  · have h2 : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    have h3 : N ^ 2 * 2 ≤ N ^ 2 * n := Nat.mul_le_mul_left _ hn2
    omega
  · rw [h0]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have key : (m₂ 3 = 0 ∧ m₂ 22 = 0) ↔
        bandMk n (FreeGroup.mk V) = bandMk n (FreeGroup.mk W) := by
      rw [b3, b22, Nat.cast_eq_zero, List.length_eq_zero_iff]
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨rfl, rfl⟩
        exact inv_mul_eq_one.1 (by simpa using hL.2.2)
      · rw [h, inv_mul_cancel] at hL
        exact isLeftCanonicalForm_band_unique hn2 hL ⟨by simp, List.IsChain.nil, by simp⟩
    rw [← key, h0]
    split_ifs with h <;> simp [h]

end FurtherTheorems.BandWordProblem
