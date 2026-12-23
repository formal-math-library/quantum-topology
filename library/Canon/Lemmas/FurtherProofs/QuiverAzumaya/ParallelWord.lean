import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Cable
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.WordSums

/-!
# Parallel words at a root of unity

All of `ℓ` strands go the same way through a quiver. At a root of unity of order `ℓ` the entries of
this word at equal ends are those of the product of the matrices that belong to the single letters,
for example of the `ℓ`-th powers of the entries for an arrow between different vertices.

* `FurtherProofs.QuiverAzumaya.vecMul_strandBraid_apply`: rows, braided.
* `FurtherProofs.QuiverAzumaya.vecMul_cabled`: a symmetric row against a cabled letter.
* `FurtherProofs.QuiverAzumaya.prod_cabled`: the parallel word.
* `FurtherProofs.QuiverAzumaya.cabled_edge`: the matrix of an arrow between different vertices.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

section Strands

variable {k : Type*} [Field k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {V : Type*} [Fintype V]
  [DecidableEq V] {d : V → ℕ} {n : ℕ}

/-- A row of the basis vectors on the strands, braided. -/
theorem vecMul_strandBraid_apply (s : Bool) {i : ℕ} (h : i + 1 < n)
    (w : (Fin n → Σ v, Fin (d v)) → B) (J : Fin n → Σ v, Fin (d v)) :
    (w ᵥ* strandBraid q B d n s i) J =
      (if J ⟨i, by omega⟩ = J ⟨i + 1, h⟩ then (0 : k) else 1) •
          w (J ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) +
        stayCoeff q s (J ⟨i, by omega⟩) (J ⟨i + 1, h⟩) • w J := by
  have e : ∀ K, strandBraid q B d n s i K J =
      (if K ⟨i, by omega⟩ = K ⟨i + 1, h⟩ then (0 : k) else 1) •
          (if K = J ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ then (1 : B) else 0) +
        stayCoeff q s (K ⟨i, by omega⟩) (K ⟨i + 1, h⟩) • (if K = J then (1 : B) else 0) := by
    intro K
    have := strandBraid_mul_apply q s h (1 : Matrix _ _ B) K J
    rw [Matrix.mul_one, Matrix.one_apply, Matrix.one_apply] at this
    rw [this]
    congr 2
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      funext x
      simp
    · rintro rfl
      funext x
      simp
  simp only [Matrix.vecMul, dotProduct, e, mul_add, mul_smul_comm, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [if_congr eq_comm rfl rfl]

/-- The basis vectors of the vertices in a linear order that refines those of the vertices. -/
abbrev basisOrder (d : V → ℕ) : LinearOrder (Σ v, Fin (d v)) :=
  LinearOrder.lift' (fun a => toLex ((Fintype.equivFin V a.1 : ℕ), (a.2 : ℕ))) fun a b h => by
    have h1 := congrArg (fun x => (ofLex x).1) h
    have h2 := congrArg (fun x => (ofLex x).2) h
    exact basis_eq_iff.2 ⟨(Fintype.equivFin V).injective (Fin.ext h1), h2⟩

/-- Basis vectors in this order do not stay in their places. -/
theorem stayCoeff_eq_zero {a b : Σ v, Fin (d v)} (h : (basisOrder d).lt a b) :
    stayCoeff q true a b = 0 := by
  have h' : toLex ((Fintype.equivFin V a.1 : ℕ), (a.2 : ℕ)) <
      toLex ((Fintype.equivFin V b.1 : ℕ), (b.2 : ℕ)) := h
  rw [Prod.Lex.toLex_lt_toLex] at h'
  by_cases h1 : a.1 = b.1
  · have h2 : (a.2 : ℕ) < b.2 := (h'.resolve_left (by simp only [h1, lt_irrefl, not_false_iff])).2
    rw [stayCoeff, if_pos h1, if_neg h2.ne, if_pos rfl, if_neg h2.not_gt]
  · exact if_neg h1

/-- The columns of a cabled letter at equal ends. -/
theorem strandBraid_mul_cabled_apply {P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B}
    (hP : IsSelfExchange q P) {i : ℕ} (hi : i < n) (I : Fin (n + 1) → Σ v, Fin (d v))
    (y : Σ v, Fin (d v)) :
    (strandBraid q B d (n + 1) true i * cabled q n P) I (fun _ => y) =
      (q : k) • cabled q n P I fun _ => y := by
  rw [strandBraid_mul_cabled hP hi]
  have h := vecMul_strandBraid_apply q true (n := n + 1) (i := n - 1 - i) (by omega)
    (cabled q n P I) fun _ => y
  rw [if_pos rfl, zero_smul, zero_add, stayCoeff, if_pos rfl, if_pos rfl, if_pos rfl] at h
  exact h

/-- A `q`-symmetric row against the cabled letter, at equal ends. -/
theorem vecMul_cabled (hq : IsPrimitiveRoot (q : k) (n + 1)) (hn : Odd (n + 1))
    {P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B} (hP : IsSelfExchange q P)
    {w : (Fin (n + 1) → Σ v, Fin (d v)) → B}
    (hw : ∀ i < n, w ᵥ* strandBraid q B d (n + 1) true i = (q : k) • w) (y : Σ v, Fin (d v)) :
    (w ᵥ* cabled q n P) (fun _ => y) =
      ∑ x, w (fun _ => x) * cabled q n P (fun _ => x) fun _ => y := by
  let _ : LinearOrder (Σ v, Fin (d v)) := basisOrder d
  refine sum_eq_sum_const (hq.pow_of_coprime 2 hn.coprime_two_left) n.succ_pos
    (fun I => w I * cabled q n P I fun _ => y) fun I i hi hI => ?_
  have h0 := stayCoeff_eq_zero q hI
  have h1 := congrFun (hw i (by omega)) I
  have h2 := strandBraid_mul_cabled_apply q hP (i := i) (by omega) I y
  rw [vecMul_strandBraid_apply q true hi, if_neg hI.ne, h0, zero_smul, add_zero, one_smul] at h1
  rw [strandBraid_mul_apply q true hi, if_neg hI.ne, h0, zero_smul, add_zero, one_smul] at h2
  rw [h1, h2, Pi.smul_apply, smul_mul_smul_comm, pow_two]

/-- A letter between different vertices goes up through strands that rest. -/
theorem up_mul_apply {ι : Type*} {x z : Σ v, Fin (d v)} (h : z.1 ≠ x.1) {m : ℕ} (hm : m < n + 1)
    (Z : Matrix (Fin (n + 1) → Σ v, Fin (d v)) ι B) (I : Fin (n + 1) → Σ v, Fin (d v))
    (hI : ∀ i : Fin (n + 1), (i : ℕ) ≤ m → I i = x) (J : ι) :
    (up (strandBraid q B d (n + 1) true) m * Z) (Function.update I 0 z) J =
      Z (Function.update I ⟨m, hm⟩ z) J := by
  induction m generalizing Z with
  | zero => rw [up, Matrix.one_mul]; rfl
  | succ m ih =>
    have hne : (⟨m + 1, hm⟩ : Fin (n + 1)) ≠ ⟨m, by omega⟩ := fun e => by simp at e
    have hzx : z ≠ x := fun e => h (congrArg Sigma.fst e)
    rw [up, Matrix.mul_assoc, ih (by omega) _ fun i hi => hI i (by omega),
      strandBraid_mul_apply q true hm, Function.update_self, Function.update_of_ne hne,
      hI _ le_rfl, if_neg hzx, one_smul, stayCoeff, if_neg h, zero_smul, add_zero,
      Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
    refine congrArg (fun I => Z (Function.update I _ z) J) (funext fun i => ?_)
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [hI _ le_rfl, hI _ (by rw [h1]; exact m.le_succ)]
    · rw [hI _ (Nat.le_succ m), hI _ (by rw [h2])]
    · rfl

/-- An arrow between different vertices on the first strands: the powers of the entries. -/
theorem cable_block_apply {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {x y : Σ v, Fin (d v)} {m : ℕ} (hm : m ≤ n + 1) {I J : Fin (n + 1) → Σ v, Fin (d v)}
    (hI : ∀ i : Fin (n + 1), (i : ℕ) < m → I i = x)
    (hJ : ∀ i : Fin (n + 1), (i : ℕ) < m → J i = y) :
    cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 (block X)) m I J =
      if ∀ i : Fin (n + 1), m ≤ i → I i = J i then block X x y ^ m else 0 := by
  induction m generalizing I with
  | zero =>
    rw [cable, Matrix.one_apply, pow_zero]
    exact if_congr ⟨fun h i _ => h ▸ rfl, fun h => funext fun i => h i (Nat.zero_le _)⟩ rfl rfl
  | succ m ih =>
    rw [cable_succ' (n := n + 1) (fun i j h _ => commute_strandBraid q true true h)
      (fun i h _ => commute_single_strandBraid q _ true h) (by omega), single_mul_apply,
      hI 0 (Nat.succ_pos m)]
    have key : ∀ z, block X x z * (up (strandBraid q B d (n + 1) true) m *
        cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 (block X)) m)
          (Function.update I 0 z) J =
        if z = y then block X x y * (if ∀ i : Fin (n + 1), m + 1 ≤ i → I i = J i then
          block X x y ^ m else 0) else 0 := fun z => by
      by_cases hz : x.1 = r ∧ z.1 = c
      · rw [up_mul_apply q (by rw [hz.1, hz.2]; exact hrc.symm) (by omega) _ _
          (fun i hi => hI i (by omega)), ih (by omega) (fun i hi => ?_) fun i hi => hJ i (by omega)]
        · have hm' := hJ ⟨m, by omega⟩ m.lt_succ_self
          by_cases hzy : z = y
          · subst hzy
            rw [if_pos rfl]
            refine congrArg (_ * ·) (if_congr ⟨fun h i hi => ?_, fun h i hi => ?_⟩ rfl rfl)
            · have := h i (by omega)
              rwa [Function.update_of_ne fun e => by simp [e] at hi] at this
            · rcases eq_or_ne i ⟨m, by omega⟩ with h' | hne
              · rw [h', Function.update_self, hm']
              · rw [Function.update_of_ne hne]
                exact h i (Nat.lt_of_le_of_ne hi fun e => hne (Fin.ext e.symm))
          · rw [if_neg hzy, if_neg, mul_zero]
            intro h
            have := h ⟨m, by omega⟩ le_rfl
            rw [Function.update_self, hm'] at this
            exact hzy this
        · rw [Function.update_of_ne fun e => by simp [e] at hi]
          exact hI i (by omega)
      · have h0 : block X x z = 0 := dif_neg hz
        rw [h0, zero_mul]
        split_ifs with hzy
        · rw [← hzy, h0, zero_mul]
        · rw [← hzy, h0, zero_mul]
        · rfl
    rw [Finset.sum_congr rfl fun z _ => key z, Finset.sum_ite_eq' , if_pos (Finset.mem_univ _)]
    split_ifs
    · exact (pow_succ' _ _).symm
    · exact mul_zero _

/-- An arrow between different vertices: the powers of the entries. -/
theorem cabled_edge {r c : V} (hrc : r ≠ c) {X : Matrix (Fin (d r)) (Fin (d c)) B}
    (x y : Σ v, Fin (d v)) :
    cabled q n (block X) (fun _ => x) (fun _ => y) = block (X.map (· ^ (n + 1))) x y := by
  refine (cable_block_apply q hrc le_rfl (fun _ _ => rfl) fun _ _ => rfl).trans ?_
  rw [if_pos fun i hi => absurd i.2 (Nat.not_lt.2 hi)]
  by_cases h : x.1 = r ∧ y.1 = c
  · have e : ∀ Y : Matrix (Fin (d r)) (Fin (d c)) B, block Y x y =
        Y (Fin.cast (congrArg d h.1) x.2) (Fin.cast (congrArg d h.2) y.2) := fun _ => dif_pos h
    rw [e, e, Matrix.map_apply]
  · have e : ∀ Y : Matrix (Fin (d r)) (Fin (d c)) B, block Y x y = 0 := fun _ => dif_neg h
    rw [e, e, zero_pow n.succ_ne_zero]

/-- The rows of a word of cabled letters at equal ends are `q`-symmetric. -/
theorem prod_cabled_vecMul {L : Type*} {P : L → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B}
    (hP : ∀ a, IsSelfExchange q (P a)) (p : List L) (x : Σ v, Fin (d v)) {i : ℕ} (hi : i < n) :
    (p.map fun a => cabled q n (P a)).prod (fun _ => x) ᵥ* strandBraid q B d (n + 1) true i =
      (q : k) • (p.map fun a => cabled q n (P a)).prod fun _ => x := by
  induction p using List.reverseRecOn generalizing i with
  | nil =>
    funext J
    rw [List.map_nil, List.prod_nil, vecMul_strandBraid_apply q true (by omega), Pi.smul_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases h : (fun _ => x) = J
    · subst h
      rw [if_pos rfl, zero_smul, zero_add, stayCoeff, if_pos rfl, if_pos rfl, if_pos rfl]
    · have h' : (fun _ => x) ≠ J ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := fun e =>
        h <| funext fun j => by
          have := congrFun e (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ j)
          rwa [Function.comp_apply, Equiv.swap_apply_self] at this
      rw [if_neg h, if_neg h', smul_zero, smul_zero, smul_zero, add_zero]
  | append_singleton p a ih =>
    have h := strandBraid_mul_cabled (n := n) (hP a) (i := n - 1 - i) (by omega)
    rw [show n - 1 - (n - 1 - i) = i by omega] at h
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Matrix.mul_apply_eq_vecMul, Matrix.vecMul_vecMul, ← h, ← Matrix.vecMul_vecMul,
      ih (i := n - 1 - i) (by omega), Matrix.smul_vecMul]

/-- **The parallel word.** -/
theorem prod_cabled (hq : IsPrimitiveRoot (q : k) (n + 1)) (hn : Odd (n + 1)) {L : Type*}
    {P F : L → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B} (hP : ∀ a, IsSelfExchange q (P a))
    (hF : ∀ a x y, cabled q n (P a) (fun _ => x) (fun _ => y) = F a x y)
    (p : List L) (x y : Σ v, Fin (d v)) :
    (p.map fun a => cabled q n (P a)).prod (fun _ => x) (fun _ => y) = (p.map F).prod x y := by
  induction p using List.reverseRecOn generalizing y with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Matrix.one_apply,
      Matrix.one_apply]
    exact if_congr ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩ rfl rfl
  | append_singleton p a ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Matrix.mul_apply_eq_vecMul, vecMul_cabled q hq hn (hP a) fun i hi =>
        prod_cabled_vecMul q hP p x hi, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [ih, hF]

end Strands

end FurtherProofs.QuiverAzumaya
