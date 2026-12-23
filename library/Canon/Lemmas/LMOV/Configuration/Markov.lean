/-
The last position of a configuration: cumulants.
-/
import Canon.Lemmas.LMOV.Configuration.Markov.Trace
import Canon.Lemmas.LMOV.Configuration.Markov.Value
import Canon.Lemmas.LMOV.Configuration.Ordinary
import Canon.Lemmas.LMOV.Configuration.Validity
import Canon.Lemmas.LMOV.Cumulant.Recursion

/-!
# Removing the last position

What removing the last position does to the cumulants, when no letter or one letter meets it.  A
position met by no letter is a split unknot or a circle.  A kink on a strand gives the framing; a
kink on a marked class gives the framing and an error term, in which this class is drawn as single
strands.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.khat_free_of_notMem`, `khat_free_of_forall_ne`,
  `khat_free_singleton`, `khat_free_mul`.
* `LMOV.Configuration.Config.khat_kink_of_notMem`, `khat_kink_ordinary`, `khat_kink_marked`.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB

variable {C : Config} {R : Type*} [CommRing R] {P : Setting R}
  {ys ym : Hk P.s (P.n + P.n)} {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n}
  {N m : ℕ} {A : Finset ℕ} {u v : List (ℕ × Bool)} {σ : Bool}

/-- A factor of the values of the sublinks with one class passes to the cumulant. -/
theorem cumulant_eq_mul_of_mem {V V' : Finset ℕ → R} {a : ℕ} {c : R}
    (h : ∀ B ⊆ A, V B = (if a ∈ B then c else 1) * V' B) :
    Cumulant.cumulant V A = (if a ∈ A then c else 1) * Cumulant.cumulant V' A := by
  have e : ∀ B : Finset ℕ, (∏ x ∈ B, if x = a then c else (1 : R)) = if a ∈ B then c else 1 :=
    fun B => Finset.prod_ite_eq' B a fun _ => c
  rw [← e A, ← Cumulant.cumulant_prod_mul]
  exact Cumulant.cumulant_congr fun B hB _ => by rw [h B hB, e B]

/-! ### A position met by no letter -/

/-- A position alone in a class that is not in the sublinks changes nothing. -/
theorem khat_free_of_notMem (hk : C.k = m + 1)
    (hN : C.strands P.n C.classes ≤ N) (hw : IsWordOn m C.word)
    (h : C.lab m ∉ A) : C.khat P N A = (C.dropTop C.word).khat P N A := by
  refine Cumulant.cumulant_congr fun B hB _ => ?_
  have hB' : C.lab m ∉ B := fun e => h (hB e)
  by_cases ha : ∃ q < m, C.lab q = C.lab m
  · rw [value_dropTop_unused hk hw ha, if_neg fun e => hB' e.1,
      show C.sizes P.n B m = 0 by simp [sizes, hB'], pow_zero, one_mul, one_mul]
  · rw [value_dropTop_alone hk hw (fun q hq e => ha ⟨q, hq, e⟩)
      (C.strands_le_strands_classes.trans hN), if_neg hB', one_mul]

/-- The values of the sublinks with a class that is one free position. -/
theorem value_insert_free (hk : C.k = m + 1) (hN : C.strands P.n C.classes ≤ N)
    (hw : IsWordOn m C.word) (hp : ∀ p < m, C.lab p ≠ C.lab m) {T : Finset ℕ}
    (hT : C.lab m ∉ T) :
    C.value P N (insert (C.lab m) T) = (if C.marked (C.lab m) = true then
      P.circle ^ P.n * Induced.family P.param P.n P.deco else P.circle) * C.value P N T := by
  rw [value_dropTop_alone hk hw hp (C.strands_le_strands_classes.trans hN),
    value_dropTop_alone hk hw hp (C.strands_le_strands_classes.trans hN),
    if_pos (Finset.mem_insert_self _ _), if_neg hT, one_mul]
  congr 1
  refine value_congr (C.dropTop C.word) P N fun p hp' => ?_
  rw [k_dropTop hk] at hp'
  exact ⟨fun h => (Finset.mem_insert.1 h).resolve_left (hp p hp'), Finset.mem_insert_of_mem⟩

/-- A split unknot kills the cumulant of more classes. -/
theorem khat_free_of_forall_ne (hk : C.k = m + 1)
    (hN : C.strands P.n C.classes ≤ N) (hw : IsWordOn m C.word)
    (h : C.lab m ∈ A) (hp : ∀ p < m, C.lab p ≠ C.lab m) (hne : A ≠ {C.lab m}) :
    C.khat P N A = 0 := by
  rw [khat, ← Finset.insert_erase h, Cumulant.cumulant_insert_of_mul (C.value_empty P N)
    (Finset.notMem_erase _ _) _
    fun T hT => value_insert_free hk hN hw hp fun e => Finset.notMem_erase _ A (hT e), if_neg]
  intro e
  exact hne (by rw [← Finset.insert_erase h, e, Finset.insert_empty])

/-- The decorated circle. -/
theorem khat_free_singleton (hL : P.HasLocal ys ym ya ya' yf yf')
    (hk : C.k = m + 1) (hN : C.strands P.n C.classes ≤ N)
    (hw : IsWordOn m C.word) (hp : ∀ p < m, C.lab p ≠ C.lab m)
    (hm : C.marked (C.lab m) = true) :
    C.khat P N {C.lab m} = ((P.v⁻¹ ^ P.n : Rˣ) : R) - ((P.v ^ P.n : Rˣ) : R) := by
  rw [khat, Cumulant.cumulant_singleton (C.value_empty P N)]
  have h := value_insert_free (P := P) hk hN hw hp (Finset.notMem_empty (C.lab m))
  rw [Finset.insert_empty, C.value_empty P N, if_pos hm, mul_one, hL.unknot] at h
  exact h

/-- A circle on a strand. -/
theorem khat_free_mul (hC : C.IsValid) (hk : C.k = m + 1) (hw : IsWordOn m C.word)
    (h : C.lab m ∈ A) {p : ℕ} (hp : p < m) (hpm : C.lab p = C.lab m) :
    C.khat P N A = P.circle * (C.dropTop C.word).khat P N A := by
  have hmk : ¬ C.marked (C.lab m) = true := fun hmk => by
    have hfix : wordPerm C.word m = m := wordPerm_eq_self hw le_rfl
    have h := hC.sameCycle m (by omega) p (by omega) hpm.symm hmk
    exact absurd (h.eq_of_left hfix) (by omega)
  rw [khat, khat, cumulant_eq_mul_of_mem (V' := (C.dropTop C.word).value P N) (a := C.lab m)
    (c := P.circle) fun B _ => ?_, if_pos h]
  rw [value_dropTop_unused hk hw ⟨p, hp, hpm⟩, if_neg fun e => hmk e.2, one_mul]
  congr 1
  by_cases hB : C.lab m ∈ B
  · rw [if_pos hB, show C.sizes P.n B m = 1 by simp [sizes, hk, hB, hmk], pow_one]
  · rw [if_neg hB, show C.sizes P.n B m = 0 by simp [sizes, hB], pow_zero]

/-! ### A position met by one letter -/

/-- The other position of the letter that meets the last position has the same class. -/
theorem exists_eq_of_kink (hC : C.IsValid) (hk : C.k = m + 1)
    (hw : C.word = u ++ (m - 1, σ) :: v) (hv : IsWordOn m v) :
    ∃ j, m = j + 1 ∧ C.lab (wordPerm u j) = C.lab m := by
  have hlt := hC.isWordOn (m - 1, σ) (by rw [hw]; simp)
  dsimp only at hlt
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  refine ⟨j, rfl, ?_⟩
  have e := hC.lab_perm (j + 1) (by omega)
  rw [hw, wordPerm_append, wordPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    wordPerm_eq_self hv le_rfl, Nat.add_sub_cancel, swapPos_apply, if_neg (by omega),
    if_pos rfl] at e
  exact e

/-- The values of the sublinks without the class of a kink. -/
theorem value_kink_of_notMem (hP : P.IsStandard) (hC : C.IsValid) (hk : C.k = m + 1)
    (hN : C.strands P.n C.classes ≤ N) (hw : C.word = u ++ (m - 1, σ) :: v) (hu : IsWordOn m u)
    (hv : IsWordOn m v) {B : Finset ℕ} (hB : C.lab m ∉ B) :
    C.value P N B = (C.dropTop (u ++ v)).value P N B := by
  obtain ⟨j, rfl, -⟩ := exists_eq_of_kink hC hk hw hv
  rw [Nat.add_sub_cancel] at hw
  rw [value_dropTop_once hP hk hC hN hw hu hv, if_neg fun e => hB e.1,
    show C.sizes P.n B (j + 1) = 0 by simp [sizes, hB], pow_zero, one_mul, one_mul,
    kinkTwist_of_le_one _ (Nat.zero_le _), slot_of_le _ _, map_one, map_one, mul_one]
  · rfl
  · exact (offset_mono _ (wordPerm_lt hu (Nat.lt_succ_self j)).le).trans
      ((offset_sizes_dropTop (w := u ++ v) hk le_rfl).trans_le
        ((offset_mono _ (by omega : j + 1 ≤ C.k)).trans (C.strands_le_strands_classes.trans hN)))

/-- A kink outside the sublinks changes nothing. -/
theorem khat_kink_of_notMem (hP : P.IsStandard) (hC : C.IsValid) (hk : C.k = m + 1)
    (hN : C.strands P.n C.classes ≤ N)
    (hw : C.word = u ++ (m - 1, σ) :: v) (hu : IsWordOn m u) (hv : IsWordOn m v)
    (h : C.lab m ∉ A) : C.khat P N A = (C.dropTop (u ++ v)).khat P N A :=
  Cumulant.cumulant_congr fun _ hB _ =>
    value_kink_of_notMem hP hC hk hN hw hu hv fun e => h (hB e)

/-- **A kink on a strand** gives the framing. -/
theorem khat_kink_ordinary (hP : P.IsStandard) (hC : C.IsValid) (hk : C.k = m + 1)
    (hN : C.strands P.n C.classes ≤ N)
    (hw : C.word = u ++ (m - 1, σ) :: v) (hu : IsWordOn m u) (hv : IsWordOn m v)
    (h : C.lab m ∈ A) (hm : C.marked (C.lab m) = false) :
    C.khat P N A = ((cond σ P.v⁻¹ P.v : Rˣ) : R) * (C.dropTop (u ++ v)).khat P N A := by
  rw [khat, khat, cumulant_eq_mul_of_mem (V' := (C.dropTop (u ++ v)).value P N) (a := C.lab m)
    (c := ((cond σ P.v⁻¹ P.v : Rˣ) : R)) fun B _ => ?_, if_pos h]
  by_cases hB : C.lab m ∈ B
  swap
  · rw [if_neg hB, one_mul, value_kink_of_notMem hP hC hk hN hw hu hv hB]
  obtain ⟨j, rfl, hlab⟩ := exists_eq_of_kink hC hk hw hv
  rw [Nat.add_sub_cancel] at hw
  have hj : wordPerm u j < C.k := by
    have := wordPerm_lt hu (Nat.lt_succ_self j)
    omega
  have hsz := C.offset_sizes_add_le (N := N) (n := P.n) (S := B)
    (C.strands_le_strands_classes.trans hN) hj
  rw [show C.sizes P.n B (wordPerm u j) = 1 by simp [sizes, hj, hlab, hB, hm]] at hsz
  rw [if_pos hB, value_dropTop_once hP hk hC hN hw hu hv, if_neg fun e => by simp [hm] at e,
    show C.sizes P.n B (j + 1) = 1 by simp [sizes, hk, hB, hm], pow_one, mul_one,
    kinkTwist_of_le_one _ le_rfl, slot_of_le _ _, map_one, map_one, mul_one]
  · rfl
  · rwa [offset_sizes_dropTop (w := u ++ v) hk (wordPerm_lt hu (Nat.lt_succ_self j)).le]

/-- **A kink on a marked class** in a sublink: the framing, and the error of the class. -/
theorem value_kink_marked (hP : P.IsStandard) (hL : P.HasLocal ys ym ya ya' yf yf')
    (hC : C.IsValid) (hk : C.k = m + 1) (hN : C.strands P.n C.classes ≤ N)
    (hw : C.word = u ++ (m - 1, σ) :: v) (hu : IsWordOn m u) (hv : IsWordOn m v)
    (hm : C.marked (C.lab m) = true) {B : Finset ℕ} (hB : C.lab m ∈ B) {f : ℕ} (hf : f < m)
    (hfl : C.lab f = C.lab m) (hfirst : ∀ q < f, C.lab q ≠ C.lab m) :
    C.value P N B = ((cond σ P.v⁻¹ P.v ^ P.n : Rˣ) : R) *
      ((C.dropTop (u ++ v)).value P N B + skeinE P.s P.n ^ 2 *
        (P.weight ^ (((C.dropTop (u ++ v)).positions (C.lab m)).card - 1) *
          (C.dropTop (u ++ v)).classTrace P N B (C.lab m) f (cond σ yf yf'))) := by
  set C' := C.dropTop (u ++ v) with hC'
  have hC'v : C'.IsValid := (hC.dropTop_once hk hw hu hv).1
  have hN' : C'.strands P.n B ≤ N := by
    have h1 := strands_eq_dropTop_add (w := u ++ v) (n := P.n) (S := B) hk
    have h2 := (C.strands_le_strands_classes (n := P.n) (S := B)).trans hN
    rw [← hC'] at h1
    omega
  have hf' : f < C'.k := by rw [hC', k_dropTop hk]; exact hf
  have hm' : C'.marked (C.lab m) = true := hm
  set ψ := C'.classTrace P N B (C.lab m) f with hψ
  have hkink : P.weight * ψ (kinkTwist P.s P.n σ * P.deco) =
      ψ P.deco + skeinE P.s P.n ^ 2 * ψ (cond σ yf yf') := by
    have htr := classTrace_comm hC'v hN' hB hm' hf' hfl
    cases σ
    · exact hL.kink_inv ψ htr
    · exact hL.kink ψ htr
  obtain ⟨j, rfl, hlab⟩ := exists_eq_of_kink hC hk hw hv
  rw [Nat.add_sub_cancel] at hw
  have hq : wordPerm u j < C'.k := by
    rw [hC', k_dropTop hk]
    exact wordPerm_lt hu (Nat.lt_succ_self j)
  rw [← weight_mul_classTrace_deco hN' hB hm' hf' hfl hfirst,
    value_dropTop_once hP hk hC hN hw hu hv, if_pos ⟨hB, hm⟩,
    C.sizes_marked (by omega) hB hm, ← hC',
    weightProd_eq_mul (C := C') hB hm' hf' hfl, ← hψ, Units.val_pow_eq_pow_val (cond σ P.v⁻¹ P.v)]
  have hs : C'.weightProd P (B \ {C.lab (j + 1)}) * P.circle ^ C'.strands P.n B *
      Induced.family P.param N (C'.decoProd P N B C'.firstPositions *
        slot _ _ N (offset (C'.sizes P.n B) (wordPerm u j)) (kinkTwist P.s P.n σ) *
          (crossHom P.s N (wordBraid N (u ++ v) (C'.sizes P.n B)) : Hk P.s N)) =
      ψ (kinkTwist P.s P.n σ * P.deco) :=
    classTrace_slot hC'v hN' hB hm' hf' hfl hfirst hq hlab _
  linear_combination
    ((cond σ P.v⁻¹ P.v : Rˣ) : R) ^ P.n *
        P.weight ^ ((C'.positions (C.lab (j + 1))).card - 1) * hkink +
      ((cond σ P.v⁻¹ P.v : Rˣ) : R) ^ P.n * P.weight *
        P.weight ^ ((C'.positions (C.lab (j + 1))).card - 1) * hs

/-- **A kink on a marked class** gives the framing and an error term. -/
theorem khat_kink_marked (hP : P.IsStandard) (hL : P.HasLocal ys ym ya ya' yf yf')
    (hC : C.IsValid) (hk : C.k = m + 1) (hN : C.strands P.n C.classes ≤ N) (hA : A ⊆ C.classes)
    (hw : C.word = u ++ (m - 1, σ) :: v) (hu : IsWordOn m u) (hv : IsWordOn m v)
    (h : C.lab m ∈ A) (hm : C.marked (C.lab m) = true) :
    ∃ E, C.IsErrorTerm P N (C.markedCount A - 1) E ∧ (yf = 0 → yf' = 0 → E = 0) ∧
      C.khat P N A = ((cond σ P.v⁻¹ P.v ^ P.n : Rˣ) : R) *
        ((C.dropTop (u ++ v)).khat P N A + skeinE P.s P.n ^ 2 * E) := by
  classical
  set C' := C.dropTop (u ++ v) with hC'
  set a := C.lab m with ha
  set S := A.erase a with hS
  have hex : ∃ q, q < m ∧ C.lab q = a := by
    obtain ⟨j, hj, hlab⟩ := exists_eq_of_kink hC hk hw hv
    exact ⟨_, wordPerm_lt hu (show j < m by omega), hlab⟩
  set f := Nat.find hex with hf
  obtain ⟨hfm, hfl⟩ := Nat.find_spec hex
  have hfirst : ∀ q < f, C.lab q ≠ a := fun q hq e => Nat.find_min hex hq ⟨by omega, e⟩
  set w' := P.weight ^ ((C'.positions a).card - 1) with hw'
  -- the values with another element on the class
  let V : Hk P.s P.n → Finset ℕ → R := fun y T =>
    if a ∈ T then w' * C'.classTrace P N T a f y else C'.value P N T
  have hV0 : ∀ y, V y ∅ = 1 := fun y => (if_neg (Finset.notMem_empty a)).trans (C'.value_empty P N)
  have hVS : ∀ y, ∀ T ⊆ S, V y T = C'.value P N T := fun y T hT =>
    if_neg fun e => Finset.notMem_erase a A (hT e)
  let E : Hk P.s P.n → R := fun y => Cumulant.cumulant (V y) A
  have hE0 : E 0 = 0 := by
    show Cumulant.cumulant (V 0) A = 0
    rw [← Finset.insert_erase h, Cumulant.cumulant_insert_of_mul (hV0 0)
      (Finset.notMem_erase _ _) 0 fun T _ => by
        show (if a ∈ insert a T then _ else _) = _
        rw [if_pos (Finset.mem_insert_self a T), map_zero, mul_zero, zero_mul]]
    split_ifs <;> rfl
  have hkhat : C.khat P N A = ((cond σ P.v⁻¹ P.v ^ P.n : Rˣ) : R) *
      (C'.khat P N A + skeinE P.s P.n ^ 2 * E (cond σ yf yf')) := by
    show Cumulant.cumulant (C.value P N) A = _ * (Cumulant.cumulant (C'.value P N) A +
      _ * Cumulant.cumulant (V _) A)
    rw [mul_add, ← mul_assoc, ← Finset.insert_erase h]
    refine Cumulant.cumulant_insert_linear (C.value_empty P N) (Finset.notMem_erase _ _) _ _
      (fun T hT => (value_kink_of_notMem hP hC hk hN hw hu hv fun e =>
        Finset.notMem_erase a A (hT e)).symm)
      (fun T hT => (hVS _ T hT).trans (value_kink_of_notMem hP hC hk hN hw hu hv fun e =>
        Finset.notMem_erase a A (hT e)).symm) fun T _ => ?_
    rw [value_kink_marked hP hL hC hk hN hw hu hv hm (Finset.mem_insert_self a T) hfm hfl hfirst,
      ← hC', ← ha, show V (cond σ yf yf') (insert a T) = w' * _ from
        if_pos (Finset.mem_insert_self a T)]
    ring
  by_cases hn : P.n = 0
  · refine ⟨0, Submodule.zero_mem _, fun _ _ => rfl, ?_⟩
    have he : skeinE P.s P.n = 0 := by simp [skeinE, hn]
    rw [hkhat, he]
    ring
  refine ⟨E (cond σ yf yf'), ?_, fun e₁ e₂ => by rw [e₁, e₂, Bool.cond_self, hE0], hkhat⟩
  obtain ⟨L, hL', hy⟩ := exists_wordsElt_eq P.s (cond σ yf yf')
  rw [← hy]
  clear hy hkhat
  induction L with
  | nil =>
    rw [show wordsElt P.s P.n ([] : List (R × List (ℕ × Bool))) = 0 from rfl, hE0]
    exact Submodule.zero_mem _
  | cons rx L ih =>
    have hlin : E (wordsElt P.s P.n (rx :: L)) =
        rx.1 * E (wordElt P.s P.n rx.2) + 1 * E (wordsElt P.s P.n L) := by
      show Cumulant.cumulant _ A = _ * Cumulant.cumulant _ A + _ * Cumulant.cumulant _ A
      rw [← Finset.insert_erase h]
      refine Cumulant.cumulant_insert_linear (hV0 _) (Finset.notMem_erase _ _) _ _
        (fun T hT => (hVS _ T hT).trans (hVS _ T hT).symm)
        (fun T hT => (hVS _ T hT).trans (hVS _ T hT).symm) fun T _ => ?_
      simp only [V, if_pos (Finset.mem_insert_self a T), wordsElt, List.map_cons, List.sum_cons,
        map_add, map_smul, smul_eq_mul]
      ring
    rw [hlin, one_mul, ← smul_eq_mul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (ih fun r hr => hL' r (List.mem_cons_of_mem _ hr))
    -- the class drawn as single strands
    have hC'v : C'.IsValid := (hC.dropTop_once hk hw hu hv).1
    have hcl : C'.classes = C.classes := classes_dropTop hk ⟨f, hfm, hfl⟩
    have hf' : f < C'.k := by rw [hC', k_dropTop hk]; exact hfm
    have hT : ({a} ∩ C'.markedClasses).Nonempty :=
      ⟨a, Finset.mem_inter.2 ⟨Finset.mem_singleton_self a,
        Finset.mem_filter.2 ⟨hcl ▸ hA h, hm⟩⟩⟩
    have hT' : ({a} ∩ C'.classes).Nonempty :=
      hT.mono (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
    have hnc : C'.IsNewClass {a} a := fun p _ _ => Finset.mem_singleton_self a
    have hsw : C'.JoinsIn {a} [] := fun l hl => absurd hl List.not_mem_nil
    have hword : IsWordOn C'.k (u ++ v) := hC'v.isWordOn
    have hparts : C'.parts P.n {a} f = P.n := by
      simp [parts, hf', show C'.lab f = a from hfl, show C'.marked a = true from hm]
    have hoff : offset (C'.parts P.n {a}) f + P.n = offset (C'.parts P.n {a}) (f + 1) := by
      rw [offset_succ, hparts]
    have hTf : ∀ p, f ≤ p → p < f + 1 → C'.lab p ∈ ({a} : Finset ℕ) := fun p h1 h2 => by
      rw [show p = f by omega]
      exact Finset.mem_singleton.2 hfl
    have hx : IsWordOn P.n rx.2 := hL' rx List.mem_cons_self
    set x := rx.2.map fun l : ℕ × Bool => (offset (C'.parts P.n {a}) f + l.1, l.2)
    have hxj : (C'.ordinary P.n {a} a [] [] (u ++ v)).JoinsIn {a} x :=
      joinsIn_shift (l := 1) hf' hTf hoff hx
    set D := C'.ordinary P.n {a} a x [] (u ++ v) with hD
    have hN' : C'.strands P.n C'.classes ≤ N := by
      have h1 := strands_eq_dropTop_add (w := u ++ v) (n := P.n) (S := C.classes) hk
      rw [← hC', ← hcl] at h1
      rw [← hcl] at hN
      omega
    have hval : ∀ B : Finset ℕ, V (wordElt P.s P.n rx.2) B =
        (if a ∈ B then w' else 1) * D.value P N B := fun B => by
      show (if a ∈ B then _ else _) = _
      by_cases hB : a ∈ B
      · have hB' : B ∪ {a} = B := Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hB)
        have hNB : C'.strands P.n B ≤ N := (C'.strands_le_strands_classes).trans hN'
        rw [if_pos hB, if_pos hB, classTrace_apply (offset_add_le_of_marked hNB hf'
          (show C'.lab f ∈ B from (show C'.lab f = a from hfl) ▸ hB)
          (show C'.marked (C'.lab f) = true from (show C'.lab f = a from hfl) ▸ hm)), hD,
          value_ordinary_shift P hsw hnc hword hf' hTf hoff hx hB (hB'.symm ▸ hNB), hB']
        rfl
      · rw [if_neg hB, if_neg hB, one_mul]
        exact (value_ordinary_of_notMem P hsw hnc rfl hword hxj hB
          (Finset.disjoint_singleton_right.2 hB) ((C'.strands_le_strands_classes).trans hN')).symm
    show Cumulant.cumulant (V _) A ∈ Submodule.span R (C.errorSet P N (C.markedCount A - 1))
    rw [cumulant_eq_mul_of_mem fun B _ => hval B, if_pos h, ← smul_eq_mul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hclD : D.classes = C.classes := by
      rw [hD, classes_ordinary (Nat.pos_of_ne_zero hn) hT', hcl]
      ext c
      by_cases hc : c = a
      · simp [hc, hA h]
      · simp [hc]
    refine ⟨D, A, isValid_ordinary hC'v hsw hnc hxj, ?_, ?_, hclD.symm ▸ hA,
      ⟨a, h, if_pos rfl⟩, ?_, rfl⟩
    · refine (markedPositions_ordinary_lt hnc hT).trans_le ?_
      rw [markedPositions, markedPositions, k_dropTop hk, hk]
      exact Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.range_subset_range.2 (Nat.le_succ m)))
    · rw [hD, strands_classes_ordinary (Nat.pos_of_ne_zero hn) hnc hT']
      exact hN'
    · have e : (A.filter fun c => D.marked c = true) =
          (A.filter fun c => C.marked c = true).erase a := by
        ext c
        have hDm : D.marked c = if c = a then false else C.marked c := rfl
        rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, hDm]
        by_cases hc : c = a <;> simp [hc]
      rw [e, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨h, hm⟩)]
      rfl

end LMOV.Configuration.Config
