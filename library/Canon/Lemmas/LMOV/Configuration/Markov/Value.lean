/-
The last position of a configuration: values.
-/
import Canon.Lemmas.Hecke.BlockTrace
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.LMOV.Configuration.Moves

/-!
# The last position of a configuration

When the last position is met by no letter, or by one letter only, the value of a sublink is that
of the configuration without it: times the circle, times the value of the decorated circle, or
times the framing with the full twist of the bundle at the other position of the letter.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.value_dropTop_unused`,
  `LMOV.Configuration.Config.value_dropTop_alone`.
* `LMOV.Configuration.Config.value_dropTop_once`.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.Induced

section Tower

variable {R : Type*} [CommRing R] {a b : R}

/-- The trace of an added cycle of `m - q + 1` strands. -/
theorem family_incl_mul_cw (p : R) (q m : ℕ) (hq : q ≤ m) (y : HeckeAlgebraB R a b q) :
    family p (m + 1) (incl a b (hq.trans (Nat.le_succ m)) y * cw m q) =
      family p q y * p ^ (m - q) := by
  induction m, hq using Nat.le_induction with
  | base => rw [cw_of_le le_rfl, mul_one, family_incl, Nat.sub_self, pow_zero, mul_one]
  | succ m hq ih =>
    rw [cw_succ_eq hq, ← mul_assoc, up,
      ← incl_incl a b (hq.trans (Nat.le_succ m)) (Nat.le_succ (m + 1)) y, ← map_mul,
      gen_of_lt (Nat.lt_succ_self m)]
    have h := family_mid p m (incl a b (hq.trans (Nat.le_succ m)) y * cw m q) 1
    rw [map_one, mul_one, mul_one] at h
    refine h.trans ?_
    rw [ih, Nat.succ_sub hq, pow_succ]
    ring

/-- The trace of two elements side by side is the product of their traces. -/
theorem family_incl_mul_slot (p : R) {o l N : ℕ} (h : o + l ≤ N) (x : HeckeAlgebraB R a b o)
    (y : HeckeAlgebraB R a b l) :
    family p N (incl a b (show o ≤ N by omega) x * slot a b N o y) =
      family p o x * family p l y := by
  rw [slot_of_le a b h, ← incl_incl a b (Nat.le_add_right o l) h x, ← map_mul,
    compatible_of_succ a b (family p) (family_incl p) h]
  exact map_incl_mul_shift_of_blocks (μ := LinearMap.mul R R) (e := (1 : R))
    (A := fun j => p ^ j) (τ := family p) mul_assoc mul_one (family_one p 0)
    (fun n x y => family_comm p n x y) (fun q m hq z => family_incl_mul_cw p q m hq z) o l x y

end Tower

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The full twist of a kink of the sign `σ`. -/
def kinkTwist (r : ℕ) : Bool → Hk s r
  | true => (bundleTwist s r : Hk s r)
  | false => ((bundleTwist s r)⁻¹ : (Hk s r)ˣ)

/-- At most one strand has no twist. -/
theorem kinkTwist_of_le_one {r : ℕ} (h : r ≤ 1) (σ : Bool) : kinkTwist s r σ = 1 := by
  have e : bundleTwist s r = 1 := by
    rw [bundleTwist, show r - 1 = 0 by omega, Garside.ascProd_zero, map_one, one_pow]
  cases σ <;> simp [kinkTwist, e]

/-- The Markov move of a bundle among the strands of a larger algebra. -/
theorem family_mul_slot_crossPair (p : R) (σ : Bool) {o r M N : ℕ} (hM : o + r = M)
    (hN : o + (r + r) ≤ N) (x y : Hk s M) :
    family p N (incl _ _ (show M ≤ N by omega) x *
        slot _ _ N o (Configuration.Flip.crossPair s (r + r) r r σ) *
          incl _ _ (show M ≤ N by omega) y) =
      cond σ (crossValue s p) (crossInvValue s p) ^ r *
        family p N (incl _ _ (show M ≤ N by omega) x * slot _ _ N o (kinkTwist s r σ) *
          incl _ _ (show M ≤ N by omega) y) := by
  rw [← incl_slot (show o + r ≤ M by omega) (show M ≤ N by omega) (kinkTwist s r σ), ← map_mul,
    ← map_mul, compatible_of_succ _ _ (family p) (family_incl p)]
  cases σ
  · exact family_mul_slot_bundleCross_inv s p hM hN x y
  · exact family_mul_slot_bundleCross s p hM hN x y

end LMOV.Congruence

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB Braid

variable {R : Type*} [CommRing R] {P : Setting R}

/-- The circle times a crossing value is the framing. -/
theorem Setting.IsStandard.circle_mul_cond (hP : P.IsStandard) (σ : Bool) :
    P.circle * cond σ (crossValue P.s P.param) (crossInvValue P.s P.param) =
      ((cond σ P.v⁻¹ P.v : Rˣ) : R) := by
  have h : P.circle * crossValue P.s P.param = ((P.v⁻¹ : Rˣ) : R) := by
    refine hP.isUnit_one_sub.mul_right_cancel ?_
    rw [crossValue, mul_assoc, mul_assoc, hP.param_mul, Units.inv_mul_cancel_left, hP.circle_mul,
      mul_sub, mul_one, sq, Units.inv_mul_cancel_left]
  cases σ
  · rw [cond_false, cond_false, crossInvValue, mul_sub, h, hP.circle_mul, sub_sub_cancel]
  · exact h

namespace Config

variable {C : Config} {m n N : ℕ} {w : List (ℕ × Bool)} {S : Finset ℕ}

/-- The sizes without the last position. -/
theorem sizes_dropTop (hk : C.k = m + 1) (p : ℕ) :
    (C.dropTop w).sizes n S p = if p < m then C.sizes n S p else 0 := by
  simp only [sizes, dropTop, hk, Nat.add_sub_cancel]
  by_cases h : p < m
  · simp [h, show p < m + 1 by omega]
  · simp [h]

/-- The offsets without the last position. -/
theorem offset_sizes_dropTop (hk : C.k = m + 1) {p : ℕ} (hp : p ≤ m) :
    offset ((C.dropTop w).sizes n S) p = offset (C.sizes n S) p :=
  offset_congr fun q hq => by rw [sizes_dropTop hk, if_pos (by omega)]

/-- The positions without the last. -/
theorem k_dropTop (hk : C.k = m + 1) : (C.dropTop w).k = m := by
  simp [dropTop, hk]

/-- The strands below the last position. -/
theorem strands_dropTop (hk : C.k = m + 1) :
    (C.dropTop w).strands n S = offset (C.sizes n S) m := by
  show offset _ (C.dropTop w).k = _
  rw [k_dropTop hk, offset_sizes_dropTop hk le_rfl]

/-- The strands of the last position and the others. -/
theorem strands_eq_dropTop_add (hk : C.k = m + 1) :
    C.strands n S = (C.dropTop w).strands n S + C.sizes n S m := by
  rw [strands_dropTop hk]
  show offset _ C.k = _
  rw [hk, offset_succ]

/-- The classes below the last position. -/
theorem classes_eq_insert (hk : C.k = m + 1) :
    C.classes = insert (C.lab m) (C.dropTop w).classes := by
  rw [classes, hk, Finset.range_add_one, Finset.image_insert, classes, k_dropTop hk]
  rfl

/-- The last position adds no class when its class occurs below. -/
theorem classes_dropTop (hk : C.k = m + 1) (ha : ∃ q < m, C.lab q = C.lab m) :
    (C.dropTop w).classes = C.classes := by
  rw [classes_eq_insert (w := w) hk, Finset.insert_eq_self.2]
  obtain ⟨q, hq, e⟩ := ha
  exact Finset.mem_image.2 ⟨q, Finset.mem_range.2 (by rw [k_dropTop hk]; exact hq), e⟩

/-- The positions of a class below the last position. -/
theorem card_positions (hk : C.k = m + 1) (c : ℕ) :
    (C.positions c).card =
      ((C.dropTop w).positions c).card + if C.lab m = c then 1 else 0 := by
  rw [positions, hk, Finset.range_add_one, Finset.filter_insert, positions, k_dropTop hk]
  show _ = (Finset.filter (fun p => C.lab p = c) _).card + _
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The first positions are below the last when its class occurs below. -/
theorem firstPositions_dropTop (hk : C.k = m + 1) (ha : ∃ q < m, C.lab q = C.lab m) :
    (C.dropTop w).firstPositions = C.firstPositions := by
  obtain ⟨q, hq, e⟩ := ha
  rw [firstPositions, firstPositions, k_dropTop hk, hk, Finset.range_add_one, Finset.filter_insert,
    if_neg fun h => h.2 q hq e]
  rfl

/-- The first positions when the last position is alone in its class. -/
theorem firstPositions_of_forall_ne (hk : C.k = m + 1) (ha : ∀ q < m, C.lab q ≠ C.lab m) :
    C.firstPositions = if C.marked (C.lab m) = true then
      insert m (C.dropTop w).firstPositions else (C.dropTop w).firstPositions := by
  conv_lhs => rw [firstPositions, hk, Finset.range_add_one, Finset.filter_insert]
  simp only [eq_true ha, and_true]
  rw [firstPositions, k_dropTop hk]
  rfl

variable {F : Finset ℕ}

/-- The decorations below the last position. -/
theorem decoProd_dropTop (hk : C.k = m + 1) (hF : m ∈ F → C.lab m ∉ S) :
    C.decoProd P N S F = (C.dropTop w).decoProd P N S F := by
  rw [decoProd, hk, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, if_neg (fun h => hF h.1 h.2), mul_one, decoProd, k_dropTop hk]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  rw [offset_sizes_dropTop hk (List.mem_range.1 hp).le]
  rfl

/-- The braid of a word below the last position. -/
theorem wordBraid_dropTop (hk : C.k = m + 1) (hw : IsWordOn m w) :
    wordBraid N w (C.sizes n S) = wordBraid N w ((C.dropTop w).sizes n S) :=
  wordBraid_congr N hw fun p hp => by rw [sizes_dropTop hk, if_pos hp]

/-- The decorations in the algebras of fewer strands. -/
theorem incl_decoProd {M : ℕ} (h : M ≤ N) (hM : offset (C.sizes P.n S) C.k ≤ M)
    (hF : ∀ p ∈ F, C.marked (C.lab p) = true) :
    incl _ _ h (C.decoProd P M S F) = C.decoProd P N S F := by
  rw [decoProd, decoProd, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  rw [Function.comp_apply, apply_ite (incl _ _ h), map_one]
  refine ite_congr rfl (fun hh => ?_) fun _ => rfl
  have hpk := List.mem_range.1 hp
  have := offset_add_le (C.sizes P.n S) hpk
  rw [C.sizes_marked hpk hh.2 (hF p hh.1)] at this
  exact incl_slot (this.trans hM) h P.deco

/-- The weights below the last position. -/
theorem weightProd_dropTop (hk : C.k = m + 1) (ha : ∃ q < m, C.lab q = C.lab m) :
    C.weightProd P S =
      (if C.lab m ∈ S ∧ C.marked (C.lab m) = true then P.weight else 1) *
        (C.dropTop w).weightProd P S := by
  have hcl : (C.dropTop w).markedClasses = C.markedClasses :=
    congrArg (Finset.filter fun c => C.marked c = true) (classes_dropTop hk ha)
  rw [weightProd, weightProd, hcl]
  set T := C.markedClasses.filter fun c => c ∈ S with hT
  have hpos : ∀ c ∈ T, C.lab m ≠ c → (C.positions c).card = ((C.dropTop w).positions c).card :=
    fun c _ h => by rw [card_positions (w := w) hk, if_neg h, Nat.add_zero]
  have hmemT : C.lab m ∈ T ↔ C.lab m ∈ S ∧ C.marked (C.lab m) = true := by
    have : C.lab m ∈ C.classes :=
      Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
    simp only [hT, markedClasses, Finset.mem_filter, this, true_and]
    exact and_comm
  by_cases hmT : C.lab m ∈ T
  · obtain ⟨q, hq, e⟩ := ha
    have h1 : 0 < ((C.dropTop w).positions (C.lab m)).card :=
      Finset.card_pos.2
        ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by rw [k_dropTop hk]; exact hq), e⟩⟩
    rw [if_pos (hmemT.1 hmT), ← Finset.mul_prod_erase _ _ hmT,
      ← Finset.mul_prod_erase _ _ hmT, ← mul_assoc, ← pow_succ']
    congr 1
    · rw [card_positions (w := w) hk, if_pos rfl]
      congr 1
      omega
    · exact Finset.prod_congr rfl fun c hc => by
        rw [hpos c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc).symm]
  · rw [if_neg (mt hmemT.2 hmT), one_mul]
    exact Finset.prod_congr rfl fun c hc => by rw [hpos c hc fun e => hmT (e ▸ hc)]

/-- The weights when the last position is alone in its class. -/
theorem weightProd_of_forall_ne (hk : C.k = m + 1) (ha : ∀ q < m, C.lab q ≠ C.lab m) :
    C.weightProd P S = (C.dropTop w).weightProd P S := by
  have h0 : ((C.dropTop w).positions (C.lab m)).card = 0 := by
    rw [Finset.card_eq_zero, positions, k_dropTop hk, Finset.filter_eq_empty_iff]
    exact fun q hq => ha q (Finset.mem_range.1 hq)
  rw [weightProd, weightProd]
  symm
  refine Finset.prod_subset_one_on_sdiff ?_ ?_ ?_
  · intro c hc
    simp only [markedClasses, Finset.mem_filter] at hc ⊢
    exact ⟨⟨by rw [classes_eq_insert (w := w) hk]; exact Finset.mem_insert_of_mem hc.1.1,
      hc.1.2⟩, hc.2⟩
  · intro c hc
    simp only [markedClasses, Finset.mem_sdiff, Finset.mem_filter] at hc
    have : c = C.lab m := by
      by_contra hne
      refine hc.2 ⟨⟨?_, hc.1.1.2⟩, hc.1.2⟩
      have h := hc.1.1.1
      rw [classes_eq_insert (w := w) hk] at h
      exact (Finset.mem_insert.1 h).resolve_left hne
    rw [this, card_positions (w := w) hk, h0, if_pos rfl, pow_zero]
  · intro c hc
    simp only [markedClasses, Finset.mem_filter] at hc
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 hc.1.1
    rw [Finset.mem_range, k_dropTop hk] at hq
    rw [card_positions (w := w) hk, if_neg fun h => ha q hq (e.trans h.symm), Nat.add_zero]

/-- The first positions are those of marked classes. -/
theorem marked_of_mem_firstPositions {p : ℕ} (hp : p ∈ C.firstPositions) :
    C.marked (C.lab p) = true :=
  (Finset.mem_filter.1 hp).2.1

/-- **The value with the last position unused, its class occurring below.** -/
theorem value_dropTop_unused (hk : C.k = m + 1) (hw : IsWordOn m C.word)
    (ha : ∃ q < m, C.lab q = C.lab m) :
    C.value P N S = (if C.lab m ∈ S ∧ C.marked (C.lab m) = true then P.weight else 1) *
      P.circle ^ C.sizes P.n S m * (C.dropTop C.word).value P N S := by
  have hm : m ∉ C.firstPositions := by
    rw [← firstPositions_dropTop (w := C.word) hk ha, firstPositions, k_dropTop hk]
    simp
  rw [value, valueAt, value, valueAt, firstPositions_dropTop hk ha,
    decoProd_dropTop (w := C.word) hk fun h => absurd h hm, wordBraid_dropTop hk hw,
    weightProd_dropTop (w := C.word) hk ha, strands_eq_dropTop_add (w := C.word) hk, pow_add]
  rw [show (C.dropTop C.word).word = C.word from rfl]
  ring

/-- **The value with the last position unused and alone in its class.** -/
theorem value_dropTop_alone (hk : C.k = m + 1) (hw : IsWordOn m C.word)
    (ha : ∀ q < m, C.lab q ≠ C.lab m) (hN : C.strands P.n S ≤ N) :
    C.value P N S = (if C.lab m ∈ S then (if C.marked (C.lab m) = true then
      P.circle ^ P.n * Induced.family P.param P.n P.deco else P.circle) else 1) *
        (C.dropTop C.word).value P N S := by
  have hm : m ∉ (C.dropTop C.word).firstPositions := by
    rw [firstPositions, k_dropTop hk]
    simp
  have hfirst := firstPositions_of_forall_ne (w := C.word) hk ha
  have hstr := strands_eq_dropTop_add (w := C.word) (n := P.n) (S := S) hk
  rw [value, valueAt, value, valueAt, weightProd_of_forall_ne (w := C.word) hk ha, hstr, pow_add,
    hfirst, show (C.dropTop C.word).word = C.word from rfl, wordBraid_dropTop hk hw]
  by_cases hS : C.lab m ∈ S
  swap
  · have h0 : C.sizes P.n S m = 0 := by simp [sizes, hS]
    rw [h0, if_neg hS, decoProd_dropTop (w := C.word) hk fun _ => hS, pow_zero]
    split_ifs with hmk
    · have e : (C.dropTop C.word).decoProd P N S (insert m (C.dropTop C.word).firstPositions) =
          (C.dropTop C.word).decoProd P N S (C.dropTop C.word).firstPositions := by
        refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
        have hpm : p ≠ m := by
          have := List.mem_range.1 hp
          rw [k_dropTop hk] at this
          omega
        simp [hpm]
      rw [e]
      ring
    · ring
  rw [if_pos hS]
  split_ifs with hmk
  swap
  · rw [decoProd_dropTop (w := C.word) hk fun h => absurd h hm,
      show C.sizes P.n S m = 1 by simp [sizes, hk, hS, hmk], pow_one]
    ring
  have hszm : C.sizes P.n S m = P.n := C.sizes_marked (by omega) hS hmk
  rw [hszm] at hstr ⊢
  obtain ⟨e, hc⟩ := C.decoProd_eq_mul P (N := N)
    (F := insert m (C.dropTop C.word).firstPositions)
    (fun q hq _ _ => (Finset.mem_insert.1 hq).elim (fun e => e ▸ hmk) fun hq =>
      marked_of_mem_firstPositions (C := C.dropTop C.word) hq)
    (show m < C.k by omega) (Finset.mem_insert_self _ _) hS
  rw [Finset.erase_insert hm] at e hc
  rw [e, hc.eq, decoProd_dropTop (w := C.word) hk fun h => absurd h hm]
  set o := offset (C.sizes P.n S) m with ho
  have hoN : o + P.n ≤ N := by
    rw [ho, ← strands_dropTop (w := C.word) hk, ← hstr]
    exact hN
  have hsz : offset ((C.dropTop C.word).sizes P.n S) m ≤ o :=
    (offset_sizes_dropTop hk le_rfl).le
  rw [← incl_decoProd (show o ≤ N by omega) (by rw [k_dropTop hk]; exact hsz)
      (fun q hq => marked_of_mem_firstPositions (C := C.dropTop C.word) hq),
    ← incl_crossHom_wordBraid P.s (show o ≤ N by omega) hw hsz,
    Induced.family_comm P.param N
      (incl _ _ _ ((C.dropTop C.word).decoProd P o S _) * slot _ _ N o P.deco),
    ← mul_assoc (incl _ _ _ _) (incl _ _ _ _), ← map_mul, family_incl_mul_slot P.param hoN,
    ← map_mul,
    compatible_of_succ _ _ (Induced.family P.param) (Induced.family_incl P.param),
    Induced.family_comm P.param o]
  ring

/-- **The value with the last position used once**, before the twist is moved. -/
theorem value_dropTop_once (hP : P.IsStandard) {j : ℕ} (hk : C.k = j + 1 + 1) (hC : C.IsValid)
    (hN : C.strands P.n C.classes ≤ N) {u v : List (ℕ × Bool)} {σ : Bool}
    (hw : C.word = u ++ (j, σ) :: v) (hu : IsWordOn (j + 1) u) (hv : IsWordOn (j + 1) v) :
    C.value P N S = ((cond σ P.v⁻¹ P.v : Rˣ) : R) ^ C.sizes P.n S (j + 1) *
      (if C.lab (j + 1) ∈ S ∧ C.marked (C.lab (j + 1)) = true then P.weight else 1) *
        ((C.dropTop (u ++ v)).weightProd P S *
          P.circle ^ (C.dropTop (u ++ v)).strands P.n S *
            Induced.family P.param N
              ((C.dropTop (u ++ v)).decoProd P N S (C.dropTop (u ++ v)).firstPositions *
                slot _ _ N (offset ((C.dropTop (u ++ v)).sizes P.n S) (wordPerm u j))
                  (kinkTwist P.s (C.sizes P.n S (j + 1)) σ) *
                (crossHom P.s N (wordBraid N (u ++ v)
                  ((C.dropTop (u ++ v)).sizes P.n S)) : Hk P.s N))) := by
  set sz := C.sizes P.n S with hsz
  set C' := C.dropTop (u ++ v) with hC'
  set r := sz (j + 1) with hr
  have hq : wordPerm u j < j + 1 := wordPerm_lt hu (Nat.lt_succ_self j)
  have hlab : C.lab (wordPerm u j) = C.lab (j + 1) := by
    have e := hC.lab_perm (j + 1) (by omega)
    rw [hw, wordPerm_append, wordPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at e
    have hfix : wordPerm v (j + 1) = j + 1 := by
      have h := sizesAfter_apply_of_le hv id (le_refl (j + 1))
      rwa [sizesAfter_eq] at h
    rwa [hfix, swapPos_apply, if_neg (by omega), if_pos rfl] at e
  have ha : ∃ q < j + 1, C.lab q = C.lab (j + 1) := ⟨_, hq, hlab⟩
  set sz' := sizesAfter u sz with hsz'
  have htop : sz' (j + 1) = r := sizesAfter_apply_of_le hu sz le_rfl
  have hj : sz' j = r := by
    rw [hsz', sizesAfter_eq, Function.comp_apply, hr, hsz]
    simp only [sizes, hlab, show wordPerm u j < C.k by omega, show j + 1 < C.k by omega]
  have hswap : sz' ∘ swapPos j = sz' := by
    funext x
    rw [Function.comp_apply, swapPos_apply]
    split_ifs with h1 h2
    · rw [h1, hj, htop]
    · rw [h2, hj, htop]
    · rfl
  set o := offset sz' j with ho
  set M := offset sz (j + 1) with hM
  have hoM : o + r = M := by rw [ho, ← hj, ← offset_succ, hsz', hM, offset_sizesAfter hu]
  have hMN : M + r ≤ N := by
    rw [hM, hr, ← offset_succ, ← hk]
    exact C.strands_le_strands_classes.trans hN
  have hm : j + 1 ∉ C.firstPositions := by
    rw [← firstPositions_dropTop (w := u ++ v) hk ha, firstPositions, k_dropTop hk]
    simp
  have hsz'' : offset (C'.sizes P.n S) (j + 1) ≤ M := (offset_sizes_dropTop hk le_rfl).le
  have hstr := strands_eq_dropTop_add (w := u ++ v) (n := P.n) (S := S) hk
  have hD : C.decoProd P N S C.firstPositions =
      incl _ _ (show M ≤ N by omega) (C'.decoProd P M S C'.firstPositions) := by
    rw [incl_decoProd (show M ≤ N by omega) (by rw [hC', k_dropTop hk]; exact hsz'')
        fun q hq => marked_of_mem_firstPositions hq, hC', firstPositions_dropTop hk ha]
    exact decoProd_dropTop hk fun h => absurd h hm
  have hWv : offset sz' (j + 1) ≤ M := by rw [hsz', offset_sizesAfter hu, hM]
  have hW : (crossHom P.s N (wordBraid N C.word sz) : Hk P.s N) =
      incl _ _ (show M ≤ N by omega) (crossHom P.s M (wordBraid M u sz) : Hk P.s M) *
        slot _ _ N o (Flip.crossPair P.s (r + r) r r σ) *
          incl _ _ (show M ≤ N by omega) (crossHom P.s M (wordBraid M v sz') : Hk P.s M) := by
    rw [hw, wordBraid_append, ← hsz', wordBraid, hswap, map_mul, map_mul, Units.val_mul,
      Units.val_mul, Flip.crossHom_letterBraid P.s (m := r + r) (by rw [hj, htop]) σ
        (by omega), hj, htop,
      incl_crossHom_wordBraid P.s _ hu (le_refl M), incl_crossHom_wordBraid P.s _ hv hWv,
      mul_assoc]
  rw [value, valueAt, hW, hD, ← mul_assoc, ← mul_assoc, ← map_mul,
    family_mul_slot_crossPair P.s P.param σ hoM (by omega), map_mul (incl _ _ _), ← hD,
    incl_crossHom_wordBraid P.s _ hu (le_refl M), incl_crossHom_wordBraid P.s _ hv hWv]
  have hslide := crossHom_wordBraid_mul_slot P.s hu (sz := sz) (N := N) (by omega)
    (Nat.lt_succ_self j) (l := r) hj (kinkTwist P.s r σ)
  rw [← hsz', ← ho] at hslide
  rw [mul_assoc (C.decoProd P N S C.firstPositions), hslide, hstr, pow_add,
    weightProd_dropTop (w := u ++ v) hk ha, decoProd_dropTop (w := u ++ v) hk fun h => absurd h hm,
    firstPositions_dropTop hk ha, ← hC', ← hP.circle_mul_cond σ, mul_pow,
    show offset (C'.sizes P.n S) (wordPerm u j) = offset sz (wordPerm u j) from
      offset_sizes_dropTop hk hq.le,
    ← wordBraid_congr N (w := u ++ v) (k := j + 1) (sz := sz) (sz' := C'.sizes P.n S)
      (isWordOn_append.2 ⟨hu, hv⟩) (fun p hp => by
        rw [hC', sizes_dropTop hk, if_pos hp]),
    wordBraid_append, ← hsz', map_mul (crossHom P.s N), Units.val_mul]
  simp only [mul_assoc]
  ring

end Config

end LMOV.Configuration
