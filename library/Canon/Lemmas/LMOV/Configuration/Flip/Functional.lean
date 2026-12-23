/-
The functional of the crossing at the first letter of a configuration.
-/
import Canon.Lemmas.LMOV.Configuration.Basic
import Canon.Lemmas.LMOV.Configuration.Error
import Canon.Lemmas.LMOV.Configuration.Flip.Crossing
import Canon.Lemmas.LMOV.Configuration.Flip.Orbit
import Canon.Lemmas.LMOV.Configuration.Moves

/-!
# The functional of a crossing

With the rest of the decorations fixed, the value of a configuration whose first letter is the
crossing at the positions `i`, `i + 1` is a linear functional of the element on the strands of the
two bundles there.  An element on one bundle below the crossing runs along its component and comes
back above the crossing: at the other position when both are in one cycle, at its own otherwise.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB Braid

variable {C : Config} {i : ℕ} {v : List (ℕ × Bool)}

/-- A word keeps the positions below `k` and the others. -/
theorem wordPerm_lt_iff {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w) (p : ℕ) :
    wordPerm w p < k ↔ p < k := by
  refine ⟨fun h => ?_, wordPerm_lt hw⟩
  by_contra hp
  have e := sizesAfter_apply_of_le hw id (not_lt.1 hp)
  rw [sizesAfter_eq] at e
  simp only [Function.comp_apply, id] at e
  omega

/-- A class is a union of cycles. -/
theorem IsValid.lab_eq_of_sameCycle (hC : C.IsValid) {p q : ℕ} (hp : p < C.k)
    (h : (wordPerm C.word).SameCycle p q) : q < C.k ∧ C.lab q = C.lab p := by
  obtain ⟨z, rfl⟩ := h
  induction z using Int.induction_on with
  | zero => exact ⟨hp, rfl⟩
  | succ z ih =>
    rw [Int.add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact ⟨wordPerm_lt hC.isWordOn ih.1, (hC.lab_perm _ ih.1).trans ih.2⟩
  | pred z ih =>
    rw [sub_eq_add_neg, Int.add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    have h' : (wordPerm C.word)⁻¹ ((wordPerm C.word ^ (-(z : ℤ))) p) < C.k :=
      (wordPerm_lt_iff hC.isWordOn _).1 (by
        rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        exact ih.1)
    refine ⟨h', ?_⟩
    have e := hC.lab_perm _ h'
    rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at e
    rw [Equiv.Perm.coe_inv, ← e, ih.2]

/-- The size of a position of an ordinary class of `S`. -/
theorem sizes_of_ordinary {n : ℕ} {S : Finset ℕ} {p : ℕ} (hp : p < C.k) (hS : C.lab p ∈ S)
    (hm : C.marked (C.lab p) = false) : C.sizes n S p = 1 := by
  simp [sizes, hp, hS, hm]

variable {R : Type*} [CommRing R] {P : Setting R} {N : ℕ}

/-- The decorations commute with an element away from their bundles. -/
theorem commute_decoProd {S G : Finset ℕ} {l o : ℕ} (x : Hk P.s l)
    (h : ∀ q ∈ G, q < C.k → C.lab q ∈ S → offset (C.sizes P.n S) q + P.n ≤ o ∨
      o + l ≤ offset (C.sizes P.n S) q) :
    Commute (C.decoProd P N S G) (slot _ _ N o x) := by
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  split_ifs with hG
  · rcases h q hG.1 (List.mem_range.1 hq) hG.2 with h' | h'
    · exact commute_slot _ _ h' _ _
    · exact (commute_slot _ _ h' _ _).symm
  · exact Commute.one_left _

/-- One decoration more. -/
theorem decoProd_insert {S G : Finset ℕ} {p : ℕ} (hp : p < C.k) (hS : C.lab p ∈ S)
    (hm : C.marked (C.lab p) = true) (hG : p ∉ G) (hGm : ∀ q ∈ G, C.marked (C.lab q) = true) :
    C.decoProd P N S (insert p G) =
      C.decoProd P N S G * slot _ _ N (offset (C.sizes P.n S) p) P.deco := by
  obtain ⟨e, hc⟩ := C.decoProd_eq_mul P (N := N) (S := S) (F := insert p G) (fun q hq _ _ => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      exacts [hm, hGm q hq]) hp (Finset.mem_insert_self p G) hS
  rw [Finset.erase_insert hG] at e hc
  rw [e, hc.eq]

variable (C) in
/-- The trace of the sublink of `S` with the decorations on `G`, the rest `v` of the word and an
element on `m` strands from the position `i` on. -/
def crossFamily (P : Setting R) (N : ℕ) (S G : Finset ℕ) (i : ℕ) (v : List (ℕ × Bool)) {m : ℕ}
    (h : offset (C.sizes P.n S) i + m ≤ N) : Hk P.s m →ₗ[R] R :=
  (Induced.family P.param N).comp ((LinearMap.mulLeft R (C.decoProd P N S G)).comp
    ((LinearMap.mulRight R
      (crossHom P.s N (wordBraid N v (C.sizes P.n S ∘ swapPos i)) : Hk P.s N)).comp
        (Flip.slotHom _ _ h).toLinearMap))

/-- The functional as a trace. -/
theorem crossFamily_apply {S G : Finset ℕ} {m : ℕ} (h : offset (C.sizes P.n S) i + m ≤ N)
    (g : Hk P.s m) :
    C.crossFamily P N S G i v h g = Induced.family P.param N (C.decoProd P N S G *
      slot _ _ N (offset (C.sizes P.n S) i) g *
        (crossHom P.s N (wordBraid N v (C.sizes P.n S ∘ swapPos i)) : Hk P.s N)) := by
  simp only [crossFamily, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Flip.slotHom_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

/-- **The value of a configuration through the functional.** -/
theorem valueAt_withWord_cons {S F G : Finset ℕ} {m : ℕ} (σ : Bool)
    (h : offset (C.sizes P.n S) i + m ≤ N) (X : Hk P.s m)
    (hX : C.decoProd P N S F =
      C.decoProd P N S G * slot _ _ N (offset (C.sizes P.n S) i) X)
    (hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = m) :
    (C.withWord ((i, σ) :: v)).valueAt P N S F =
      C.weightProd P S * P.circle ^ C.strands P.n S * C.crossFamily P N S G i v h
        (X * Flip.crossPair P.s m (C.sizes P.n S i) (C.sizes P.n S (i + 1)) σ) := by
  show C.weightProd P S * P.circle ^ C.strands P.n S * Induced.family P.param N
    (C.decoProd P N S F *
      (crossHom P.s N (wordBraid N ((i, σ) :: v) (C.sizes P.n S)) : Hk P.s N)) = _
  rw [crossFamily_apply, wordBraid, map_mul (crossHom P.s N), Units.val_mul,
    Flip.crossHom_letterBraid P.s hm σ h, hX, Flip.slot_mul _ _ h]
  simp only [mul_assoc]

/-- Where a position begins among the strands of the crossing, above it. -/
theorem offset_eq_add {sz : ℕ → ℕ} {d : ℕ} (h : d = i ∨ d = i + 1) :
    offset sz d = offset sz i + (if d = i then 0 else sz i) := by
  rcases h with rfl | rfl
  · simp
  · simp [offset_succ]

variable (hC : C.IsValid) (hw : C.word = (i, true) :: v) (hN : C.strands P.n C.classes ≤ N)
include hC hw hN

/-- An element on a bundle goes round the crossing once. -/
private theorem slot_step {S G : Finset ℕ} {m q : ℕ}
    (hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = m)
    (_h : offset (C.sizes P.n S) i + m ≤ N) (hq : q < C.k) (hlab : C.lab q ∈ S)
    (hmk : C.marked (C.lab q) = true) (hG : ∀ p ∈ G, C.marked (C.lab p) = true)
    (hGc : ∀ p ∈ G, C.lab p ≠ C.lab q) (h₁ : wordPerm C.word q ≠ i)
    (h₂ : wordPerm C.word q ≠ i + 1) (g : Hk P.s m) (x : Hk P.s P.n) :
    Induced.family P.param N (C.decoProd P N S G * slot _ _ N (offset (C.sizes P.n S) i) g *
      (crossHom P.s N (wordBraid N v (C.sizes P.n S ∘ swapPos i)) : Hk P.s N) *
        slot _ _ N (offset (C.sizes P.n S) (wordPerm C.word q)) x) =
    Induced.family P.param N (C.decoProd P N S G * slot _ _ N (offset (C.sizes P.n S) i) g *
      (crossHom P.s N (wordBraid N v (C.sizes P.n S ∘ swapPos i)) : Hk P.s N) *
        slot _ _ N (offset (C.sizes P.n S) q) x) := by
  set sz := C.sizes P.n S with hsz
  set W := (crossHom P.s N (wordBraid N v (sz ∘ swapPos i)) : Hk P.s N) with hW
  set p := wordPerm C.word q with hp
  have hv : IsWordOn C.k v := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).2
  have hi : i + 1 < C.k := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have hpk : p < C.k := wordPerm_lt hC.isWordOn hq
  have hpl : C.lab p = C.lab q := hC.lab_perm q hq
  have hszp : sz p = P.n := C.sizes_marked hpk (hpl ▸ hlab) (hpl ▸ hmk)
  have hswap : wordPerm v q = p := by
    rw [hp, hw, wordPerm_cons, Equiv.Perm.mul_apply] at h₁ h₂ ⊢
    simp only [swapPos_apply] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ <;> simp_all
  have hafter : sizesAfter v (sz ∘ swapPos i) = sz := by
    have e := hC.sizesAfter_sizes P.n S
    rw [hw] at e
    exact e
  have slide := crossHom_wordBraid_mul_slot P.s hv
    (sz := sz ∘ swapPos i) (N := N)
    ((offset_comp_swapPos sz i C.k hi.ne').trans_le (C.strands_le_strands_classes.trans hN)) hq
    (l := P.n) (by rw [hafter]; exact C.sizes_marked hq hlab hmk) x
  rw [hafter, hswap, offset_comp_swapPos sz i p h₂, ← hW] at slide
  have hcg : Commute (slot _ _ N (offset sz i) g) (slot _ _ N (offset sz p) x) := by
    rcases lt_or_gt_of_ne h₁ with hlt | hgt
    · refine (commute_slot _ _ ?_ _ _).symm
      simpa [hszp] using offset_add_le sz hlt
    · refine commute_slot _ _ ?_ _ _
      have := offset_add_le sz (show i + 1 < p by omega)
      rw [offset_succ] at this
      omega
  have hcd : Commute (C.decoProd P N S G) (slot _ _ N (offset sz p) x) :=
    commute_decoProd x fun r hr hrk hrS => by
      rcases Nat.lt_trichotomy r p with hlt | heq | hgt
      · left
        have := offset_add_le sz hlt
        rwa [hsz, C.sizes_marked hrk hrS (hG r hr)] at this
      · exact absurd ((congrArg C.lab heq).trans hpl) (hGc r hr)
      · right
        have := offset_add_le sz hgt
        rwa [hszp] at this
  symm
  rw [mul_assoc _ W, slide, ← mul_assoc, mul_assoc (C.decoProd P N S G), hcg.eq, ← mul_assoc,
    hcd.eq, mul_assoc, mul_assoc, Induced.family_comm]
  simp only [mul_assoc]

/-- **An element below the crossing comes back above it** at the other position when the two are
in one cycle, at its own otherwise. -/
theorem crossFamily_mul_slot {S G : Finset ℕ} {m t u : ℕ}
    (hm : C.sizes P.n S i + C.sizes P.n S (i + 1) = m)
    (h : offset (C.sizes P.n S) i + m ≤ N) (htu : t = i ∧ u = i + 1 ∨ t = i + 1 ∧ u = i)
    (hlab : C.lab t ∈ S) (hmk : C.marked (C.lab t) = true)
    (hG : ∀ p ∈ G, C.marked (C.lab p) = true) (hGc : ∀ p ∈ G, C.lab p ≠ C.lab t)
    {d : ℕ} (hd : C.lab t = C.lab u ∧ d = u ∨ C.lab t ≠ C.lab u ∧ d = t)
    (g : Hk P.s m) (x : Hk P.s P.n) :
    C.crossFamily P N S G i v h
        (g * slot _ _ m (if t = i then C.sizes P.n S (i + 1) else 0) x) =
      C.crossFamily P N S G i v h
        (slot _ _ m (if d = i then 0 else C.sizes P.n S i) x * g) := by
  set sz := C.sizes P.n S with hsz
  set W := (crossHom P.s N (wordBraid N v (sz ∘ swapPos i)) : Hk P.s N) with hW
  have hv : IsWordOn C.k v := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).2
  have hi : i + 1 < C.k := (isWordOn_cons.1 (hw ▸ hC.isWordOn)).1
  have ht : t < C.k := by omega
  have hu : u < C.k := by omega
  have hcyc : (C.lab t = C.lab u) ↔ (wordPerm C.word).SameCycle t u :=
    ⟨fun e => hC.sameCycle t ht u hu e hmk, fun e => (hC.lab_eq_of_sameCycle ht e).2.symm⟩
  have hdlab : C.lab d = C.lab t := by
    rcases hd with ⟨e, rfl⟩ | ⟨-, rfl⟩
    · exact e.symm
    · rfl
  classical
  have hdif : (if (wordPerm C.word).SameCycle t u then u else t) = d := by
    rcases hd with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact if_pos (hcyc.1 e)
    · exact if_neg fun e' => e (hcyc.2 e')
  set Φ : ℕ → R := fun q => Induced.family P.param N (C.decoProd P N S G *
    slot _ _ N (offset sz i) g * W * slot _ _ N (offset sz q) x) with hΦ
  have hfirst : Φ ((wordPerm C.word)⁻¹ t) = Φ d := by
    rw [← hdif]
    refine Flip.first_return (Φ := Φ) (u := u) (wordPerm_lt_iff hC.isWordOn) ht (by omega)
      fun q hq h₁ h₂ => ?_
    obtain ⟨hqk, hql⟩ := hC.lab_eq_of_sameCycle ht (Equiv.Perm.sameCycle_inv.1 hq)
    have hqk' : q < C.k := (wordPerm_lt_iff hC.isWordOn q).1 hqk
    rw [hC.lab_perm q hqk'] at hql
    exact slot_step hC hw hN hm h hqk' (hql ▸ hlab) (hql ▸ hmk) hG (hql ▸ hGc) (by omega)
      (by omega) g x
  have hszt : sz t = P.n := C.sizes_marked ht hlab hmk
  have hszd : sz d = P.n :=
    C.sizes_marked (by rcases hd with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption) (hdlab ▸ hlab)
      (hdlab ▸ hmk)
  obtain ⟨q, hq⟩ : ∃ q, q = (wordPerm C.word)⁻¹ t := ⟨_, rfl⟩
  have hqt : wordPerm C.word q = t := by rw [hq, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  have hqk : q < C.k := (wordPerm_lt_iff hC.isWordOn q).1 (hqt.symm ▸ ht)
  have hqlab : C.lab q = C.lab t := by rw [← hC.lab_perm q hqk, hqt]
  have hvq : wordPerm v q = u := by
    rw [hw, wordPerm_cons, Equiv.Perm.mul_apply] at hqt
    have e := congrArg (swapPos i) hqt
    rw [swapPos_swapPos] at e
    rw [e, swapPos_apply]
    split_ifs <;> omega
  have hafter : sizesAfter v (sz ∘ swapPos i) = sz := by
    have e := hC.sizesAfter_sizes P.n S
    rw [hw] at e
    exact e
  have slide := crossHom_wordBraid_mul_slot P.s hv
    (sz := sz ∘ swapPos i) (N := N)
    ((offset_comp_swapPos sz i C.k hi.ne').trans_le (C.strands_le_strands_classes.trans hN)) hqk
    (l := P.n) (by rw [hafter]; exact C.sizes_marked hqk (hqlab ▸ hlab) (hqlab ▸ hmk)) x
  have hu_off : offset (sz ∘ swapPos i) u =
      offset sz i + (if t = i then sz (i + 1) else 0) := by
    rcases htu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl, offset_comp_swapPos_succ]
    · rw [if_neg (by omega), offset_comp_swapPos sz u u (by omega), add_zero]
  rw [hafter, hvq, hu_off, ← hW] at slide
  have hbelow : (if t = i then sz (i + 1) else 0) + P.n ≤ m := by
    rcases htu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_pos rfl]; omega
    · rw [if_neg (by omega)]; omega
  have hd' : d = i ∨ d = i + 1 := by omega
  have habove : (if d = i then 0 else sz i) + P.n ≤ m := by
    rcases hd' with rfl | rfl
    · rw [if_pos rfl]; omega
    · rw [if_neg (by omega)]; omega
  have hdec : ∀ r ∈ G, r < C.k → C.lab r ∈ S → offset sz r + P.n ≤ offset sz d ∨
      offset sz d + P.n ≤ offset sz r := fun r hr hrk hrS => by
    rcases Nat.lt_trichotomy r d with hlt | heq | hgt
    · left
      have := offset_add_le sz hlt
      rwa [hsz, C.sizes_marked hrk hrS (hG r hr)] at this
    · exact absurd ((congrArg C.lab heq).trans hdlab) (hGc r hr)
    · right
      have := offset_add_le sz hgt
      rwa [hszd] at this
  rw [← hq] at hfirst
  calc _ = Φ q := by
        rw [crossFamily_apply, ← hW, Flip.slot_mul _ _ h, Flip.slot_slot _ _ h hbelow, hΦ]
        simp only [mul_assoc, slide]
    _ = Φ d := hfirst
    _ = _ := by
        rw [crossFamily_apply, ← hW, Flip.slot_mul _ _ h, Flip.slot_slot _ _ h habove,
          ← offset_eq_add hd', ← mul_assoc,
          (commute_decoProd (P := P) (N := N) x hdec).eq, mul_assoc, mul_assoc,
          Induced.family_comm]
        simp only [hΦ, mul_assoc]

end LMOV.Configuration.Config
