/-
Twisted decorations as refined bundles with torus words and kinks.
-/
import Canon.Lemmas.LMOV.Cable.TorusInsertion
import Canon.Lemmas.LMOV.Configuration.Kink
import Canon.Lemmas.LMOV.Configuration.Refinement

/-!
# Twisting

A class of bundles of `m c * g c` strands with a decoration that every trace takes for the torus
braid `(m c, r c)` of `m c` bundles of `g c` strands, with the `r c`-th power of the full twist and
an element `P c` on the first of them, has up to a power of the value of a kink the values of the
word on bundles of `g c` strands in which the torus braid stands in the word and the full twists
are kinks.  The decorations of the twisted word are the elements `P c` alone.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.IsValid.twisted`: the twisted word is valid.
* `LMOV.Configuration.Bundled.value_twisted`: the values of the twisted word.
* `LMOV.Configuration.Bundled.value_twisted_powerSum`: the case of power sums on the first parts.
* `LMOV.Configuration.Bundled.card_positions_twisted`: the positions of a class in it.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB HeckeAlgebraB.ContentRep

/-! ### The word of a torus braid -/

/-- The word of the torus braid `(m, r)` on `m` positions. -/
def torusWord (m r : ℕ) : List (ℕ × Bool) :=
  (List.replicate r ((List.range (m - 1)).map fun i => (i, true))).flatten

/-- The torus word lives on `m` positions. -/
theorem isWordOn_torusWord (m r : ℕ) : IsWordOn m (torusWord m r) := fun l hl => by
  obtain ⟨u, hu, hl⟩ := List.mem_flatten.1 hl
  obtain rfl := List.eq_of_mem_replicate hu
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  have := List.mem_range.1 hi
  show i + 1 < m
  omega

/-- The first letters carry every position one up and the last one to the start. -/
theorem wordPerm_range_apply : ∀ d q : ℕ,
    wordPerm ((List.range d).map fun i => (i, true)) q =
      if q < d then q + 1 else if q = d then 0 else q
  | 0, q => by
    split_ifs with h1 h2
    · omega
    · exact h2
    · rfl
  | d + 1, q => by
    rw [List.range_succ, List.map_append, wordPerm_append, Equiv.Perm.mul_apply,
      List.map_singleton, wordPerm_cons, Equiv.Perm.mul_apply,
      show wordPerm ([] : List (ℕ × Bool)) q = q from rfl, swapPos_apply,
      wordPerm_range_apply d]
    dsimp only
    split_ifs <;> omega

/-- The permutation of the torus word is a power of that of one turn. -/
theorem wordPerm_torusWord (m : ℕ) : ∀ r : ℕ, wordPerm (torusWord m r) =
    wordPerm ((List.range (m - 1)).map fun i => (i, true)) ^ r
  | 0 => rfl
  | r + 1 => by
    rw [torusWord, List.replicate_succ, List.flatten_cons, wordPerm_append, ← torusWord,
      wordPerm_torusWord m r, pow_succ']

/-- The torus word of coprime parameters joins all positions. -/
theorem sameCycle_torusWord {m r : ℕ} (h : m.Coprime r) {j : ℕ} (hj : j < m) :
    (wordPerm (torusWord m r)).SameCycle 0 j := by
  rw [wordPerm_torusWord]
  set C := wordPerm ((List.range (m - 1)).map fun i => (i, true)) with hC
  have hup : ∀ i : ℕ, i < m → (C ^ i) 0 = i := fun i hi => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hC, wordPerm_range_apply,
        if_pos (by omega)]
  have hper : (C ^ m) 0 = 0 := by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hup d d.lt_succ_self, hC, wordPerm_range_apply,
      if_neg (by omega), if_pos (by omega)]
  obtain ⟨a, b, hab⟩ : IsCoprime (r : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 h.symm
  refine ⟨j * a, ?_⟩
  rw [← zpow_natCast C r, ← zpow_mul,
    show (r : ℤ) * (j * a) = (j : ℤ) + m * -(j * b) by linear_combination (j : ℤ) * hab, zpow_add,
    Equiv.Perm.mul_apply, zpow_mul, zpow_natCast, zpow_natCast,
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hper, hup j hj]

namespace Bundled

variable (B : Bundled) (m g r : ℕ → ℕ)

/-- The kinks of the twisted word: `r c` of them at the first part of the class `c`. -/
def twistKinks : List ℕ :=
  (List.range B.k).flatMap fun p =>
    if ∀ q < p, B.lab q ≠ B.lab p then List.replicate (r (B.lab p)) (offset (B.parts m) p) else []

/-- The twisted word: `m c` parts of `g c` strands with the torus word of `(m c, r c)` above the
first position of the class `c`, and `r c` kinks. -/
def twisted : Bundled :=
  (B.refine m g fun c => torusWord (m c) (r c)).addKinks (B.twistKinks m r)

/-- The twisted word depends neither on the sizes of the bundles nor on those of their parts. -/
theorem twisted_withSize (z g' : ℕ → ℕ) :
    ({ B with size := z } : Bundled).twisted m g' r =
      { B.twisted m g r with size := g' } := by
  show (({ B with size := z } : Bundled).refine m g' fun c => torusWord (m c) (r c)).addKinks
    (B.twistKinks m r) = _
  rw [twisted]
  induction B.twistKinks m r with
  | nil => rfl
  | cons p L ih => simp only [addKinks_cons, ih]; rfl

/-- Kinks add their positions to the classes. -/
theorem card_positions_addKinks (c : ℕ) : ∀ {L : List ℕ}, (∀ p ∈ L, p < B.k) →
    ((Finset.range (B.addKinks L).k).filter fun q => (B.addKinks L).lab q = c).card =
      ((Finset.range B.k).filter fun q => B.lab q = c).card + (L.map B.lab).count c
  | [], _ => rfl
  | p :: L, hL => by
    have hL' : ∀ q ∈ L, q < B.k := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨hk, hlab, -⟩ := addKinks_old hL'
    have hp := hL p List.mem_cons_self
    rw [addKinks_cons, Finset.card_filter]
    show (∑ q ∈ Finset.range ((B.addKinks L).k + 1), _) = _
    rw [Finset.sum_range_succ, lab_addKink_self, hlab p hp, List.map_cons, List.count_cons,
      ← add_assoc, ← card_positions_addKinks c hL', Finset.card_filter]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q hq => ?_) (by simp)
    rw [lab_addKink_of_lt (Finset.mem_range.1 hq)]

/-- The strands of a sublink with kinks. -/
theorem strands_addKinks (S : Finset ℕ) : ∀ {L : List ℕ}, (∀ p ∈ L, p < B.k) →
    (B.addKinks L).strands S =
      B.strands S + (L.map fun p => if B.lab p ∈ S then B.size (B.lab p) else 0).sum
  | [], _ => rfl
  | p :: L, hL => by
    have hL' : ∀ q ∈ L, q < B.k := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨hk, hlab, -⟩ := addKinks_old hL'
    have hp := hL p List.mem_cons_self
    rw [addKinks_cons, strands_addKink S (hp.trans_le hk), strands_addKinks S hL', sizes, hlab p hp,
      List.map_cons, List.sum_cons, show (B.addKinks L).size = B.size from rfl]
    simp only [show p < (B.addKinks L).k from hp.trans_le hk, true_and]
    omega

variable {B m g r}

/-- A kink stands at the first refined position of its class. -/
theorem mem_twistKinks (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    {u : ℕ → List (ℕ × Bool)} {p : ℕ} (hp : p ∈ B.twistKinks m r) :
    p < (B.refine m g u).k ∧
      ∀ q < p, (B.refine m g u).lab q ≠ (B.refine m g u).lab p := by
  obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
  have hi' := List.mem_range.1 hi
  split_ifs at hp with h
  · obtain rfl := List.eq_of_mem_replicate hp
    have hj : 0 < B.parts m i :=
      parts_of_lt hi' ▸ (hm _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi'))).1
    have hlab : (B.refine m g u).lab (offset (B.parts m) i) = B.lab i := lab_refine (j := 0) hj
    refine ⟨offset_add_lt (j := 0) hi' hj, fun q hq => ?_⟩
    rw [hlab]
    exact (first_refine_iff hm hi' hj).2 ⟨rfl, h⟩ q hq
  · simp at hp

/-- The number of kinks on a class. -/
theorem count_twistKinks (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (u : ℕ → List (ℕ × Bool)) {c : ℕ} (hc : c ∈ B.classes) :
    ((B.twistKinks m r).map (B.refine m g u).lab).count c = r c := by
  rw [twistKinks, List.map_flatMap, List.count_flatMap]
  obtain ⟨hk, hlab⟩ := firstPos_spec hc
  show ∑ p ∈ Finset.range B.k, List.count c (List.map _ _) = r c
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hk)]
  · rw [if_pos ((firstPos_lab_eq_iff _).1 (by rw [hlab])), List.map_replicate,
      ← Nat.add_zero (offset _ _), lab_refine (parts_of_lt hk ▸ (hm _ (hlab.symm ▸ hc)).1), hlab,
      List.count_replicate_self]
  · intro p hp hne
    have hp' := Finset.mem_range.1 hp
    split_ifs with h
    · rw [List.map_replicate, ← Nat.add_zero (offset _ _),
        lab_refine (parts_of_lt hp' ▸ (hm _ (Finset.mem_image_of_mem _ hp)).1),
        List.count_replicate, if_neg]
      simp only [beq_iff_eq]
      exact fun e => hne (by rw [← e, (firstPos_lab_eq_iff p).2 h])
    · rfl

/-- The strands added by the kinks. -/
theorem sum_twistKinks (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (u : ℕ → List (ℕ × Bool)) (S : Finset ℕ) :
    ((B.twistKinks m r).map fun p => if (B.refine m g u).lab p ∈ S then
        g ((B.refine m g u).lab p) else 0).sum =
      ∑ c ∈ B.classes.filter (fun c => c ∈ S), r c * g c := by
  set L := (B.twistKinks m r).map (B.refine m g u).lab with hL
  have hsub : L.toFinset ⊆ B.classes := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
    rw [← classes_refine (g := g) (u := u) hm]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (mem_twistKinks hm hp).1)
  have h := Finset.sum_list_map_count L fun c => if c ∈ S then g c else 0
  rw [hL, List.map_map] at h
  refine h.trans ?_
  rw [Finset.sum_subset hsub fun c _ hc => by
    rw [List.count_eq_zero.2 fun e => hc (List.mem_toFinset.2 e), zero_smul], Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [count_twistKinks hm u hc, smul_eq_mul, mul_ite, mul_zero]

/-- The twisted word is valid. -/
theorem IsValid.twisted (hB : B.IsValid) (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hr : ∀ c ∈ B.classes, (m c).Coprime (r c)) : (B.twisted m g r).IsValid :=
  (hB.refine (fun c _ => isWordOn_torusWord (m c) (r c))
    fun c hc _ hj => sameCycle_torusWord (hr c hc) hj).addKinks fun _ hp => (mem_twistKinks hm hp).1

/-- Twisting keeps the classes. -/
theorem classes_twisted (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) :
    (B.twisted m g r).classes = B.classes := by
  rw [twisted, classes_addKinks fun _ hp => (mem_twistKinks hm hp).1, classes_refine hm]

/-- **The positions of a class in the twisted word.** -/
theorem card_positions_twisted (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) {c : ℕ}
    (hc : c ∈ B.classes) :
    ((Finset.range (B.twisted m g r).k).filter fun q => (B.twisted m g r).lab q = c).card =
      m c * ((Finset.range B.k).filter fun p => B.lab p = c).card + r c := by
  rw [twisted, card_positions_addKinks _ _ fun _ hp => (mem_twistKinks hm hp).1,
    count_twistKinks hm _ hc]
  congr 1
  set B' := B.refine m g fun c => torusWord (m c) (r c) with hB'
  suffices h : ∀ k ≤ B.k, (∑ q ∈ Finset.range (offset (B.parts m) k),
      if B'.lab q = c then 1 else 0) = m c * ∑ p ∈ Finset.range k, if B.lab p = c then 1 else 0 by
    rw [Finset.card_filter, Finset.card_filter]
    exact h B.k le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < B.k := hk
    rw [offset_succ, Finset.sum_range_add, ih hk'.le, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_congr rfl fun j hj =>
      show (if B'.lab (offset (B.parts m) k + j) = c then 1 else 0) =
          if B.lab k = c then 1 else 0 by rw [hB', lab_refine (Finset.mem_range.1 hj)],
      Finset.sum_const, Finset.card_range, parts_of_lt hk', smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp

/-- The strands of the twisted word. -/
theorem strands_twisted (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c) (S : Finset ℕ) :
    (B.twisted m g r).strands S =
      B.strands S + ∑ c ∈ B.classes.filter (fun c => c ∈ S), r c * g c := by
  rw [twisted, strands_addKinks _ _ fun _ hp => (mem_twistKinks hm hp).1, strands_refine hm]
  exact congrArg (_ + ·) (sum_twistKinks hm _ S)

variable {R : Type*} [CommRing R] (s : Rˣ) (circle param : R)

/-- Decorations that all traces take for the same give the same value. -/
theorem value_eq_of_forall_trace (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    {D D' : ∀ c, Hk s (B.size c)}
    (h : ∀ c ∈ B.classes, c ∈ S → ∀ φ : Hk s (B.size c) →ₗ[R] R,
      (∀ x y, φ (x * y) = φ (y * x)) → φ (D c) = φ (D' c)) :
    B.value s circle param N D S = B.value s circle param N D' S := by
  classical
  have key : ∀ T ⊆ B.classes.filter (fun c => c ∈ S),
      B.value s circle param N D S = B.value s circle param N (T.piecewise D' D) S := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert c T hcT ih =>
      intro hT
      rw [Finset.insert_subset_iff, Finset.mem_filter] at hT
      obtain ⟨⟨hc, hcS⟩, hT⟩ := hT
      obtain ⟨τ, hτ, hcomm⟩ :=
        exists_trace_eq_value_update s circle param hB hN hc hcS (T.piecewise D' D)
      rw [Finset.piecewise_insert, hτ, ← h c hc hcS τ hcomm, ← hτ,
        ← Finset.piecewise_eq_of_notMem T D' D hcT, Function.update_eq_self]
      exact ih hT
  exact (key _ subset_rfl).trans (value_congr s circle param fun c hc hcS =>
    Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_filter.2 ⟨hc, hcS⟩))

/-- **The value of a twisted word.**  If every trace takes the decoration of a class for the torus
braid with the full twists and `P c` on the first part, the twisted word with the decorations `P`
has the value of `B` times a power of the value of a kink. -/
theorem value_twisted (hB : B.IsValid) (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hr : ∀ c ∈ B.classes, (m c).Coprime (r c)) {N : ℕ} {S : Finset ℕ}
    (hN : (B.twisted m g r).strands S ≤ N) (P : ∀ c, Hk s (g c)) {D : ∀ c, Hk s (B.size c)}
    (hD : ∀ c ∈ B.classes, c ∈ S → ∀ φ : Hk s (B.size c) →ₗ[R] R,
      (∀ x y, φ (x * y) = φ (y * x)) → φ (D c) =
        φ (slot _ _ (B.size c) 0 ((bundleTwist s (g c) : Hk s (g c)) ^ r c * P c) *
          (crossHom s (B.size c) (wordBraid (B.size c) (torusWord (m c) (r c)) fun _ => g c) :
            Hk s (B.size c)))) :
    (B.twisted m g r).value s circle param N P S =
      (circle * crossValue s param) ^ (∑ c ∈ B.classes.filter (fun c => c ∈ S), r c * g c) *
        B.value s circle param N D S := by
  have hNB : B.strands S ≤ N := by
    rw [strands_twisted hm] at hN
    omega
  have hu : ∀ c ∈ B.classes, IsWordOn (m c) (torusWord (m c) (r c)) :=
    fun c _ => isWordOn_torusWord (m c) (r c)
  set B' := B.refine m g fun c => torusWord (m c) (r c) with hB'
  have hv : B'.IsValid := hB.refine hu fun c hc _ hj => sameCycle_torusWord (hr c hc) hj
  refine (value_addKinks (B := B') circle param hv (fun _ hp => mem_twistKinks hm hp) hN P).trans ?_
  rw [show ((B.twistKinks m r).map fun p => if B'.lab p ∈ S then B'.size (B'.lab p) else 0).sum =
      ∑ c ∈ B.classes.filter (fun c => c ∈ S), r c * g c from sum_twistKinks hm _ S]
  refine congrArg (_ * ·) (Eq.trans ?_ (value_eq_of_forall_trace s circle param hB hNB hD).symm)
  refine Eq.trans ?_ (value_refine s circle param hB hm hu hNB (D' := fun c =>
    (bundleTwist s (g c) : Hk s (g c)) ^ r c * P c) fun c _ _ => rfl).symm
  refine value_congr s circle param fun c hc _ => ?_
  rw [count_twistKinks hm _ (classes_refine (g := g) (u := fun c => torusWord (m c) (r c)) hm ▸ hc)]
  exact congrArg (· * P c) (Units.val_pow_eq_pow_val _ _)

variable [DecidableEq YoungDiagram] {K : Type} [Field K] [CharZero K] (u : Kˣ) (cK pK : K)

/-- **The value of a twisted power sum.**  With elements of the block traces `w c χ_λ` on the parts,
the twisted word has the value of `B` with the twisted sums of idempotents, up to the kinks. -/
theorem value_twisted_powerSum (ht : Admissible (u ^ 2)) (hB : B.IsValid)
    (hm : ∀ c ∈ B.classes, 0 < m c ∧ B.size c = m c * g c)
    (hr : ∀ c ∈ B.classes, (m c).Coprime (r c)) (hg : ∀ c ∈ B.classes, 0 < g c) {N : ℕ}
    {S : Finset ℕ} (hN : (B.twisted m g r).strands S ≤ N) (P : ∀ c, Hk u (g c)) (w : ℕ → K)
    (hP : ∀ c ∈ B.classes, c ∈ S → ∀ lam : YoungDiagram, lam.card = g c →
      Matrix.blockTrace (seminormalRep ht (g c) (P c)) YoungDiagram.Std.shape lam =
        w c * (cycleCharacter (g c) lam : K)) :
    (B.twisted m g r).value u cK pK N P S =
      (cK * crossValue u pK) ^ (∑ c ∈ B.classes.filter (fun c => c ∈ S), r c * g c) *
        B.value u cK pK N (fun c => ∑ ν ∈ diagramsOfSize (B.size c),
          (w c * (cycleCharacter (B.size c) ν : K) *
            zp u ((r c : ℤ) * (2 * contentSum ν / (m c : ℤ)))) •
              shapeIdem ht (B.size c) ν) S := by
  refine value_twisted u cK pK hB hm hr hN P fun c hc hcS φ hφ => ?_
  obtain ⟨k, hk⟩ : ∃ k, m c = k + 1 := ⟨m c - 1, by have := (hm c hc).1; omega⟩
  rw [torusWord, hk, Nat.add_sub_cancel]
  exact (trace_torusWord u ht (hg c hc) (hk ▸ (hm c hc).2) (hk ▸ hr c hc) (P c) (w c)
    (hP c hc hcS) φ hφ).symm

end Bundled

/-- **A kink is worth `v⁻¹`** in a standard setting. -/
theorem Setting.IsStandard.circle_mul_crossValue {R : Type*} [CommRing R] {P : Setting R}
    (hP : P.IsStandard) : P.circle * crossValue P.s P.param = ((P.v⁻¹ : Rˣ) : R) := by
  refine hP.isUnit_one_sub.mul_right_cancel ?_
  rw [crossValue, mul_assoc, mul_assoc, hP.param_mul, Units.inv_mul_cancel_left, hP.circle_mul,
    mul_sub, mul_one, sq, Units.inv_mul_cancel_left]

end LMOV.Configuration

end
