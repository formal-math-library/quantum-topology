/-
The levels of a bracketed diagram next to the events of a sliced diagram.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence
import Canon.Lemmas.StrandChord.SlicedPlat.Reduction

/-!
# Brackets on the levels of a sliced diagram

On a level of a sliced diagram with `d` ended pairs and the word `w` of brackets on its live edges
let `c(w)` be the element that re-brackets `w` into the left-normed word, on the places from
`2 d` on.  The value of an event is what stands between these elements: a crossing in the
innermost pair of its two edges is carried by them exactly into the value of the event, a maximum
and a minimum up to what a closing map does not see.

* `StrandChord.SlicedPlat.crossing_mul_combWord`: a crossing.
* `StrandChord.SlicedPlat.IsClosing.map_cap_combWord`: a maximum.
* `StrandChord.SlicedPlat.IsClosing.map_cup_combWord`: a minimum.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct MonomialCoherence

namespace MonomialCoherence

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) {N M : ℕ}

/-- What lives on the strands of `T` is only seen through the strands over `T`. -/
theorem pullU_congr_of_mem_localSubgroup {T : Set (Fin N)}
    {g : (CompletedChordAlgebra R (Fin N))ˣ} (hg : g ∈ localSubgroup h N T)
    (f f' : Fin M → Option (Fin N)) (hf : ∀ c, ∀ j ∈ T, f c = some j ↔ f' c = some j) :
    pullU R f g = pullU R f' g := by
  refine Subgroup.closure_induction (p := fun g _ => pullU R f g = pullU R f' g) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨e, he, rfl⟩
    rw [pullU_pullU, pullU_pullU]
    refine congrArg (fun u => pullU R u h.unit) (funext fun c => ?_)
    have side : ∀ u u' : Option (Fin N), (∀ j ∈ T, u = some j → u' = some j) →
        u.bind e ≠ none → u.bind e = u'.bind e := by
      intro u u' huu hne
      rcases u with _ | j
      · exact absurd rfl hne
      · rw [huu j (he j hne) rfl]
    by_cases h1 : (f c).bind e = none
    · by_cases h2 : (f' c).bind e = none
      · rw [h1, h2]
      · exact (side _ _ (fun j hj => (hf c j hj).mpr) h2).symm
    · exact side _ _ (fun j hj => (hf c j hj).mp) h1
  · rw [map_one, map_one]
  · intro x y _ _ hx hy
    rw [map_mul, map_mul, hx, hy]
  · intro x _ hx
    rw [map_inv, map_inv, hx]

end MonomialCoherence

namespace SlicedPlat

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) {N : ℕ}

/-- A slide moves the places that it passes two places down. -/
theorem slidePerm_between (i k : ℕ) (hk : i + k + 1 < N) {c : Fin N} (h1 : i + 2 ≤ c.val)
    (h2 : c.val < i + k + 2) : (slidePerm N i k c).val + 2 = c.val := by
  induction k generalizing i c with
  | zero => omega
  | succ k ih =>
    show (slidePerm N (i + 1) k (sw N i (sw N (i + 1) c))).val + 2 = _
    by_cases hc : c.val = i + 2
    · have e1 : (sw N (i + 1) c).val = i + 1 := by
        rw [sw_apply (by omega), if_neg (by omega), if_pos (by omega)]
      have e2 : (sw N i (sw N (i + 1) c)).val = i := by
        rw [sw_apply (by omega), if_neg (by omega), if_pos e1]
      rw [slidePerm_fix _ _ (Or.inl (by omega)), e2, hc]
    · rw [sw_fix (i + 1) (by omega) (by omega), sw_fix i (by omega) (by omega)]
      exact ih (i + 1) (by omega) (by omega) (by omega)

/-- The exchange of a pair fixes the other places. -/
theorem flipPerm_fix (M : ℕ) (fl : Bool) {c : Fin N} (h1 : c.val ≠ M) (h2 : c.val ≠ M + 1) :
    flipPerm N M fl c = c := by
  cases fl
  · rfl
  · exact sw_fix M h1 h2

/-- The exchange of a pair keeps the pair. -/
theorem flipPerm_pair (M : ℕ) (fl : Bool) (hM : M + 1 < N) {c : Fin N}
    (hc : c.val = M ∨ c.val = M + 1) :
    (flipPerm N M fl c).val = M ∨ (flipPerm N M fl c).val = M + 1 := by
  cases fl
  · exact hc
  · show (sw N M c).val = M ∨ (sw N M c).val = M + 1
    rw [sw_apply hM]
    rcases hc with hc | hc <;> simp [hc]

/-- Above finished pairs the associator of a place is an associator on consecutive strands. -/
theorem pullU_keepAbove_assoc (d i : ℕ) :
    pullU R (keepAbove N (2 * d)) (assoc h N (2 * d + i)) = assocAt h N (2 * d) i 1 1 := by
  unfold assoc assocAt
  rw [pullU_pullU]
  refine congrArg (fun u => pullU R u h.unit) (funext fun c => ?_)
  unfold keepAbove cable
  by_cases hc : c.val < 2 * d
  · rw [if_pos hc, if_pos hc]
    rfl
  · rw [if_neg hc, if_neg hc]
    show BraidRep.cab N (2 * d + i) c = _
    unfold BraidRep.cab
    split_ifs <;> first | rfl | omega

/-- The element of the word `v v'` of two letters behind `i` letters. -/
theorem combWord_pair (s i : ℕ) :
    combWord h N s (NonAssocWord.of () * NonAssocWord.of ()) i = assocAt h N s i 1 1 := by
  show comb h N s (FreeMagma.of () * FreeMagma.of ()) i = _
  rw [comb_mul, comb_of, comb_of, mul_one, mul_one]
  rfl

/-- The element of a word with a pair at a leaf. -/
theorem combWord_substAt_pair (s i : ℕ) (t : FreeMagma Unit) (hi : i < t.length)
    (hN : s + t.length + 1 ≤ N) :
    combWord h N s (NonAssocWord.substAt (NonAssocWord.of () * NonAssocWord.of ()) t i) 0 =
      pullU R (blow N (s + i) 2) (comb h N s t 0) * assocAt h N s i 1 1 := by
  rw [combWord_substAt h s _ t i 0 hi (by omega)
      (by rw [NonAssocWord.length_mul, NonAssocWord.length_of]; omega),
    NonAssocWord.length_mul, NonAssocWord.length_of, add_zero, zero_add, combWord_pair]

/-- The element of a word with a leaf deleted. -/
theorem combWord_substAt_one (s i : ℕ) (t : FreeMagma Unit) (hi : i < t.length)
    (hN : s + t.length ≤ N) :
    combWord h N s (NonAssocWord.substAt 1 t i) 0 =
      pullU R (blow N (s + i) 0) (comb h N s t 0) := by
  rw [combWord_substAt h s 1 t i 0 hi (by omega) (by rw [NonAssocWord.length_one]; omega),
    NonAssocWord.length_one, combWord_one, mul_one, add_zero]

/-- The element `R` of a pair does not change when the two strands are exchanged. -/
theorem permAut_sw_rPair (i : ℕ) :
    permAut R (Fin N) (sw N i) (rPair N i) = (rPair N i : (CompletedChordAlgebra R (Fin N))ˣ) := by
  by_cases hi : i + 1 < N
  · have hsymm : pullU R ![some 1, some 0] (rMatrix R (0 : Fin 2) 1) = rMatrix R (0 : Fin 2) 1 :=
      (pullU_rMatrix_of_filter R ![some 1, some 0] (i := (0 : Fin 2)) (j := 1)
        (a := (1 : Fin 2)) (b := 0) (by decide) (by decide) (by decide)).trans
          (rMatrix_comm R (by decide))
    unfold rPair
    rw [permAut_pullU R]
    conv_rhs => rw [← hsymm, pullU_pullU]
    refine congrArg (fun u => pullU R u _) (funext fun c => ?_)
    rw [sw_symm]
    unfold BraidRep.pair
    rw [sw_apply hi]
    split_ifs <;> first | rfl | omega
  · unfold sw
    rw [dif_neg (by omega), map_one]
    rfl

/-- A crossing of two edges with its sign, without brackets. -/
noncomputable def crossingEl (i : ℕ) (pos : Bool) : Strands R N :=
  inl (if pos then rPair N i else (rPair N i)⁻¹) * inr (sw N i)

/-- The value of a crossing lies between two associators. -/
theorem eventValue_cross (i : ℕ) (pos : Bool) (d m : ℕ) (hi : 2 * d + i + 1 < N) :
    eventValue N h (.cross i pos) d m =
      (inl (assocAt h N (2 * d) i 1 1))⁻¹ * crossingEl (2 * d + i) pos *
        inl (assocAt h N (2 * d) i 1 1) := by
  set q := 2 * d + i with hq
  set a := assoc h N q with ha
  have hR := permAut_sw_rPair (R := R) (N := N) q
  have hs : ∀ z : (CompletedChordAlgebra R (Fin N))ˣ,
      pullU R (keepAbove N (2 * d)) (permAut R (Fin N) (sw N q) z) =
        permAut R (Fin N) (sw N q) (pullU R (keepAbove N (2 * d)) z) := by
    intro z
    conv_rhs => rw [permAut_pullU R]
    rw [show permAut R (Fin N) (sw N q) z = permAut R (Fin N) (sw N q) (pullU R some z) by
        rw [pullU_some R z],
      permAut_pullU R, pullU_pullU]
    refine congrArg (fun u => pullU R u z) (funext fun c => ?_)
    rw [sw_symm]
    unfold keepAbove
    by_cases hc : c.val < 2 * d
    · rw [if_pos hc, if_pos (by rwa [sw_fix q (by omega) (by omega)])]
      rfl
    · rw [if_neg hc, if_neg]
      · rfl
      · rw [sw_apply (by omega)]
        split_ifs <;> omega
  have hkR : pullU R (keepAbove N (2 * d)) (rPair N q : (CompletedChordAlgebra R (Fin N))ˣ) =
      rPair N q := by
    unfold rPair
    rw [pullU_pullU]
    refine congrArg (fun u => pullU R u _) (funext fun c => ?_)
    unfold keepAbove BraidRep.pair
    by_cases hc : c.val < 2 * d
    · rw [if_pos hc, if_neg (by omega), if_neg (by omega)]
      rfl
    · rw [if_neg hc]
      rfl
  have hinv : (crossingEl (R := R) (N := N) q true)⁻¹ = crossingEl q false := by
    simp only [crossingEl, if_true, Bool.false_eq_true, if_false]
    rw [mul_inv_rev, ← map_inv inl, ← map_inv inr,
      show (sw N q)⁻¹ = sw N q from sw_symm q, inr_mul_inl, map_inv, hR]
  have gen : braidRep h N (eventBraid N (.cross i pos) d m) =
      (inl a)⁻¹ * crossingEl q pos * inl a := by
    have e := braidRep_letterBraid' h (N := N) (i := q) hi
    rw [map_inv] at e
    cases pos
    · simp only [eventBraid, Bool.false_eq_true, if_false, map_inv, ← hq, e]
      rw [show inl (rPair N q) * (inr (sw N q) : Strands R N) = crossingEl q true from rfl,
        mul_inv_rev, mul_inv_rev, inv_inv, hinv, mul_assoc]
    · simp only [eventBraid, if_true, ← hq, e, crossingEl, ← ha]
  show inl (pullU R (keepAbove N (2 * d)) (braidRep h N (eventBraid N (.cross i pos) d m)).left) *
    inr (braidRep h N (eventBraid N (.cross i pos) d m)).right = _
  rw [gen, ← pullU_keepAbove_assoc h d i, ← hq, ← ha]
  simp only [crossingEl, mul_left, mul_right, inv_left, inv_right, left_inl, right_inl, left_inr,
    right_inr, inv_one, map_one, MulAut.one_apply, one_mul, mul_one, map_mul, map_inv, hs]
  rw [show pullU R (keepAbove N (2 * d))
      (if pos then rPair N q else (rPair N q)⁻¹ : (CompletedChordAlgebra R (Fin N))ˣ) =
        if pos then rPair N q else (rPair N q)⁻¹ by
      cases pos <;> simp [hkR]]
  simp only [mul_assoc]
  rw [inr_mul_inl]

/-- **A crossing between the brackets.** -/
theorem crossing_mul_combWord (i : ℕ) (pos : Bool) (d m : ℕ) (t : FreeMagma Unit)
    (hi : i < t.length) (hN : 2 * d + t.length + 1 ≤ N) :
    crossingEl (2 * d + i) pos *
        inl (combWord h N (2 * d)
          (NonAssocWord.substAt (NonAssocWord.of () * NonAssocWord.of ()) t i) 0) =
      inl (combWord h N (2 * d)
          (NonAssocWord.substAt (NonAssocWord.of () * NonAssocWord.of ()) t i) 0) *
        eventValue N h (.cross i pos) d m := by
  set q := 2 * d + i with hq
  set a := assocAt h N (2 * d) i 1 1
  set D := pullU R (blow N q 2) (comb h N (2 * d) t 0) with hD
  rw [combWord_substAt_pair h _ i t hi hN, ← hq, ← hD, map_mul,
    eventValue_cross h i pos d m (by omega)]
  have hsD : permAut R (Fin N) (sw N q) D = D := by
    refine permAut_pullU_of_fix _ _ (fun c => ?_) _
    rw [sw_symm]
    by_cases hc : c.val = q ∨ c.val = q + 1
    · have e : ∀ x : Fin N, x.val = q ∨ x.val = q + 1 → blow N q 2 x = some ⟨q, by omega⟩ := by
        intro x hx
        unfold blow
        rw [dif_neg (by omega), if_pos (by omega)]
      rw [e c hc, e _ ?_]
      rw [sw_apply (by omega)]
      rcases hc with hc | hc <;> simp [hc]
    · rw [sw_fix q (by omega) (by omega)]
  have hRD : Commute D (rPair N q : (CompletedChordAlgebra R (Fin N))ˣ) := by
    refine commute_pullU_pullU_of_fibre R _ _ ⟨q, by omega⟩ (fun c hc => ?_) _ _
    unfold BraidRep.pair at hc
    split_ifs at hc with h1 h2 <;>
    · first
      | exact absurd rfl hc
      | (unfold blow
         rw [dif_neg (by omega), if_pos (by omega)])
  have hX : crossingEl q pos * (inl D : Strands R N) = inl D * crossingEl q pos := by
    unfold crossingEl
    rw [mul_assoc, inr_mul_inl, hsD, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    cases pos
    · exact hRD.inv_right.symm.eq
    · exact hRD.symm.eq
  rw [← mul_assoc (crossingEl q pos), hX]
  simp only [hq, mul_assoc, mul_inv_cancel_left]

/-- The places of a pair above a maximum come from the pair of the maximum, and the places beside
it from the places beside the maximum. -/
theorem blow_symm_cap {i d m : ℕ} (fl : Bool) (hi : i ≤ m) (hroom : 2 * d + m + 2 ≤ N)
    {a b : Fin N} (ha : a.val = 2 * d + m) (hb : b.val = 2 * d + m + 1) :
    blow N (2 * d + i) 2 ((flipPerm N (2 * d + m) fl * slidePerm N (2 * d + i) (m - i)).symm a) =
        blow N (2 * d + i) 2
          ((flipPerm N (2 * d + m) fl * slidePerm N (2 * d + i) (m - i)).symm b) ∧
      ∀ (c j : Fin N), j.val < 2 * d + m + 1 →
        (dropPair a b (fun c => blow N (2 * d + i) 2
            ((flipPerm N (2 * d + m) fl * slidePerm N (2 * d + i) (m - i)).symm c)) c = some j ↔
          blow N (2 * d + i) 0 c = some j) := by
  set q := 2 * d + i with hq
  set Q := flipPerm N (2 * d + m) fl * slidePerm N q (m - i) with hQ
  have hfwd : ∀ c : Fin N,
      (c.val < q ∨ q + (m - i) + 2 ≤ c.val → Q c = c) ∧
      (q + 2 ≤ c.val → c.val < q + (m - i) + 2 → (Q c).val + 2 = c.val) ∧
      (c.val = q ∨ c.val = q + 1 → (Q c).val = 2 * d + m ∨ (Q c).val = 2 * d + m + 1) := by
    intro c
    refine ⟨fun hc => ?_, fun h1 h2 => ?_, fun hc => ?_⟩
    · rw [hQ, Equiv.Perm.mul_apply, slidePerm_fix _ _ hc, flipPerm_fix _ _ (by omega) (by omega)]
    · have e := slidePerm_between q (m - i) (by omega) h1 h2
      rw [hQ, Equiv.Perm.mul_apply, flipPerm_fix _ _ (by omega) (by omega)]
      exact e
    · have e := slidePerm_apply (N := N) q (m - i) (by omega) (c := c)
      rw [hQ, Equiv.Perm.mul_apply]
      refine flipPerm_pair _ fl (by omega) ?_
      rcases hc with hc | hc
      · exact Or.inl (by rw [e.1 hc]; omega)
      · exact Or.inr (by rw [e.2 hc]; omega)
  have hback : ∀ c : Fin N,
      (c.val = 2 * d + m ∨ c.val = 2 * d + m + 1) ∧
          ((Q.symm c).val = q ∨ (Q.symm c).val = q + 1) ∨
        c.val < q ∧ (Q.symm c).val = c.val ∨
        2 * d + m + 2 ≤ c.val ∧ (Q.symm c).val = c.val ∨
        q ≤ c.val ∧ c.val < 2 * d + m ∧ (Q.symm c).val = c.val + 2 := by
    intro c
    obtain ⟨h1, h2, h3⟩ := hfwd (Q.symm c)
    rw [Equiv.apply_symm_apply] at h1 h2 h3
    by_cases hx : (Q.symm c).val < q ∨ q + (m - i) + 2 ≤ (Q.symm c).val
    · have := congrArg Fin.val (h1 hx)
      omega
    · by_cases hp : (Q.symm c).val = q ∨ (Q.symm c).val = q + 1
      · exact Or.inl ⟨h3 hp, hp⟩
      · have := h2 (by omega) (by omega)
        omega
  refine ⟨?_, fun c j hj => ?_⟩
  · have e : ∀ c : Fin N, c.val = 2 * d + m ∨ c.val = 2 * d + m + 1 →
        blow N q 2 (Q.symm c) = some ⟨q, by omega⟩ := by
      intro c hc
      have := hback c
      unfold blow
      rw [dif_neg (by omega), if_pos (by omega)]
    rw [e a (Or.inl ha), e b (Or.inr hb)]
  · have := hback c
    have hc := c.isLt
    unfold dropPair blow
    simp only [Fin.ext_iff]
    split_ifs <;>
      simp only [Option.some_inj, Fin.ext_iff, false_iff, iff_false] <;> omega

/-- The places of a pair below a minimum come from the pair of the minimum, and the places beside
it from the places beside the minimum, two places further to the left. -/
theorem blow_cup {i d : ℕ} (fl : Bool) (hroom : 2 * d + i + 2 ≤ N)
    {a b : Fin N} (ha : a.val = 2 * d) (hb : b.val = 2 * d + 1) :
    blow N (2 * d + i) 2 ((slidePerm N (2 * d) i * flipPerm N (2 * d) fl) a) =
        blow N (2 * d + i) 2 ((slidePerm N (2 * d) i * flipPerm N (2 * d) fl) b) ∧
      ∀ (c j : Fin N), 2 * d ≤ j.val →
        (dropPair a b (fun c => blow N (2 * d + i) 2
            ((slidePerm N (2 * d) i * flipPerm N (2 * d) fl) c)) c = some j ↔
          (if hc : 2 ≤ c.val then blow N (2 * d + i) 0 ⟨c.val - 2, by omega⟩ else none) =
            some j) := by
  set q := 2 * d + i with hq
  set Q := slidePerm N (2 * d) i * flipPerm N (2 * d) fl with hQ
  have hfwd : ∀ c : Fin N,
      (c.val = 2 * d ∨ c.val = 2 * d + 1) ∧ ((Q c).val = q ∨ (Q c).val = q + 1) ∨
        c.val < 2 * d ∧ (Q c).val = c.val ∨
        q + 2 ≤ c.val ∧ (Q c).val = c.val ∨
        2 * d + 2 ≤ c.val ∧ c.val < q + 2 ∧ (Q c).val + 2 = c.val := by
    intro c
    by_cases hp : c.val = 2 * d ∨ c.val = 2 * d + 1
    · refine Or.inl ⟨hp, ?_⟩
      have e := slidePerm_apply (N := N) (2 * d) i (by omega) (c := flipPerm N (2 * d) fl c)
      rw [hQ, Equiv.Perm.mul_apply]
      rcases flipPerm_pair (2 * d) fl (by omega) hp with h1 | h1
      · exact Or.inl (e.1 h1)
      · exact Or.inr (e.2 h1)
    · have e : Q c = slidePerm N (2 * d) i c := by
        rw [hQ, Equiv.Perm.mul_apply, flipPerm_fix _ _ (by omega) (by omega)]
      rw [e]
      by_cases hx : c.val < 2 * d ∨ 2 * d + i + 2 ≤ c.val
      · rw [slidePerm_fix _ _ hx]
        omega
      · have := slidePerm_between (2 * d) i (by omega) (c := c) (by omega) (by omega)
        omega
  refine ⟨?_, fun c j hj => ?_⟩
  · have e : ∀ c : Fin N, c.val = 2 * d ∨ c.val = 2 * d + 1 →
        blow N q 2 (Q c) = some ⟨q, by omega⟩ := by
      intro c hc
      have := hfwd c
      unfold blow
      rw [dif_neg (by omega), if_pos (by omega)]
    rw [e a (Or.inl ha), e b (Or.inr hb)]
  · have := hfwd c
    have hc := c.isLt
    unfold dropPair blow
    simp only [Fin.ext_iff]
    split_ifs <;>
      simp only [Option.some_inj, Fin.ext_iff, false_iff, iff_false] <;> omega

section Closing

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module R V]
  {K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V} {τ : Equiv.Perm (Fin (2 * n))}

omit [Algebra ℚ R] in
/-- What is cabled along a map with one value on two strands, or along it without the two strands,
is cabled along their merging, and without them it is what is cabled along the map without
them. -/
theorem pullU_merge {ι : Type} [DecidableEq ι] {κ : Type} [DecidableEq κ] [Fintype κ] {a b : κ}
    (f : κ → Option ι) (hf : f a = f b) (y : (CompletedChordAlgebra R ι)ˣ) (u : κ → Option ι)
    (hu : u = f ∨ u = dropPair a b f) :
    pullU R (fun c => some (if c = b then a else c)) (pullU R u y) = pullU R u y ∧
      pullU R (dropPair a b fun c => some (if c = b then a else c)) (pullU R u y) =
        pullU R (dropPair a b f) y := by
  have hab' : u a = u b := by
    rcases hu with rfl | rfl
    · exact hf
    · simp [dropPair]
  refine ⟨pullU_pullU_eq R _ _ _ (fun c => ?_) y, pullU_pullU_eq R _ _ _ (fun c => ?_) y⟩
  · show u (if c = b then a else c) = u c
    split_ifs with hc
    · rw [hc, hab']
    · rfl
  · unfold dropPair
    by_cases hc : c = a ∨ c = b
    · rw [if_pos hc, if_pos hc]
      rfl
    · rw [if_neg hc, if_neg hc]
      show u (if c = b then a else c) = f c
      rw [if_neg fun e => hc (Or.inr e)]
      rcases hu with rfl | rfl
      · rfl
      · exact if_neg hc

open Plat in
/-- Under a new cap a cabled factor may lose the strands of the cap. -/
theorem IsClosing.map_birth_drop (hK : IsClosing K τ) (j : Fin n) {G : Strands R (2 * n)}
    (hG : G ∈ low R (2 * j.val)) {ι : Type} [DecidableEq ι] (f : Fin (2 * n) → Option ι)
    (hf : f (even j) = f (odd j)) (y : (CompletedChordAlgebra R ι)ˣ) (X : Strands R (2 * n)) :
    K (G * inl (pullU R f y) * X).left.val =
      K (G * inl (pullU R (dropPair (even j) (odd j) f) y) * X).left.val := by
  obtain ⟨h1, h2⟩ := pullU_merge (R := R) f hf y f (Or.inl rfl)
  obtain ⟨h3, h4⟩ := pullU_merge (R := R) f hf y _ (Or.inr rfl)
  have e := hK.map_birth j hG (fun c => some (if c = odd j then even j else c))
    (by simp [even_ne_odd j j])
    (pullU R f y * (pullU R (dropPair (even j) (odd j) f) y)⁻¹)
    (by rw [map_mul, map_inv, h2, h4, mul_inv_cancel])
    (inl (pullU R (dropPair (even j) (odd j) f) y) * X)
  rw [map_mul (pullU R _), map_inv (pullU R _), h1, h3, map_mul inl, map_inv inl] at e
  simp only [← mul_assoc] at e
  rwa [inv_mul_cancel_right] at e

open Plat in
/-- Over a last cup a cabled factor may lose the strands of the cup. -/
theorem IsClosing.map_death_drop (hK : IsClosing K τ) (j : Fin n) {G X : Strands R (2 * n)}
    (hX : X ∈ above R (2 * j.val + 2)) (hτ : (G * X).right = τ) {ι : Type} [DecidableEq ι]
    (f : Fin (2 * n) → Option ι) (hf : f (even j) = f (odd j))
    (y : (CompletedChordAlgebra R ι)ˣ) :
    K (G * inl (pullU R f y) * X).left.val =
      K (G * inl (pullU R (dropPair (even j) (odd j) f) y) * X).left.val := by
  obtain ⟨h1, h2⟩ := pullU_merge (R := R) f hf y f (Or.inl rfl)
  obtain ⟨h3, h4⟩ := pullU_merge (R := R) f hf y _ (Or.inr rfl)
  have e := hK.map_death j (G := G * inl (pullU R (dropPair (even j) (odd j) f) y)) hX
    (by rw [← hτ]; simp only [mul_right, right_inl, mul_one])
    (fun c => some (if c = odd j then even j else c)) (by simp [even_ne_odd j j])
    ((pullU R (dropPair (even j) (odd j) f) y)⁻¹ * pullU R f y)
    (by rw [map_mul, map_inv, h2, h4, inv_mul_cancel])
  rw [map_mul (pullU R _), map_inv (pullU R _), h1, h3, map_mul inl, map_inv inl] at e
  simp only [← mul_assoc] at e
  rwa [mul_inv_cancel_right] at e

/-- **A maximum between the brackets.** -/
theorem IsClosing.map_cap_combWord (hK : IsClosing K τ) {i d m : ℕ} (fl : Bool)
    (t : FreeMagma Unit) (ht : t.length = m + 1) (hi : i < t.length) (hm : m % 2 = 0)
    (hroom : 2 * d + m + 2 ≤ 2 * n) {G E : Strands R (2 * n)}
    (hG : G ∈ low R (2 * d + m)) :
    K (G * inr (flipPerm (2 * n) (2 * d + m) fl * slidePerm (2 * n) (2 * d + i) (m - i)) *
        inl (combWord h (2 * n) (2 * d)
          (NonAssocWord.substAt (NonAssocWord.of () * NonAssocWord.of ()) t i) 0) * E).left.val =
      K (G * inl (combWord h (2 * n) (2 * d) (NonAssocWord.substAt 1 t i) 0) *
        eventValue (2 * n) h (.cap i fl) d m * E).left.val := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, 2 * j.val = 2 * d + m := by
    obtain ⟨p, hp⟩ : ∃ p, 2 * p = 2 * d + m := ⟨d + m / 2, by omega⟩
    exact ⟨⟨p, by omega⟩, hp⟩
  have hb : (Plat.odd j).val = 2 * d + m + 1 := by rw [Plat.val_odd, hj]
  obtain ⟨hab, hwin⟩ := blow_symm_cap (N := 2 * n) fl (by omega : i ≤ m) hroom
    (a := Plat.even j) hj hb
  have hz : pullU R (dropPair (Plat.even j) (Plat.odd j) fun c => blow (2 * n) (2 * d + i) 2
      ((flipPerm (2 * n) (2 * d + m) fl * slidePerm (2 * n) (2 * d + i) (m - i)).symm c))
        (comb h (2 * n) (2 * d) t 0) =
      combWord h (2 * n) (2 * d) (NonAssocWord.substAt 1 t i) 0 := by
    rw [combWord_substAt_one h _ i t hi (by omega)]
    exact pullU_congr_of_mem_localSubgroup h (comb_mem h (2 * d) t 0) _ _
      fun c j' hj' => hwin c j' (by have := hj'.2; omega)
  show _ = K (G * inl _ *
    (inr _ * inl (pullU R (keepAbove (2 * n) (2 * d)) (assoc h (2 * n) (2 * d + i)))) * E).left.val
  rw [pullU_keepAbove_assoc h d i, combWord_substAt_pair h _ i t hi (by omega), map_mul inl,
    ← hz]
  have e := hK.map_birth_drop j (hj ▸ hG) (fun c => blow (2 * n) (2 * d + i) 2
      ((flipPerm (2 * n) (2 * d + m) fl * slidePerm (2 * n) (2 * d + i) (m - i)).symm c))
    hab (comb h (2 * n) (2 * d) t 0)
    (inr (flipPerm (2 * n) (2 * d + m) fl * slidePerm (2 * n) (2 * d + i) (m - i)) *
      inl (assocAt h (2 * n) (2 * d) i 1 1) * E)
  simp only [mul_assoc] at e ⊢
  rw [← mul_assoc (inr _) (inl (pullU R (blow (2 * n) (2 * d + i) 2) _)), inr_mul_inl,
    permAut_pullU R]
  simp only [mul_assoc]
  exact e

/-- **A minimum between the brackets.** -/
theorem IsClosing.map_cup_combWord (hK : IsClosing K τ) {i d m : ℕ} (fl : Bool)
    (t : FreeMagma Unit) (ht : t.length + 1 = m) (hi : i < t.length)
    (hfit : 2 * d + m ≤ 2 * n) {G E : Strands R (2 * n)}
    (hE : E ∈ above R (2 * (d + 1)))
    (hτ : (G * inr (slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) * E).right = τ) :
    K (G * inr (slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) *
        inl (combWord h (2 * n) (2 * (d + 1)) (NonAssocWord.substAt 1 t i) 0) * E).left.val =
      K (G * inl (combWord h (2 * n) (2 * d)
          (NonAssocWord.substAt (NonAssocWord.of () * NonAssocWord.of ()) t i) 0) *
        eventValue (2 * n) h (.cup i fl) d m * E).left.val := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val = d := ⟨⟨d, by omega⟩, rfl⟩
  obtain ⟨hab, hwin⟩ := blow_cup (N := 2 * n) (i := i) (d := d) fl (by omega)
    (a := Plat.even j) (b := Plat.odd j) (by rw [Plat.val_even, hj]) (by rw [Plat.val_odd, hj])
  set sh : Fin (2 * n) → Option (Fin (2 * n)) := fun c =>
    if hc : 2 ≤ c.val then some ⟨c.val - 2, by omega⟩ else none with hsh
  have hshift : combWord h (2 * n) (2 * (d + 1)) (NonAssocWord.substAt 1 t i) 0 =
      pullU R sh (combWord h (2 * n) (2 * d) (NonAssocWord.substAt 1 t i) 0) := by
    have hl := NonAssocWord.length_substAt (α := Unit) 1 t i hi
    rw [NonAssocWord.length_one] at hl
    revert hl
    induction NonAssocWord.substAt (1 : NonAssocWord Unit) t i using WithOne.recOneCoe with
    | one =>
      intro _
      rw [combWord_one, combWord_one, map_one]
    | coe u =>
      intro hl
      rw [NonAssocWord.length_coe] at hl
      rw [combWord_coe, combWord_coe, show 2 * (d + 1) = 2 * d + 2 by omega]
      refine (pullU_comb h sh 2 (fun c x hcx => ?_) (fun c hcx => ?_) (2 * d) u 0 (by omega)).symm
      · simp only [hsh] at hcx
        split_ifs at hcx with hc
        rw [Option.some_inj] at hcx
        rw [← hcx]
        dsimp only
        omega
      · simp only [hsh] at hcx
        split_ifs at hcx with hc
        exact Or.inl (by omega)
  have hz : pullU R (dropPair (Plat.even j) (Plat.odd j) fun c => blow (2 * n) (2 * d + i) 2
      ((slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) c))
        (comb h (2 * n) (2 * d) t 0) =
      combWord h (2 * n) (2 * (d + 1)) (NonAssocWord.substAt 1 t i) 0 := by
    rw [hshift, combWord_substAt_one h _ i t hi (by omega), pullU_pullU]
    refine pullU_congr_of_mem_localSubgroup h (comb_mem h (2 * d) t 0) _ _ fun c j' hj' => ?_
    rw [hwin c j' hj'.1, hsh]
    by_cases h2 : 2 ≤ c.val
    · simp only [dif_pos h2, Option.bind_some]
    · simp only [dif_neg h2, Option.bind_none]
  have e := hK.map_death_drop j
    (G := G * inr (slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl)) (X := E)
    (by rw [hj]; exact hE) hτ (fun c => blow (2 * n) (2 * d + i) 2
      ((slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) c))
    hab (comb h (2 * n) (2 * d) t 0)
  show _ = K (G * inl _ *
    (inl (pullU R (keepAbove (2 * n) (2 * d)) (assoc h (2 * n) (2 * d + i))⁻¹) * inr _) *
      E).left.val
  rw [map_inv, pullU_keepAbove_assoc h d i, combWord_substAt_pair h _ i t hi (by omega),
    map_mul inl, map_inv inl, ← hz, ← e]
  have hmove : (inl (pullU R (blow (2 * n) (2 * d + i) 2) (comb h (2 * n) (2 * d) t 0)) :
      Strands R (2 * n)) * inr (slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) =
        inr (slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) *
          inl (pullU R (fun c => blow (2 * n) (2 * d + i) 2
            ((slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) fl) c))
              (comb h (2 * n) (2 * d) t 0)) := by
    rw [inr_mul_inl, permAut_pullU R]
    simp only [Equiv.apply_symm_apply]
  simp only [mul_assoc]
  rw [mul_inv_cancel_left, ← mul_assoc (inl _) (inr _), hmove]
  simp only [mul_assoc]

end Closing

end SlicedPlat

end StrandChord
