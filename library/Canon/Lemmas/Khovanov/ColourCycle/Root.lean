/-
A piece that is the whole diagram gives a cycle in colour coordinates.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Glue
import Canon.Lemmas.Khovanov.ColourCycle.Bridge

/-!
# The root of a tree of pieces

The leaves of the tree of pieces list the crossings in an order of their own.  Multiplied by the
sign of this order on the 1-smoothed crossings and divided by the product of the roots of all
points, the expansion of a generator of the whole diagram without boundary satisfies Lee's local
equations with the signs of the crossing numbers.

* `KhovanovB.ColourCycle.sum_edgeSign_rootValue`: the equations.
* `KhovanovB.ColourCycle.rootValue_mem_fil`: the degree.
-/

namespace KhovanovB

namespace ColourCycle

open Diagram Equiv

/-- The number of crossings of a list that are 1-smoothed and smaller than a crossing. -/
def onesBelow (L : List ℕ) (s : ℕ → Bool) (c : ℕ) : ℕ :=
  L.countP fun k => s k && decide (k < c)

/-- The number of pairs of 1-smoothed crossings of a list in the opposite order. -/
def inversions : List ℕ → (ℕ → Bool) → ℕ
  | [], _ => 0
  | c :: L, s => (if s c then onesBelow L s c else 0) + inversions L s

/-- Changing one crossing of a list back removes it from a count. -/
theorem onesBelow_update {s : ℕ → Bool} {d c : ℕ} : ∀ {L : List ℕ}, L.Nodup → d ∈ L →
    s d = true →
    onesBelow L (Function.update s d false) c + (if d < c then 1 else 0) = onesBelow L s c := by
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons e L ih =>
    intro hnd hmem hd
    obtain ⟨he, hnd'⟩ := List.nodup_cons.1 hnd
    simp only [onesBelow, List.countP_cons] at ih ⊢
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · have hcongr : L.countP (fun k => Function.update s d false k && decide (k < c)) =
          L.countP (fun k => s k && decide (k < c)) :=
        List.countP_congr fun k hk => by
          rw [Function.update_of_ne (fun e : k = d => he (e ▸ hk))]
      rw [hcongr, Function.update_self, hd]
      by_cases h : d < c <;> simp [h]
    · have hne : e ≠ d := fun e' => he (e' ▸ hmem')
      rw [Function.update_of_ne hne, ← ih hnd' hmem' hd]
      ring

/-- The pairs in the opposite order do not see crossings outside the list. -/
theorem inversions_congr : ∀ {L : List ℕ} {s s' : ℕ → Bool}, (∀ c ∈ L, s c = s' c) →
    inversions L s = inversions L s' := by
  intro L
  induction L with
  | nil => exact fun _ => rfl
  | cons c L ih =>
    intro s s' h
    have h' : ∀ d ∈ L, s d = s' d := fun d hd => h d (List.mem_cons_of_mem _ hd)
    have e : onesBelow L s c = onesBelow L s' c :=
      List.countP_congr fun k hk => by rw [h' k hk]
    simp only [inversions, h c List.mem_cons_self, e, ih h']

/-- The sum with the signs of the numbers of the crossings. -/
theorem sum_onesBelow (k : ℕ → Bool) (s : ℕ → Bool) (F : (ℕ → Bool) → ℂ) :
    ∀ L : List ℕ, L.Nodup →
      (L.map fun c => if s c then (-1) ^ onesBelow L s c * pairValue k (2 * c, 2 * c + 1) *
        ((-1) ^ inversions L (Function.update s c false) * F (Function.update s c false))
        else 0).sum = (-1) ^ inversions L s * edgeSum k L s F := by
  intro L
  induction L with
  | nil => simp [edgeSum]
  | cons c L ih =>
    intro hnd
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.1 hnd
    have hbelow : onesBelow (c :: L) s c = onesBelow L s c := by
      simp [onesBelow]
    have htail : ∀ d ∈ L, (if s d then (-1 : ℂ) ^ onesBelow (c :: L) s d *
          pairValue k (2 * d, 2 * d + 1) * ((-1) ^ inversions (c :: L) (Function.update s d false) *
            F (Function.update s d false)) else 0) =
        (if s c then -(-1) ^ onesBelow L s c else 1) * (if s d then (-1) ^ onesBelow L s d *
          pairValue k (2 * d, 2 * d + 1) * ((-1) ^ inversions L (Function.update s d false) *
            F (Function.update s d false)) else 0) := by
      intro d hd
      have hcd : c ≠ d := fun e => hc (e ▸ hd)
      by_cases hsd : s d = true
      · have h1 : onesBelow (c :: L) s d =
            onesBelow L s d + if s c && decide (c < d) then 1 else 0 := by
          simp [onesBelow, List.countP_cons]
        have h2 : inversions (c :: L) (Function.update s d false) =
            (if s c then onesBelow L (Function.update s d false) c else 0) +
              inversions L (Function.update s d false) := by
          rw [inversions, Function.update_of_ne hcd]
        rw [if_pos hsd, if_pos hsd, h1, h2]
        cases hsc : s c
        · simp
        · have h3 := onesBelow_update (c := c) hnd' hd hsd
          simp only [Bool.true_and, if_true, decide_eq_true_eq]
          rw [← h3]
          rcases lt_or_gt_of_ne hcd with h | h
          · rw [if_pos h, if_neg (by omega)]
            simp only [pow_add, pow_one, add_zero]
            ring
          · rw [if_neg (by omega), if_pos h]
            simp only [pow_add, pow_one, add_zero]
            ring
      · simp [hsd]
    have hcons : inversions (c :: L) s =
        (if s c then onesBelow L s c else 0) + inversions L s := rfl
    rw [List.map_cons, List.sum_cons, List.map_congr_left htail, List.sum_map_mul_left,
      ih hnd', hbelow, hcons, edgeSum]
    cases hsc : s c
    · simp
    · have e : inversions (c :: L) (Function.update s c false) = inversions L s := by
        rw [inversions, Function.update_self]
        simp only [Bool.false_eq_true, if_false, zero_add]
        refine inversions_congr fun d hd => Function.update_of_ne (fun h => hc ?_) _ _
        rw [← h]
        exact hd
      rw [e]
      simp only [if_true, pow_add]
      ring

variable {D : PD} {N : ℕ} [NeZero N] (Q : Points D (Fin N))

/-- A state read at all numbers. -/
def extendState (s : D.State) (i : ℕ) : Bool :=
  if h : i < D.numCrossings then s ⟨i, h⟩ else false

/-- The permutation of the points for a state on all numbers. -/
noncomputable def statePerm (s : ℕ → Bool) : Perm (Fin N) :=
  Q.perm fun c => s c.val

omit [NeZero N] in
/-- The permutation of an extended state. -/
theorem statePerm_extendState (s : D.State) : statePerm Q (extendState s) = Q.perm s := by
  unfold statePerm
  congr 1
  funext c
  simp [extendState]

/-- The chain of a piece that is the whole diagram. -/
noncomputable def rootValue (L : List ℕ)
    (val : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ) (s : D.State) (κ : Fin N → Bool) : ℂ :=
  (-1) ^ inversions L (extendState s) * (∏ x, root (κ x))⁻¹ * val 0 (extendState s) κ

/-- A count over the crossings listed in any order. -/
theorem countP_eq_card {L : List ℕ} (hperm : L.Perm (List.range D.numCrossings))
    (P : ℕ → Bool) :
    L.countP P = (Finset.univ.filter fun c : D.Crossing => P c.val = true).card := by
  rw [hperm.countP_eq, ← List.map_coe_finRange_eq_range, List.countP_map]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup]
  · congr 1
    ext c
    simp
  · exact (List.nodup_finRange _).filter _

variable {L : List ℕ} {T : Layer} {val : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ}
  (h : IsPiece (statePerm Q) L T val) (hperm : L.Perm (List.range D.numCrossings))
  (hpos : 0 < T.checked) (htab : (T.gen 0).tab = [])

include h hperm hpos htab

/-- **The local equations of the whole diagram.** -/
theorem sum_edgeSign_rootValue (hbd : (T.gen 0).bd = [])
    (ha : ∀ c : D.Crossing, Q.a c = point N (2 * c.val))
    (hb : ∀ c : D.Crossing, Q.b c = point N (2 * c.val + 1)) (s : D.State) (κ : Fin N → Bool) :
    ∑ c : D.Crossing, (if s c = true then (edgeSign (Function.update s c false) c : ℂ) *
      flip (Q.a c) (Q.b c) κ * rootValue L val (Function.update s c false) κ else 0) = 0 := by
  have hnd : L.Nodup := hperm.nodup_iff.2 List.nodup_range
  have hinv : TableInvariant (T.gen 0).tab (onNumbers κ) := by
    rw [htab]
    exact fun x => rfl
  have he := h.equation 0 hpos (extendState s) κ hinv
  rw [hbd, List.map_nil, List.sum_nil, mul_eq_zero] at he
  have he' : edgeSum (onNumbers κ) L (extendState s) (fun s' => val 0 s' κ) = 0 :=
    he.resolve_left (Int.cast_ne_zero.2 h.delta_ne)
  have key := sum_onesBelow (onNumbers κ) (extendState s) (fun s' => val 0 s' κ) L hnd
  rw [he', mul_zero, (hperm.map _).sum_eq, ← List.map_coe_finRange_eq_range, List.map_map] at key
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] at key
  simp only [Function.comp_apply] at key
  have hupd : ∀ c : D.Crossing, extendState (Function.update s c false) =
      Function.update (extendState s) c.val false := by
    intro c
    funext i
    by_cases hi : i = c.val
    · subst hi
      simp [extendState]
    · rw [Function.update_of_ne hi]
      by_cases hlt : i < D.numCrossings
      · have hne : (⟨i, hlt⟩ : D.Crossing) ≠ c := fun e => hi (congrArg Fin.val e)
        simp [extendState, hlt, Function.update_of_ne hne]
      · simp [extendState, hlt]
  calc _ = (∏ x, root (κ x))⁻¹ * ∑ c : D.Crossing, (if extendState s c.val then
        (-1) ^ onesBelow L (extendState s) c.val *
          pairValue (onNumbers κ) (2 * c.val, 2 * c.val + 1) *
          ((-1) ^ inversions L (Function.update (extendState s) c.val false) *
            val 0 (Function.update (extendState s) c.val false) κ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsc : extendState s c.val = s c := by simp [extendState]
        rw [hsc]
        by_cases hc : s c = true
        · rw [if_pos hc, if_pos hc, rootValue, hupd, ha, hb]
          have hsign : (edgeSign (Function.update s c false) c : ℂ) =
              (-1) ^ onesBelow L (extendState s) c.val := by
            rw [edgeSign, onesBelow, countP_eq_card hperm]
            push_cast
            congr 2
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
              decide_eq_true_eq]
            constructor
            · rintro ⟨h1, h2⟩
              rw [Function.update_of_ne (ne_of_lt h1)] at h2
              exact ⟨by simpa [extendState] using h2, h1⟩
            · rintro ⟨h1, h2⟩
              have h3 : d < c := h2
              exact ⟨h3, by rw [Function.update_of_ne (ne_of_lt h3)]
                            simpa [extendState] using h1⟩
          rw [hsign]
          show _ * pairValue (onNumbers κ) (2 * c.val, 2 * c.val + 1) * _ = _
          ring
        · rw [if_neg hc, if_neg hc, mul_zero]
    _ = 0 := by
        rw [show (∑ c : D.Crossing, _) = (0 : ℂ) from key, mul_zero]

/-- **The degree of the whole diagram.** -/
theorem rootValue_mem_fil (hN : N = 2 * D.numCrossings) {M : ℤ}
    (hM : M ≤ N + (T.gen 0).deg) (s : D.State) :
    rootValue L val s ∈ Fil (Q.perm s)
      (M - ((Finset.univ.filter fun c => s c = true).card : ℤ)) := by
  have hfun : rootValue L val s = ((-1 : ℂ) ^ inversions L (extendState s)) •
      fun κ => (∏ x, root (κ x))⁻¹ * val 0 (extendState s) κ := by
    funext κ
    simp only [rootValue, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  refine Submodule.smul_mem _ _ ?_
  rcases h.degree 0 hpos (extendState s) with h0 | hdeg
  · convert Submodule.zero_mem _ using 1
    funext κ
    simp [h0]
  · obtain ⟨σ, -, hσ, hmem⟩ := hdeg 1 (by
      rw [htab]
      exact fun x _ => rfl)
    have hσeq : (1 : Perm (Fin N)) * σ = Q.perm s := by
      refine Equiv.ext fun z => ?_
      have hz : z.val ∈ crossingPoints L := mem_crossingPoints.2
        (hperm.mem_iff.2 (List.mem_range.2 (by have := z.isLt; omega)))
      have hpz : point N z.val = z := by simp [point]
      rw [← hpz, hσ _ hz, statePerm_extendState, hpz]
    have h1 := hmem _ _ inv_prod_root_mem_fil
    rw [hσeq] at h1
    refine fil_antitone _ ?_ h1
    have hcount : (L.countP (extendState s) : ℤ) =
        ((Finset.univ.filter fun c => s c = true).card : ℤ) := by
      rw [countP_eq_card hperm]
      simp [extendState]
    rw [Fintype.card_fin]
    omega

end ColourCycle

end KhovanovB
