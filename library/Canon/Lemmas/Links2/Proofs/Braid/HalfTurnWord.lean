/-
The half turn of a bundle of strands draws the Garside element of the braid group.
-/
import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.Braid.Garside
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.HalfTurn

/-!
# Half turns of bundles of strands

`Canon.Skein.RibbonLevel.halfTurnWord` draws the half turn of a bundle of strands, one slice for
each crossing. This drawing is that of a braid word on as many strands, with one letter for each
slice, and the braid of this word is the Garside element `Braid.garside` for the positive half turn
and its inverse for the negative one.

## Main results

* `Published2.Links.HalfTurnWord.exists_braidWord`: the word and its braid.
-/

namespace Published2.Links.HalfTurnWord

open Canon Canon.SlicedTangle Canon.Skein.RibbonLevel

universe u v

section Family

variable {M : Type*} [Monoid M] {s : ℕ → M} {m : ℕ}

/-- The half twist on `s 1, …, s k` and then `s 0 * ⋯ * s k` make the half twist on
`s 0, …, s k`. -/
theorem halfTwist_shift_mul_ascProd (h : Garside.ArtinFamily s m) {k : ℕ} (hk : k + 1 ≤ m) :
    Garside.halfTwist (fun i ↦ s (i + 1)) k * Garside.ascProd s (k + 1) =
      Garside.halfTwist s (k + 1) := by
  have asc : ∀ j ≤ k, Garside.ascProd (fun i ↦ s (i + 1)) j * Garside.ascProd s (k + 1) =
      Garside.ascProd s (k + 1) * Garside.ascProd s j := by
    intro j
    induction j with
    | zero => simp [Garside.ascProd]
    | succ j ih =>
      intro hj
      rw [Garside.ascProd_succ, mul_assoc, h.mul_ascProd (by omega) hk, ← mul_assoc,
        ih (by omega), mul_assoc, ← Garside.ascProd_succ]
  have twist : ∀ j ≤ k, Garside.halfTwist (fun i ↦ s (i + 1)) j * Garside.ascProd s (k + 1) =
      Garside.ascProd s (k + 1) * Garside.halfTwist s j := by
    intro j
    induction j with
    | zero => simp [Garside.halfTwist]
    | succ j ih =>
      intro hj
      rw [Garside.halfTwist_succ, mul_assoc, ih (by omega), ← mul_assoc, asc _ hj, mul_assoc,
        ← Garside.halfTwist_succ]
  exact twist k le_rfl

/-- A homomorphism carries half twists to half twists. -/
theorem map_halfTwistDesc {N : Type*} [Monoid N] (φ : M →* N) {k : ℕ} {s : ℕ → M} {t : ℕ → N}
    (h : ∀ i < k, φ (s i) = t i) :
    φ (Garside.halfTwistDesc s k) = Garside.halfTwistDesc t k := by
  have desc : ∀ {s : ℕ → M} {t : ℕ → N} (j : ℕ), (∀ i < j, φ (s i) = t i) →
      φ (Garside.descProd s j) = Garside.descProd t j := by
    intro s t j
    induction j with
    | zero => simp [Garside.descProd]
    | succ j ih =>
      intro h
      rw [Garside.descProd_succ, Garside.descProd_succ, map_mul, h j (by omega),
        ih fun i hi ↦ h i (by omega)]
  induction k generalizing s t with
  | zero => simp [Garside.halfTwistDesc]
  | succ k ih =>
    rw [Garside.halfTwistDesc_succ, Garside.halfTwistDesc_succ, map_mul, desc _ h,
      ih fun i hi ↦ h (i + 1) (by omega)]

end Family

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The word of the letters `0, 1, …` with one sign draws a bundle that passes across one strand. -/
theorem braidSlices_row (o : Bool) (z : TangleEnd κ) {m : ℕ} {s : List (TangleEnd κ)}
    (hs : s.length = m) :
    braidEnds (n := m + 1) (s ++ [z]) ((List.finRange m).map fun i ↦ (i, o)) = z :: s ∧
      braidSlices (Coupon := Coupon) (n := m + 1) (s ++ [z])
        ((List.finRange m).map fun i ↦ (i, o)) = braidWord o s [z] := by
  subst hs
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a s ih =>
    have hl : [a].length + (s.length + 1) ≤ (a :: s).length + 1 := by simp; omega
    have hw : ((List.finRange (a :: s).length).map fun i ↦ (i, o) :
        BraidWord ((a :: s).length + 1)) =
        (⟨0, by simp⟩, o) :: shiftWord [a].length hl
          ((List.finRange s.length).map fun i ↦ (i, o)) := by
      refine (congrArg (List.map _) (List.finRange_succ (n := s.length))).trans ?_
      rw [List.map_cons, shiftWord, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun i _ ↦ Prod.ext (Fin.ext ?_) rfl)
      simp [add_comm]
    have hs : a :: s ++ [z] = [a] ++ ((s ++ [z]) ++ []) := by simp
    have hz : (s ++ [z]).length = s.length + 1 := by simp
    rw [hw, braidEnds, braidSlices, hs, braidEnds_shiftWord hz hl, braidSlices_shiftWord hz hl,
      ih.1, ih.2]
    simp [swapAt, crossingAt, braidWord, passRight, Slice.whisker]

open BraidGroup in
/-- The last letters of the half turn of a bundle with one more strand. -/
theorem shift_ofWord_mul_row (o : Bool) {m : ℕ} (hl : 1 + m ≤ m + 1) {w : BraidWord m}
    (hw : ofWord w = bif o then Bridge.Braid.groupEquiv m (Braid.garside m)
      else (Bridge.Braid.groupEquiv m (Braid.garside m))⁻¹) :
    shift 1 hl (ofWord w) * ofWord (n := m + 1) ((List.finRange m).map fun i ↦ (i, o)) =
      bif o then Bridge.Braid.groupEquiv (m + 1) (Braid.garside (m + 1))
        else (Bridge.Braid.groupEquiv (m + 1) (Braid.garside (m + 1)))⁻¹ := by
  let S : ℕ → Canon.BraidGroup (m + 1) := fun i ↦
    Bridge.Braid.groupEquiv (m + 1) (Braid.BraidGroup.σNat (m + 1) i)
  have hS : ∀ i : Fin m, S i = σ (n := m + 1) i := fun i ↦ by
    simp only [S, Braid.BraidGroup.σNat_of_lt (n := m + 1) i.2]
    exact Bridge.Braid.groupEquiv_σ (n := m + 1) i
  have hG : Bridge.Braid.groupEquiv (m + 1) (Braid.garside (m + 1)) =
      Garside.halfTwistDesc S m := by
    rw [Braid.garside_eq_halfTwistDesc]
    exact map_halfTwistDesc (Bridge.Braid.groupEquiv (m + 1)).toMonoidHom fun _ _ ↦ rfl
  have hG' : shift 1 hl (Bridge.Braid.groupEquiv m (Braid.garside m)) =
      Garside.halfTwistDesc (fun i ↦ S (i + 1)) (m - 1) := by
    rw [Braid.garside_eq_halfTwistDesc]
    refine map_halfTwistDesc ((shift 1 hl).comp (Bridge.Braid.groupEquiv m).toMonoidHom)
      fun i hi ↦ ?_
    rw [Braid.BraidGroup.σNat_of_lt hi, hS ⟨i + 1, by omega⟩]
    refine (congrArg (shift 1 hl) (Bridge.Braid.groupEquiv_σ _)).trans ?_
    rw [shift_σ]
    congr 2
    exact add_comm 1 i
  have hasc : ∀ (T : ℕ → Canon.BraidGroup (m + 1)), (∀ i : Fin m, T i =
      bif o then σ (n := m + 1) i else (σ (n := m + 1) i)⁻¹) →
      ofWord (n := m + 1) ((List.finRange m).map fun i ↦ (i, o)) = Garside.ascProd T m := by
    intro T hT
    have h : ∀ k, ((List.range k).map T).prod = Garside.ascProd T k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.prod_append, ih, Garside.ascProd_succ,
          List.map_singleton, List.prod_singleton]
    rw [ofWord, List.map_map, ← h, ← List.map_coe_finRange_eq_range, List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ ↦ (hT i).symm)
  have hinv : ∀ k, Garside.ascProd (fun i ↦ (S i)⁻¹) k = (Garside.descProd S k)⁻¹ := fun k ↦ by
    induction k with
    | zero => simp [Garside.ascProd, Garside.descProd]
    | succ k ih => rw [Garside.ascProd_succ, Garside.descProd_succ, ih, mul_inv_rev]
  have hrel : Garside.ArtinFamily S m := by
    refine ⟨fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [S, ← map_mul, (Braid.artinFamily_σNat (m + 1)).comm i j hij hj]
    · simp only [S, ← map_mul, (Braid.artinFamily_σNat (m + 1)).braid i hi]
  rw [hw]
  cases m with
  | zero => cases o <;> simp [Braid.garside] <;> exact ofWord_nil
  | succ k =>
    cases o with
    | false =>
      simp only [cond_false] at hasc ⊢
      rw [map_inv, hG', hasc (fun i ↦ (S i)⁻¹) fun i ↦ congrArg _ (hS i), hinv, hG,
        Garside.halfTwistDesc_succ, mul_inv_rev]
      rfl
    | true =>
      simp only [cond_true] at hasc ⊢
      rw [hG', hasc S hS, hG, hrel.halfTwistDesc_eq le_rfl,
        ← halfTwist_shift_mul_ascProd hrel le_rfl]
      congr 1
      exact hrel.shift.halfTwistDesc_eq le_rfl

open BraidGroup in
/-- **The half turn of a bundle draws the Garside element**: its slices are those of a braid word
for the Garside element when a strand from further left passes over, and of a word for the inverse
of the Garside element otherwise. -/
theorem exists_braidWord (o : Bool) (r : List (TangleEnd κ)) :
    ∃ w : BraidWord r.length,
      halfTurnWord o r = braidSlices (Coupon := Coupon) r.reverse w ∧
        ofWord w = bif o then Bridge.Braid.groupEquiv _ (Braid.garside r.length)
          else (Bridge.Braid.groupEquiv _ (Braid.garside r.length))⁻¹ := by
  induction r with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    rw [ofWord_nil]
    cases o <;> simp [Braid.garside]
  | cons z r ih =>
    obtain ⟨w, hw, hb⟩ := ih
    have hl : [z].length + r.length ≤ r.length + 1 := by simp; omega
    have hr : r.reverse.length = r.length := List.length_reverse
    let row : BraidWord (r.length + 1) := (List.finRange r.length).map fun i ↦ (i, o)
    refine ⟨shiftWord [z].length hl w ++ row, ?_, ?_⟩
    · have h := braidSlices_row (Coupon := Coupon) o z hr
      have h' := braidSlices_shiftWord (Coupon := Coupon) (l := [z]) (r := []) hr hl w
      rw [List.append_nil] at h'
      rw [halfTurnWord, List.reverse_cons, braidSlices_append, h.1, h.2, hw]
      exact congrArg _ h'.symm
    · rw [ofWord_append, ofWord_shiftWord]
      exact shift_ofWord_mul_row o hl hb

end Published2.Links.HalfTurnWord
