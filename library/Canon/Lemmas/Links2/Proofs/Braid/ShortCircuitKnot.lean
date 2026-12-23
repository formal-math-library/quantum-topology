import Canon.Bridge.Proofs.Knot.BrunnianBox
import Canon.Lemmas.Braid.GammaGroup.Bridge
import Canon.Lemmas.Links3.Braid.ShortCircuitMap
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.SnakeKnot

/-!
# The short-circuit closure of a pure braid in two versions

In the proofs a pure braid word on `2 * k + 1` strands is closed to one fixed knot,
`Canon.BraidWord.Snake.knot`: it runs down the first strand, up the second one, and so on, and
turns round in the plane of the picture. The official notion `Braid.IsShortCircuitClosure` is a
relation between an element of the union of the pure braid groups and a knot, in which the closing
arcs in that plane are free. Exactly the knots of the type of the fixed knot are the closures of
the braid of the word.

The knot of the empty word, moved by one to the left, is in the official position. The strands of
the word, drawn in the way of the proofs, are deformed in the box of the braid to the strands of
the official geometric braid.

## Main results

* `Published2.Links.ShortCircuit.isShortCircuitClosure_iff`: a knot is the short-circuit closure of
  the braid of a pure word exactly when it has the type of the knot of the word.
* `Published2.Links.ShortCircuit.exists_word`: the closures of every element of the union arise in
  this way.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Published2.Links.ShortCircuit

open Canon (BraidWord)
open Canon.BraidWord.Snake
open Canon.SnakeCurve (z)
open Braid Braid.IsShortCircuitClosure

variable {k : ℕ}

/-! ### The knot of a word in the official position -/

/-- The vector that moves the strands from the points `1, 2, …` to the points `0, 1, …`. -/
private abbrev left : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]

private theorem add_left_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (v + left) 0 = v 0 - 1 ∧ (v + left) 1 = v 1 ∧ (v + left) 2 = v 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp
  ring

/-- The knot of a pure word, read with the period `2π` and moved by one to the left. -/
theorem exists_moved (w : BraidWord (2 * k + 1))
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot.type = (knot w hw).type ∧
        ∀ t, L 0 t = loop w ((2 * π)⁻¹ * t) + left := by
  obtain ⟨L, hL, hc⟩ := Knot.Link.exists_type_toPeriodOneKnot (knot w hw)
  refine ⟨L.translateBy left 1, ?_, fun t => ?_⟩
  · rw [← hL, Knot.Link.type_toPeriodOneKnot_eq_iff]
    exact (L.isotopicB_translateBy _).symm
  · change L 0 t + (1 : ℝ) • left = _
    rw [hc, one_smul]
    rfl

/-- A point of the official box is, moved back to the right, in the box of the proofs. -/
theorem mem_box {n : ℕ} {v : EuclideanSpace ℝ (Fin 3)} (h : v + left ∈ braidBox n) :
    v ∈ BraidWord.box n := by
  obtain ⟨e0, e1, e2⟩ := add_left_apply v
  simp only [braidBox, mem_ofPred_eq, e0, e1, e2] at h
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨⟨by linarith, by linarith⟩, ⟨c, d⟩, e, f⟩

/-- A strand of the empty word is a vertical segment. -/
theorem strand_nil_add (p : Fin (2 * k + 1)) (h : ℝ) :
    BraidWord.strand ([] : BraidWord (2 * k + 1)) p h + left = !₂[((p : ℕ) : ℝ), 0, h] := by
  ext i
  fin_cases i <;> simp [BraidWord.strand, BraidWord.strandX, BraidWord.strandY]

theorem toPerm_nil :
    Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord ([] : BraidWord (2 * k + 1))) = 1 :=
  map_one _

/-- Within a period the knot of the empty word is in the box only on a pass. -/
theorem exists_pass {T : ℝ} (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10)
    (h : point ([] : BraidWord (2 * k + 1)) T + left ∈ braidBox (2 * k + 1)) :
    ∃ p : Fin (2 * k + 1), |T - ((p : ℕ) + 1 / 2)| < 1 / 4 ∧ z k T ∈ Icc (0 : ℝ) 1 := by
  rcases point_cases [] toPerm_nil h₀ h₁ with ⟨p, hp, hz, -⟩ | ⟨-, hn, -⟩
  · exact ⟨p, hp, hz⟩
  · exact absurd (mem_box h) hn

/-- On a pass the height changes in the direction of the pass. -/
theorem pass_lt (p : Fin (2 * k + 1)) {s t : ℝ} (hs : |s - ((p : ℕ) + 1 / 2)| < 1 / 4)
    (ht : |t - ((p : ℕ) + 1 / 2)| < 1 / 4) (hst : s < t) :
    (-1) ^ (p : ℕ) * z k t < (-1) ^ (p : ℕ) * z k s := by
  rw [abs_lt] at hs ht
  exact Canon.SnakeCurve.z_lt_z_pass (by omega) (by linarith) hst (Or.inl (by linarith))

/-- The knot at a time of the first period. -/
theorem loop_eq_point (w : BraidWord (2 * k + 1)) {T : ℝ} (h₀ : -3 / 10 ≤ T)
    (h₁ : T < 2 * k + 2 - 3 / 10) : loop w ((T + 3 / 10) / (2 * k + 2)) = point w T := by
  rw [loop, exists_time_eq ⟨h₀, h₁⟩]

/-- The ends of the strands of the empty word. -/
theorem loop_passTime (p : Fin (2 * k + 1)) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    loop ([] : BraidWord (2 * k + 1)) ((passTime p h + 3 / 10) / (2 * k + 2)) + left =
      !₂[((p : ℕ) : ℝ), 0, h] := by
  have hm := passTime_mem p hh
  rw [loop_eq_point _ hm.1 hm.2, point_pass _ (abs_passTime_sub_lt p hh).le, z_passTime p hh,
    strand_nil_add]

section

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  (hL : ∀ t, L 0 t = loop ([] : BraidWord (2 * k + 1)) ((2 * π)⁻¹ * t) + left)
include hL

/-- The arc of the knot between two times at which it is not in the box. -/
theorem runsOutside {a b : ℝ} (hab : a < b) {v v' : EuclideanSpace ℝ (Fin 3)}
    (hv : loop ([] : BraidWord (2 * k + 1)) ((a + 3 / 10) / (2 * k + 2)) + left = v)
    (hv' : loop ([] : BraidWord (2 * k + 1)) ((b + 3 / 10) / (2 * k + 2)) + left = v')
    (h : ∀ T ∈ Ioo a b, loop ([] : BraidWord (2 * k + 1)) ((T + 3 / 10) / (2 * k + 2)) + left ∉
      braidBox (2 * k + 1)) : RunsOutside L (braidBox (2 * k + 1)) v v' := by
  have hk : (0 : ℝ) < 2 * k + 2 := by positivity
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine ⟨2 * π * ((a + 3 / 10) / (2 * k + 2)), 2 * π * ((b + 3 / 10) / (2 * k + 2)), ?_, ?_, ?_,
    fun u hu => ?_⟩
  · gcongr
  · rw [hL, inv_mul_cancel_left₀ hp.ne', hv]
  · rw [hL, inv_mul_cancel_left₀ hp.ne', hv']
  · have hT : (((2 * k + 2) * ((2 * π)⁻¹ * u) - 3 / 10) + 3 / 10) / (2 * (k : ℝ) + 2) =
        (2 * π)⁻¹ * u := by
      field_simp
      ring
    rw [hL, ← hT]
    refine h _ ⟨?_, ?_⟩
    · have := hu.1
      rw [← lt_inv_mul_iff₀ hp, div_lt_iff₀ hk] at this
      linarith
    · have := hu.2
      rw [← inv_mul_lt_iff₀ hp, lt_div_iff₀ hk] at this
      linarith

/-- The arc from a strand to the next one: at the bottom after a strand of even number, at the top
after a strand of odd number. -/
theorem runsOutside_succ {p : ℕ} (hp : p + 1 < 2 * k + 1) {h : ℝ}
    (hh : Even p ∧ h = 0 ∨ Odd p ∧ h = 1) :
    RunsOutside L (braidBox (2 * k + 1)) !₂[(p : ℝ), 0, h] !₂[((p + 1 : ℕ) : ℝ), 0, h] := by
  have hI : h ∈ Icc (0 : ℝ) 1 := by rcases hh with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  set P : Fin (2 * k + 1) := ⟨p, by omega⟩
  set Q : Fin (2 * k + 1) := ⟨p + 1, hp⟩
  have hP := abs_lt.1 (abs_passTime_sub_lt P hI)
  have hQ := abs_lt.1 (abs_passTime_sub_lt Q hI)
  have hQv : ((Q : ℕ) : ℝ) = p + 1 := by simp [Q]
  have hPv : ((P : ℕ) : ℝ) = p := rfl
  rw [hQv] at hQ
  rw [hPv] at hP
  refine runsOutside hL (a := passTime P h) (b := passTime Q h) (by linarith)
    (loop_passTime P hI) (loop_passTime Q hI) fun T hT hb => ?_
  have hPm := passTime_mem P hI
  have hQm := passTime_mem Q hI
  rw [loop_eq_point _ (by linarith [hT.1, hPm.1]) (by linarith [hT.2, hQm.2])] at hb
  obtain ⟨r, hr, hz⟩ := exists_pass (by linarith [hT.1, hPm.1]) (by linarith [hT.2, hQm.2]) hb
  have hr' := abs_lt.1 hr
  have h₁ : p < (r : ℕ) + 1 := by
    have : (p : ℝ) < (r : ℕ) + 1 := by linarith [hT.1]
    exact_mod_cast this
  have h₂ : (r : ℕ) < p + 2 := by
    have : ((r : ℕ) : ℝ) < p + 2 := by linarith [hT.2]
    exact_mod_cast this
  rcases (show (r : ℕ) = p ∨ (r : ℕ) = p + 1 by omega) with e | e
  · obtain rfl : r = P := Fin.ext e
    have := pass_lt P (abs_passTime_sub_lt P hI) hr hT.1
    rw [z_passTime P hI] at this
    rcases hh with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rw [he.neg_one_pow] at this
      linarith [hz.1]
    · rw [he.neg_one_pow] at this
      linarith [hz.2]
  · obtain rfl : r = Q := Fin.ext e
    have := pass_lt Q hr (abs_passTime_sub_lt Q hI) hT.2
    rw [z_passTime Q hI] at this
    rcases hh with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rw [(he.add_one).neg_one_pow] at this
      linarith [hz.1]
    · rw [(he.add_one).neg_one_pow] at this
      linarith [hz.2]

/-- The arc from the bottom of the last strand back to the top of the first one. -/
theorem runsOutside_back :
    RunsOutside L (braidBox (2 * k + 1)) !₂[(2 * k : ℝ), 0, 0] !₂[(0 : ℝ), 0, 1] := by
  set P : Fin (2 * k + 1) := Fin.last (2 * k)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hk : (0 : ℝ) < 2 * k + 2 := by positivity
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hPm := passTime_mem P h0
  have hQm := passTime_mem (0 : Fin (2 * k + 1)) h1
  have hP := abs_lt.1 (abs_passTime_sub_lt P h0)
  have hQ := abs_lt.1 (abs_passTime_sub_lt (0 : Fin (2 * k + 1)) h1)
  have hPv : ((P : ℕ) : ℝ) = 2 * k := by simp [P]
  rw [hPv] at hP
  have hper : ∀ T : ℝ, loop ([] : BraidWord (2 * k + 1)) ((T + 3 / 10) / (2 * k + 2)) =
      loop [] ((T - (2 * k + 2) + 3 / 10) / (2 * k + 2)) := fun T => by
    rw [← periodic_loop [] ((T - (2 * k + 2) + 3 / 10) / (2 * k + 2))]
    congr 1
    field_simp
    ring
  refine runsOutside hL (a := passTime P 0) (b := passTime 0 1 + (2 * k + 2))
    (by linarith [hQm.1, hPm.2]) ?_ ?_ fun T hT hb => ?_
  · rw [loop_passTime P h0, hPv]
  · rw [hper, add_sub_cancel_right, loop_passTime 0 h1]
    simp
  rcases lt_or_ge T (2 * k + 2 - 3 / 10) with hlt | hge
  · rw [loop_eq_point _ (by linarith [hT.1, hPm.1]) hlt] at hb
    obtain ⟨r, hr, hz⟩ := exists_pass (by linarith [hT.1, hPm.1]) hlt hb
    have hr' := abs_lt.1 hr
    have h₁ : 2 * k < (r : ℕ) + 1 := by
      have : (2 * k : ℝ) < (r : ℕ) + 1 := by linarith [hT.1]
      exact_mod_cast this
    obtain rfl : r = P := Fin.ext (by simp [P]; omega)
    have := pass_lt P (abs_passTime_sub_lt P h0) hr hT.1
    rw [z_passTime P h0, show ((P : Fin (2 * k + 1)) : ℕ) = 2 * k by simp [P], pow_mul] at this
    simp at this
    linarith [hz.1]
  · rw [hper, loop_eq_point _ (by linarith) (by linarith [hT.2, hQm.2])] at hb
    obtain ⟨r, hr, hz⟩ := exists_pass (by linarith) (by linarith [hT.2, hQm.2]) hb
    have hr' := abs_lt.1 hr
    have h₁ : (r : ℕ) < 1 := by
      have : ((r : ℕ) : ℝ) < 1 := by
        simp at hQ
        linarith [hT.2]
      exact_mod_cast this
    obtain rfl : r = 0 := Fin.ext (show (r : ℕ) = 0 by omega)
    have := pass_lt 0 hr (abs_passTime_sub_lt 0 h1) (by linarith [hT.2])
    rw [z_passTime 0 h1] at this
    simp at this
    linarith [hz.2]

/-- The knot of the empty word, moved by one to the left, is in the official position. -/
theorem inPosition_nil : InPosition ([] : List (Fin (2 * k + 1 - 1) × Bool)) L := by
  have hc : ∀ t : ℝ, loop ([] : BraidWord (2 * k + 1)) t + left ∈ L.carrier := fun t => by
    refine Knot.Link.mem_carrier.2 ⟨0, 2 * π * t, ?_⟩
    rw [hL, inv_mul_cancel_left₀ (by positivity)]
  refine ⟨Subset.antisymm ?_ ?_, fun v hv _ => ?_, fun j hj => ?_, fun j hj => ?_,
    runsOutside_back hL⟩
  · rintro _ ⟨hx, hb⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hL] at hb ⊢
    obtain ⟨p, h, hh, e⟩ := mem_iUnion.1
      ((range_inter_box ([] : BraidWord (2 * k + 1)) toPerm_nil).subset ⟨⟨_, rfl⟩, mem_box hb⟩)
    refine ⟨p, 1 - h, by linarith [hh.2], by linarith [hh.1], ?_⟩
    rw [← e, strand_nil_add]
    simp
  · rintro _ ⟨p, s, hs₀, hs₁, rfl⟩
    have e := loop_passTime p (h := 1 - s) ⟨by linarith, by linarith⟩
    change Traversal.point ([] : List (Fin (2 * k + 1 - 1) × Bool)) p s ∈ _
    refine ⟨?_, BoxTraversal.point_mem_braidBox _ p hs₀ hs₁⟩
    rw [show Traversal.point ([] : List (Fin (2 * k + 1 - 1) × Bool)) p s =
      !₂[((p : ℕ) : ℝ), 0, 1 - s] by simp [Traversal.point], ← e]
    exact hc _
  · obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hv
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hL, (add_left_apply _).2.1]
    have hT := time_mem k ((2 * π)⁻¹ * t)
    rcases point_cases ([] : BraidWord (2 * k + 1)) toPerm_nil hT.1 hT.2 with
      ⟨p, -, -, e⟩ | ⟨e, -, -⟩
    · rw [loop, e]
      simp [BraidWord.strand, BraidWord.strandY]
    · rw [loop, e]
      simp
  · have := runsOutside_succ hL (p := 2 * j + 1) (h := 1) (by omega) (.inr ⟨⟨j, rfl⟩, rfl⟩)
    push_cast at this
    convert this using 3
    ring
  · have := runsOutside_succ hL (p := 2 * j) (h := 0) (by omega) (.inl ⟨even_two_mul j, rfl⟩)
    push_cast at this
    exact this

/-- The knot of a pure word runs through the strands of the word where the knot of the empty word
runs through vertical segments. -/
theorem eq_curve {w : BraidWord (2 * k + 1)} (hp : strandPerm w = 1)
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1) (t : ℝ) :
    loop w ((2 * π)⁻¹ * t) + left = BoxFamily.curve L ([] : List (Fin (2 * k + 1 - 1) × Bool))
      (Knot.IsGoussarovMove.drawingHomotopy w) 1 t := by
  have hT := time_mem k ((2 * π)⁻¹ * t)
  rcases point_cases ([] : BraidWord (2 * k + 1)) toPerm_nil hT.1 hT.2 with
    ⟨p, hp', hz, e⟩ | ⟨e, hn, -⟩
  · have e₁ : L 0 t = !₂[((p : ℕ) : ℝ), 0, z k (time k ((2 * π)⁻¹ * t))] := by
      rw [hL, loop, e, strand_nil_add]
    have e₂ : L 0 t 2 = z k (time k ((2 * π)⁻¹ * t)) := by rw [e₁]; simp
    rw [BoxFamily.curve_of_eq_point (k := p) _ _ (by rw [e₁]; simp [Traversal.point]), e₂, loop,
      point_pass w hp'.le]
    ext i
    fin_cases i <;> simp [Knot.IsGoussarovMove.drawingHomotopy, Knot.IsGoussarovMove.bumpStrand,
      Real.smoothTransition.one_of_one_le le_rfl, BraidWord.strand]
    ring
  · rw [BoxFamily.curve_of_notMem (Knot.IsGoussarovMove.isBraidFamily_drawingHomotopy hp) 1
      (by rw [hL]; exact fun hb => hn (mem_box hb)), hL, loop, loop, e]
    rcases point_cases w hw hT.1 hT.2 with ⟨p, hp', hz, -⟩ | ⟨e', -, -⟩
    · refine absurd (?_ : point ([] : BraidWord (2 * k + 1)) _ ∈ BraidWord.box (2 * k + 1)) hn
      rw [point_pass _ hp'.le]
      exact BraidWord.geometricBraid_subset_box [] (mem_iUnion.2 ⟨p, _, hz, rfl⟩)
    · rw [e']

end

/-! ### The closure of a word -/

/-- A word gives a pure braid in the official sense exactly when it does in the proofs. -/
theorem mk_mem_pureBraidGroup_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)} :
    BraidGroup.mk n (FreeGroup.mk w) ∈ PureBraidGroup n ↔
      Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1 := by
  rw [PureBraidGroup.mem_iff, ← inv_eq_one, ← strandPerm_eq_toPerm_inv, ← inv_eq_one (a :=
    Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w)),
    show strandPerm w = (Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w))⁻¹ from
      Equiv.ext (Knot.IsGoussarovMove.strandPerm_apply_eq w)]

/-- **The knot of a pure word is the short-circuit closure of its braid.** A knot is a short-circuit
closure of the braid of a pure word on `2 * k + 1` strands exactly when it has the type of the knot
that the proofs make from the word. -/
theorem isShortCircuitClosure_iff (w : BraidWord (2 * k + 1))
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsShortCircuitClosure (InfinitePureBraidGroup.of k
        ⟨BraidGroup.mk (2 * k + 1) (FreeGroup.mk w), mk_mem_pureBraidGroup_iff.2 hw⟩) K ↔
      K.toPeriodOneKnot.type = (knot w hw).type := by
  obtain ⟨L, -, hL⟩ := exists_moved ([] : BraidWord (2 * k + 1)) toPerm_nil
  obtain ⟨L', hLt, hL'⟩ := exists_moved w hw
  have hpos := inPosition_nil hL
  have hp : strandPerm w = 1 := strandPerm_eq_one (mk_mem_pureBraidGroup_iff.2 hw)
  have hemb := BoxFamily.isEmbCurve_wordCurve hpos.1 (hp.trans strandPerm_nil.symm)
  have hM := (hpos.of_wordCurve strandPerm_nil hp fun t =>
    Vassiliev.IsEmbCurve.link_apply hemb 0 t).1
  have hiso : hemb.link.IsotopicB L' := BoxFamily.isotopicB_of_isBraidFamily hpos.1
    (Knot.IsGoussarovMove.isBraidFamily_drawingHomotopy hp)
    (fun u s _ _ h => Knot.IsGoussarovMove.eq_of_mix_eq w (Real.smoothTransition.nonneg u)
      (Real.smoothTransition.le_one u) _ h)
    (fun t => congrFun (BoxFamily.curve_congr fun p s => by
      simp [Knot.IsGoussarovMove.drawingHomotopy, Real.smoothTransition.zero_of_nonpos le_rfl]) t)
    fun t => (hL' t).trans (eq_curve hL hp hw t)
  have hcl : IsShortCircuitClosure (InfinitePureBraidGroup.of k
      ⟨BraidGroup.mk (2 * k + 1) (FreeGroup.mk w), mk_mem_pureBraidGroup_iff.2 hw⟩) L' :=
    ⟨k, w, _, rfl, _, hiso, hM⟩
  rw [← hLt, Knot.Link.type_toPeriodOneKnot_eq_iff]
  refine ⟨fun h => Published3.Braid.isotopicB_of_isShortCircuitClosure h hcl, fun h => ?_⟩
  exact ⟨k, w, _, rfl, _, hiso.trans h.symm, hM⟩

/-- Every element of the union of the pure braid groups is the braid of a pure word, so its closures
are the knots of one type that the proofs make from a word. -/
theorem exists_word (g : InfinitePureBraidGroup) : ∃ (k : ℕ) (w : BraidWord (2 * k + 1))
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1),
    ∀ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsShortCircuitClosure g K ↔ K.toPeriodOneKnot.type = (knot w hw).type := by
  obtain ⟨⟨k, b, hb⟩, rfl⟩ := Quotient.exists_rep g
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective _ b
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨k, w, mk_mem_pureBraidGroup_iff.1 hb, isShortCircuitClosure_iff w _⟩

end Published2.Links.ShortCircuit
