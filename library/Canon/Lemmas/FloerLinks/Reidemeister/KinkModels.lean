/-
Models of first moves of the four types.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.CurlLocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.RightCurlMap

/-!
# Models of first moves

The standard strand and curl in the round disc are a model of a first move: turning left, the
crossing is first passed on the over branch exactly if it is negative, and turning right exactly
if it is positive.  So there is a model of each of the four types.

* `FloerLinks.MovePlacement.arcs_of_path`: the arcs of a diagram with one path in a disc.
* `FloerLinks.MovePlacement.exists_kinkModel_of_localMaps`: the four models, given the maps.
-/

open GlFoam GlFoam.Witness FoamCat

namespace FloerLinks.MovePlacement

open FoamCat.StandardCurl (disc curlPoints strandPoints)
open RightCurl (mirrored)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- In a disc that holds one path `x 0`, …, `x n` the only arc runs from the first point to the
last, along the path in its order. -/
theorem arcs_of_path {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {n : ℕ}
    (x : Fin (n + 1) → Fin D.numEdges) (hin : ∀ e, InDisc D U e ↔ ∃ i, x i = e)
    (hlink : ∀ i j, D.tail (x j) = D.head (x i) ↔ (j : ℕ) = i + 1) :
    (∀ i j, Precedes D U (x i) (x j) ↔ i ≤ j) ∧
      ∀ p q, Joins D U p q ↔ p = D.tail (x 0) ∧ q = D.head (x (Fin.last n)) := by
  have up : ∀ (k : ℕ) (i j : Fin (n + 1)), (j : ℕ) = i + k → Precedes D U (x i) (x j) := by
    intro k
    induction k with
    | zero =>
      intro i j h
      rw [Fin.ext (by simpa using h) (a := j) (b := i)]
      exact .refl
    | succ k ih =>
      intro i j h
      refine (ih i ⟨i + k, by omega⟩ rfl).tail ⟨(hin _).2 ⟨_, rfl⟩, (hin _).2 ⟨_, rfl⟩,
        (hlink _ _).2 (by simp only; omega)⟩
  have inj : Function.Injective x := fun i j h => by
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i h.symm (Ne.symm hne) (by omega)
    have h' := (hlink ⟨(j : ℕ) - 1, by omega⟩ j).2 (by simp only; omega)
    rw [← h, hlink] at h'
    simp only at h'
    omega
  have mono : ∀ e f, Precedes D U e f → ∀ i j, x i = e → x j = f → i ≤ j := by
    intro e f h
    induction h with
    | refl => exact fun i j hi hj => (inj (hi.trans hj.symm)).le
    | @tail b c _ hbc ih =>
      intro i j hi hj
      obtain ⟨k, hk⟩ := (hin b).1 hbc.1
      have hkj := (hlink k j).1 (by rw [hk, hj]; exact hbc.2.2)
      have := ih i k hi hk
      omega
  have entry : IsEntry D U (x 0) := ⟨(hin _).2 ⟨_, rfl⟩, fun e he hin' => by
    obtain ⟨k, rfl⟩ := (hin e).1 hin'
    simpa using (hlink k 0).1 he.symm⟩
  have exit : IsExit D U (x (Fin.last n)) := ⟨(hin _).2 ⟨_, rfl⟩, fun e he hin' => by
    obtain ⟨k, rfl⟩ := (hin e).1 hin'
    have := (hlink (Fin.last n) k).1 he
    simp only [Fin.val_last] at this
    omega⟩
  refine ⟨fun i j => ⟨fun h => mono _ _ h i j rfl rfl, fun h => up ((j : ℕ) - i) i j (by omega)⟩,
    fun p q => ⟨?_, ?_⟩⟩
  · rintro ⟨e, f, ⟨he, he'⟩, ⟨hf, hf'⟩, -, rfl, rfl⟩
    obtain ⟨i, rfl⟩ := (hin e).1 he
    obtain ⟨j, rfl⟩ := (hin f).1 hf
    have hi : i = 0 := by
      by_contra hne
      refine he' (x ⟨(i : ℕ) - 1, by omega⟩) ((hlink _ i).2 ?_).symm ((hin _).2 ⟨_, rfl⟩)
      have : (i : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
      simp only
      omega
    have hj : j = Fin.last n := by
      by_contra hne
      have : (j : ℕ) < n := Fin.lt_last_iff_ne_last.2 hne
      exact hf' (x ⟨(j : ℕ) + 1, by omega⟩) ((hlink j _).2 rfl) ((hin _).2 ⟨_, rfl⟩)
    exact ⟨by rw [hi], by rw [hj]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, entry, exit, up n 0 _ (by simp), rfl, rfl⟩

/-- A segment in the disc that starts and ends inside or where the segment before or after it is
outside. -/
theorem touchesRimAtEnds_of_ends {D : DrawnDiagram}
    (h : ∀ e, InDisc D disc e →
      ((3 * (D.tail e).1 - 4) ^ 2 + (3 * (D.tail e).2 - 6) ^ 2 < 100 ∨
          ∃ e', ¬InDisc D disc e' ∧ D.head e' = D.tail e) ∧
        ((3 * (D.head e).1 - 4) ^ 2 + (3 * (D.head e).2 - 6) ^ 2 < 100 ∨
          ∃ e', ¬InDisc D disc e' ∧ D.tail e' = D.head e)) :
    TouchesRimAtEnds D disc :=
  fun e he => (h e he).imp
    (Or.imp_left fun h' => lt_mem_interior (by nlinarith))
    (Or.imp_left fun h' => lt_mem_interior (by nlinarith))

/-- The segments of the strand in the disc are the first three. -/
theorem path5 : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 ↔
    ∃ i : Fin 3, Fin.castLE (by norm_num : 3 ≤ 5) i = e := by
  decide

/-- The segments of the curl in the disc are the first four. -/
theorem path6 : ∀ e : Fin 6, e ≠ 4 ∧ e ≠ 5 ↔
    ∃ i : Fin 4, Fin.castLE (by norm_num : 4 ≤ 6) i = e := by
  decide

/-- The left turn, of either sign, is a model, given its maps. -/
theorem isKinkModel_left {N : ℕ} (pos : Bool)
    (hmaps : HasLocalMaps N StandardCurl.strand (StandardCurl.curl pos) disc) :
    IsMoveModel N StandardCurl.strand (StandardCurl.curl pos) (4 / 3, 2) (10 / 3) ∧
      HasKinkType (StandardCurl.curl pos) disc 0 pos (!pos) := by
  obtain ⟨-, hjoin⟩ := arcs_of_path (D := StandardCurl.strand) (U := disc) (n := 2)
    (Fin.castLE (by norm_num : 3 ≤ 5) : Fin 3 → Fin 5)
    (fun (e : Fin 5) => (StandardCurl.inDisc_strand e).trans (path5 e))
    (fun i j => intPoint_injective.eq_iff.trans (by revert i j; decide))
  obtain ⟨hprec, hjoin'⟩ := arcs_of_path (D := StandardCurl.curl pos) (U := disc) (n := 3)
    (Fin.castLE (by norm_num : 4 ≤ 6) : Fin 4 → Fin 6)
    (fun (e : Fin 6) => (StandardCurl.inDisc_curl pos e).trans (path6 e))
    (fun i j => intPoint_injective.eq_iff.trans (by revert i j; decide))
  refine ⟨⟨by norm_num, StandardCurl.agreeOutside pos, fun _ _ _ => .inl fun c => c.elim0, ?_,
      touchesRimAtEnds_of_ends fun (e : Fin 5) he => ?_,
      touchesRimAtEnds_of_ends fun (e : Fin 6) he => ?_,
      ⟨1, 0, 1, .inr (.inl ⟨rfl, rfl, rfl⟩), StandardCurl.isMoveShape_strand,
        StandardCurl.isMoveShape_curl pos, fun p q => (hjoin p q).trans (hjoin' p q).symm,
        fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩, hmaps⟩,
    fun c _ => ⟨StandardCurl.isPositive_curl pos c, ?_⟩⟩
  · have key : ∀ (pos : Bool) (e e' : Fin 6), curlPoints e' = curlPoints (e + 1) →
        ((if pos then 3 else 0) ≠ e ∧ (if pos then 0 else 3) ≠ e) ∨
          ((if pos then 3 else 0) ≠ e' ∧ (if pos then 0 else 3) ≠ e') := by
      decide +kernel
    exact fun e e' h => (key pos e e' (intPoint_injective h)).imp
      (fun h' _ => h') (fun h' _ => h')
  · have key : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 →
        ((3 * (strandPoints e).1 - 4) ^ 2 + (3 * (strandPoints e).2 - 6) ^ 2 < 100 ∨ e = 0) ∧
          ((3 * (strandPoints (e + 1)).1 - 4) ^ 2 + (3 * (strandPoints (e + 1)).2 - 6) ^ 2 < 100 ∨
            e = 2) := by
      decide +kernel
    obtain ⟨h₁, h₂⟩ := key e ((StandardCurl.inDisc_strand e).1 he)
    exact ⟨h₁.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(4 : Fin 5), mt (StandardCurl.inDisc_strand 4).1 (by decide), by rw [h]; rfl⟩,
      h₂.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(3 : Fin 5), mt (StandardCurl.inDisc_strand 3).1 (by decide), by rw [h]; rfl⟩⟩
  · have key : ∀ e : Fin 6, e ≠ 4 ∧ e ≠ 5 →
        ((3 * (curlPoints e).1 - 4) ^ 2 + (3 * (curlPoints e).2 - 6) ^ 2 < 100 ∨ e = 0) ∧
          ((3 * (curlPoints (e + 1)).1 - 4) ^ 2 + (3 * (curlPoints (e + 1)).2 - 6) ^ 2 < 100 ∨
            e = 3) := by
      decide +kernel
    obtain ⟨h₁, h₂⟩ := key e ((StandardCurl.inDisc_curl pos e).1 he)
    exact ⟨h₁.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(5 : Fin 6), mt (StandardCurl.inDisc_curl pos 5).1 (by decide), by rw [h]; rfl⟩,
      h₂.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(4 : Fin 6), mt (StandardCurl.inDisc_curl pos 4).1 (by decide), by rw [h]; rfl⟩⟩
  · cases pos
    · exact iff_of_true ((hprec 0 3).2 (by decide)) rfl
    · exact iff_of_false (fun h => absurd ((hprec 3 0).1 h) (by decide)) (by decide)

/-- The right turn, of either sign, is a model, given its maps. -/
theorem isKinkModel_right {N : ℕ} (pos : Bool)
    (hmaps : HasLocalMaps N RightCurl.strand (RightCurl.curl pos) disc) :
    IsMoveModel N RightCurl.strand (RightCurl.curl pos) (4 / 3, 2) (10 / 3) ∧
      HasKinkType (RightCurl.curl pos) disc 0 pos pos := by
  obtain ⟨-, hjoin⟩ := arcs_of_path (D := RightCurl.strand) (U := disc) (n := 2)
    (Fin.castLE (by norm_num : 3 ≤ 5) : Fin 3 → Fin 5)
    (fun (e : Fin 5) => (RightCurl.inDisc_strand e).trans (path5 e))
    (fun i j => intPoint_injective.eq_iff.trans (by revert i j; decide))
  obtain ⟨hprec, hjoin'⟩ := arcs_of_path (D := RightCurl.curl pos) (U := disc) (n := 3)
    (Fin.castLE (by norm_num : 4 ≤ 6) : Fin 4 → Fin 6)
    (fun (e : Fin 6) => (RightCurl.inDisc_curl pos e).trans (path6 e))
    (fun i j => intPoint_injective.eq_iff.trans (by revert i j; decide))
  refine ⟨⟨by norm_num, RightCurl.agreeOutside pos, fun _ _ _ => .inl fun c => c.elim0, ?_,
      touchesRimAtEnds_of_ends fun (e : Fin 5) he => ?_,
      touchesRimAtEnds_of_ends fun (e : Fin 6) he => ?_,
      ⟨1, 0, 1, .inr (.inl ⟨rfl, rfl, rfl⟩), RightCurl.isMoveShape_strand,
        RightCurl.isMoveShape_curl pos, fun p q => (hjoin p q).trans (hjoin' p q).symm,
        fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩, hmaps⟩,
    fun c _ => ⟨RightCurl.isPositive_curl pos c, ?_⟩⟩
  · have key : ∀ (pos : Bool) (e e' : Fin 6),
        mirrored (curlPoints e') = mirrored (curlPoints (e + 1)) →
          ((if pos then 0 else 3) ≠ e ∧ (if pos then 3 else 0) ≠ e) ∨
            ((if pos then 0 else 3) ≠ e' ∧ (if pos then 3 else 0) ≠ e') := by
      decide +kernel
    exact fun e e' h => (key pos e e' (intPoint_injective h)).imp
      (fun h' _ => h') (fun h' _ => h')
  · have key : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 →
        ((3 * (mirrored (strandPoints e)).1 - 4) ^ 2 +
          (3 * (mirrored (strandPoints e)).2 - 6) ^ 2 < 100 ∨ e = 0) ∧
          ((3 * (mirrored (strandPoints (e + 1))).1 - 4) ^ 2 +
            (3 * (mirrored (strandPoints (e + 1))).2 - 6) ^ 2 < 100 ∨
            e = 2) := by
      decide +kernel
    obtain ⟨h₁, h₂⟩ := key e ((RightCurl.inDisc_strand e).1 he)
    exact ⟨h₁.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(4 : Fin 5), mt (RightCurl.inDisc_strand 4).1 (by decide), by rw [h]; rfl⟩,
      h₂.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(3 : Fin 5), mt (RightCurl.inDisc_strand 3).1 (by decide), by rw [h]; rfl⟩⟩
  · have key : ∀ e : Fin 6, e ≠ 4 ∧ e ≠ 5 →
        ((3 * (mirrored (curlPoints e)).1 - 4) ^ 2 +
          (3 * (mirrored (curlPoints e)).2 - 6) ^ 2 < 100 ∨ e = 0) ∧
          ((3 * (mirrored (curlPoints (e + 1))).1 - 4) ^ 2 +
            (3 * (mirrored (curlPoints (e + 1))).2 - 6) ^ 2 < 100 ∨
            e = 3) := by
      decide +kernel
    obtain ⟨h₁, h₂⟩ := key e ((RightCurl.inDisc_curl pos e).1 he)
    exact ⟨h₁.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(5 : Fin 6), mt (RightCurl.inDisc_curl pos 5).1 (by decide), by rw [h]; rfl⟩,
      h₂.imp (fun h => by simp only [intPoint]; exact_mod_cast h)
        fun h => ⟨(4 : Fin 6), mt (RightCurl.inDisc_curl pos 4).1 (by decide), by rw [h]; rfl⟩⟩
  · cases pos
    · exact iff_of_false (fun h => absurd ((hprec 3 0).1 h) (by decide)) (by decide)
    · exact iff_of_true ((hprec 0 3).2 (by decide)) rfl

/-- **There is a model of each type of first move**, given maps at the curls turning left and
right. -/
theorem exists_kinkModel_of_localMaps {N : ℕ}
    (left : ∀ pos, HasLocalMaps N StandardCurl.strand (StandardCurl.curl pos) disc)
    (right : ∀ pos, HasLocalMaps N RightCurl.strand (RightCurl.curl pos) disc)
    (pos first : Bool) : ∃ S S' c r, IsMoveModel N S S' c r ∧
      IsMoveShape S' (roundDisc c r) 0 1 1 ∧ HasKinkType S' (roundDisc c r) 0 pos first := by
  by_cases h : first = pos
  · subst h
    obtain ⟨h₁, h₂⟩ := isKinkModel_right first (right first)
    exact ⟨_, _, _, _, h₁, RightCurl.isMoveShape_curl first, h₂⟩
  · obtain rfl : first = !pos := by revert h; cases first <;> cases pos <;> simp
    obtain ⟨h₁, h₂⟩ := isKinkModel_left pos (left pos)
    exact ⟨_, _, _, _, h₁, StandardCurl.isMoveShape_curl pos, h₂⟩

end FloerLinks.MovePlacement
