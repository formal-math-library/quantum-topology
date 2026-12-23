/-
A cup or a cap and a crossing to its right are met in either order.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarCrossingTurns
import Canon.Lemmas.FoamCategories.Invariance.PassageSlides

/-!
# The interchange of a turn and a crossing to its right

The word of a cup is a passage of a pair of labels `n`, `0` to its place followed by a letter
there; the crossing to its right passes both, if the composites of opposite Rickard complexes
commute along the raising letters right of them.  Caps are the same backwards.

## Main results

* `FoamCat.nonempty_killedCrossingPair_labels`: opposite Rickard complexes at a stage.
* `FoamCat.nonempty_killed_cup_crossing`, `FoamCat.nonempty_killed_cap_crossing`.
* `FoamCat.nonempty_pathComplex_turn_crossing`: the interchange.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Limits KacMoody HomologicalComplex PresentedBicategory
  Diagram.Layered QuantumGroup

namespace FoamCat

variable {k : Type u} [Field k] {n s : ℕ}
  (hcomm : ∀ (i j : Fin (2 * s - 1)) (inverse : Bool), (i : ℕ) < j →
    ∀ (nu nu' : Fin (2 * s) → ℤ) (hl : wordAct (act (glRoot (2 * s))) [((1 : ℤˣ), j)] nu = nu'),
      CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
        (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0))
include hcomm

/-- Opposite Rickard complexes are inverse where a label `n` stands to their right. -/
theorem nonempty_killedCrossingPair_labels (A cs B : List ℕ) (a b : ℕ) {i : Fin (2 * s - 1)}
    (hA : A.length = i) (hlen : (A ++ a :: b :: cs ++ n :: B).length = 2 * s)
    (hle : ∀ c ∈ A ++ a :: b :: cs ++ n :: B, c ≤ n) {l : List ℕ}
    (hl : A ++ a :: b :: cs ++ n :: B = l) {nu : Fin (2 * s) → ℤ}
    (hnu : labelsWeight (2 * s) l = nu) (inverse : Bool) :
    Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse nu).1
      (identityComplex (killedWeight (k := k) n nu)).1) := by
  subst hl hnu
  exact nonempty_killedCrossingPair_identity i inverse A cs B a b hA hlen hle
    fun j hj => hcomm i j inverse hj

variable (p mid q : List (Strand n)) (z x y : Strand n) (over : Bool) {t : ℕ}
  (ht : p.length + mid.length + q.length + 2 + 2 * (t + 1 + 1) = 2 * s)
  {i i' : Fin (2 * s - 1)} (hi : p.length + mid.length = i)
  (hi' : p.length + mid.length + 2 = i')
include ht hi hi'

omit hcomm ht hi hi' in
/-- The labels along the four sides of the interchange are bounded. -/
theorem turnLabels_le {c : ℕ}
    (hc : c ∈ p.map Strand.label ++ mid.map Strand.label ++ x.label :: y.label ::
      (q.map Strand.label ++ List.replicate (t + 1) n) ++ n :: 0 :: List.replicate (t + 1) 0) :
    c ≤ n := by
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate] at hc
  rcases hc with ((⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) | rfl | rfl | ⟨w, -, rfl⟩ | ⟨-, rfl⟩) |
    rfl | rfl | ⟨-, rfl⟩
  exacts [w.label_le, w.label_le, x.label_le, y.label_le, w.label_le, le_rfl, le_rfl,
    Nat.zero_le _, Nat.zero_le _]

/-- **The hypothesis of the passage**: opposite Rickard complexes at the four sides. -/
theorem nonempty_killedCrossingPair_sides (j : Fin (2 * s - 1)) (nu : Fin (2 * s) → ℤ)
    (inverse : Bool)
    (h : j = i ∧
        (nu = labelsWeight (2 * s) (p.map Strand.label ++ mid.map Strand.label ++
            x.label :: y.label :: (q.map Strand.label ++ List.replicate (t + 1) n) ++
            n :: 0 :: List.replicate (t + 1) 0) ∧ inverse = over ∨
          nu = labelsWeight (2 * s) (p.map Strand.label ++ mid.map Strand.label ++
            y.label :: x.label :: (q.map Strand.label ++ List.replicate (t + 1) n) ++
            n :: 0 :: List.replicate (t + 1) 0) ∧ inverse = !over) ∨
      j = i' ∧
        (nu = labelsWeight (2 * s) (p.map Strand.label ++ n :: 0 :: mid.map Strand.label ++
            x.label :: y.label :: (q.map Strand.label ++ List.replicate (t + 1) n) ++
            List.replicate (t + 1) 0) ∧ inverse = over ∨
          nu = labelsWeight (2 * s) (p.map Strand.label ++ n :: 0 :: mid.map Strand.label ++
            y.label :: x.label :: (q.map Strand.label ++ List.replicate (t + 1) n) ++
            List.replicate (t + 1) 0) ∧ inverse = !over)) :
    Nonempty (HomotopyEquiv (killedCrossingPair k n j inverse nu).1
      (identityComplex (killedWeight (k := k) n nu)).1) := by
  have hb := fun c hc => turnLabels_le (t := t) p mid q x y (c := c) hc
  have hb' : ∀ c ∈ p.map Strand.label ++ n :: 0 :: mid.map Strand.label ++
      x.label :: y.label :: (q.map Strand.label ++ List.replicate (t + 1) n) ++
        List.replicate (t + 1) 0, c ≤ n := fun c hc => hb c (by
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto)
  rcases h with ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ | ⟨rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · refine nonempty_killedCrossingPair_labels hcomm (p.map Strand.label ++ mid.map Strand.label)
      (q.map Strand.label ++ List.replicate (t + 1) n) (0 :: List.replicate (t + 1) 0)
      x.label y.label (by simpa using hi) ?_ ?_ rfl (by simp) inverse
    · simp
      omega
    · exact fun c hc => hb c (by simpa using hc)
  · refine nonempty_killedCrossingPair_labels hcomm (p.map Strand.label ++ mid.map Strand.label)
      (q.map Strand.label ++ List.replicate (t + 1) n) (0 :: List.replicate (t + 1) 0)
      y.label x.label (by simpa using hi) ?_ ?_ rfl (by simp) inverse
    · simp
      omega
    · exact fun c hc => hb c (by simp only [List.mem_append, List.mem_cons] at hc ⊢; tauto)
  · refine nonempty_killedCrossingPair_labels hcomm
      (p.map Strand.label ++ n :: 0 :: mid.map Strand.label)
      (q.map Strand.label ++ List.replicate t n) (List.replicate (t + 1) 0)
      x.label y.label (by simp; omega) ?_ ?_ rfl (by simp [List.replicate_succ']) inverse
    · simp
      omega
    · exact fun c hc => hb' c (by simpa [List.replicate_succ', or_assoc] using hc)
  · refine nonempty_killedCrossingPair_labels hcomm
      (p.map Strand.label ++ n :: 0 :: mid.map Strand.label)
      (q.map Strand.label ++ List.replicate t n) (List.replicate (t + 1) 0)
      y.label x.label (by simp; omega) ?_ ?_ rfl (by simp [List.replicate_succ']) inverse
    · simp
      omega
    · refine fun c hc => hb' c ?_
      simp [List.replicate_succ'] at hc ⊢
      rcases hc with h | h | h | h | h | h | h <;> simp [h]

/-- **A cup before a crossing to its right.** -/
theorem nonempty_killed_cup_crossing
    {lam mu lam' mu' : Fin (2 * s) → ℤ}
    (hlam : stageWeight s (p ++ (mid ++ [x, y] ++ q)) = lam)
    (hmu : stageWeight s (p ++ (mid ++ [y, x] ++ q)) = mu)
    (h : glReflect i lam = mu) (h' : glReflect i' lam' = mu')
    (hw : lam + Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (cupWord s p z (mid ++ [x, y] ++ q))) = lam')
    (hw' : mu + Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (cupWord s p z (mid ++ [y, x] ++ q))) = mu') :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (cupWord s p z (mid ++ [x, y] ++ q))) lam lam' hw))
        (killedCrossing k n x y over i' lam' mu' h')).1
      (hcompComplex (killedCrossing k n x y over i lam mu h)
        (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (cupWord s p z (mid ++ [y, x] ++ q))) mu mu' hw'))).1) := by
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  set P := p.map Strand.label with hP
  set X := mid.map Strand.label with hX
  set Y := q.map Strand.label ++ List.replicate (t + 1) n with hY
  set B := List.replicate (t + 1) 0 with hB
  have hu : ∀ a b : Strand n, stageObject s (p ++ (mid ++ [a, b] ++ q)) =
      P ++ X ++ a.label :: b.label :: Y ++ n :: 0 :: B := fun a b => by
    rw [stageObject_eq_of_length (t := t + 1 + 1) _ (by simp; omega),
      List.append_assoc _ (List.replicate _ _),
      replicate_labels_succ]
    simp [hP, hX, hY, hB]
  have tail : ∀ a b : Strand n, PassageWord n
      (leftwardWord 0 (p.length + 1)
          ((mid ++ [a, b] ++ q).map Strand.label ++ List.replicate (t + 1) n) ++
        leftwardWord n p.length ((mid ++ [a, b] ++ q).map Strand.label))
      (P ++ X ++ a.label :: b.label :: Y ++ n :: 0 :: B)
      (P ++ n :: 0 :: X ++ a.label :: b.label :: Y ++ B) := fun a b => by
    simpa [replicate_labels_succ, hP, hX, hY, hB] using passageWord_cupTail (n := n) P
      ((mid ++ [a, b] ++ q).map Strand.label) (t + 1)
  have hl : (P ++ X ++ x.label :: y.label :: Y ++ n :: 0 :: B).length = 2 * s := by
    simp [hP, hX, hY, hB]
    omega
  have hb : ∀ c ∈ P ++ X ++ x.label :: y.label :: Y ++ n :: 0 :: B, c ≤ n := fun c hc =>
    turnLabels_le (t := t) p mid q x y hc
  have hl' : (P ++ X ++ y.label :: x.label :: Y ++ n :: 0 :: B).length = 2 * s := by simpa using hl
  have hb' : ∀ c ∈ P ++ X ++ y.label :: x.label :: Y ++ n :: 0 :: B, c ≤ n := fun c hc => hb c (by
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto)
  rw [stageWeight_eq_labelsWeight, hu] at hlam hmu
  subst hlam hmu
  set i₀ : Fin (2 * s - 1) := ⟨p.length, by omega⟩ with hi₀
  have hd : IsDistant (glQ k (2 * s)) (glCartan (2 * s)) i' i₀ :=
    isDistant_gl (.inr (by simp [hi₀]; omega))
  have split : ∀ a b : Strand n, nodeWord (2 * s) (cupWord s p z (mid ++ [a, b] ++ q)) =
      [((-1 : ℤˣ), i₀, n - z.label)] ++ nodeWord (2 * s)
        (leftwardWord 0 (p.length + 1)
            ((mid ++ [a, b] ++ q).map Strand.label ++ List.replicate (t + 1) n) ++
          leftwardWord n p.length ((mid ++ [a, b] ++ q).map Strand.label)) := fun a b => by
    rw [cupWord_eq_of_length (j := t + 1) p z _ (by simp; omega), nodeWord_cons _ (by omega)]
    rfl
  simp only [split] at hw hw' ⊢
  have e₁ := (tail x y).weight_eq hl hb
  have e₂ := (tail y x).weight_eq hl' hb'
  have hr : labelsWeight (2 * s) (P ++ n :: 0 :: X ++ x.label :: y.label :: Y ++ B) +
      Udot.wtDiv (glRoot (2 * s)) [((-1 : ℤˣ), i₀, n - z.label)] = lam' := by
    rw [← e₁, ← hw, wtDiv_append_gl]
    abel
  have hr' : labelsWeight (2 * s) (P ++ n :: 0 :: X ++ y.label :: x.label :: Y ++ B) +
      Udot.wtDiv (glRoot (2 * s)) [((-1 : ℤˣ), i₀, n - z.label)] = mu' := by
    rw [← e₂, ← hw', wtDiv_append_gl]
    abel
  have href : glReflect i'
      (labelsWeight (2 * s) (P ++ n :: 0 :: X ++ x.label :: y.label :: Y ++ B)) =
      labelsWeight (2 * s) (P ++ n :: 0 :: X ++ y.label :: x.label :: Y ++ B) := by
    simpa using glReflect_labelsWeight (m := 2 * s) (P ++ n :: 0 :: X) (Y ++ B) x.label y.label
      (i := i') (by simp [hP, hX]; omega)
  have h₁ := (nonempty_killedCrossing_passage (k := k) P X Y B hn (tail x y) (tail y x) hl hb
    x y over (by simpa [hP, hX] using hi) (by simpa [hP, hX] using hi') rfl rfl rfl rfl h href
    e₁ e₂ fun j nu inverse hj =>
      nonempty_killedCrossingPair_sides hcomm p mid q x y over ht hi hi' j nu inverse hj).map
    HomotopyEquiv.symm
  have h₂ := nonempty_killedCrossing_letter_exchange (k := k) (n := n) x y over
    ((-1 : ℤˣ), i₀, n - z.label) hd href h' hr hr'
  obtain ⟨c⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) _ _ e₁ hr hw
  obtain ⟨c'⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) _ _ e₂ hr' hw'
  exact nonempty_slide_of_iso c c' (nonempty_slide_comp h₁ h₂)

/-- **A cap before a crossing to its right.** -/
theorem nonempty_killed_cap_crossing
    {lam mu lam' mu' : Fin (2 * s) → ℤ}
    (hlam' : stageWeight s (p ++ (mid ++ [x, y] ++ q)) = lam')
    (hmu' : stageWeight s (p ++ (mid ++ [y, x] ++ q)) = mu')
    (h : glReflect i' lam = mu) (h' : glReflect i lam' = mu')
    (hw : lam + Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (capWord s p z (mid ++ [x, y] ++ q))) = lam')
    (hw' : mu + Udot.wtDiv (glRoot (2 * s))
      (nodeWord (2 * s) (capWord s p z (mid ++ [y, x] ++ q))) = mu') :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (capWord s p z (mid ++ [x, y] ++ q))) lam lam' hw))
        (killedCrossing k n x y over i lam' mu' h')).1
      (hcompComplex (killedCrossing k n x y over i' lam mu h)
        (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (capWord s p z (mid ++ [y, x] ++ q))) mu mu' hw'))).1) := by
  have hn : 0 < n := x.colour_pos.trans x.colour_lt
  set P := p.map Strand.label with hP
  set X := mid.map Strand.label with hX
  set Y := q.map Strand.label ++ List.replicate (t + 1) n with hY
  set B := List.replicate (t + 1) 0 with hB
  have hu : ∀ a b : Strand n, stageObject s (p ++ (mid ++ [a, b] ++ q)) =
      P ++ X ++ a.label :: b.label :: Y ++ n :: 0 :: B := fun a b => by
    rw [stageObject_eq_of_length (t := t + 1 + 1) _ (by simp; omega),
      List.append_assoc _ (List.replicate _ _),
      replicate_labels_succ]
    simp [hP, hX, hY, hB]
  have hl : (P ++ X ++ x.label :: y.label :: Y ++ n :: 0 :: B).length = 2 * s := by
    simp [hP, hX, hY, hB]
    omega
  have hb : ∀ c ∈ P ++ X ++ x.label :: y.label :: Y ++ n :: 0 :: B, c ≤ n := fun c hc =>
    turnLabels_le (t := t) p mid q x y hc
  have hl' : (P ++ X ++ y.label :: x.label :: Y ++ n :: 0 :: B).length = 2 * s := by simpa using hl
  have hb' : ∀ c ∈ P ++ X ++ y.label :: x.label :: Y ++ n :: 0 :: B, c ≤ n := fun c hc => hb c (by
    simp only [List.mem_append, List.mem_cons] at hc ⊢
    tauto)
  have cup : ∀ a b : Strand n, PassageWord n
      (leftwardWord 0 (p.length + 1)
          ((mid ++ [a, b] ++ q).map Strand.label ++ List.replicate (t + 1) n) ++
        leftwardWord n p.length ((mid ++ [a, b] ++ q).map Strand.label))
      (P ++ X ++ a.label :: b.label :: Y ++ n :: 0 :: B)
      (P ++ n :: 0 :: X ++ a.label :: b.label :: Y ++ B) := fun a b => by
    simpa [replicate_labels_succ, hP, hX, hY, hB] using passageWord_cupTail (n := n) P
      ((mid ++ [a, b] ++ q).map Strand.label) (t + 1)
  have tail : ∀ a b : Strand n, PassageWord n
      (rightwardWord n p.length ((mid ++ [a, b] ++ q).map Strand.label) ++
        rightwardWord 0 (p.length + 1)
          ((mid ++ [a, b] ++ q).map Strand.label ++ List.replicate (t + 1) n))
      (P ++ n :: 0 :: X ++ a.label :: b.label :: Y ++ B)
      (P ++ X ++ a.label :: b.label :: Y ++ n :: 0 :: B) := fun a b => by
    simpa [replicate_labels_succ, hP, hX, hY, hB] using passageWord_capTail (n := n) P
      ((mid ++ [a, b] ++ q).map Strand.label) (t + 1)
  rw [stageWeight_eq_labelsWeight, hu] at hlam' hmu'
  subst hlam' hmu'
  set i₀ : Fin (2 * s - 1) := ⟨p.length, by omega⟩ with hi₀
  have hd : IsDistant (glQ k (2 * s)) (glCartan (2 * s)) i' i₀ :=
    isDistant_gl (.inr (by simp [hi₀]; omega))
  have split : ∀ a b : Strand n, nodeWord (2 * s) (capWord s p z (mid ++ [a, b] ++ q)) =
      nodeWord (2 * s)
        (rightwardWord n p.length ((mid ++ [a, b] ++ q).map Strand.label) ++
          rightwardWord 0 (p.length + 1)
            ((mid ++ [a, b] ++ q).map Strand.label ++ List.replicate (t + 1) n)) ++
        [((1 : ℤˣ), i₀, z.label)] := fun a b => by
    rw [capWord_eq_of_length (j := t + 1) p z _ (by simp; omega), nodeWord_append,
      nodeWord_cons _ (by omega)]
    rfl
  simp only [split] at hw hw' ⊢
  have e₁ := (tail x y).weight_eq ((cup x y).perm.length_eq.trans hl)
    fun c hc => hb c ((cup x y).perm.mem_iff.1 hc)
  have e₂ := (tail y x).weight_eq ((cup y x).perm.length_eq.trans hl')
    fun c hc => hb' c ((cup y x).perm.mem_iff.1 hc)
  have hr : lam + Udot.wtDiv (glRoot (2 * s)) [((1 : ℤˣ), i₀, z.label)] =
      labelsWeight (2 * s) (P ++ n :: 0 :: X ++ x.label :: y.label :: Y ++ B) := by
    rw [wtDiv_append_gl, ← e₁, ← add_assoc, add_right_comm] at hw
    exact add_right_cancel hw
  have hr' : mu + Udot.wtDiv (glRoot (2 * s)) [((1 : ℤˣ), i₀, z.label)] =
      labelsWeight (2 * s) (P ++ n :: 0 :: X ++ y.label :: x.label :: Y ++ B) := by
    rw [wtDiv_append_gl, ← e₂, ← add_assoc, add_right_comm] at hw'
    exact add_right_cancel hw'
  have href : glReflect i'
      (labelsWeight (2 * s) (P ++ n :: 0 :: X ++ x.label :: y.label :: Y ++ B)) =
      labelsWeight (2 * s) (P ++ n :: 0 :: X ++ y.label :: x.label :: Y ++ B) := by
    simpa using glReflect_labelsWeight (m := 2 * s) (P ++ n :: 0 :: X) (Y ++ B) x.label y.label
      (i := i') (by simp [hP, hX]; omega)
  have h₁ := nonempty_killedCrossing_letter_exchange (k := k) (n := n) x y over
    ((1 : ℤˣ), i₀, z.label) hd h href hr hr'
  have h₂ := nonempty_killedCrossing_passage' (k := k) P X Y B hn (cup x y) (cup y x) hl hb
    x y over (tail x y) (tail y x) (by simpa [hP, hX] using hi) (by simpa [hP, hX] using hi')
    rfl rfl rfl rfl h' href e₁ e₂ fun j nu inverse hj =>
      nonempty_killedCrossingPair_sides hcomm p mid q x y over ht hi hi' j nu inverse hj
  obtain ⟨c⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) _ _ hr e₁ hw
  obtain ⟨c'⟩ := nonempty_killedDividedPower_comp (k := k) (n := n) _ _ hr' e₂ hw'
  exact nonempty_slide_of_iso c c' (nonempty_slide_comp h₁ h₂)

omit ht hi hi' in
/-- **A turn and a crossing to its right are met in either order.** -/
theorem nonempty_pathComplex_turn_crossing
    {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)} (hΦ : IsFoamation n Φ)
    {g : Piece (Strand n) PEmpty.{1}} (hg : ∃ z, g = Piece.cup z ∨ g = Piece.cap z)
    (w w' : List (Strand n))
    (hw : IsTanglePath w ([(([], g, mid ++ [x, y]) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ mid, Piece.cross x y over, [])].map
        (Layer.whisker p q)) w')
    (hw' : IsTanglePath w ([((g.dom Strand.reverse PEmpty.elim ++ mid,
        Piece.cross x y over, []) : LinkLayer n),
      ([], g, mid ++ [y, x])].map (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage (s - 1) ([(([], g, mid ++ [x, y]) : LinkLayer n),
      (g.cod Strand.reverse PEmpty.elim ++ mid, Piece.cross x y over, [])].map
        (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' hw').1) := by
  obtain rfl := hw.1
  obtain rfl := hw.2.2
  obtain ⟨ha₁, ha₂⟩ := hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))
  obtain ⟨z, rfl | rfl⟩ := hg
  all_goals
    simp [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.dom,
      Piece.cod, Nat.even_add_one, ← add_assoc] at ha₁ ha₂ he
    have hpar := Nat.even_iff.1 he
    obtain ⟨t, ht⟩ : ∃ t, p.length + mid.length + q.length + 2 + 2 * (t + 1 + 1) = 2 * s :=
      ⟨s - (p.length + mid.length + q.length) / 2 - 3, by omega⟩
    let i : Fin (2 * s - 1) := ⟨p.length + mid.length, by omega⟩
    let i' : Fin (2 * s - 1) := ⟨p.length + mid.length + 2, by omega⟩
    have hh : ∀ {r : List (Strand n)} (j : Fin (2 * s - 1)), r.length = j →
        ∀ a b : Strand n, glReflect j (stageWeight s (r ++ [a, b] ++ q)) =
          stageWeight s (r ++ [b, a] ++ q) := by
      intro r j hj a b
      obtain ⟨j, hjlt⟩ := j
      obtain rfl : r.length = j := hj
      simpa [glReflect] using stageWeight_cross r a b q hjlt
  · refine hΦ.nonempty_pathComplex_of_killed hw hw' rfl rfl hw.2.1.symm hw.2.2 hw'.1.symm rfl
      hw'.2.1.symm hw'.2.2
      (hΦ.nonempty_layerComplex_killedWord rfl rfl
        (word := nodeWord (2 * s) (cupWord s p z (mid ++ [x, y] ++ q))) ?_ ?_)
      ((hΦ.nonempty_layerComplex_killedCrossing hw.2.1.symm hw.2.2 (i := i') ?_ ?_).map
        HomotopyEquiv.ofIso)
      ((hΦ.nonempty_layerComplex_killedCrossing hw'.1.symm rfl (i := i) ?_ ?_).map
        HomotopyEquiv.ofIso)
      (hΦ.nonempty_layerComplex_killedWord hw'.2.1.symm hw'.2.2
        (word := nodeWord (2 * s) (cupWord s p z (mid ++ [y, x] ++ q))) ?_ ?_)
      (nonempty_killed_cup_crossing (i := i) (i' := i') hcomm p mid q z x y over ht rfl rfl
        ?_ ?_ _ _ _ _)
    · rw [show cupWord s p z (mid ++ [x, y] ++ q) =
          cupWord s (p ++ []) z ((mid ++ [x, y]) ++ q) by rw [List.append_nil]]
      rfl
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using stageWeight_cup (s := s) p z (mid ++ [x, y] ++ q)
          (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    · simp [i', Piece.cup, Piece.cod]
      omega
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using hh (r := p ++ [z, z.reverse] ++ mid) i' (by simp [i']; omega) x y
    · simp [i, Piece.cup, Piece.dom]
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using hh (r := p ++ mid) i (by simp [i]) x y
    · rw [show cupWord s p z (mid ++ [y, x] ++ q) =
          cupWord s (p ++ []) z ((mid ++ [y, x]) ++ q) by rw [List.append_nil]]
      rfl
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using stageWeight_cup (s := s) p z (mid ++ [y, x] ++ q)
          (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    · simp [Layer.whisker, Layer.dom, Piece.cup, Piece.dom
        ]
    · simp [Layer.cod, Piece.cup, Piece.cross, Piece.dom,
        Piece.cod]
  · refine hΦ.nonempty_pathComplex_of_killed hw hw' rfl rfl hw.2.1.symm hw.2.2 hw'.1.symm rfl
      hw'.2.1.symm hw'.2.2
      (hΦ.nonempty_layerComplex_killedWord rfl rfl
        (word := nodeWord (2 * s) (capWord s p z (mid ++ [x, y] ++ q))) ?_ ?_)
      ((hΦ.nonempty_layerComplex_killedCrossing hw.2.1.symm hw.2.2 (i := i) ?_ ?_).map
        HomotopyEquiv.ofIso)
      ((hΦ.nonempty_layerComplex_killedCrossing hw'.1.symm rfl (i := i') ?_ ?_).map
        HomotopyEquiv.ofIso)
      (hΦ.nonempty_layerComplex_killedWord hw'.2.1.symm hw'.2.2
        (word := nodeWord (2 * s) (capWord s p z (mid ++ [y, x] ++ q))) ?_ ?_)
      (nonempty_killed_cap_crossing (i := i) (i' := i') hcomm p mid q z x y over ht rfl rfl
        ?_ ?_ _ _ _ _)
    · rw [show capWord s p z (mid ++ [x, y] ++ q) =
          capWord s (p ++ []) z ((mid ++ [x, y]) ++ q) by rw [List.append_nil]]
      rfl
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using stageWeight_cap (s := s) p z (mid ++ [x, y] ++ q)
          (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    · simp [i, Piece.cap, Piece.cod]
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using hh (r := p ++ mid) i (by simp [i]) x y
    · simp [i', Piece.cap, Piece.dom]
      omega
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using hh (r := p ++ [z.reverse, z] ++ mid) i' (by simp [i']; omega) x y
    · rw [show capWord s p z (mid ++ [y, x] ++ q) =
          capWord s (p ++ []) z ((mid ++ [y, x]) ++ q) by rw [List.append_nil]]
      rfl
    · simpa [Layer.whisker, Layer.dom, Layer.cod, Piece.cup, Piece.cap, Piece.cross, Piece.dom,
        Piece.cod] using stageWeight_cap (s := s) p z (mid ++ [y, x] ++ q)
          (Nat.even_iff.2 (by simp; omega)) (by simp; omega)
    · simp [Layer.whisker, Layer.cod, Piece.cap,
        Piece.cod]
    · simp [Layer.whisker, Layer.cod, Piece.cap, Piece.cross,
        Piece.cod]

end FoamCat

end
