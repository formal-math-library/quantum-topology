/-
A crossing rotates through a cup or a cap.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarTurns
import Canon.Lemmas.FoamCategories.Invariance.KilledLayers
import Canon.Lemmas.FoamCategories.Invariance.TurnSlideBlocks

/-!
# A crossing rotates through a turn

A cup next to a strand followed by the crossing of the strand and the near leg is the cup on the
other side followed by the opposite crossing with the other leg, and likewise for caps.  The two
passages of the pair `n`, `0` differ by the transpositions past the label of the strand, so the
exchange of the blocks gives the moves.

## Main results

* `FoamCat.crossingShift_sub_reverse`: the shifts of the two crossings.
* `FoamCat.nonempty_pathComplex_cupSlide`, `FoamCat.nonempty_pathComplex_capSlide`: the moves.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory Limits KacMoody QuantumGroup
  Diagram.Layered HomologicalComplex

namespace FoamCat

/-- The two crossings at a turn differ in their shifts by the degree of the slide. -/
theorem crossingShift_sub_reverse {n : ℕ} (z x : Strand n) (over : Bool) :
    turnSign over * (crossingShift z x over - crossingShift x.reverse z (!over)) =
      min (z.label : ℤ) x.label + min (z.label : ℤ) x.reverse.label - z.label := by
  unfold crossingShift strandCrossingSign Strand.label Strand.reverse
  rcases z with ⟨a, _, _, fz⟩
  rcases x with ⟨b, _, _, fx⟩
  cases over <;> cases fz <;> cases fx <;> simp [turnSign] <;> omega

variable {k : Type u} [Field k] {n s : ℕ}

section Killed

variable (p q : List (Strand n)) (z x : Strand n) (over : Bool) {j : ℕ}
  (hj : p.length + q.length + 1 + 2 * (j + 1 + 1) = 2 * s) {i i' : Fin (2 * s - 1)}
  (hi : p.length = i) (hi' : p.length + 1 = i')

/-- The labels of the strand, of the strands behind it and of the pairs left. -/
theorem stageWeight_slide (e f g : Strand n)
    (hj : p.length + q.length + 1 + 2 * (j + 1 + 1) = 2 * s) :
    stageWeight s (p ++ z :: q) = labelsWeight (2 * s) (p.map Strand.label ++ z.label ::
        (q.map Strand.label ++
          (List.replicate (j + 1 + 1) n ++ List.replicate (j + 1 + 1) 0))) ∧
      stageWeight s (p ++ e :: f :: g :: q) = labelsWeight (2 * s) (p.map Strand.label ++
        e.label :: f.label :: g.label :: (q.map Strand.label ++
          (List.replicate (j + 1) n ++ List.replicate (j + 1) 0))) := by
  constructor
  · rw [stageWeight_eq_labelsWeight,
      stageObject_eq_of_length (t := j + 1 + 1) _ (by simp; omega)]
    simp
  · rw [stageWeight_eq_labelsWeight, stageObject_eq_of_length (t := j + 1) _ (by simp; omega)]
    simp

include hj in
/-- Labels of strands and pairs, after and among three. -/
theorem slideLabels :
    ((p.map Strand.label ++ z.label :: (q.map Strand.label ++
        (List.replicate (j + 1 + 1) n ++ List.replicate (j + 1 + 1) 0))).length = 2 * s ∧
      ∀ e ∈ p.map Strand.label ++ z.label :: (q.map Strand.label ++
        (List.replicate (j + 1 + 1) n ++ List.replicate (j + 1 + 1) 0)), e ≤ n) ∧
      (∀ e f g : ℕ, (p.map Strand.label ++ e :: f :: g :: (q.map Strand.label ++
        (List.replicate (j + 1) n ++ List.replicate (j + 1) 0))).length = 2 * s) ∧
      (∀ e ∈ p.map Strand.label ++ (q.map Strand.label ++
        (List.replicate (j + 1) n ++ List.replicate (j + 1) 0)), e ≤ n) := by
  refine ⟨⟨by simp; omega, ?_⟩, fun e f g => by simp; omega, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_replicate]
    rintro e (⟨w, -, rfl⟩ | rfl | ⟨w, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)
    exacts [w.label_le, z.label_le, w.label_le, le_rfl, Nat.zero_le n]
  · simp only [List.mem_append, List.mem_map, List.mem_replicate]
    rintro e (⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩)
    exacts [w.label_le, w.label_le, le_rfl, Nat.zero_le n]

include hj hi hi' in
/-- **A cup rotates a crossing**, without unbounded weights. -/
theorem nonempty_killed_cupSlide {lam u' u'' v : Fin (2 * s) → ℤ}
    (hlam : stageWeight s (p ++ z :: q) = lam)
    (hu' : stageWeight s (p ++ z :: x :: x.reverse :: q) = u')
    (hu'' : stageWeight s (p ++ x :: x.reverse :: z :: q) = u'')
    (hv : stageWeight s (p ++ x :: z :: x.reverse :: q) = v)
    (hw : lam + Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (cupWord s (p ++ [z]) x q)) = u')
    (hw' : lam + Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (cupWord s p x (z :: q))) = u'')
    (h₁ : glReflect i u' = v) (h₂ : glReflect i' u'' = v) :
    Nonempty (HomotopyEquiv
      (hcompComplex (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (cupWord s (p ++ [z]) x q)) lam u' hw))
        (killedCrossing k n z x over i u' v h₁)).1
      (hcompComplex (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (cupWord s p x (z :: q))) lam u'' hw'))
        (killedCrossing k n x.reverse z (!over) i' u'' v h₂)).1) := by
  obtain ⟨i, him⟩ := i
  obtain rfl : p.length = i := hi
  obtain ⟨i', him'⟩ := i'
  obtain rfl : p.length + 1 = i' := hi'
  obtain ⟨hyr, hy₀, hyn⟩ := Strand.label_reverse x
  have hn : 0 < n := hy₀.trans hyn
  obtain ⟨⟨hl₀, hb₀⟩, hl, hle⟩ := slideLabels p q z (j := j) hj
  rw [(stageWeight_slide p q z z z z hj).1] at hlam
  rw [(stageWeight_slide p q z _ _ _ hj).2] at hu' hu'' hv
  subst hlam hu' hu'' hv
  set P := p.map Strand.label with hP
  set Q := q.map Strand.label with hQ
  set B := Q ++ (List.replicate (j + 1) n ++ List.replicate (j + 1) 0) with hB
  set W := P ++ z.label :: (Q ++
    (List.replicate (j + 1 + 1) n ++ List.replicate (j + 1 + 1) 0)) with hW
  set T₁ := leftwardWord 0 (p.length + 1) ((z :: q).map Strand.label ++ List.replicate (j + 1) n) ++
    leftwardWord n p.length ((z :: q).map Strand.label) with hT₁
  set T₂ := leftwardWord 0 (p.length + 1 + 1) (q.map Strand.label ++ List.replicate (j + 1) n) ++
    leftwardWord n (p.length + 1) (q.map Strand.label) with hT₂
  have t₁ : PassageWord n T₁ W (P ++ n :: 0 :: z.label :: B) := by
    simpa [hT₁, hW, hB, hP, hQ] using passageWord_cupTail (n := n) P (z.label :: Q) (j + 1)
  have t₂ : PassageWord n T₂ W (P ++ z.label :: n :: 0 :: B) := by
    simpa [hT₂, hW, hB, hP, hQ] using passageWord_cupTail (n := n) (P ++ [z.label]) Q (j + 1)
  have hPl : P.length = p.length := by simp [hP]
  have split₂ : nodeWord (2 * s) (cupWord s (p ++ [z]) x q) =
      [((-1 : ℤˣ), ⟨p.length + 1, by omega⟩, x.reverse.label)] ++ nodeWord (2 * s) T₂ := by
    rw [cupWord_eq_of_length (j := j + 1) _ x _ (by simp; omega),
      nodeWord_cons _ (by simp; omega), hyr, hT₂]
    simp
  have split₁ : nodeWord (2 * s) (cupWord s p x (z :: q)) =
      [((-1 : ℤˣ), ⟨p.length, by omega⟩, x.reverse.label)] ++ nodeWord (2 * s) T₁ := by
    rw [cupWord_eq_of_length (j := j + 1) _ x _ (by simp; omega),
      nodeWord_cons _ (by omega), hyr, hT₁]
    simp
  simp only [split₁, split₂] at hw hw' ⊢
  have e₂ := t₂.weight_eq hl₀ hb₀
  have e₁ := t₁.weight_eq hl₀ hb₀
  have eτ := (passageWord_pairLeft (n := n) P B z.label).weight_eq (hl _ _ _)
    (le_of_mem_three hle z.label_le le_rfl (Nat.zero_le n) rfl)
  have hF : labelsWeight (2 * s) (P ++ z.label :: n :: 0 :: B) +
      Udot.wtDiv (glRoot (2 * s)) [((-1 : ℤˣ), ⟨p.length + 1, by omega⟩, x.reverse.label)] =
        labelsWeight (2 * s) (P ++ z.label :: x.label :: x.reverse.label :: B) := by
    rw [← e₂, add_assoc, add_comm (Udot.wtDiv (glRoot (2 * s)) (nodeWord _ T₂)), ← wtDiv_append_gl]
    exact hw
  have hτF : labelsWeight (2 * s) (P ++ z.label :: n :: 0 :: B) + Udot.wtDiv (glRoot (2 * s))
      ([((-1 : ℤˣ), ⟨p.length, by omega⟩, x.reverse.label)] ++
        nodeWord (2 * s) (pairLeftWord n P.length z.label)) =
          labelsWeight (2 * s) (P ++ x.label :: x.reverse.label :: z.label :: B) := by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot (2 * s)) [_]), ← add_assoc, eτ, ← e₁,
      add_assoc, add_comm (Udot.wtDiv (glRoot (2 * s)) (nodeWord _ T₁)), ← wtDiv_append_gl]
    exact hw'
  have hw₁ : labelsWeight (2 * s) W + Udot.wtDiv (glRoot (2 * s))
      (([((-1 : ℤˣ), ⟨p.length, by omega⟩, x.reverse.label)] ++
        nodeWord (2 * s) (pairLeftWord n P.length z.label)) ++ nodeWord (2 * s) T₂) =
          labelsWeight (2 * s) (P ++ x.label :: x.reverse.label :: z.label :: B) := by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot (2 * s)) (_ ++ _)), ← add_assoc, e₂]
    exact hτF
  have hlab : LabelsIso k n (2 * s) W (pairLeftWord n P.length z.label ++ T₂) T₁ :=
    PassageWord.labelsIso hn (t₂.append (passageWord_pairLeft P B z.label)) t₁ hl₀ hb₀
  have hiso : WordsIso k n (labelsWeight (2 * s) W)
      (([((-1 : ℤˣ), ⟨p.length, by omega⟩, x.reverse.label)] ++
        nodeWord (2 * s) (pairLeftWord n P.length z.label)) ++ nodeWord (2 * s) T₂)
      ([((-1 : ℤˣ), ⟨p.length, by omega⟩, x.reverse.label)] ++ nodeWord (2 * s) T₁) := by
    unfold LabelsIso at hlab
    rw [nodeWord_append] at hlab
    simpa using WordsIso.congr (u := [((-1 : ℤˣ), ⟨p.length, by omega⟩, x.reverse.label)]) (v := [])
      (lam := labelsWeight (2 * s) W) (nu := labelsWeight (2 * s) W) (by simp [Udot.wtDiv]) hlab
  obtain ⟨f⟩ := hiso.nonempty_iso hw₁ hw'
  obtain ⟨c₂⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n) _ _ e₂ hF hw
  obtain ⟨c₁⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n) _ _ e₂ hτF hw₁
  obtain ⟨r⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) z x over h₁
  obtain ⟨r'⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) x.reverse z (!over) h₂
  obtain ⟨blk⟩ := nonempty_slide_cupBlock (k := k) P B z.label x.label x.reverse.label _ _ hPl
    rfl (by omega) z.label_le (hl _ _ _) hle (by simp [hB]) hn over
    (crossingShift z x over) (crossingShift x.reverse z (!over))
    (crossingShift_sub_reverse z x over) rfl rfl rfl rfl hF hτF h₁ h₂
  exact ⟨((((hcompComplexHomotopyEquiv c₂.symm (.ofIso r)).trans
    (.ofIso (hcompComplexAssociator _ _ _))).trans (hcompComplexHomotopyEquiv (.refl _) blk)).trans
      (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
        (hcompComplexHomotopyEquiv (c₁.trans (singleComplexEquiv f)) (.ofIso r'.symm))⟩

include hj hi hi' in
/-- **A cap rotates a crossing**, without unbounded weights. -/
theorem nonempty_killed_capSlide {u v v' lam : Fin (2 * s) → ℤ}
    (hu : stageWeight s (p ++ x.reverse :: z :: x :: q) = u)
    (hv : stageWeight s (p ++ x.reverse :: x :: z :: q) = v)
    (hv' : stageWeight s (p ++ z :: x.reverse :: x :: q) = v')
    (hlam : stageWeight s (p ++ z :: q) = lam)
    (hw : v + Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (capWord s p x (z :: q))) = lam)
    (hw' : v' + Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) (capWord s (p ++ [z]) x q)) = lam)
    (h₁ : glReflect i' u = v) (h₂ : glReflect i u = v') :
    Nonempty (HomotopyEquiv
      (hcompComplex (killedCrossing k n z x over i' u v h₁)
        (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (capWord s p x (z :: q))) v lam hw))).1
      (hcompComplex (killedCrossing k n x.reverse z (!over) i u v' h₂)
        (singleComplex (killedDividedPower k n
          (nodeWord (2 * s) (capWord s (p ++ [z]) x q)) v' lam hw'))).1) := by
  obtain ⟨i, him⟩ := i
  obtain rfl : p.length = i := hi
  obtain ⟨i', him'⟩ := i'
  obtain rfl : p.length + 1 = i' := hi'
  obtain ⟨hyr, hy₀, hyn⟩ := Strand.label_reverse x
  have hn : 0 < n := hy₀.trans hyn
  obtain ⟨⟨hl₀, hb₀⟩, hl, hle⟩ := slideLabels p q z (j := j) hj
  rw [(stageWeight_slide p q z z z z hj).1] at hlam
  rw [(stageWeight_slide p q z _ _ _ hj).2] at hu hv hv'
  subst hlam hu hv hv'
  set P := p.map Strand.label with hP
  set Q := q.map Strand.label with hQ
  set B := Q ++ (List.replicate (j + 1) n ++ List.replicate (j + 1) 0) with hB
  set W := P ++ z.label :: (Q ++
    (List.replicate (j + 1 + 1) n ++ List.replicate (j + 1 + 1) 0)) with hW
  set T₁ := rightwardWord n p.length ((z :: q).map Strand.label) ++
    rightwardWord 0 (p.length + 1) ((z :: q).map Strand.label ++ List.replicate (j + 1) n) with hT₁
  set T₂ := rightwardWord n (p.length + 1) (q.map Strand.label) ++
    rightwardWord 0 (p.length + 1 + 1) (q.map Strand.label ++ List.replicate (j + 1) n) with hT₂
  have t₁ : PassageWord n T₁ (P ++ n :: 0 :: z.label :: B) W := by
    simpa [hT₁, hW, hB, hP, hQ] using passageWord_capTail (n := n) P (z.label :: Q) (j + 1)
  have t₂ : PassageWord n T₂ (P ++ z.label :: n :: 0 :: B) W := by
    simpa [hT₂, hW, hB, hP, hQ] using passageWord_capTail (n := n) (P ++ [z.label]) Q (j + 1)
  have hPl : P.length = p.length := by simp [hP]
  have split₁ : nodeWord (2 * s) (capWord s p x (z :: q)) =
      nodeWord (2 * s) T₁ ++ [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)] := by
    rw [capWord_eq_of_length (j := j + 1) _ x _ (by simp; omega), nodeWord_append,
      nodeWord_cons _ (by omega), hT₁]
    simp [nodeWord]
  have split₂ : nodeWord (2 * s) (capWord s (p ++ [z]) x q) =
      nodeWord (2 * s) T₂ ++ [((1 : ℤˣ), ⟨p.length + 1, by omega⟩, x.label)] := by
    rw [capWord_eq_of_length (j := j + 1) _ x _ (by simp; omega), nodeWord_append,
      nodeWord_cons _ (by simp; omega), hT₂]
    simp [nodeWord]
  simp only [split₁, split₂] at hw hw' ⊢
  have hb₁ := le_of_mem_three hle le_rfl (Nat.zero_le n) z.label_le
    (rfl : P ++ n :: 0 :: z.label :: B = _)
  have e₁ := t₁.weight_eq (hl _ _ _) hb₁
  have e₂ := t₂.weight_eq (hl _ _ _) (le_of_mem_three hle z.label_le le_rfl (Nat.zero_le n) rfl)
  have eτ := (passageWord_pairRight (n := n) P B z.label).weight_eq (hl _ _ _) hb₁
  have hEa : labelsWeight (2 * s) (P ++ x.reverse.label :: x.label :: z.label :: B) +
      Udot.wtDiv (glRoot (2 * s)) [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)] =
        labelsWeight (2 * s) (P ++ n :: 0 :: z.label :: B) := by
    refine add_right_cancel (b := Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) T₁)) ?_
    rw [e₁, add_assoc, add_comm (Udot.wtDiv (glRoot (2 * s)) [_]), ← wtDiv_append_gl, hw]
  have hE : labelsWeight (2 * s) (P ++ z.label :: x.reverse.label :: x.label :: B) +
      Udot.wtDiv (glRoot (2 * s)) [((1 : ℤˣ), ⟨p.length + 1, by omega⟩, x.label)] =
        labelsWeight (2 * s) (P ++ z.label :: n :: 0 :: B) := by
    refine add_right_cancel (b := Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) T₂)) ?_
    rw [e₂, add_assoc, add_comm (Udot.wtDiv (glRoot (2 * s)) [_]), ← wtDiv_append_gl, hw']
  have hEτ : labelsWeight (2 * s) (P ++ x.reverse.label :: x.label :: z.label :: B) +
      Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (pairRightWord n P.length z.label) ++
            [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)]) =
          labelsWeight (2 * s) (P ++ z.label :: n :: 0 :: B) := by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot (2 * s)) (nodeWord _ _)),
        ← add_assoc, hEa, eτ]
  have hw₁ : labelsWeight (2 * s) (P ++ x.reverse.label :: x.label :: z.label :: B) +
      Udot.wtDiv (glRoot (2 * s)) (nodeWord (2 * s) T₂ ++
        (nodeWord (2 * s) (pairRightWord n P.length z.label) ++
            [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)])) =
          labelsWeight (2 * s) W := by
    rw [wtDiv_append_gl, add_comm (Udot.wtDiv (glRoot (2 * s)) (nodeWord _ T₂)), ← add_assoc, hEτ,
      e₂]
  have hlab : LabelsIso k n (2 * s) (P ++ n :: 0 :: z.label :: B)
      (T₂ ++ pairRightWord n P.length z.label) T₁ :=
    PassageWord.labelsIso hn ((passageWord_pairRight P B z.label).append t₂) t₁ (hl _ _ _) hb₁
  have hiso : WordsIso k n
      (labelsWeight (2 * s) (P ++ x.reverse.label :: x.label :: z.label :: B))
      (nodeWord (2 * s) T₂ ++
        (nodeWord (2 * s) (pairRightWord n P.length z.label) ++
            [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)]))
      (nodeWord (2 * s) T₁ ++ [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)]) := by
    unfold LabelsIso at hlab
    rw [nodeWord_append] at hlab
    simpa using WordsIso.congr (u := []) (v := [((1 : ℤˣ), ⟨p.length, by omega⟩, x.label)]) hEa hlab
  obtain ⟨f⟩ := hiso.nonempty_iso hw₁ hw
  obtain ⟨c₁⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n) _ _ hEτ e₂ hw₁
  obtain ⟨c₂⟩ := nonempty_hcompComplex_killedDividedPower (k := k) (n := n) _ _ hE e₂ hw'
  obtain ⟨r⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) z x over h₁
  obtain ⟨r'⟩ := nonempty_killedCrossing_shifted (k := k) (n := n) x.reverse z (!over) h₂
  obtain ⟨blk⟩ := nonempty_slide_capBlock (k := k) P B z.label x.reverse.label x.label _ _ hPl
    rfl (by omega) z.label_le (hl _ _ _) hle (by simp [hB]) hn over
    (crossingShift z x over) (crossingShift x.reverse z (!over))
    (by rw [crossingShift_sub_reverse]; abel) rfl rfl rfl rfl hEτ hE h₁ h₂
  exact ⟨(((((hcompComplexHomotopyEquiv (.ofIso r)
    ((singleComplexEquiv f.symm).trans c₁.symm)).trans
      (.ofIso (hcompComplexAssociator _ _ _).symm)).trans
        (hcompComplexHomotopyEquiv blk (.refl _))).trans
          (.ofIso (hcompComplexAssociator _ _ _))).trans
            (hcompComplexHomotopyEquiv (.ofIso r'.symm) c₂))⟩

end Killed

variable {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)}

/-- **A crossing rotates through a cup.** -/
theorem nonempty_pathComplex_cupSlide (hΦ : IsFoamation n Φ) (z x : Strand n) (over : Bool)
    (p q w w' : List (Strand n))
    (h : IsTanglePath w ([(([z], Piece.cup x, []) : LinkLayer n),
      ([], Piece.cross z x over, [x.reverse])].map (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([(([], Piece.cup x, [z]) : LinkLayer n),
      ([x], Piece.cross x.reverse z (!over), [])].map (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage (s - 1) ([(([z], Piece.cup x, []) : LinkLayer n),
      ([], Piece.cross z x over, [x.reverse])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  have hsize := (hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))).2
  have eM : [(([z], Piece.cup x, []) : LinkLayer n), ([], Piece.cross z x over, [x.reverse])].map
      (Layer.whisker p q) =
      [(p ++ [z], Piece.cup x, q), (p, Piece.cross z x over, x.reverse :: q)] := by
    simp [Layer.whisker]
  have eM' : [(([], Piece.cup x, [z]) : LinkLayer n),
      ([x], Piece.cross x.reverse z (!over), [])].map (Layer.whisker p q) =
      [(p, Piece.cup x, z :: q), (p ++ [x], Piece.cross x.reverse z (!over), q)] := by
    simp [Layer.whisker]
  revert h h'
  rw [eM, eM']
  intro h h'
  obtain rfl : w = p ++ z :: q := by
    rw [h.1]
    simp [Layer.dom, Piece.cup, Piece.dom]
  obtain rfl : w' = p ++ x :: z :: x.reverse :: q := by
    rw [← h.2.2]
    simp [Layer.cod, Piece.cross, Piece.cod]
  simp [Layer.whisker, Layer.cod, Piece.cup, Piece.cod] at hsize
  simp at he
  have := Nat.even_iff.1 he
  obtain ⟨j, hj⟩ : ∃ j, p.length + q.length + 1 + 2 * (j + 1 + 1) = 2 * s :=
    ⟨s - (p.length + q.length + 1) / 2 - 2, by omega⟩
  have h₁ : Layer.dom Strand.reverse PEmpty.elim ((p ++ [z], Piece.cup x, q) : LinkLayer n) =
      p ++ z :: q := h.1.symm
  have h₂ : Layer.cod Strand.reverse PEmpty.elim ((p ++ [z], Piece.cup x, q) : LinkLayer n) =
      p ++ z :: x :: x.reverse :: q := by simp [Layer.cod, Piece.cup, Piece.cod]
  have h₃ : Layer.dom Strand.reverse PEmpty.elim
      ((p, Piece.cross z x over, x.reverse :: q) : LinkLayer n) =
        p ++ z :: x :: x.reverse :: q := h.2.1.symm.trans h₂
  have h₂' : Layer.cod Strand.reverse PEmpty.elim ((p, Piece.cup x, z :: q) : LinkLayer n) =
      p ++ x :: x.reverse :: z :: q := by simp [Layer.cod, Piece.cup, Piece.cod]
  have h₃' : Layer.dom Strand.reverse PEmpty.elim
      ((p ++ [x], Piece.cross x.reverse z (!over), q) : LinkLayer n) =
        p ++ x :: x.reverse :: z :: q := h'.2.1.symm.trans h₂'
  refine hΦ.nonempty_pathComplex_of_killed h h' h₁ h₂ h₃ h.2.2 h'.1.symm h₂' h₃' h'.2.2
    (hΦ.nonempty_layerComplex_killedWord h₁ h₂
      (word := nodeWord (2 * s) (cupWord s (p ++ [z]) x q)) rfl ?_)
    ((hΦ.nonempty_layerComplex_killedCrossing h₃ h.2.2 (i := ⟨p.length, by omega⟩) rfl ?_).map
      HomotopyEquiv.ofIso)
    (hΦ.nonempty_layerComplex_killedWord h'.1.symm h₂'
      (word := nodeWord (2 * s) (cupWord s p x (z :: q))) rfl ?_)
    ((hΦ.nonempty_layerComplex_killedCrossing h₃' h'.2.2 (i := ⟨p.length + 1, by omega⟩) ?_ ?_).map
      HomotopyEquiv.ofIso)
    (nonempty_killed_cupSlide p q z x over hj rfl rfl rfl rfl rfl rfl _ _ _ _)
  · simpa using stageWeight_cup (s := s) (p ++ [z]) x q (Nat.even_iff.2 (by simp; omega))
      (by simp; omega)
  · simpa [glReflect] using stageWeight_cross (s := s) p z x (x.reverse :: q) (by omega)
  · simpa using stageWeight_cup (s := s) p x (z :: q) (Nat.even_iff.2 (by simp; omega))
      (by simp; omega)
  · simp
  · simpa [glReflect] using stageWeight_cross (s := s) (p ++ [x]) x.reverse z q (by simp; omega)

/-- **A crossing rotates through a cap.** -/
theorem nonempty_pathComplex_capSlide (hΦ : IsFoamation n Φ) (z x : Strand n) (over : Bool)
    (p q w w' : List (Strand n))
    (h : IsTanglePath w ([(([x.reverse], Piece.cross z x over, []) : LinkLayer n),
      ([], Piece.cap x, [z])].map (Layer.whisker p q)) w')
    (h' : IsTanglePath w ([(([], Piece.cross x.reverse z (!over), [x]) : LinkLayer n),
      ([z], Piece.cap x, [])].map (Layer.whisker p q)) w')
    (he : Even w.length)
    (hfit : FitsStage (s - 1) ([(([x.reverse], Piece.cross z x over, []) : LinkLayer n),
      ([], Piece.cap x, [z])].map (Layer.whisker p q))) :
    Nonempty (HomotopyEquiv
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
      (pathComplex (fun u => completedObj Φ (stageWeight s u))
        (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1) := by
  have hsize := (hfit _ (List.mem_map_of_mem (List.mem_cons_self ..))).1
  have eM : [(([x.reverse], Piece.cross z x over, []) : LinkLayer n),
      ([], Piece.cap x, [z])].map (Layer.whisker p q) =
      [(p ++ [x.reverse], Piece.cross z x over, q), (p, Piece.cap x, z :: q)] := by
    simp [Layer.whisker]
  have eM' : [(([], Piece.cross x.reverse z (!over), [x]) : LinkLayer n),
      ([z], Piece.cap x, [])].map (Layer.whisker p q) =
      [(p, Piece.cross x.reverse z (!over), x :: q), (p ++ [z], Piece.cap x, q)] := by
    simp [Layer.whisker]
  revert h h'
  rw [eM, eM']
  intro h h'
  obtain rfl : w = p ++ x.reverse :: z :: x :: q := by
    rw [h.1]
    simp [Layer.dom, Piece.cross, Piece.dom]
  obtain rfl : w' = p ++ z :: q := by
    rw [← h.2.2]
    simp [Layer.cod, Piece.cap, Piece.cod]
  simp [Layer.whisker, Layer.dom, Piece.cross, Piece.dom] at hsize
  simp at he
  have := Nat.even_iff.1 he
  obtain ⟨j, hj⟩ : ∃ j, p.length + q.length + 1 + 2 * (j + 1 + 1) = 2 * s :=
    ⟨s - (p.length + q.length + 1) / 2 - 2, by omega⟩
  have h₂ : Layer.cod Strand.reverse PEmpty.elim
      ((p ++ [x.reverse], Piece.cross z x over, q) : LinkLayer n) =
        p ++ x.reverse :: x :: z :: q := by simp [Layer.cod, Piece.cross, Piece.cod]
  have h₃ : Layer.dom Strand.reverse PEmpty.elim ((p, Piece.cap x, z :: q) : LinkLayer n) =
      p ++ x.reverse :: x :: z :: q := h.2.1.symm.trans h₂
  have h₂' : Layer.cod Strand.reverse PEmpty.elim
      ((p, Piece.cross x.reverse z (!over), x :: q) : LinkLayer n) =
        p ++ z :: x.reverse :: x :: q := by simp [Layer.cod, Piece.cross, Piece.cod]
  have h₃' : Layer.dom Strand.reverse PEmpty.elim ((p ++ [z], Piece.cap x, q) : LinkLayer n) =
      p ++ z :: x.reverse :: x :: q := h'.2.1.symm.trans h₂'
  refine hΦ.nonempty_pathComplex_of_killed h h' h.1.symm h₂ h₃ h.2.2 h'.1.symm h₂' h₃' h'.2.2
    ((hΦ.nonempty_layerComplex_killedCrossing h.1.symm h₂ (i := ⟨p.length + 1, by omega⟩) ?_ ?_).map
      HomotopyEquiv.ofIso)
    (hΦ.nonempty_layerComplex_killedWord h₃ h.2.2
      (word := nodeWord (2 * s) (capWord s p x (z :: q))) rfl ?_)
    ((hΦ.nonempty_layerComplex_killedCrossing h'.1.symm h₂' (i := ⟨p.length, by omega⟩) rfl ?_).map
      HomotopyEquiv.ofIso)
    (hΦ.nonempty_layerComplex_killedWord h₃' h'.2.2
      (word := nodeWord (2 * s) (capWord s (p ++ [z]) x q)) rfl ?_)
    (nonempty_killed_capSlide p q z x over hj rfl rfl rfl rfl rfl rfl _ _ _ _)
  · simp
  · simpa [glReflect] using stageWeight_cross (s := s) (p ++ [x.reverse]) z x q (by simp; omega)
  · simpa using stageWeight_cap (s := s) p x (z :: q) (Nat.even_iff.2 (by simp; omega))
      (by simp; omega)
  · simpa [glReflect] using stageWeight_cross (s := s) p x.reverse z (x :: q) (by omega)
  · simpa using stageWeight_cap (s := s) (p ++ [z]) x q (Nat.even_iff.2 (by simp; omega))
      (by simp; omega)

end FoamCat

end
