/-
The braid relation for three consecutive colours, the first one crossing last.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.HalfNaturalBack
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.MergePastCrossings

/-!
# The braid relation for three consecutive colours, reversed

* `FoamCat.braid_lji`: from `E_{i+2} E_{i+1} E_i` to `E_i E_{i+1} E_{i+2}`.
* `FoamCat.braid_jli`: from `E_{i+1} E_{i+2} E_i` to `E_i E_{i+2} E_{i+1}`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {a b c d : ℕ} {R : List ℕ}

/-- The crossing of distant colours back is two vertices slid back past the rung. -/
theorem crossFarInvFoam_eq_vertexPastRungBack (K : List ℕ) :
    crossFarInvFoam k L a b c d R K =
      whisk k [] (splitWord (L ++ [a]) 1 b)
          (vertexPastRungBack k L (.merge a 1) (b :: K) c d R) *
        whisk k (mergeWord L a 1) [] (vertexPastRungBack k (L ++ [a]) (.split 1 b) K c d R) := by
  simp [crossFarInvFoam, vertexPastRungBack, placed, Vertex.input, Vertex.output, map_mul,
    whisk_whisk, mul_assoc, Nat.add_comm 1 b]

/-- A merge passes back above the crossings of neighbouring colours to its right. -/
theorem merge_past_crossings_back (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)))
      (eRung (L ++ [a + 1, b + 1]) c d 1 ++ eRung (L ++ [a + 1]) b c 1 ++ mergeWord L a 1)
      (mergeWord L a 1 ++
        (eRung (L ++ [a, 1]) b (c + 1) 1 ++ eRung (L ++ [a, 1, b]) (c + 1) d 1))
      (whisk k [] (mergeWord L a 1) (crossDownFoam k (L ++ [a + 1]) b c d R) *
        (whisk k (eRung (L ++ [a + 1]) b (c + 1) 1) []
            (vertexPastRungBack k L (.merge a 1) [b] (c + 1) d R) *
          whisk k [] (eRung (L ++ [a, 1, b]) (c + 1) d 1)
            (vertexPastRungBack k L (.merge a 1) [] b (c + 1) (d :: R))))
      (whisk k (eRung (L ++ [a + 1, b + 1]) c d 1) []
            (vertexPastRungBack k L (.merge a 1) [] b c ((d + 1) :: R)) *
          whisk k [] (eRung (L ++ [a, 1]) b c 1)
            (vertexPastRungBack k L (.merge a 1) [b + 1] c d R) *
        whisk k (mergeWord L a 1) [] (crossDownFoam k (L ++ [a, 1]) b c d R)) ∧
    FoamEq k n (some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)))
      (eRung (L ++ [a + 1]) b (c + 1) 1 ++ eRung (L ++ [a + 1, b]) (c + 1) d 1 ++ mergeWord L a 1)
      (mergeWord L a 1 ++ (eRung (L ++ [a, 1, b + 1]) c d 1 ++ eRung (L ++ [a, 1]) b c 1))
      (whisk k [] (mergeWord L a 1) (crossUpFoam k (L ++ [a + 1]) b c d R) *
        (whisk k (eRung (L ++ [a + 1, b + 1]) c d 1) []
            (vertexPastRungBack k L (.merge a 1) [] b c ((d + 1) :: R)) *
          whisk k [] (eRung (L ++ [a, 1]) b c 1)
            (vertexPastRungBack k L (.merge a 1) [b + 1] c d R)))
      (whisk k (eRung (L ++ [a + 1]) b (c + 1) 1) []
            (vertexPastRungBack k L (.merge a 1) [b] (c + 1) d R) *
          whisk k [] (eRung (L ++ [a, 1, b]) (c + 1) d 1)
            (vertexPastRungBack k L (.merge a 1) [] b (c + 1) (d :: R)) *
        whisk k (mergeWord L a 1) [] (crossUpFoam k (L ++ [a, 1]) b c d R)) := by
  have hv : (Vertex.merge a 1).WeakFits n := ha
  have hb1 : b + 1 ≤ n := by omega
  have hc1 : c + 1 ≤ n := by omega
  obtain ⟨M₁, M₂⟩ := vertex_past_crossUpFoam (k := k) (L := L) (d := d) (R := R) hv hb hc
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  have hM : some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [b, c + 1, d + 1] ++ R)) = o := by
    simp [ho, Vertex.input]
  rw [hM] at M₁ M₂
  rw [← ho]
  have sl : wordAct (webAct n) (eRung (L ++ [a, 1, b]) (c + 1) d 1) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R)) := by
    rw [ho]
    simpa [Vertex.input, List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1, b]) (c + 1) d R hc
  have sj : wordAct (webAct n) (eRung (L ++ [a, 1]) b c 1) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R)) := by
    rw [ho]
    simpa [Vertex.input, List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1]) b c ((d + 1) :: R) hb1
  obtain ⟨⟨g₁, g₁'⟩, i₁, j₁⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := b)
    (d := c + 1) (R := d :: R) hv hb1
  obtain ⟨⟨g₂, g₂'⟩, i₂, j₂⟩ := vertexPastRung_mem (k := k) (L := L) (M := [b]) (c := c + 1)
    (d := d) (R := R) hv hc
  obtain ⟨⟨g₃, g₃'⟩, i₃, j₃⟩ := vertexPastRung_mem (k := k) (L := L) (M := [b + 1]) (c := c)
    (d := d) (R := R) hv hc1
  obtain ⟨⟨g₄, g₄'⟩, i₄, j₄⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c)
    (R := (d + 1) :: R) hv hb1
  have o₂ : wordAct (webAct n) [] o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [b] ++ [c + 1, d + 1] ++ R)) := by
    simp [ho, Vertex.input]
  have o₄ : wordAct (webAct n) [] o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1] ++ (d + 1) :: R)) := by
    simp [ho, Vertex.input]
  have m₁ := whisk_mem [] (eRung (L ++ [a, 1, b]) (c + 1) d 1) g₁ sl rfl rfl
  have m₁' := whisk_mem [] (eRung (L ++ [a, 1, b]) (c + 1) d 1) g₁' sl rfl rfl
  have m₂ := whisk_mem (eRung (L ++ [a + 1]) b (c + 1) 1) [] g₂ o₂ rfl rfl
  have m₂' := whisk_mem (eRung (L ++ [a + 1]) b (c + 1) 1) [] g₂' o₂ rfl rfl
  have m₃ := whisk_mem [] (eRung (L ++ [a, 1]) b c 1) g₃ sj rfl rfl
  have m₃' := whisk_mem [] (eRung (L ++ [a, 1]) b c 1) g₃' sj rfl rfl
  have m₄ := whisk_mem (eRung (L ++ [a + 1, b + 1]) c d 1) [] g₄ o₄ rfl rfl
  have m₄' := whisk_mem (eRung (L ++ [a + 1, b + 1]) c d 1) [] g₄' o₄ rfl rfl
  have p₁ := i₁.whisk [] (eRung (L ++ [a, 1, b]) (c + 1) d 1) sl rfl rfl
  have q₁ := j₁.whisk [] (eRung (L ++ [a, 1, b]) (c + 1) d 1) sl rfl rfl
  have p₂ := i₂.whisk (eRung (L ++ [a + 1]) b (c + 1) 1) [] o₂ rfl rfl
  have q₂ := j₂.whisk (eRung (L ++ [a + 1]) b (c + 1) 1) [] o₂ rfl rfl
  have p₃ := i₃.whisk [] (eRung (L ++ [a, 1]) b c 1) sj rfl rfl
  have q₃ := j₃.whisk [] (eRung (L ++ [a, 1]) b c 1) sj rfl rfl
  have p₄ := i₄.whisk (eRung (L ++ [a + 1, b + 1]) c d 1) [] o₄ rfl rfl
  have q₄ := j₄.whisk (eRung (L ++ [a + 1, b + 1]) c d 1) [] o₄ rfl rfl
  have st : wordAct (webAct n) (mergeWord L a 1) o =
      some (eraseZeros (L ++ [a + 1] ++ [b, c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_mergeWord' L a 1 ([b, c + 1, d + 1] ++ R) (by simp) ha]
    simp
  have u₁ := whisk_mem [] (mergeWord L a 1)
    (crossUpFoam_mem (k := k) (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (c := d) (R := R)
      hb1 hc) st rfl rfl
  have u₂ := whisk_mem [] (mergeWord L a 1)
    (crossDownFoam_mem (k := k) (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (c := d) (R := R)
      hb1 hc) st rfl rfl
  have w₁ := whisk_mem (o := o) (mergeWord L a 1) []
    (crossUpFoam_mem (k := k) (n := n) (L := L ++ [a, 1]) (a := b) (b := c) (c := d) (R := R)
      hb1 hc) (by simp [ho]) rfl rfl
  have w₂ := whisk_mem (o := o) (mergeWord L a 1) []
    (crossDownFoam_mem (k := k) (n := n) (L := L ++ [a, 1]) (a := b) (b := c) (c := d) (R := R)
      hb1 hc) (by simp [ho]) rfl rfl
  simp only [upWeb, downWeb, Vertex.word, Vertex.input, Vertex.output, map_mul, map_one,
    List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
    at M₁ M₂ m₁ m₁' m₂ m₂' m₃ m₃' m₄ m₄' p₁ q₁ p₂ q₂ p₃ q₃ p₄ q₄ u₁ u₂ w₁ w₂ ⊢
  exact ⟨FoamEq.turn_square (mul_mem_cells m₄' m₃') u₂ w₂ (mul_mem_cells m₂' m₁')
      (FoamEq.mul_nested m₄' m₄ q₄ q₃) (FoamEq.mul_nested m₁ m₁' p₁ p₂) M₂,
    FoamEq.turn_square (mul_mem_cells m₂' m₁') u₁ w₁ (mul_mem_cells m₄' m₃')
      (FoamEq.mul_nested m₂' m₂ q₂ q₁) (FoamEq.mul_nested m₃ m₃' p₃ p₄) M₁⟩

/-- The braid relation from `E_{i+2} E_{i+1} E_i` to `E_i E_{i+1} E_{i+2}`. -/
theorem braid_lji (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)))
      (eRung (L ++ [a + 1, b + 1]) c d 1 ++ (eRung (L ++ [a + 1]) b c 1 ++ eRung L a b 1))
      (eRung L a (b + 1) 1 ++
        (eRung (L ++ [a]) (b + 1) (c + 1) 1 ++ eRung (L ++ [a, b + 1]) (c + 1) d 1))
      (whisk k [] (eRung L a b 1) (crossDownFoam k (L ++ [a + 1]) b c d R) *
        whisk k (eRung (L ++ [a + 1]) b (c + 1) 1) [] (crossFarInvFoam k L a b (c + 1) d R []) *
        whisk k [] (eRung (L ++ [a, b + 1]) (c + 1) d 1) (crossDownFoam k L a b (c + 1) (d :: R)))
      (whisk k (eRung (L ++ [a + 1, b + 1]) c d 1) [] (crossDownFoam k L a b c ((d + 1) :: R)) *
        whisk k [] (eRung (L ++ [a]) (b + 1) c 1) (crossFarInvFoam k L a (b + 1) c d R []) *
        whisk k (eRung L a (b + 1) 1) [] (crossDownFoam k (L ++ [a]) (b + 1) c d R)) := by
  have T := halfDown_past_crossDownFoam (k := k) (L := L ++ [a]) (d := d) (R := R) hb hc
  have M := (merge_past_crossings_back (k := k) (L := L) (d := d) (R := R) ha hb hc).1
  have hm : (Vertex.merge a 1).WeakFits n := ha
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have hb1 : b + 1 ≤ n := by omega
  have hc1 : c + 1 ≤ n := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have sb : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [a]) 1 b ([c + 1, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sj : wordAct (webAct n) (eRung (L ++ [a]) (b + 1) c 1) o =
      some (eraseZeros (L ++ [a, b + 1 + 1, c, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a]) (b + 1) c ((d + 1) :: R) hb
  have sl : wordAct (webAct n) (eRung (L ++ [a, b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [a, b + 1, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a, b + 1]) (c + 1) d R hc
  have srb : wordAct (webAct n) (eRung L a b 1) o =
      some (eraseZeros (L ++ [a + 1] ++ [b, c + 1, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) L a b ([c + 1, d + 1] ++ R) ha
  have sbl : wordAct (webAct n)
      (eRung (L ++ [a, 1, b]) (c + 1) d 1 ++ splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R)) := by
    rw [wordAct_append, sb]
    simpa [Vertex.input, List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1, b]) (c + 1) d R hc
  have sjb : wordAct (webAct n) (eRung (L ++ [a, 1]) b c 1 ++ splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R)) := by
    rw [wordAct_append, sb]
    simpa [Vertex.input, List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1]) b c ((d + 1) :: R) hb1
  have gS := (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c + 1) (d := d) (R := R)
    hs hc).1.2
  have hS : some (eraseZeros (L ++ [a] ++ (Vertex.split 1 b).input ++ [] ++ [c + 1, d + 1] ++ R)) =
      o := by simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hS] at gS
  have gA := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c + 1) (R := d :: R)
    hm hb1).1.2
  have gA' := (vertexPastRung_mem (k := k) (L := L) (M := [b + 1]) (c := c) (d := d) (R := R)
    hm hc1).1.2
  have gH := (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c) (R := (d + 1) :: R) hb).2
  have hH : some (eraseZeros (L ++ [a] ++ [b + 1, c + 1] ++ (d + 1) :: R)) = o := by simp [ho]
  rw [hH] at gH
  have exA := FoamEq.exchange gS (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R))) (by
    simpa [Vertex.word, Vertex.output, List.append_assoc] using sbl) gA
  have exB := FoamEq.exchange gH (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R))) (by
    simpa [List.append_assoc] using sjb) gA'
  have mB := whisk_mem (o := o) (eRung (L ++ [a + 1, b + 1]) c d 1) (splitWord (L ++ [a]) 1 b)
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c) (R := (d + 1) :: R)
      hm hb1).1.2 (sb.trans (by simp [Vertex.input])) rfl rfl
  have mC := whisk_mem (o := o) (eRung (L ++ [a + 1]) b (c + 1) 1) (splitWord (L ++ [a]) 1 b)
    (vertexPastRung_mem (k := k) (L := L) (M := [b]) (c := c + 1) (d := d) (R := R)
      hm hc).1.2 (sb.trans (by simp [Vertex.input])) rfl rfl
  have mD := whisk_mem [] (eRung (L ++ [a, 1]) b c 1 ++ splitWord (L ++ [a]) 1 b) gA' sjb rfl rfl
  have mS' := whisk_mem (mergeWord L a 1) (eRung (L ++ [a]) (b + 1) c 1)
    (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c) (d := d) (R := R) hs' hc1).1.2
    (sj.trans (by simp [Vertex.input, Nat.add_comm 1 (b + 1)])) rfl rfl
  have mH := whisk_mem (mergeWord L a 1) (eRung (L ++ [a, b + 1]) (c + 1) d 1)
    (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c + 1) (R := d :: R) hb).2
    (sl.trans (by simp)) rfl rfl
  have mU := whisk_mem [] (eRung L a b 1)
    (crossDownFoam_mem (k := k) (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (c := d) (R := R)
      hb1 hc) srb rfl rfl
  have mJ := whisk_mem (o := o) (mergeWord L a 1 ++ splitWord (L ++ [a]) 1 (b + 1)) []
    (crossDownFoam_mem (k := k) (n := n) (L := L ++ [a]) (a := b + 1) (b := c) (c := d) (R := R)
      hb hc) (by simp [ho]) rfl rfl
  have eT := T.whisk (o := o) (mergeWord L a 1) [] (by simp [ho]) rfl rfl
  have eM := M.whisk [] (splitWord (L ++ [a]) 1 b) (sb.trans (by simp)) rfl rfl
  have mS := whisk_mem (o := o) (mergeWord L a 1 ++ eRung (L ++ [a, 1]) b (c + 1) 1) [] gS
    rfl rfl rfl
  simp only [crossFarInvFoam_eq_vertexPastRungBack, crossDownFoam_eq_half (L := L), eRung, upWeb,
    downWeb, Vertex.word, Vertex.input, Vertex.output, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 1 + 1 by omega, show b + 1 + 1 = b + 2 by omega]
    at exA exB mB mC mD mS mS' mH mU mJ eT eM ⊢
  have e₁ := FoamEq.mul_left (mul_mem_cells mU mC) (exA.symm.mul_right mH)
  have e₂ := eM.mul_right (mul_mem_cells mS mH)
  have e₃ := FoamEq.mul_left (mul_mem_cells mB mD) eT
  have e₄ := FoamEq.mul_left mB (exB.mul_right (mul_mem_cells mS' mJ))
  simp only [mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₃.trans e₄))

/-- The braid relation from `E_{i+1} E_{i+2} E_i` to `E_i E_{i+2} E_{i+1}`. -/
theorem braid_jli (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)))
      (eRung (L ++ [a + 1]) b (c + 1) 1 ++ (eRung (L ++ [a + 1, b]) (c + 1) d 1 ++ eRung L a b 1))
      (eRung L a (b + 1) 1 ++
        (eRung (L ++ [a, b + 2]) c d 1 ++ eRung (L ++ [a]) (b + 1) c 1))
      (whisk k [] (eRung L a b 1) (crossUpFoam k (L ++ [a + 1]) b c d R) *
        whisk k (eRung (L ++ [a + 1, b + 1]) c d 1) [] (crossDownFoam k L a b c ((d + 1) :: R)) *
        whisk k [] (eRung (L ++ [a]) (b + 1) c 1) (crossFarInvFoam k L a (b + 1) c d R []))
      (whisk k (eRung (L ++ [a + 1]) b (c + 1) 1) [] (crossFarInvFoam k L a b (c + 1) d R []) *
        whisk k [] (eRung (L ++ [a, b + 1]) (c + 1) d 1) (crossDownFoam k L a b (c + 1) (d :: R)) *
        whisk k (eRung L a (b + 1) 1) [] (crossUpFoam k (L ++ [a]) (b + 1) c d R)) := by
  have T := halfDown_past_crossUpFoam (k := k) (L := L ++ [a]) (d := d) (R := R) hb hc
  have M := (merge_past_crossings_back (k := k) (L := L) (d := d) (R := R) ha hb hc).2
  have hm : (Vertex.merge a 1).WeakFits n := ha
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have hb1 : b + 1 ≤ n := by omega
  have hc1 : c + 1 ≤ n := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have sb : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [a]) 1 b ([c + 1, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sj : wordAct (webAct n) (eRung (L ++ [a]) (b + 1) c 1) o =
      some (eraseZeros (L ++ [a, b + 1 + 1, c, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a]) (b + 1) c ((d + 1) :: R) hb
  have sl : wordAct (webAct n) (eRung (L ++ [a, b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [a, b + 1, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a, b + 1]) (c + 1) d R hc
  have srb : wordAct (webAct n) (eRung L a b 1) o =
      some (eraseZeros (L ++ [a + 1] ++ [b, c + 1, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) L a b ([c + 1, d + 1] ++ R) ha
  have sbl : wordAct (webAct n)
      (eRung (L ++ [a, 1, b]) (c + 1) d 1 ++ splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R)) := by
    rw [wordAct_append, sb]
    simpa [Vertex.input, List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1, b]) (c + 1) d R hc
  have sjb : wordAct (webAct n) (eRung (L ++ [a, 1]) b c 1 ++ splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R)) := by
    rw [wordAct_append, sb]
    simpa [Vertex.input, List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1]) b c ((d + 1) :: R) hb1
  have gS := (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c + 1) (d := d) (R := R)
    hs hc).1.2
  have hS : some (eraseZeros (L ++ [a] ++ (Vertex.split 1 b).input ++ [] ++ [c + 1, d + 1] ++ R)) =
      o := by simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hS] at gS
  have gA := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c + 1) (R := d :: R)
    hm hb1).1.2
  have gA' := (vertexPastRung_mem (k := k) (L := L) (M := [b + 1]) (c := c) (d := d) (R := R)
    hm hc1).1.2
  have gH := (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c) (R := (d + 1) :: R) hb).2
  have hH : some (eraseZeros (L ++ [a] ++ [b + 1, c + 1] ++ (d + 1) :: R)) = o := by simp [ho]
  rw [hH] at gH
  have exA := FoamEq.exchange gS (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R))) (by
    simpa [Vertex.word, Vertex.output, List.append_assoc] using sbl) gA
  have exB := FoamEq.exchange gH (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R))) (by
    simpa [List.append_assoc] using sjb) gA'
  have mB := whisk_mem (o := o) (eRung (L ++ [a + 1, b + 1]) c d 1) (splitWord (L ++ [a]) 1 b)
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c) (R := (d + 1) :: R)
      hm hb1).1.2 (sb.trans (by simp [Vertex.input])) rfl rfl
  have mC := whisk_mem (o := o) (eRung (L ++ [a + 1]) b (c + 1) 1) (splitWord (L ++ [a]) 1 b)
    (vertexPastRung_mem (k := k) (L := L) (M := [b]) (c := c + 1) (d := d) (R := R)
      hm hc).1.2 (sb.trans (by simp [Vertex.input])) rfl rfl
  have mA := whisk_mem [] (eRung (L ++ [a, 1, b]) (c + 1) d 1 ++ splitWord (L ++ [a]) 1 b) gA sbl
    rfl rfl
  have mS' := whisk_mem (mergeWord L a 1) (eRung (L ++ [a]) (b + 1) c 1)
    (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c) (d := d) (R := R) hs' hc1).1.2
    (sj.trans (by simp [Vertex.input, Nat.add_comm 1 (b + 1)])) rfl rfl
  have mH := whisk_mem (mergeWord L a 1) (eRung (L ++ [a, b + 1]) (c + 1) d 1)
    (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c + 1) (R := d :: R) hb).2
    (sl.trans (by simp)) rfl rfl
  have mU := whisk_mem [] (eRung L a b 1)
    (crossUpFoam_mem (k := k) (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (c := d) (R := R)
      hb1 hc) srb rfl rfl
  have mJ := whisk_mem (o := o) (mergeWord L a 1 ++ splitWord (L ++ [a]) 1 (b + 1)) []
    (crossUpFoam_mem (k := k) (n := n) (L := L ++ [a]) (a := b + 1) (b := c) (c := d) (R := R)
      hb hc) (by simp [ho]) rfl rfl
  have eT := T.whisk (o := o) (mergeWord L a 1) [] (by simp [ho]) rfl rfl
  have eM := M.whisk [] (splitWord (L ++ [a]) 1 b) (sb.trans (by simp)) rfl rfl
  have mH' := whisk_mem (o := o) (mergeWord L a 1 ++ eRung (L ++ [a, 1, b + 1]) c d 1) [] gH
    rfl rfl rfl
  simp only [crossFarInvFoam_eq_vertexPastRungBack, crossDownFoam_eq_half (L := L), eRung, upWeb,
    downWeb, Vertex.word, Vertex.input, Vertex.output, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 1 + 1 by omega, show b + 1 + 1 = b + 2 by omega]
    at exA exB mB mC mA mS' mH mH' mU mJ eT eM ⊢
  have e₁ := (FoamEq.mul_left (mul_mem_cells mU mB) exB.symm).mul_right mS'
  have e₂ := eM.mul_right (mul_mem_cells mH' mS')
  have e₃ := FoamEq.mul_left (mul_mem_cells mC mA) eT
  have e₄ := FoamEq.mul_left mC (exA.mul_right (mul_mem_cells mH mJ))
  simp only [mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end FoamCat
