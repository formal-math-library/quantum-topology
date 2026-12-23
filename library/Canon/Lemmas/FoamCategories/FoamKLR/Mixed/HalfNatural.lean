/-
The half crossing of a split passes the crossings of the two rungs below it.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.HalfCrossings

/-!
# The half crossing of a split passes the crossings of two neighbouring colours

On the uprights `b + 1`, `c + 1`, `d + 1` the split of the rung `i` moves below the rungs `i + 1`
and `i + 2`; doing so before or after these two cross gives the same foam.

* `FoamCat.halfUp_past_crossUpFoam`, `FoamCat.halfUp_past_crossDownFoam`: both crossings pass.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {b c d : ℕ} {R : List ℕ}

/-- The square on the first two uprights and the slides past the rung `i + 2` after it. -/
theorem square_slide_core (hb : b + 2 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)))
      (squareI L 1 1 b ++ (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c))
      (eRung (L ++ [1, b + 1]) c d 1 ++ (eRung (L ++ [1]) b c 1 ++ splitWord L 1 b))
      (whisk k [] (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c)
          (squareToN k L 1 1 b ((c + 1) :: d :: R)) *
        whisk k (mergeWord (L ++ [1]) b 1) []
          (whisk k [] (splitWord (L ++ [b + 1]) 1 c) (vertexPastRung k L (.split 1 b) [1] c d R) *
            placed k (eRung (L ++ [1, b, 1]) c d 1) L (.interchange (.split 1 b) [] (.split 1 c))
              ((d + 1) :: R) []) *
        whisk k [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b)
          (vertexPastRung k (L ++ [1]) (.merge b 1) [] c d R))
      (whisk k (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c)
          (vertexPastRung k L (.merge (b + 1) 1) [] c d R) *
        whisk k [] (eRung L (b + 1) c 1) (vertexPastRung k L (.split 1 (b + 1)) [] c d R) *
        whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (halfUp k L b c ((d + 1) :: R))) := by
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have sc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R) (by simp [Nat.add_comm 1 c])]
    simp
  have sl : wordAct (webAct n) (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    rw [wordAct_append, sc]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [b + 1, 1]) c d R hc
  have key := ((squares_past_rung (k := k) (L := L) (d := d) (R := R) hb hc).1).whisk []
    (splitWord (L ++ [b + 1]) 1 c) sc rfl rfl
  have gX := (pieceCell_interchange_mem (k := k) L (.split 1 b) [] (.split 1 c) ((d + 1) :: R) hs
    (show (Vertex.split 1 c).WeakFits n from trivial)).1
  have hX : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 c).input ++
      (d + 1) :: R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]
  rw [hX] at gX
  have hact : wordAct (webAct n) (splitWord L 1 b ++ splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [1] ++ [b, 1] ++ [c, d + 1] ++ R)) := by
    rw [wordAct_append, sc, wordAct_splitWord' L 1 b ([1, c, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b])]
    simp
  have gV := (vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c) (d := d) (R := R) hm
    hc).1.1
  simp only [Vertex.word, Vertex.input, Vertex.output, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append, Nat.add_comm 1 b] at gX gV hact
  have ex := FoamEq.exchange gX hact gV
  have hQ := squareToN_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  rw [Nat.add_comm 1 b] at hQ
  have mQ := whisk_mem [] (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c) hQ sl
    rfl rfl
  have mV := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c)
    (vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d) (R := R) hs hc).1.1
    (sc.trans (by simp [Vertex.input, Nat.add_comm 1 b])) rfl rfl
  have mX := whisk_mem (eRung (L ++ [1, b + 1]) c d 1 ++ mergeWord (L ++ [1]) b 1) [] gX rfl rfl rfl
  simp only [halfUp, placed, squareI, squareN, eRung, Vertex.word, Vertex.input, Vertex.output,
    map_mul, whisk_whisk, List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
    Nat.add_comm 1 b] at key ex mQ mV mX ⊢
  have e₁ := FoamEq.mul_left (mul_mem_cells mQ mV) ex.symm
  have e₂ := key.mul_right mX
  simp only [mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- The half crossing passes the crossing from `E_{i+1} E_{i+2}` to `E_{i+2} E_{i+1}`. -/
theorem halfUp_past_crossUpFoam (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)))
      (splitWord L 1 (b + 1) ++ (eRung L (b + 1) (c + 1) 1 ++ eRung (L ++ [b + 1]) (c + 1) d 1))
      (eRung (L ++ [1, b + 1]) c d 1 ++ (eRung (L ++ [1]) b c 1 ++ splitWord L 1 b))
      (whisk k (splitWord L 1 (b + 1)) [] (crossUpFoam k L (b + 1) c d R) *
        whisk k [] (eRung L (b + 1) c 1) (vertexPastRung k L (.split 1 (b + 1)) [] c d R) *
        whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (halfUp k L b c ((d + 1) :: R)))
      (whisk k [] (eRung (L ++ [b + 1]) (c + 1) d 1) (halfUp k L b (c + 1) (d :: R)) *
        whisk k (eRung (L ++ [1]) b (c + 1) 1) [] (vertexPastRung k L (.split 1 b) [] (c + 1) d R) *
        whisk k [] (splitWord L 1 b) (crossUpFoam k (L ++ [1]) b c d R)) := by
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have core := square_slide_core (k := k) (L := L) (d := d) (R := R) hb (show c + 1 ≤ n by omega)
  rw [← ho] at core
  have v := (vertex_past_halves (k := k) (L := L) (b := c) (c := d) (R := R) hs hc).1
  have hv : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [c + 1, d + 1] ++ R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hv] at v
  have hH := (halves_mem (k := k) (L := L ++ [b + 1]) (b := c) (c := d) (R := R) hc).1
  have hH' : some (eraseZeros (L ++ [b + 1] ++ [c + 1, d + 1] ++ R)) = o := by simp [ho]
  rw [hH'] at hH
  have sz : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 (c + 1) ++
      eRung (L ++ [b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    have h := eRung_act (n := n) (L ++ [b + 1]) (c + 1) d R hc
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h ho
    rw [ho, wordAct_append, h, wordAct_splitWord' (L ++ [b + 1]) 1 (c + 1) (d :: R)
      (by simp [Nat.add_comm 1 (c + 1)])]
    simp
  have hQ := squareToN_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  rw [Nat.add_comm 1 b] at hQ
  have mQ := whisk_mem [] (splitWord (L ++ [b + 1]) 1 (c + 1) ++ eRung (L ++ [b + 1]) (c + 1) d 1)
    hQ sz rfl rfl
  have ex := FoamEq.exchange hH (sz.trans rfl) hQ
  have sd : wordAct (webAct n) (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) o =
      some (eraseZeros (L ++ [1] ++ [b, 1] ++ [c, d + 1] ++ R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' L 1 b ([c + 1, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b]), wordAct_splitWord' (L ++ [1, b]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    simp
  have mV := whisk_mem [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b)
    (vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c) (d := d) (R := R) hm
      (show c + 1 ≤ n by omega)).1.1
    (sd.trans (by simp [Vertex.input])) rfl rfl
  have hmH := whisk_mem (o := o) (squareI L 1 1 b) [] hH rfl rfl rfl
  have sc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R) (by simp [Nat.add_comm 1 c])]
    simp
  have mP₁ := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c)
    (vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d) (R := R) hs
      (show c + 1 ≤ n by omega)).1.1
    (sc.trans (by simp [Vertex.input, Nat.add_comm 1 b])) rfl rfl
  have gX := (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 b) [] (.split 1 c)
    ((d + 1) :: R) hs (show (Vertex.split 1 c).WeakFits n from trivial)).1
  have hX : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 c).input ++
      (d + 1) :: R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]
  rw [hX] at gX
  have mP₂ := whisk_mem (o := o)
    (mergeWord (L ++ [1]) b 1 ++ eRung (L ++ [1, b, 1]) c d 1) [] gX rfl rfl rfl
  have ev := v.whisk (o := o) (mergeWord (L ++ [1]) b 1) [] rfl rfl rfl
  simp only [crossUpFoam_eq_half, halfUp, vertexPastRung, placed, squareI, squareN, eRung,
    Vertex.word, Vertex.input, Vertex.output, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b]
    at core ev ex mQ mV hmH mP₁ mP₂ ⊢
  have e₁ := (FoamEq.mul_left mQ ev.symm).mul_right mV
  have e₃ := FoamEq.mul_left hmH core
  have e₂ := ex.mul_right (mul_mem_cells (mul_mem_cells mP₁ mP₂) mV)
  simp only [mul_assoc] at e₁ e₂ e₃ ⊢
  exact ((e₁.trans e₂).trans e₃).symm

/-- The half crossing passes the crossing from `E_{i+2} E_{i+1}` to `E_{i+1} E_{i+2}`. -/
theorem halfUp_past_crossDownFoam (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)))
      (splitWord L 1 (b + 1) ++ (eRung (L ++ [b + 2]) c d 1 ++ eRung L (b + 1) c 1))
      (eRung (L ++ [1]) b (c + 1) 1 ++ (eRung (L ++ [1, b]) (c + 1) d 1 ++ splitWord L 1 b))
      (whisk k (splitWord L 1 (b + 1)) [] (crossDownFoam k L (b + 1) c d R) *
        (whisk k [] (eRung (L ++ [b + 1]) (c + 1) d 1) (halfUp k L b (c + 1) (d :: R)) *
          whisk k (eRung (L ++ [1]) b (c + 1) 1) []
            (vertexPastRung k L (.split 1 b) [] (c + 1) d R)))
      (whisk k [] (eRung L (b + 1) c 1) (vertexPastRung k L (.split 1 (b + 1)) [] c d R) *
        whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (halfUp k L b c ((d + 1) :: R)) *
        whisk k [] (splitWord L 1 b) (crossDownFoam k (L ++ [1]) b c d R)) := by
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  have hm' : (Vertex.merge (b + 1) 1).WeakFits n := hb
  have hc1 : c + 1 ≤ n := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have core := square_slide_core (k := k) (L := L) (d := d) (R := R) hb hc1
  rw [← ho] at core
  have v := (vertex_past_halves (k := k) (L := L) (b := c) (c := d) (R := R) hs hc).2
  have hv : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [c + 1, d + 1] ++ R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hv] at v
  have hH := (halves_mem (k := k) (L := L ++ [b + 1]) (b := c) (c := d) (R := R) hc).2
  have hH' : some (eraseZeros (L ++ [b + 1] ++ [c + 1, d + 1] ++ R)) = o := by simp [ho]
  rw [hH'] at hH
  have hL := (halves_mem (k := k) (L := L ++ [1, b]) (b := c) (c := d) (R := R) hc).2
  have sb : wordAct (webAct n) (splitWord L 1 b) o =
      some (eraseZeros (L ++ [1, b, c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' L 1 b ([c + 1, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sz : wordAct (webAct n) (eRung (L ++ [b + 1] ++ [1]) c d 1 ++
      splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    have h := eRung_act (n := n) (L ++ [b + 1, 1]) c d R hc1
    simpa [List.append_assoc] using h
  have hQ := squareToN_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  rw [Nat.add_comm 1 b] at hQ
  have mQ := whisk_mem [] (eRung (L ++ [b + 1] ++ [1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c)
    hQ sz rfl rfl
  have ex := FoamEq.exchange hH (sz.trans rfl) hQ
  have sd : wordAct (webAct n) (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) o =
      some (eraseZeros (L ++ [1] ++ [b, 1] ++ [c, d + 1] ++ R)) := by
    rw [wordAct_append, sb, wordAct_splitWord' (L ++ [1, b]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    simp
  have sc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R) (by simp [Nat.add_comm 1 c])]
    simp
  obtain ⟨⟨gV, gV'⟩, iV, -⟩ := vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c)
    (d := d) (R := R) hm hc1
  obtain ⟨⟨-, gM'⟩, -, iM⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := c)
    (d := d) (R := R) hm' hc1
  have mV' := whisk_mem [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) gV'
    (sd.trans (by simp [Vertex.input])) rfl rfl
  have jV := iV.whisk [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b)
    (sd.trans (by simp [Vertex.input])) rfl rfl
  have mM' := whisk_mem (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c) gM'
    (sc.trans (by simp [Vertex.input])) rfl rfl
  have jM := iM.whisk (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c)
    (sc.trans (by simp [Vertex.input])) rfl rfl
  have mL := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord L 1 b) hL
    (sb.trans (by simp)) rfl rfl
  have mP₁ := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c)
    (vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d) (R := R) hs hc1).1.1
    (sc.trans (by simp [Vertex.input, Nat.add_comm 1 b])) rfl rfl
  have gX := (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 b) [] (.split 1 c)
    ((d + 1) :: R) hs (show (Vertex.split 1 c).WeakFits n from trivial)).1
  have hX : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 c).input ++
      (d + 1) :: R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]
  rw [hX] at gX
  have mP₂ := whisk_mem (o := o)
    (mergeWord (L ++ [1]) b 1 ++ eRung (L ++ [1, b, 1]) c d 1) [] gX rfl rfl rfl
  have mS := whisk_mem [] (eRung L (b + 1) c 1)
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hs' hc1).1.1
    (show wordAct (webAct n) (eRung L (b + 1) c 1) o = _ by
      rw [ho]
      simpa [Vertex.input, Nat.add_comm 1 (b + 1), List.append_assoc] using
        eRung_act (n := n) L (b + 1) c ((d + 1) :: R) hb) rfl rfl
  have hU := (halves_mem (k := k) (L := L) (b := b) (c := c) (R := (d + 1) :: R) hb).1
  have hU' : some (eraseZeros (L ++ [b + 1, c + 1] ++ (d + 1) :: R)) = o := by simp [ho]
  rw [hU'] at hU
  have mU := whisk_mem (o := o) (eRung (L ++ [1, b + 1]) c d 1) [] hU rfl rfl rfl
  have g₁ := (pieceCell_interchange_mem (k := k) L (.split 1 b) [] (.split 1 (c + 1)) (d :: R) hs
    (show (Vertex.split 1 (c + 1)).WeakFits n from trivial)).1
  have mP₃ := whisk_mem (o := o) (mergeWord (L ++ [1]) b 1) (eRung (L ++ [b + 1]) (c + 1) d 1) g₁
    (by
      rw [ho]
      simpa [Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 (c + 1), List.append_assoc] using
        eRung_act (n := n) (L ++ [b + 1]) (c + 1) d R hc) rfl rfl
  have mP₄ := whisk_mem (o := o)
    (mergeWord (L ++ [1]) b 1 ++ splitWord (L ++ [1, b]) 1 (c + 1)) []
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := c + 1) (d := d) (R := R) hs hc).1.1
    (by simp [ho, Vertex.input, Nat.add_comm 1 b]) rfl rfl
  have ev := v.whisk (o := o) (mergeWord (L ++ [1]) b 1) [] rfl rfl rfl
  simp only [crossDownFoam_eq_half, halfUp, halfDown, vertexPastRung, vertexPastRungBack, placed,
    squareI, squareN, eRung, Vertex.word, Vertex.input, Vertex.output, map_mul, map_one,
    whisk_whisk, List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
    Nat.add_comm 1 b, show 1 + (b + 1) = b + 2 by omega, show b + 1 + 1 = b + 2 by omega]
    at core ev ex mQ mV' jV mM' jM mL mP₁ mP₂ mS mU mP₃ mP₄ ⊢
  have e₁ := FoamEq.mul_left mM' (ex.symm.mul_right (mul_mem_cells mP₃ mP₄))
  have e₂ := FoamEq.mul_left (mul_mem_cells mM' mQ) ev
  have e₃ := (FoamEq.mul_left (mul_mem_cells (mul_mem_cells mM' mQ) (mul_mem_cells mP₁ mP₂))
    jV).symm.mul_right mL
  have e₄ := (FoamEq.mul_left mM' core).mul_right (mul_mem_cells mV' mL)
  have e₅ := (jM.mul_right (mul_mem_cells mS mU)).mul_right (mul_mem_cells mV' mL)
  simp only [mul_assoc, mul_one, one_mul] at e₁ e₂ e₃ e₄ e₅ ⊢
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

end FoamCat
