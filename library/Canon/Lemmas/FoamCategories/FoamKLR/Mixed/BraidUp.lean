/-
The braid relation for three consecutive colours, the first one crossing first.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.MergePastCrossings

/-!
# The braid relation for three consecutive colours

* `FoamCat.braid_ijl`: from `E_i E_{i+1} E_{i+2}` to `E_{i+2} E_{i+1} E_i`.
* `FoamCat.braid_ilj`: from `E_i E_{i+2} E_{i+1}` to `E_{i+1} E_{i+2} E_i`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {a b c d : ℕ} {R : List ℕ}

/-- The braid relation from `E_i E_{i+1} E_{i+2}` to `E_{i+2} E_{i+1} E_i`. -/
theorem braid_ijl (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)))
      (eRung L a (b + 1) 1 ++
        (eRung (L ++ [a]) (b + 1) (c + 1) 1 ++ eRung (L ++ [a, b + 1]) (c + 1) d 1))
      (eRung (L ++ [a + 1, b + 1]) c d 1 ++ (eRung (L ++ [a + 1]) b c 1 ++ eRung L a b 1))
      (whisk k [] (eRung (L ++ [a, b + 1]) (c + 1) d 1) (crossUpFoam k L a b (c + 1) (d :: R)) *
        whisk k (eRung (L ++ [a + 1]) b (c + 1) 1) [] (crossFarFoam k L a b (c + 1) d R []) *
        whisk k [] (eRung L a b 1) (crossUpFoam k (L ++ [a + 1]) b c d R))
      (whisk k (eRung L a (b + 1) 1) [] (crossUpFoam k (L ++ [a]) (b + 1) c d R) *
        whisk k [] (eRung (L ++ [a]) (b + 1) c 1) (crossFarFoam k L a (b + 1) c d R []) *
        whisk k (eRung (L ++ [a + 1, b + 1]) c d 1) [] (crossUpFoam k L a b c ((d + 1) :: R))) := by
  have hm : (Vertex.merge a 1).WeakFits n := ha
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have T := halfUp_past_crossUpFoam (k := k) (L := L ++ [a]) (d := d) (R := R) hb hc
  have M := (vertex_past_crossUpFoam (k := k) (L := L) (d := d) (R := R) hm hb hc).1
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have sb : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [a]) 1 b ([c + 1, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sl : wordAct (webAct n) (eRung (L ++ [a, b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [a, b + 1, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a, b + 1]) (c + 1) d R hc
  have sj : wordAct (webAct n) (eRung (L ++ [a]) (b + 1) c 1) o =
      some (eraseZeros (L ++ [a, b + 1 + 1, c, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a]) (b + 1) c ((d + 1) :: R) hb
  have gS := (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c + 1) (d := d) (R := R)
    hs hc).1.1
  have gS' := (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c) (d := d) (R := R)
    hs' (show c + 1 ≤ n by omega)).1.1
  have gA := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c + 1) (R := d :: R)
    hm (show b + 1 ≤ n by omega)).1.1
  have gA' := (vertexPastRung_mem (k := k) (L := L) (M := [b + 1]) (c := c) (d := d) (R := R)
    hm (show c + 1 ≤ n by omega)).1.1
  have hS : some (eraseZeros (L ++ [a] ++ (Vertex.split 1 b).input ++ [] ++ [c + 1, d + 1] ++ R)) =
      o := by simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hS] at gS
  have hH := (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c) (R := (d + 1) :: R) hb).1
  have hH' : some (eraseZeros (L ++ [a] ++ [b + 1, c + 1] ++ (d + 1) :: R)) = o := by simp [ho]
  rw [hH'] at hH
  have hH₁ := (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c + 1) (R := d :: R) hb).1
  have sbl : wordAct (webAct n)
      (splitWord (L ++ [a]) 1 b ++ eRung (L ++ [a, b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R)) := by
    rw [wordAct_append, sl, wordAct_splitWord' (L ++ [a]) 1 b ([c + 1 + 1, d] ++ R)
      (by simp [Nat.add_comm 1 b])]
    simp [Vertex.input]
  have sjb : wordAct (webAct n)
      (eRung (L ++ [a, 1]) b c 1 ++ splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b + 1, c, d + 1] ++ R)) := by
    rw [wordAct_append, sb]
    simpa [List.append_assoc] using
      eRung_act (n := n) (L ++ [a, 1]) b c ((d + 1) :: R) (show b + 1 ≤ n by omega)
  have ss : wordAct (webAct n) (splitWord (L ++ [a]) 1 (b + 1) ++ eRung (L ++ [a]) (b + 1) c 1) o =
      some (eraseZeros (L ++ [a, 1, b + 1, c, d + 1] ++ R)) := by
    rw [wordAct_append, sj, wordAct_splitWord' (L ++ [a]) 1 (b + 1) ([c, d + 1] ++ R)
      (by simp [Nat.add_comm 1 (b + 1)])]
    simp
  have exA := FoamEq.exchange gS (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R))) (by
    simpa [Vertex.word, Vertex.input, Nat.add_comm 1 b, List.append_assoc] using sbl) gA
  have exB := FoamEq.exchange hH (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R))) (by
    simpa [Vertex.input, List.append_assoc] using ss) gA'
  have mH := whisk_mem (mergeWord L a 1) (eRung (L ++ [a, b + 1]) (c + 1) d 1) hH₁
    (sl.trans (by simp)) rfl rfl
  have gA2 := (vertexPastRung_mem (k := k) (L := L) (M := [b]) (c := c + 1) (d := d) (R := R)
    hm hc).1.1
  have gU := crossUpFoam_mem (k := k) (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (c := d)
    (R := R) (by omega) hc
  have mA2 := whisk_mem (eRung (L ++ [a + 1]) b (c + 1) 1) (splitWord (L ++ [a]) 1 b) gA2
    (sb.trans (by simp [Vertex.input])) rfl rfl
  have srb : wordAct (webAct n) (eRung L a b 1) o =
      some (eraseZeros (L ++ [a + 1, b, c + 1, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) L a b ([c + 1, d + 1] ++ R) ha
  have mU := whisk_mem [] (eRung L a b 1) gU (srb.trans (by simp)) rfl rfl
  have mS := whisk_mem (o := o) (mergeWord L a 1 ++ eRung (L ++ [a, 1]) b (c + 1) 1) [] gS
    rfl rfl rfl
  have gJ := crossUpFoam_mem (k := k) (n := n) (L := L ++ [a]) (a := b + 1) (b := c) (c := d)
    (R := R) hb hc
  have hJ : some (eraseZeros (L ++ [a] ++ [b + 1, c + 1, d + 1] ++ R)) = o := by simp [ho]
  rw [hJ] at gJ
  have mJ := whisk_mem (o := o) (mergeWord L a 1 ++ splitWord (L ++ [a]) 1 (b + 1)) [] gJ
    rfl rfl rfl
  have mS' := whisk_mem (mergeWord L a 1) (eRung (L ++ [a]) (b + 1) c 1) gS'
    (sj.trans (by simp [Vertex.input, Nat.add_comm 1 (b + 1)])) rfl rfl
  have gA3 := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c)
    (R := (d + 1) :: R) hm (show b + 1 ≤ n by omega)).1.1
  have mA3 := whisk_mem (eRung (L ++ [a + 1, b + 1]) c d 1) (splitWord (L ++ [a]) 1 b) gA3
    (sb.trans (by simp [Vertex.input])) rfl rfl
  have mA2' := whisk_mem [] (eRung (L ++ [a, 1]) b c 1 ++ splitWord (L ++ [a]) 1 b) gA'
    (sjb.trans (by simp [Vertex.input])) rfl rfl
  have eT := T.whisk (o := o) (mergeWord L a 1) [] (by simp [ho]) rfl rfl
  have eM := M.whisk [] (splitWord (L ++ [a]) 1 b) (sb.trans (by simp [Vertex.input])) rfl rfl
  simp only [crossFarFoam_eq_vertexPastRung, crossUpFoam_eq_half (L := L), eRung, upWeb, downWeb,
    Vertex.word, Vertex.input, Vertex.output, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 1 + 1 by omega]
    at exA exB mH mA2 mU mS mJ mS' mA3 mA2' eT eM ⊢
  have e₁ := FoamEq.mul_left mH (exA.mul_right (mul_mem_cells mA2 mU))
  have e₂ := FoamEq.mul_left (mul_mem_cells mH mS) eM.symm
  have e₃ := eT.symm.mul_right (mul_mem_cells mA2' mA3)
  have e₄ := (FoamEq.mul_left (mul_mem_cells mJ mS') exB.symm).mul_right mA3
  simp only [mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₃.trans e₄))

/-- The braid relation from `E_i E_{i+2} E_{i+1}` to `E_{i+1} E_{i+2} E_i`. -/
theorem braid_ilj (ha : a + 1 ≤ n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)))
      (eRung L a (b + 1) 1 ++
        (eRung (L ++ [a, b + 2]) c d 1 ++ eRung (L ++ [a]) (b + 1) c 1))
      (eRung (L ++ [a + 1]) b (c + 1) 1 ++ (eRung (L ++ [a + 1, b]) (c + 1) d 1 ++ eRung L a b 1))
      (whisk k (eRung L a (b + 1) 1) [] (crossDownFoam k (L ++ [a]) (b + 1) c d R) *
        whisk k [] (eRung (L ++ [a, b + 1]) (c + 1) d 1) (crossUpFoam k L a b (c + 1) (d :: R)) *
        whisk k (eRung (L ++ [a + 1]) b (c + 1) 1) [] (crossFarFoam k L a b (c + 1) d R []))
      (whisk k [] (eRung (L ++ [a]) (b + 1) c 1) (crossFarFoam k L a (b + 1) c d R []) *
        whisk k (eRung (L ++ [a + 1, b + 1]) c d 1) [] (crossUpFoam k L a b c ((d + 1) :: R)) *
        whisk k [] (eRung L a b 1) (crossDownFoam k (L ++ [a + 1]) b c d R)) := by
  have hm : (Vertex.merge a 1).WeakFits n := ha
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have T := halfUp_past_crossDownFoam (k := k) (L := L ++ [a]) (d := d) (R := R) hb hc
  have M := (vertex_past_crossUpFoam (k := k) (L := L) (d := d) (R := R) hm hb hc).2
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [a, b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have sb : wordAct (webAct n) (splitWord (L ++ [a]) 1 b) o =
      some (eraseZeros (L ++ [a, 1, b, c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [a]) 1 b ([c + 1, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sl : wordAct (webAct n) (eRung (L ++ [a, b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [a, b + 1, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a, b + 1]) (c + 1) d R hc
  have sj : wordAct (webAct n) (eRung (L ++ [a]) (b + 1) c 1) o =
      some (eraseZeros (L ++ [a, b + 1 + 1, c, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [a]) (b + 1) c ((d + 1) :: R) hb
  have gS := (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c + 1) (d := d) (R := R)
    hs hc).1.1
  have gS' := (vertexPastRung_mem (k := k) (L := L ++ [a]) (M := []) (c := c) (d := d) (R := R)
    hs' (show c + 1 ≤ n by omega)).1.1
  have gA := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c + 1) (R := d :: R)
    hm (show b + 1 ≤ n by omega)).1.1
  have gA' := (vertexPastRung_mem (k := k) (L := L) (M := [b + 1]) (c := c) (d := d) (R := R)
    hm (show c + 1 ≤ n by omega)).1.1
  have hS : some (eraseZeros (L ++ [a] ++ (Vertex.split 1 b).input ++ [] ++ [c + 1, d + 1] ++ R)) =
      o := by simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hS] at gS
  have hH := (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c) (R := (d + 1) :: R) hb).1
  have hH' : some (eraseZeros (L ++ [a] ++ [b + 1, c + 1] ++ (d + 1) :: R)) = o := by simp [ho]
  rw [hH'] at hH
  have hH₁ := (halves_mem (k := k) (L := L ++ [a]) (b := b) (c := c + 1) (R := d :: R) hb).1
  have sbl : wordAct (webAct n)
      (splitWord (L ++ [a]) 1 b ++ eRung (L ++ [a, b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R)) := by
    rw [wordAct_append, sl, wordAct_splitWord' (L ++ [a]) 1 b ([c + 1 + 1, d] ++ R)
      (by simp [Nat.add_comm 1 b])]
    simp [Vertex.input]
  have ss : wordAct (webAct n) (splitWord (L ++ [a]) 1 (b + 1) ++ eRung (L ++ [a]) (b + 1) c 1) o =
      some (eraseZeros (L ++ [a, 1, b + 1, c, d + 1] ++ R)) := by
    rw [wordAct_append, sj, wordAct_splitWord' (L ++ [a]) 1 (b + 1) ([c, d + 1] ++ R)
      (by simp [Nat.add_comm 1 (b + 1)])]
    simp
  have exA := FoamEq.exchange gS (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [] ++ [b, c + 1 + 1] ++ d :: R))) (by
    simpa [Vertex.word, Vertex.input, Nat.add_comm 1 b, List.append_assoc] using sbl) gA
  have exB := FoamEq.exchange hH (o' := some (eraseZeros
      (L ++ (Vertex.merge a 1).input ++ [b + 1] ++ [c, d + 1] ++ R))) (by
    simpa [Vertex.input, List.append_assoc] using ss) gA'
  have mH := whisk_mem (mergeWord L a 1) (eRung (L ++ [a, b + 1]) (c + 1) d 1) hH₁
    (sl.trans (by simp)) rfl rfl
  have gA2 := (vertexPastRung_mem (k := k) (L := L) (M := [b]) (c := c + 1) (d := d) (R := R)
    hm hc).1.1
  have gU := crossDownFoam_mem (k := k) (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (c := d)
    (R := R) (by omega) hc
  have mA2 := whisk_mem (eRung (L ++ [a + 1]) b (c + 1) 1) (splitWord (L ++ [a]) 1 b) gA2
    (sb.trans (by simp [Vertex.input])) rfl rfl
  have srb : wordAct (webAct n) (eRung L a b 1) o =
      some (eraseZeros (L ++ [a + 1, b, c + 1, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) L a b ([c + 1, d + 1] ++ R) ha
  have mU := whisk_mem [] (eRung L a b 1) gU (srb.trans (by simp)) rfl rfl
  have gJ := crossDownFoam_mem (k := k) (n := n) (L := L ++ [a]) (a := b + 1) (b := c) (c := d)
    (R := R) hb hc
  have hJ : some (eraseZeros (L ++ [a] ++ [b + 1, c + 1, d + 1] ++ R)) = o := by simp [ho]
  rw [hJ] at gJ
  have mJ := whisk_mem (o := o) (mergeWord L a 1 ++ splitWord (L ++ [a]) 1 (b + 1)) [] gJ
    rfl rfl rfl
  have mS' := whisk_mem (mergeWord L a 1) (eRung (L ++ [a]) (b + 1) c 1) gS'
    (sj.trans (by simp [Vertex.input, Nat.add_comm 1 (b + 1)])) rfl rfl
  have gA3 := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c)
    (R := (d + 1) :: R) hm (show b + 1 ≤ n by omega)).1.1
  have mA3 := whisk_mem (eRung (L ++ [a + 1, b + 1]) c d 1) (splitWord (L ++ [a]) 1 b) gA3
    (sb.trans (by simp [Vertex.input])) rfl rfl
  have mL := whisk_mem (o := o) (mergeWord L a 1 ++ eRung (L ++ [a, 1, b + 1]) c d 1) [] hH
    rfl rfl rfl
  have eT := T.whisk (o := o) (mergeWord L a 1) [] (by simp [ho]) rfl rfl
  have eM := M.whisk [] (splitWord (L ++ [a]) 1 b) (sb.trans (by simp [Vertex.input])) rfl rfl
  have gA1 := whisk_mem [] (eRung (L ++ [a, 1, b]) (c + 1) d 1 ++ splitWord (L ++ [a]) 1 b) gA
    (show wordAct (webAct n) _ o = _ by
      rw [wordAct_append, sb]
      simpa [Vertex.input, List.append_assoc] using
        eRung_act (n := n) (L ++ [a, 1, b]) (c + 1) d R hc) rfl rfl
  simp only [crossFarFoam_eq_vertexPastRung, crossUpFoam_eq_half (L := L), eRung, upWeb, downWeb,
    Vertex.word, Vertex.input, Vertex.output, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 1 + 1 by omega, show b + 1 + 1 = b + 2 by omega]
    at exA exB mH mA2 mU mJ mS' mA3 mL gA1 eT eM ⊢
  have e₁ := FoamEq.mul_left (mul_mem_cells mJ mH) (exA.mul_right mA2)
  have e₂ := eT.mul_right (mul_mem_cells gA1 mA2)
  have e₃ := FoamEq.mul_left (mul_mem_cells mS' mL) eM
  have e₄ := (FoamEq.mul_left mS' exB.symm).mul_right (mul_mem_cells mA3 mU)
  simp only [mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end FoamCat
