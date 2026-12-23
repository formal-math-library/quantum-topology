/-
The half crossing back of a split passes the crossings of the two rungs below it.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.HalvesBack

/-!
# The half crossing back passes the crossings of two neighbouring colours

* `FoamCat.halfDown_past_crossDownFoam`, `FoamCat.halfDown_past_crossUpFoam`: the split of the
  rung `i` moves back above the rungs `i + 1` and `i + 2` before or after these two cross.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {b c d : ℕ} {R : List ℕ}

/-- The half crossing back passes the crossing from `E_{i+2} E_{i+1}`. -/
theorem halfDown_past_crossDownFoam (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)))
      (eRung (L ++ [1, b + 1]) c d 1 ++ (eRung (L ++ [1]) b c 1 ++ splitWord L 1 b))
      (splitWord L 1 (b + 1) ++ (eRung L (b + 1) (c + 1) 1 ++ eRung (L ++ [b + 1]) (c + 1) d 1))
      (whisk k [] (splitWord L 1 b) (crossDownFoam k (L ++ [1]) b c d R) *
        whisk k (eRung (L ++ [1]) b (c + 1) 1) []
          (vertexPastRungBack k L (.split 1 b) [] (c + 1) d R) *
        whisk k [] (eRung (L ++ [b + 1]) (c + 1) d 1) (halfDown k L b (c + 1) (d :: R)))
      (whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (halfDown k L b c ((d + 1) :: R)) *
        whisk k [] (eRung L (b + 1) c 1) (vertexPastRungBack k L (.split 1 (b + 1)) [] c d R) *
        whisk k (splitWord L 1 (b + 1)) [] (crossDownFoam k L (b + 1) c d R)) := by
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  have hc1 : c + 1 ≤ n := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have core := square_slideBack_core (k := k) (L := L) (d := d) (R := R) hb hc1
  rw [← ho] at core
  have v := (vertex_past_halves_back (k := k) (L := L) (b := c) (c := d) (R := R) hs hc).2
  have hv : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [c + 1, d + 1] ++ R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hv] at v
  have hH := (halves_mem (k := k) (L := L ++ [b + 1]) (b := c) (c := d) (R := R) hc).2
  have hH' : some (eraseZeros (L ++ [b + 1] ++ [c + 1, d + 1] ++ R)) = o := by simp [ho]
  rw [hH'] at hH
  have sz : wordAct (webAct n) (eRung (L ++ [b + 1] ++ [1]) c d 1 ++
      splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    have h := eRung_act (n := n) (L ++ [b + 1, 1]) c d R hc1
    simpa [List.append_assoc] using h
  have hQ := squareToI_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  rw [Nat.add_comm 1 b] at hQ
  have ex := FoamEq.exchange hH (sz.trans rfl) hQ
  have sl : wordAct (webAct n) (eRung (L ++ [b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [b + 1, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [b + 1]) (c + 1) d R hc
  have sq : wordAct (webAct n)
      (splitWord (L ++ [b + 1]) 1 (c + 1) ++ eRung (L ++ [b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    rw [wordAct_append, sl, wordAct_splitWord' (L ++ [b + 1]) 1 (c + 1) (d :: R)
      (by simp [Nat.add_comm 1 (c + 1)])]
    simp
  have sd : wordAct (webAct n) (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) o =
      some (eraseZeros (L ++ [1] ++ (Vertex.merge b 1).input ++ [] ++ [c, d + 1] ++ R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' L 1 b ([c + 1, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b]), wordAct_splitWord' (L ++ [1, b]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    simp [Vertex.input]
  obtain ⟨⟨-, gV'⟩, -, -⟩ := vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c)
    (d := d) (R := R) hm hc1
  have mV := whisk_mem [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) gV' sd rfl rfl
  have gX := (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 b) [] (.split 1 c)
    ((d + 1) :: R) hs (show (Vertex.split 1 c).WeakFits n from trivial)).2
  have hX : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 c).input ++
      (d + 1) :: R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]
  rw [hX] at gX
  have sc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [1] ++ [c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R) (by simp [Nat.add_comm 1 c])]
    simp [Vertex.input, Nat.add_comm 1 b]
  have mX := whisk_mem (o := o) (mergeWord (L ++ [1]) b 1 ++ eRung (L ++ [1, b, 1]) c d 1) [] gX
    rfl rfl rfl
  have mP := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c)
    (vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d) (R := R) hs hc1).1.2 sc
    rfl rfl
  have mQ := whisk_mem [] (splitWord (L ++ [b + 1]) 1 (c + 1) ++ eRung (L ++ [b + 1]) (c + 1) d 1)
    hQ sq rfl rfl
  have mH := whisk_mem (o := o) (squareI L 1 1 b) [] hH rfl rfl rfl
  have ev := v.whisk (o := o) (mergeWord (L ++ [1]) b 1) [] rfl rfl rfl
  simp only [crossDownFoam_eq_half, halfDown, vertexPastRungBack, placed, squareI, squareN, eRung,
    Vertex.word, Vertex.input, Vertex.output, map_mul, whisk_whisk, List.nil_append,
    List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 1 + 1 by omega]
    at core ev ex mV mX mP mQ mH ⊢
  have e₁ := core.mul_right mH
  have e₂ := FoamEq.mul_left (mul_mem_cells mV (mul_mem_cells mX mP)) ex
  have e₃ := (FoamEq.mul_left mV ev.symm).mul_right mQ
  simp only [mul_assoc] at e₁ e₂ e₃ ⊢
  exact (e₁.trans (e₂.trans e₃)).symm

/-- The half crossing back passes the crossing from `E_{i+1} E_{i+2}`. -/
theorem halfDown_past_crossUpFoam (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)))
      (eRung (L ++ [1]) b (c + 1) 1 ++ (eRung (L ++ [1, b]) (c + 1) d 1 ++ splitWord L 1 b))
      (splitWord L 1 (b + 1) ++ (eRung (L ++ [b + 2]) c d 1 ++ eRung L (b + 1) c 1))
      (whisk k [] (splitWord L 1 b) (crossUpFoam k (L ++ [1]) b c d R) *
        whisk k (eRung (L ++ [1, b + 1]) c d 1) [] (halfDown k L b c ((d + 1) :: R)) *
        whisk k [] (eRung L (b + 1) c 1) (vertexPastRungBack k L (.split 1 (b + 1)) [] c d R))
      (whisk k (eRung (L ++ [1]) b (c + 1) 1) []
          (vertexPastRungBack k L (.split 1 b) [] (c + 1) d R) *
        whisk k [] (eRung (L ++ [b + 1]) (c + 1) d 1) (halfDown k L b (c + 1) (d :: R)) *
        whisk k (splitWord L 1 (b + 1)) [] (crossUpFoam k L (b + 1) c d R)) := by
  have hs : (Vertex.split 1 b).WeakFits n := trivial
  have hs' : (Vertex.split 1 (b + 1)).WeakFits n := trivial
  have hm : (Vertex.merge b 1).WeakFits n := show b + 1 ≤ n by omega
  have hm' : (Vertex.merge (b + 1) 1).WeakFits n := hb
  have hc1 : c + 1 ≤ n := by omega
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ [b + 1, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  rw [← ho]
  have core := square_slideBack_core (k := k) (L := L) (d := d) (R := R) hb hc1
  rw [← ho] at core
  have v := (vertex_past_halves_back (k := k) (L := L) (b := c) (c := d) (R := R) hs hc).1
  have hv : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [c + 1, d + 1] ++ R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b]
  rw [hv] at v
  have hH := (halves_mem (k := k) (L := L ++ [b + 1]) (b := c) (c := d) (R := R) hc).1
  have hH' : some (eraseZeros (L ++ [b + 1] ++ [c + 1, d + 1] ++ R)) = o := by simp [ho]
  rw [hH'] at hH
  have sl : wordAct (webAct n) (eRung (L ++ [b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [b + 1, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [b + 1]) (c + 1) d R hc
  have sz : wordAct (webAct n)
      (splitWord (L ++ [b + 1]) 1 (c + 1) ++ eRung (L ++ [b + 1]) (c + 1) d 1) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    rw [wordAct_append, sl, wordAct_splitWord' (L ++ [b + 1]) 1 (c + 1) (d :: R)
      (by simp [Nat.add_comm 1 (c + 1)])]
    simp
  have hQ := squareToI_mem (k := k) (n := n) L 1 1 b ((c + 1) :: d :: R) (by omega)
  rw [Nat.add_comm 1 b] at hQ
  have ex := FoamEq.exchange hH (sz.trans rfl) hQ
  have sz' : wordAct (webAct n) (eRung (L ++ [b + 1, 1]) c d 1 ++
      splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1] ++ (c + 1) :: d :: R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ [b + 1, 1]) c d R hc1
  have sd : wordAct (webAct n) (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) o =
      some (eraseZeros (L ++ [1] ++ (Vertex.merge b 1).input ++ [] ++ [c, d + 1] ++ R)) := by
    rw [ho, wordAct_append, wordAct_splitWord' L 1 b ([c + 1, d + 1] ++ R)
      (by simp [Nat.add_comm 1 b]), wordAct_splitWord' (L ++ [1, b]) 1 c ((d + 1) :: R)
      (by simp [Nat.add_comm 1 c])]
    simp [Vertex.input]
  have sb : wordAct (webAct n) (splitWord L 1 b) o =
      some (eraseZeros (L ++ [1, b] ++ [c + 1, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' L 1 b ([c + 1, d + 1] ++ R) (by simp [Nat.add_comm 1 b])]
    simp
  have sc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ [b + 1, 1, c, d + 1] ++ R)) := by
    rw [ho, wordAct_splitWord' (L ++ [b + 1]) 1 c ((d + 1) :: R) (by simp [Nat.add_comm 1 c])]
    simp
  obtain ⟨⟨gV, gV'⟩, iV, -⟩ := vertexPastRung_mem (k := k) (L := L ++ [1]) (M := []) (c := c)
    (d := d) (R := R) hm hc1
  have mV := whisk_mem [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) gV sd rfl rfl
  have jV := iV.whisk [] (splitWord (L ++ [1, b]) 1 c ++ splitWord L 1 b) sd rfl rfl
  obtain ⟨⟨gM, gM'⟩, -, iM⟩ := vertexPastRung_mem (k := k) (L := L) (M := []) (c := c)
    (d := d) (R := R) hm' hc1
  have oc : wordAct (webAct n) (splitWord (L ++ [b + 1]) 1 c) o =
      some (eraseZeros (L ++ (Vertex.merge (b + 1) 1).input ++ [] ++ [c, d + 1] ++ R)) :=
    sc.trans (by simp [Vertex.input])
  have mM := whisk_mem (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c) gM oc rfl rfl
  have jM := iM.whisk (splitWord L 1 (b + 1)) (splitWord (L ++ [b + 1]) 1 c) oc rfl rfl
  have mU := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord L 1 b)
    (halves_mem (k := k) (L := L ++ [1, b]) (b := c) (c := d) (R := R) hc).1
    (sb.trans (by simp)) rfl rfl
  have hD := (halves_mem (k := k) (L := L) (b := b) (c := c) (R := (d + 1) :: R) hb).2
  have hD' : some (eraseZeros (L ++ [b + 1, c + 1] ++ (d + 1) :: R)) = o := by simp [ho]
  rw [hD'] at hD
  have mD := whisk_mem (o := o) (eRung (L ++ [1, b + 1]) c d 1) [] hD rfl rfl rfl
  have sj : wordAct (webAct n) (eRung L (b + 1) c 1) o =
      some (eraseZeros (L ++ (Vertex.split 1 (b + 1)).input ++ [] ++ [c, d + 1] ++ R)) := by
    rw [ho]
    simpa [Vertex.input, Nat.add_comm 1 (b + 1), List.append_assoc] using
      eRung_act (n := n) L (b + 1) c ((d + 1) :: R) hb
  have mS := whisk_mem [] (eRung L (b + 1) c 1)
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hs' hc1).1.2 sj
    rfl rfl
  have mQ := whisk_mem [] (eRung (L ++ [b + 1, 1]) c d 1 ++ splitWord (L ++ [b + 1]) 1 c)
    hQ sz' rfl rfl
  have gX := (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 b) [] (.split 1 (c + 1))
    (d :: R) hs (show (Vertex.split 1 (c + 1)).WeakFits n from trivial)).2
  have sX : wordAct (webAct n) (eRung (L ++ [b + 1]) (c + 1) d 1) o = some (eraseZeros
      (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 (c + 1)).input ++ d :: R)) :=
    sl.trans (by simp [Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 (c + 1)])
  have mX := whisk_mem (mergeWord (L ++ [1]) b 1) (eRung (L ++ [b + 1]) (c + 1) d 1) gX sX rfl rfl
  have mP := whisk_mem (o := o)
    (mergeWord (L ++ [1]) b 1 ++ splitWord (L ++ [1, b]) 1 (c + 1)) []
    (vertexPastRung_mem (k := k) (L := L) (M := []) (c := c + 1) (d := d) (R := R) hs hc).1.2
    (by simp [ho, Vertex.input, Nat.add_comm 1 b]) rfl rfl
  have gY := (pieceCell_interchange_mem (k := k) (n := n) L (.split 1 b) [] (.split 1 c)
    ((d + 1) :: R) hs (show (Vertex.split 1 c).WeakFits n from trivial)).2
  have hY : some (eraseZeros (L ++ (Vertex.split 1 b).input ++ [] ++ (Vertex.split 1 c).input ++
      (d + 1) :: R)) = o := by
    simp [ho, Vertex.input, Nat.add_comm 1 b, Nat.add_comm 1 c]
  rw [hY] at gY
  have mY := whisk_mem (o := o) (mergeWord (L ++ [1]) b 1 ++ eRung (L ++ [1, b, 1]) c d 1) [] gY
    rfl rfl rfl
  have mP' := whisk_mem (mergeWord (L ++ [1]) b 1) (splitWord (L ++ [b + 1]) 1 c)
    (vertexPastRung_mem (k := k) (L := L) (M := [1]) (c := c) (d := d) (R := R) hs hc1).1.2
    (sc.trans (by simp [Vertex.input, Nat.add_comm 1 b])) rfl rfl
  have ev := v.whisk (o := o) (mergeWord (L ++ [1]) b 1) [] rfl rfl rfl
  simp only [crossUpFoam_eq_half, halfDown, vertexPastRung, vertexPastRungBack, placed, squareI,
    squareN, eRung, Vertex.word, Vertex.input, Vertex.output, map_mul, map_one, whisk_whisk,
    List.nil_append, List.append_nil, List.append_assoc, List.cons_append, Nat.add_comm 1 b,
    show 1 + (b + 1) = b + 1 + 1 by omega, show b + 1 + 1 = b + 2 by omega]
    at core ev ex mV jV mM jM mU mD mS mQ mX mP mY mP' ⊢
  have e₁ := FoamEq.mul_left (mul_mem_cells mU mV) (FoamEq.mul_left (mul_mem_cells mD mS) jM).symm
  have e₂ := FoamEq.mul_left (mul_mem_cells mU mV) (core.mul_right mM)
  have e₃ := FoamEq.mul_left mU
    (jV.mul_right (mul_mem_cells (mul_mem_cells mY mP') (mul_mem_cells mQ mM)))
  have e₄ := ev.mul_right (mul_mem_cells mQ mM)
  have e₅ := FoamEq.mul_left (mul_mem_cells mP mX) (ex.symm.mul_right mM)
  simp only [mul_one, one_mul, mul_assoc] at e₁ e₂ e₃ e₄ e₅ ⊢
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

end FoamCat
