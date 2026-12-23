/-
A merge to the left passes the crossings of two neighbouring colours.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.HalfNatural
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.SheetedCrossings

/-!
# A merge to the left passes the crossings of two neighbouring colours

* `FoamCat.vertex_past_crossUpFoam`: both crossings pass a vertex to their left.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {v : Vertex} {b c d : ℕ} {R : List ℕ}

/-- The slide of a vertex past the two webs of two neighbouring colours. -/
theorem slideWords_vertex_two_rungs (hv : v.WeakFits n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b, c + 1, d + 1] ++ R)))
      (v.word L ++ (eRung (L ++ v.input) b (c + 1) 1 ++ eRung (L ++ v.input ++ [b]) (c + 1) d 1))
      (eRung (L ++ v.output) b (c + 1) 1 ++ eRung (L ++ v.output ++ [b]) (c + 1) d 1 ++ v.word L)
      (slideWords k n (eraseZeros L) (v.word []) (eraseZeros v.input) [] (eraseZeros R)
        (eRung [] b (c + 1) 1 ++ eRung [b] (c + 1) d 1) (eraseZeros [b, c + 1, d + 1]))
      (whisk k [] (eRung (L ++ v.input ++ [b]) (c + 1) d 1)
          (vertexPastRung k L v [] b (c + 1) (d :: R)) *
        whisk k (eRung (L ++ v.output) b (c + 1) 1) [] (vertexPastRung k L v [b] (c + 1) d R)) ∧
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b, c + 1, d + 1] ++ R)))
      (v.word L ++ (eRung (L ++ v.input ++ [b + 1]) c d 1 ++ eRung (L ++ v.input) b c 1))
      (eRung (L ++ v.output ++ [b + 1]) c d 1 ++ eRung (L ++ v.output) b c 1 ++ v.word L)
      (slideWords k n (eraseZeros L) (v.word []) (eraseZeros v.input) [] (eraseZeros R)
        (eRung [b + 1] c d 1 ++ eRung [] b c 1) (eraseZeros [b, c + 1, d + 1]))
      (whisk k [] (eRung (L ++ v.input) b c 1) (vertexPastRung k L v [b + 1] c d R) *
        whisk k (eRung (L ++ v.output ++ [b + 1]) c d 1) []
          (vertexPastRung k L v [] b c ((d + 1) :: R))) := by
  have au : wordAct (webAct n) (v.word []) (some (eraseZeros v.input)) =
      some (eraseZeros v.output) := by simpa using hv.act [] []
  have i₁ : wordAct (webAct n) (eRung [b] (c + 1) d 1) (some (eraseZeros [b, c + 1, d + 1])) =
      some (eraseZeros [b, c + 1 + 1, d]) := by
    simpa using eRung_act (n := n) [b] (c + 1) d [] hc
  have i₂ : wordAct (webAct n) (eRung [] b (c + 1) 1) (some (eraseZeros [b, c + 1 + 1, d])) =
      some (eraseZeros [b + 1, c + 1, d]) := by
    simpa using eRung_act (n := n) [] b (c + 1) [d] (show b + 1 ≤ n by omega)
  have j₁ : wordAct (webAct n) (eRung [] b c 1) (some (eraseZeros [b, c + 1, d + 1])) =
      some (eraseZeros [b + 1, c, d + 1]) := by
    simpa using eRung_act (n := n) [] b c [d + 1] (show b + 1 ≤ n by omega)
  have j₂ : wordAct (webAct n) (eRung [b + 1] c d 1) (some (eraseZeros [b + 1, c, d + 1])) =
      some (eraseZeros [b + 1, c + 1, d]) := by
    simpa using eRung_act (n := n) [b + 1] c d [] (show c + 1 ≤ n by omega)
  have ei := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    i₁ i₂
  have ej := slideWords_append_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    j₁ j₂
  have h₁ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := b) (d := c + 1) (R := R) hv
    (show b + 1 ≤ n by omega) [] [] [] [d]
  have h₂ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := c + 1) (d := d) (R := R) hv
    hc [] [] [b] []
  have h₃ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := c) (d := d) (R := R) hv
    (show c + 1 ≤ n by omega) [] [] [b + 1] []
  have h₄ := slideWords_vertexRung (k := k) (L := L) (M := []) (c := b) (d := c) (R := R) hv
    (show b + 1 ≤ n by omega) [] [] [] [d + 1]
  simp only [List.nil_append, List.append_nil, List.append_assoc, List.cons_append, eraseZeros_nil]
    at h₁ h₂ h₃ h₄ ei ej
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ v.input ++ [b, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ho
  have s₁ : wordAct (webAct n) (eRung (L ++ v.input ++ [b]) (c + 1) d 1) o =
      some (eraseZeros (L ++ v.input ++ [b, c + 1 + 1, d] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using eRung_act (n := n) (L ++ v.input ++ [b]) (c + 1) d R hc
  have s₂ : wordAct (webAct n) (eRung (L ++ v.input) b c 1) o =
      some (eraseZeros (L ++ v.input ++ [b + 1, c, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using
      eRung_act (n := n) (L ++ v.input) b c ((d + 1) :: R) (show b + 1 ≤ n by omega)
  have f₁ := h₁.whisk [] (eRung (L ++ v.input ++ [b]) (c + 1) d 1)
    (s₁.trans (by simp [List.append_assoc])) rfl rfl
  have f₂ := h₂.whisk (o := o) (eRung (L ++ v.output) b (c + 1) 1) [] (by simp [ho]) rfl rfl
  have f₃ := h₃.whisk [] (eRung (L ++ v.input) b c 1) (s₂.trans (by simp [List.append_assoc]))
    rfl rfl
  have f₄ := h₄.whisk (o := o) (eRung (L ++ v.output ++ [b + 1]) c d 1) [] (by simp [ho]) rfl rfl
  have v₁ := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c + 1) (R := d :: R)
    hv (show b + 1 ≤ n by omega)).1.1
  have v₂ := (vertexPastRung_mem (k := k) (L := L) (M := [b]) (c := c + 1) (d := d) (R := R)
    hv hc).1.1
  have v₃ := (vertexPastRung_mem (k := k) (L := L) (M := [b + 1]) (c := c) (d := d) (R := R)
    hv (show c + 1 ≤ n by omega)).1.1
  have v₄ := (vertexPastRung_mem (k := k) (L := L) (M := []) (c := b) (d := c)
    (R := (d + 1) :: R) hv (show b + 1 ≤ n by omega)).1.1
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
    at v₁ v₂ v₃ v₄
  have g₂ := f₂.symm.mem_cells (whisk_mem (o := o) (eRung (L ++ v.output) b (c + 1) 1) [] v₂
    (by simp [ho]) rfl rfl)
  have g₁ := whisk_mem [] (eRung (L ++ v.input ++ [b]) (c + 1) d 1) v₁
    (s₁.trans (by simp [List.append_assoc])) rfl rfl
  have g₄ := f₄.symm.mem_cells (whisk_mem (o := o) (eRung (L ++ v.output ++ [b + 1]) c d 1) [] v₄
    (by simp [ho]) rfl rfl)
  have g₃ := whisk_mem [] (eRung (L ++ v.input) b c 1) v₃
    (s₂.trans (by simp [List.append_assoc])) rfl rfl
  simp only [← List.length_append, ← eraseZeros_append, List.length_nil, Nat.add_zero,
    List.map_append, eRung_map_shift, Vertex.word_map_shift, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append, ← ho] at ei ej f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ ⊢
  exact ⟨ei.trans ((f₁.mul_right g₂).trans (FoamEq.mul_left g₁ f₂)),
    ej.trans ((f₃.mul_right g₄).trans (FoamEq.mul_left g₃ f₄))⟩

/-- A vertex to the left passes a crossing of neighbouring colours. -/
theorem vertex_past_crossUpFoam (hv : v.WeakFits n) (hb : b + 2 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b, c + 1, d + 1] ++ R)))
      (v.word L ++ (eRung (L ++ v.input) b (c + 1) 1 ++ eRung (L ++ v.input ++ [b]) (c + 1) d 1))
      (eRung (L ++ v.output ++ [b + 1]) c d 1 ++ eRung (L ++ v.output) b c 1 ++ v.word L)
      (whisk k (v.word L) [] (crossUpFoam k (L ++ v.input) b c d R) *
        (whisk k [] (eRung (L ++ v.input) b c 1) (vertexPastRung k L v [b + 1] c d R) *
          whisk k (eRung (L ++ v.output ++ [b + 1]) c d 1) []
            (vertexPastRung k L v [] b c ((d + 1) :: R))))
      (whisk k [] (eRung (L ++ v.input ++ [b]) (c + 1) d 1)
          (vertexPastRung k L v [] b (c + 1) (d :: R)) *
        whisk k (eRung (L ++ v.output) b (c + 1) 1) [] (vertexPastRung k L v [b] (c + 1) d R) *
        whisk k [] (v.word L) (crossUpFoam k (L ++ v.output) b c d R)) ∧
    FoamEq k n (some (eraseZeros (L ++ v.input ++ [b, c + 1, d + 1] ++ R)))
      (v.word L ++ (eRung (L ++ v.input ++ [b + 1]) c d 1 ++ eRung (L ++ v.input) b c 1))
      (eRung (L ++ v.output) b (c + 1) 1 ++ eRung (L ++ v.output ++ [b]) (c + 1) d 1 ++ v.word L)
      (whisk k (v.word L) [] (crossDownFoam k (L ++ v.input) b c d R) *
        (whisk k [] (eRung (L ++ v.input ++ [b]) (c + 1) d 1)
            (vertexPastRung k L v [] b (c + 1) (d :: R)) *
          whisk k (eRung (L ++ v.output) b (c + 1) 1) []
            (vertexPastRung k L v [b] (c + 1) d R)))
      (whisk k [] (eRung (L ++ v.input) b c 1) (vertexPastRung k L v [b + 1] c d R) *
          whisk k (eRung (L ++ v.output ++ [b + 1]) c d 1) []
            (vertexPastRung k L v [] b c ((d + 1) :: R)) *
        whisk k [] (v.word L) (crossDownFoam k (L ++ v.output) b c d R)) := by
  have au : wordAct (webAct n) (v.word []) (some (eraseZeros v.input)) =
      some (eraseZeros v.output) := by simpa using hv.act [] []
  obtain ⟨su, sd⟩ := slideWords_vertex_two_rungs (k := k) (L := L) (d := d) (R := R) hv hb hc
  have ai : wordAct (webAct n) (eRung [] b (c + 1) 1 ++ eRung [b] (c + 1) d 1)
      (some (eraseZeros [b, c + 1, d + 1])) = some (eraseZeros [b + 1, c + 1, d]) := by
    rw [wordAct_append]
    have h₁ := eRung_act (n := n) [b] (c + 1) d [] hc
    have h₂ := eRung_act (n := n) [] b (c + 1) [d] (show b + 1 ≤ n by omega)
    simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    rw [h₁, h₂]
  have aj : wordAct (webAct n) (eRung [b + 1] c d 1 ++ eRung [] b c 1)
      (some (eraseZeros [b, c + 1, d + 1])) = some (eraseZeros [b + 1, c + 1, d]) := by
    rw [wordAct_append]
    have h₁ := eRung_act (n := n) [] b c [d + 1] (show b + 1 ≤ n by omega)
    have h₂ := eRung_act (n := n) [b + 1] c d [] (show c + 1 ≤ n by omega)
    simp only [List.nil_append, List.append_nil, List.cons_append] at h₁ h₂
    rw [h₁, h₂]
  obtain ⟨o, ho⟩ : ∃ o, o = some (eraseZeros (L ++ v.input ++ [b, c + 1, d + 1] ++ R)) := ⟨_, rfl⟩
  have hU := crossUpFoam_mem (k := k) (n := n) (L := []) (a := b) (b := c) (c := d) (R := [])
    (by omega) hc
  have hD := crossDownFoam_mem (k := k) (n := n) (L := []) (a := b) (b := c) (c := d) (R := [])
    (by omega) hc
  simp only [upWeb, downWeb, List.nil_append, List.append_nil] at hU hD
  have natU := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    ai aj hU
  have natD := slideWords_natural_right (k := k) (M := []) (R := eraseZeros R) (eraseZeros L) au
    aj ai hD
  have hU' := crossUpFoam_mem (k := k) (n := n) (L := L ++ v.input) (a := b) (b := c) (c := d)
    (R := R) (by omega) hc
  have hD' := crossDownFoam_mem (k := k) (n := n) (L := L ++ v.input) (a := b) (b := c) (c := d)
    (R := R) (by omega) hc
  have hU'' := crossUpFoam_mem (k := k) (n := n) (L := L ++ v.output) (a := b) (b := c) (c := d)
    (R := R) (by omega) hc
  have hD'' := crossDownFoam_mem (k := k) (n := n) (L := L ++ v.output) (a := b) (b := c) (c := d)
    (R := R) (by omega) hc
  simp only [upWeb, downWeb] at hU' hD' hU'' hD''
  have st : wordAct (webAct n) (v.word L) o =
      some (eraseZeros (L ++ v.output ++ [b, c + 1, d + 1] ++ R)) := by
    rw [ho]
    simpa [List.append_assoc] using hv.act L ([b, c + 1, d + 1] ++ R)
  have mU := whisk_mem (o := o) (v.word L) [] hU' (by simp [ho]) rfl rfl
  have mD := whisk_mem (o := o) (v.word L) [] hD' (by simp [ho]) rfl rfl
  have mU' := whisk_mem [] (v.word L) hU'' st rfl rfl
  have mD' := whisk_mem [] (v.word L) hD'' st rfl rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append] at ho
  simp only [← List.length_append, ← eraseZeros_append, List.length_nil, Nat.add_zero,
    List.map_append, eRung_map_shift, Vertex.word_map_shift, sheeted_crossUpFoam,
    sheeted_crossDownFoam, List.nil_append, List.append_nil, List.append_assoc, List.cons_append,
    ← ho] at natU natD su sd mU mD mU' mD' ⊢
  exact ⟨((FoamEq.mul_left mU sd).symm.trans natU).trans (su.mul_right mU'),
    ((FoamEq.mul_left mD su).symm.trans natD).trans (sd.mul_right mD')⟩

end FoamCat
