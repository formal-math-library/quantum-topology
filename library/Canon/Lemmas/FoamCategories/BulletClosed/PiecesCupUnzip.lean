/-
Cups and unzips of any labels are translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.PieceExpansions
import Canon.Lemmas.FoamCategories.BulletClosed.TranslatableMates

/-!
# Cups and unzips

* `FoamCat.Translatable.pow`: powers.
* `FoamCat.translatable_cup`, `FoamCat.translatable_unzip`: cups and unzips of any labels, by
  their expansions into those with a thin front edge.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {A B : List ℕ} {a b : ℕ}

/-- **Powers.** -/
theorem Translatable.pow {s t : List ℕ} {x : List WebStep} {ρ : FoamCell k}
    (h : FitLabels n m s) (hx : wordAct (webAct n) x (some s) = some t)
    (hρ : ρ ∈ foamCells k n (some s) x x) (e : Translatable k n m s x x ρ) (j : ℕ) :
    Translatable k n m s x x (ρ ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero]
    exact Translatable.one h hx
  | succ j ih =>
    rw [pow_succ]
    exact ih.mul h hx hx hx (pow_mem_cells hρ j) hρ e

/-- Dots on a facet of label `1`. -/
theorem translatable_dot_one_pow (h : FitLabels n m (A ++ [1] ++ B)) (j : ℕ) :
    Translatable k n m (A ++ [1] ++ B) [] [] (pieceCell k A (.dot 1 0) B ^ j) ∧
      pieceCell k A (.dot 1 0) B ^ j ∈ foamCells k n (some (A ++ [1] ++ B)) [] [] := by
  have hm : pieceCell k A (.dot 1 0) B ∈ foamCells k n (some (A ++ [1] ++ B)) [] [] := by
    rw [← h.eraseZeros_eq]
    simpa using pieceCell_dot_mem (k := k) (n := n) A 1 0 B
  exact ⟨(translatable_dot_one h).pow h rfl hm j, pow_mem_cells hm j⟩

/-- **A cup.** -/
theorem translatable_cup (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    Translatable k n m (A ++ [a + b] ++ B) [] (mergeWord A a b ++ splitWord A a b)
      (pieceCell k A (.cup a b) B) := by
  induction b using Nat.strong_induction_on generalizing A B a with
  | _ b ih =>
  match b, (h.1 b (by simp)).1 with
  | 1, _ => exact translatable_cup_one h hab
  | b + 2, _ =>
    have ha := (h.1 a (by simp)).1
    have hR : FitLabels n m (A ++ [a] ++ [b + 1, 1] ++ B) :=
      FitLabels.of_split (A := A ++ [a]) (B := B) (by simpa using h) (by omega) one_pos
    have hL : FitLabels n m (A ++ [a, b + 1] ++ 1 :: B) := by simpa using hR
    have hD : FitLabels n m (A ++ [a, b + 1] ++ [1] ++ B) := by simpa using hR
    have h3 : FitLabels n m (A ++ [a, b + 1, 1] ++ B) := by simpa using hR
    have hab' : a + (b + 1) + 1 ≤ n := by omega
    have hL' : FitLabels n m (A ++ [a + (b + 1), 1] ++ B) := by simpa using hL.merge (by omega)
    have hT : FitLabels n m (A ++ [a + (b + 1) + 1] ++ B) := by simpa using hL'.merge hab'
    have eT : a + (b + 2) = a + (b + 1) + 1 := by omega
    rw [eT]
    -- the adjunctions
    have a₂ := isWebAdjoint_split (k := k) (n := n) A (a + (b + 1)) 1 B hab'
    have a₁ := isWebAdjoint_split (k := k) (n := n) A a (b + 1) (1 :: B) (by omega)
    rw [hT.eraseZeros_eq, hL'.eraseZeros_eq] at a₂
    rw [hL.eraseZeros_eq, (hL.merge (by omega)).eraseZeros_eq] at a₁
    have al := isWebAdjoint_splitLeft (k := k) (n := n) A a (b + 1) 1 B hab'
    have ar := isWebAdjoint_splitRight (k := k) (n := n) A a (b + 1) 1 B hab'
    rw [hT.eraseZeros_eq, h3.eraseZeros_eq] at al ar
    -- the parts
    have c₁ := translatable_cup_one (k := k) hL' hab'
    have c₂ := ih (b + 1) (by omega) hL (by omega)
    have eU : Translatable k n m (A ++ [a + (b + 1) + 1] ++ B) []
        (mergeLeft A a (b + 1) 1 ++ splitLeft A a (b + 1) 1)
        (splitLeftUnit A a (b + 1) 1 B k) :=
      c₁.unit_comp hT a₂ (by simpa using a₁) (by simpa using c₂)
    obtain ⟨-, es⟩ := translatable_splitSeams_one (k := k) h3 hab'
    obtain ⟨em, -⟩ := translatable_mergeSeams_one (k := k) h3 hab'
    obtain ⟨ed, md⟩ := translatable_dot_one_pow (k := k) hD (b + 1)
    have ec := translatable_cap (k := k) hR (by omega)
    have hP : wordAct (webAct n) (mergeWord A a (b + 2)) (some (A ++ [a, b + 2] ++ B)) =
        some (A ++ [a + (b + 1) + 1] ++ B) := by
      simpa [eT] using (wordAct_vertex h hab).1
    have hQ : wordAct (webAct n) (splitWord A a (b + 2)) (some (A ++ [a + (b + 1) + 1] ++ B)) =
        some (A ++ [a, b + 2] ++ B) := by
      simpa [eT] using (wordAct_vertex h hab).2
    -- the memberships
    have ma : pieceCell k A (.assoc a (b + 1) 1) B ∈ foamCells k n
        (some (A ++ [a + (b + 1) + 1] ++ B)) (splitLeft A a (b + 1) 1)
        (splitRight A a (b + 1) 1) := by
      rw [← hT.eraseZeros_eq]
      exact pieceCell_assoc_mem _ _ _ _ _
    have mm : mergeCoassoc k A a (b + 1) 1 B ∈ foamCells k n
        (some (A ++ [a, b + 1, 1] ++ B)) (mergeLeft A a (b + 1) 1)
        (mergeRight A a (b + 1) 1) := by
      rw [← h3.eraseZeros_eq]
      exact mergeCoassoc_mem _ _ _ _ _ hab'
    have mp : pieceCell k (A ++ [a]) (.cap (b + 1) 1) B ∈ foamCells k n
        (some (A ++ [a, b + 2] ++ B))
        (mergeWord (A ++ [a]) (b + 1) 1 ++ splitWord (A ++ [a]) (b + 1) 1) [] := by
      rw [← h.eraseZeros_eq]
      simpa using pieceCell_cap_mem (k := k) (n := n) (A ++ [a]) (b + 1) 1 B (by omega)
    -- the placements
    have al' := wordAct_append_of_eq al.act_left al.act_right
    have am := wordAct_append_of_eq ar.act_left al.act_right
    have ar' := wordAct_append_of_eq ar.act_left ar.act_right
    have aPQ := wordAct_append_of_eq hQ hP
    have t₁ := es.whisk (p := mergeLeft A a (b + 1) 1) (q := []) hT rfl al.act_left ar.act_left
      al.act_right ma
    have t₂ := em.whisk (p := []) (q := splitRight A a (b + 1) 1) hT ar.act_left al.act_right
      ar.act_right rfl mm
    have t₃ := ed.whisk (p := mergeRight A a (b + 1) 1) (q := splitRight A a (b + 1) 1) hT
      (ar.act_left.trans (by simp)) rfl rfl
      ((congrArg (wordAct (webAct n) _) (by simp)).trans ar.act_right) md
    have t₄ := ec.whisk (p := mergeWord A a (b + 2)) (q := splitWord A a (b + 2)) hT
      (hQ.trans (by simp))
      ((congrArg (wordAct (webAct n) _) (by simp)).trans ((wordAct_append_of_eq
        (wordAct_vertex hR (by omega)).2 (wordAct_vertex hR (by omega)).1).trans (by simp)))
      rfl ((congrArg (wordAct (webAct n) _) (by simp)).trans hP) (by simpa using mp)
    simp only [List.append_nil, List.nil_append] at t₁ t₂ t₃ t₄
    have m₁ : whisk k (mergeLeft A a (b + 1) 1) [] (pieceCell k A (.assoc a (b + 1) 1) B) ∈
        foamCells k n (some (A ++ [a + (b + 1) + 1] ++ B))
          (mergeLeft A a (b + 1) 1 ++ splitLeft A a (b + 1) 1)
          (mergeLeft A a (b + 1) 1 ++ splitRight A a (b + 1) 1) :=
      whisk_mem _ _ ma rfl (by simp) (by simp)
    have m₂ : whisk k [] (splitRight A a (b + 1) 1) (mergeCoassoc k A a (b + 1) 1 B) ∈
        foamCells k n (some (A ++ [a + (b + 1) + 1] ++ B))
          (mergeLeft A a (b + 1) 1 ++ splitRight A a (b + 1) 1)
          (mergeRight A a (b + 1) 1 ++ splitRight A a (b + 1) 1) :=
      whisk_mem _ _ mm ar.act_left (by simp) (by simp)
    have m₃ : whisk k (mergeRight A a (b + 1) 1) (splitRight A a (b + 1) 1)
        (pieceCell k (A ++ [a, b + 1]) (.dot 1 0) B ^ (b + 1)) ∈
        foamCells k n (some (A ++ [a + (b + 1) + 1] ++ B))
          (mergeRight A a (b + 1) 1 ++ splitRight A a (b + 1) 1)
          (mergeRight A a (b + 1) 1 ++ splitRight A a (b + 1) 1) :=
      whisk_mem _ _ md (ar.act_left.trans (by simp)) (by simp) (by simp)
    have m₄ : whisk k (mergeWord A a (b + 2)) (splitWord A a (b + 2))
        (pieceCell k (A ++ [a]) (.cap (b + 1) 1) B) ∈
        foamCells k n (some (A ++ [a + (b + 1) + 1] ++ B))
          (mergeRight A a (b + 1) 1 ++ splitRight A a (b + 1) 1)
          (mergeWord A a (b + 2) ++ splitWord A a (b + 2)) :=
      whisk_mem _ _ mp hQ (by simp [mergeRight, splitRight]) (by simp)
    have t₁₂ := t₁.mul hT al' am ar' m₁ m₂ t₂
    have e₁ := eU.mul hT rfl al' ar' al.unit_mem (mul_mem_cells m₁ m₂) t₁₂
    have e₂ := e₁.mul hT rfl ar' ar'
      (mul_mem_cells al.unit_mem (mul_mem_cells m₁ m₂)) m₃ t₃
    have e₃ := e₂.mul hT rfl ar' aPQ
      (mul_mem_cells (mul_mem_cells al.unit_mem (mul_mem_cells m₁ m₂)) m₃) m₄
      (by simpa [mergeRight, splitRight] using t₄)
    refine e₃.congr hT rfl aPQ ?_
    rw [← hT.eraseZeros_eq]
    exact cup_succ_foamEq A a (b + 1) B hab'

/-- **An unzip.** -/
theorem translatable_unzip (h : FitLabels n m (A ++ [a, b] ++ B)) (hab : a + b ≤ n) :
    Translatable k n m (A ++ [a, b] ++ B) (splitWord A a b ++ mergeWord A a b) []
      (pieceCell k A (.unzip a b) B) := by
  induction b using Nat.strong_induction_on generalizing A B a with
  | _ b ih =>
  match b, (h.1 b (by simp)).1 with
  | 1, _ => exact translatable_unzip_one h hab
  | b + 2, _ =>
    have hR : FitLabels n m (A ++ [a] ++ [b + 1, 1] ++ B) :=
      FitLabels.of_split (A := A ++ [a]) (B := B) (by simpa using h) (by omega) one_pos
    have hL : FitLabels n m (A ++ [a, b + 1] ++ 1 :: B) := by simpa using hR
    have hD : FitLabels n m (A ++ [a, b + 1] ++ [1] ++ B) := by simpa using hR
    have h3 : FitLabels n m (A ++ [a, b + 1, 1] ++ B) := by simpa using hR
    have hab' : a + (b + 1) + 1 ≤ n := by omega
    have hL' : FitLabels n m (A ++ [a + (b + 1), 1] ++ B) := by simpa using hL.merge (by omega)
    have hT : FitLabels n m (A ++ [a + (b + 1) + 1] ++ B) := by simpa using hL'.merge hab'
    have eT : a + (b + 2) = a + (b + 1) + 1 := by omega
    -- the adjunctions
    have a₂ := isWebAdjoint_split (k := k) (n := n) A (a + (b + 1)) 1 B hab'
    have a₁ := isWebAdjoint_split (k := k) (n := n) A a (b + 1) (1 :: B) (by omega)
    have av := isWebAdjoint_split (k := k) (n := n) (A ++ [a]) (b + 1) 1 B (by omega)
    rw [hT.eraseZeros_eq, hL'.eraseZeros_eq] at a₂
    rw [hL.eraseZeros_eq, (hL.merge (by omega)).eraseZeros_eq] at a₁
    rw [hR.eraseZeros_eq, (hR.merge (by omega)).eraseZeros_eq] at av
    simp only [List.append_assoc, List.cons_append, List.nil_append] at av
    have al := isWebAdjoint_splitLeft (k := k) (n := n) A a (b + 1) 1 B hab'
    have ar := isWebAdjoint_splitRight (k := k) (n := n) A a (b + 1) 1 B hab'
    rw [hT.eraseZeros_eq, h3.eraseZeros_eq] at al ar
    -- the parts
    have eC : Translatable k n m (A ++ [a, b + 1, 1] ++ B)
        (splitLeft A a (b + 1) 1 ++ mergeLeft A a (b + 1) 1) []
        (splitLeftCounit A a (b + 1) 1 B k) :=
      (translatable_unzip_one (k := k) hL' hab').counit_comp h3 a₂ (by simpa using a₁)
        (by simpa using ih (b + 1) (by omega) hL (by omega))
    obtain ⟨es, -⟩ := translatable_splitSeams_one (k := k) h3 hab'
    obtain ⟨-, em⟩ := translatable_mergeSeams_one (k := k) h3 hab'
    obtain ⟨ed, md⟩ := translatable_dot_one_pow (k := k) hD (b + 1)
    have eu := translatable_cup_one (k := k) hR (by omega)
    have ec := translatable_cap (k := k) hR (by omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ed md
    set W := splitWord (A ++ [a]) (b + 1) 1 with hW
    set N := mergeWord (A ++ [a]) (b + 1) 1 with hN
    set Q := splitWord A a (b + 2) ++ mergeWord A a (b + 2) with hQ
    have aW : wordAct (webAct n) W (some (A ++ [a, b + 2] ++ B)) =
        some (A ++ [a, b + 1, 1] ++ B) := by
      simpa [hW] using av.act_left
    have aN : wordAct (webAct n) N (some (A ++ [a, b + 1, 1] ++ B)) =
        some (A ++ [a, b + 2] ++ B) := by
      simpa [hN] using av.act_right
    have aNW := wordAct_append_of_eq aW aN
    have aQ : wordAct (webAct n) Q (some (A ++ [a, b + 2] ++ B)) =
        some (A ++ [a, b + 2] ++ B) :=
      wordAct_append_of_eq (wordAct_vertex h hab).1 (wordAct_vertex h hab).2
    have mu : pieceCell k (A ++ [a]) (.cup (b + 1) 1) B ∈
        foamCells k n (some (A ++ [a, b + 2] ++ B)) [] (N ++ W) := by
      simpa [hN, hW] using av.unit_mem
    have eu' : Translatable k n m (A ++ [a, b + 2] ++ B) [] (N ++ W)
        (pieceCell k (A ++ [a]) (.cup (b + 1) 1) B) := by
      simpa [hN, hW] using eu
    have ec' : Translatable k n m (A ++ [a, b + 2] ++ B) (N ++ W) []
        (pieceCell k (A ++ [a]) (.cap (b + 1) 1) B) := by
      simpa [hN, hW] using ec
    have mp : pieceCell k (A ++ [a]) (.cap (b + 1) 1) B ∈
        foamCells k n (some (A ++ [a, b + 2] ++ B)) (N ++ W) [] := by
      rw [← h.eraseZeros_eq]
      simpa [hN, hW] using pieceCell_cap_mem (k := k) (n := n) (A ++ [a]) (b + 1) 1 B (by omega)
    have mc : pieceCell k A (.coassoc a (b + 1) 1) B ∈ foamCells k n
        (some (A ++ [a + (b + 1) + 1] ++ B)) (splitRight A a (b + 1) 1)
        (splitLeft A a (b + 1) 1) := by
      rw [← hT.eraseZeros_eq]
      exact pieceCell_coassoc_mem _ _ _ _ _
    have mm : mergeAssoc k A a (b + 1) 1 B ∈ foamCells k n
        (some (A ++ [a, b + 1, 1] ++ B)) (mergeRight A a (b + 1) 1)
        (mergeLeft A a (b + 1) 1) := by
      rw [← h3.eraseZeros_eq]
      exact mergeAssoc_mem _ _ _ _ _ hab'
    -- the seams and the nested unzip
    have aRR := wordAct_append_of_eq ar.act_right ar.act_left
    have aLR := wordAct_append_of_eq ar.act_right al.act_left
    have aLL := wordAct_append_of_eq al.act_right al.act_left
    have u₁ := es.whisk (p := []) (q := mergeRight A a (b + 1) 1) h3 ar.act_right ar.act_left
      al.act_left rfl mc
    have u₂ := em.whisk (p := splitLeft A a (b + 1) 1) (q := []) h3 rfl ar.act_right al.act_right
      al.act_left mm
    simp only [List.append_nil, List.nil_append] at u₁ u₂
    have v₁ : whisk k [] (mergeRight A a (b + 1) 1) (pieceCell k A (.coassoc a (b + 1) 1) B) ∈
        foamCells k n (some (A ++ [a, b + 1, 1] ++ B))
          (splitRight A a (b + 1) 1 ++ mergeRight A a (b + 1) 1)
          (splitLeft A a (b + 1) 1 ++ mergeRight A a (b + 1) 1) :=
      whisk_mem _ _ mc ar.act_right (by simp) (by simp)
    have v₂ : whisk k (splitLeft A a (b + 1) 1) [] (mergeAssoc k A a (b + 1) 1 B) ∈
        foamCells k n (some (A ++ [a, b + 1, 1] ++ B))
          (splitLeft A a (b + 1) 1 ++ mergeRight A a (b + 1) 1)
          (splitLeft A a (b + 1) 1 ++ mergeLeft A a (b + 1) 1) :=
      whisk_mem _ _ mm rfl (by simp) (by simp)
    have u₂₃ := u₂.mul h3 aLR aLL rfl v₂ al.counit_mem eC
    have eX := u₁.mul h3 aRR aLR rfl v₁ (mul_mem_cells v₂ al.counit_mem) u₂₃
    have mX := mul_mem_cells v₁ (mul_mem_cells v₂ al.counit_mem)
    -- the placements
    have w₁ := eu'.whisk (p := []) (q := Q) h aQ rfl aNW rfl mu
    have w₂ := eu'.whisk (p := N ++ W ++ Q) (q := []) h rfl rfl aNW
      (wordAct_append_of_eq aQ aNW) mu
    have w₃ := eX.whisk (p := N) (q := W) h aW aRR rfl aN mX
    have w₄ := ed.whisk (p := N) (q := W) h (aW.trans (by simp)) rfl rfl
      ((congrArg (wordAct (webAct n) _) (by simp)).trans aN) md
    simp only [List.append_nil, List.nil_append] at w₁ w₂ w₃ w₄
    have n₁ : whisk k [] Q (pieceCell k (A ++ [a]) (.cup (b + 1) 1) B) ∈
        foamCells k n (some (A ++ [a, b + 2] ++ B)) Q (N ++ W ++ Q) :=
      whisk_mem _ _ mu aQ (by simp) (by simp)
    have n₂ : whisk k (N ++ W ++ Q) [] (pieceCell k (A ++ [a]) (.cup (b + 1) 1) B) ∈
        foamCells k n (some (A ++ [a, b + 2] ++ B)) (N ++ W ++ Q) (N ++ W ++ Q ++ (N ++ W)) :=
      whisk_mem _ _ mu rfl (by simp) (by simp)
    have eX' : N ++ W ++ Q ++ (N ++ W) =
        N ++ ((splitRight A a (b + 1) 1 ++ mergeRight A a (b + 1) 1) ++ W) := by
      simp [hN, hW, hQ, splitRight, mergeRight]
    have n₃ : whisk k N W (whisk k [] (mergeRight A a (b + 1) 1)
          (pieceCell k A (.coassoc a (b + 1) 1) B) *
        (whisk k (splitLeft A a (b + 1) 1) [] (mergeAssoc k A a (b + 1) 1 B) *
          splitLeftCounit A a (b + 1) 1 B k)) ∈
        foamCells k n (some (A ++ [a, b + 2] ++ B)) (N ++ W ++ Q ++ (N ++ W)) (N ++ W) :=
      whisk_mem _ _ mX aW (by rw [eX']; simp) (by simp)
    have n₄ : whisk k N W (pieceCell k (A ++ [a, b + 1]) (.dot 1 0) B ^ (b + 1)) ∈
        foamCells k n (some (A ++ [a, b + 2] ++ B)) (N ++ W) (N ++ W) :=
      whisk_mem _ _ md (aW.trans (by simp)) (by simp) (by simp)
    rw [← eX'] at w₃
    have aY := wordAct_append_of_eq aNW (wordAct_append_of_eq aQ aNW)
    have f₁ := (show Translatable k n m (A ++ [a, b + 2] ++ B) Q (N ++ W ++ Q) _ by
      simpa using w₁).mul h aQ (wordAct_append_of_eq aQ aNW) aY n₁ n₂ (by simpa using w₂)
    have f₂ := f₁.mul h aQ aY aNW (mul_mem_cells n₁ n₂) n₃ w₃
    have f₃ := f₂.mul h aQ aNW aNW (mul_mem_cells (mul_mem_cells n₁ n₂) n₃) n₄
      (by simpa using w₄)
    have f₄ := f₃.mul h aQ aNW rfl
      (mul_mem_cells (mul_mem_cells (mul_mem_cells n₁ n₂) n₃) n₄) mp ec'
    refine f₄.congr h aQ rfl ?_
    rw [← h.eraseZeros_eq]
    exact unzip_succ_foamEq A a (b + 1) B hab'

end FoamCat
