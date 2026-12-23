/-
Mates of translatable foams.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.ThinSeams
import Canon.Lemmas.FoamCategories.FoamCalculus.MergeAdjoint

/-!
# Mates of translatable foams

Nested units and counits and mates of translatable foams are translatable, so the seam crossings
of splits follow those of merges.

* `FoamCat.Translatable.unit_comp`, `FoamCat.Translatable.counit_comp`: nested units and counits.
* `FoamCat.Translatable.mate`: mates.
* `FoamCat.translatable_splitSeams_one`: the seam crossings of splits of `a`, `b`, `1`.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

namespace Translatable

variable {s t r : List ℕ} {S M S' M' S₁ S₂ M₁ M₂ : List WebStep}
  {η ε η' ε' η₁ ε₁ η₂ ε₂ σ : FoamCell k}

/-- **Nested units.** -/
theorem unit_comp (h : FitLabels n m s) (a : IsWebAdjoint k n (some s) (some t) S M η ε)
    (a' : IsWebAdjoint k n (some t) (some r) S' M' η' ε')
    (e : Translatable k n m s [] (M ++ S) η) (e' : Translatable k n m t [] (M' ++ S') η') :
    Translatable k n m s [] ((M ++ M') ++ (S' ++ S)) (η * PresentedBicategory.whisk k M S η') := by
  have hy : wordAct (webAct n) (M' ++ S') (some t) = some t :=
    wordAct_append_of_eq a'.act_left a'.act_right
  have hSM : wordAct (webAct n) (M ++ S) (some s) = some s :=
    wordAct_append_of_eq a.act_left a.act_right
  have w := e'.whisk (p := M) h a.act_left rfl hy a.act_right a'.unit_mem
  rw [List.nil_append] at w
  have hm : PresentedBicategory.whisk k M S η' ∈
      foamCells k n (some s) (M ++ S) ((M ++ M') ++ (S' ++ S)) :=
    whisk_mem _ _ a'.unit_mem a.act_left (by simp) (by simp)
  refine e.mul h rfl hSM ?_ a.unit_mem hm (by simpa using w)
  exact wordAct_append_of_eq (wordAct_append_of_eq a.act_left a'.act_left)
    (wordAct_append_of_eq a'.act_right a.act_right)

/-- **Nested counits.** -/
theorem counit_comp (h : FitLabels n m r) (a : IsWebAdjoint k n (some s) (some t) S M η ε)
    (a' : IsWebAdjoint k n (some t) (some r) S' M' η' ε')
    (e : Translatable k n m t (S ++ M) [] ε) (e' : Translatable k n m r (S' ++ M') [] ε') :
    Translatable k n m r ((S' ++ S) ++ (M ++ M')) []
      (PresentedBicategory.whisk k S' M' ε * ε') := by
  have hy : wordAct (webAct n) (S ++ M) (some t) = some t :=
    wordAct_append_of_eq a.act_right a.act_left
  have w := e.whisk (p := S') h a'.act_right hy rfl a'.act_left a.counit_mem
  rw [List.nil_append] at w
  have hm : PresentedBicategory.whisk k S' M' ε ∈
      foamCells k n (some r) ((S' ++ S) ++ (M ++ M')) (S' ++ M') :=
    whisk_mem _ _ a.counit_mem a'.act_right (by simp) (by simp)
  refine (show Translatable k n m r _ _ _ by simpa using w).mul h ?_
    (wordAct_append_of_eq a'.act_right a'.act_left) rfl hm a'.counit_mem e'
  exact wordAct_append_of_eq (wordAct_append_of_eq a'.act_right a.act_right)
    (wordAct_append_of_eq a.act_left a'.act_left)

/-- **Mates.** -/
theorem mate (h : FitLabels n m s) (a₁ : IsWebAdjoint k n (some s) (some t) S₁ M₁ η₁ ε₁)
    (a₂ : IsWebAdjoint k n (some s) (some t) S₂ M₂ η₂ ε₂)
    (eη : Translatable k n m s [] (M₁ ++ S₁) η₁) (eε : Translatable k n m t (S₂ ++ M₂) [] ε₂)
    (hσ : σ ∈ foamCells k n (some s) S₁ S₂) (eσ : Translatable k n m s S₁ S₂ σ) :
    Translatable k n m t M₂ M₁ (PresentedBicategory.whisk k [] M₂ η₁ *
      PresentedBicategory.whisk k M₁ [] (PresentedBicategory.whisk k [] M₂ σ * ε₂)) := by
  have ht := (isWordLift_webLift (k := k) h a₁.act_left).1
  have h₁ : wordAct (webAct n) (M₁ ++ S₁) (some s) = some s :=
    wordAct_append_of_eq a₁.act_left a₁.act_right
  have h₂ : wordAct (webAct n) (S₂ ++ M₂) (some t) = some t :=
    wordAct_append_of_eq a₂.act_right a₂.act_left
  have h₃ : wordAct (webAct n) (S₁ ++ M₂) (some t) = some t :=
    wordAct_append_of_eq a₂.act_right a₁.act_left
  have w₁ := eη.whisk (p := []) ht a₂.act_right rfl h₁ rfl a₁.unit_mem
  have w₂ := eσ.whisk (p := []) ht a₂.act_right a₁.act_left a₂.act_left rfl hσ
  simp only [List.nil_append, List.append_assoc] at w₁ w₂
  have m₂ : PresentedBicategory.whisk k [] M₂ σ ∈
      foamCells k n (some t) (S₁ ++ M₂) (S₂ ++ M₂) :=
    whisk_mem _ _ hσ a₂.act_right (by simp) (by simp)
  have w₃ := (w₂.mul ht h₃ h₂ rfl m₂ a₂.counit_mem eε).whisk (p := M₁) (q := []) ht rfl h₃ rfl
    a₁.act_right (mul_mem_cells m₂ a₂.counit_mem)
  simp only [List.append_nil] at w₃
  refine w₁.mul ht a₂.act_right ?_ a₁.act_right
    (whisk_mem (o' := some s) _ _ a₁.unit_mem a₂.act_right (by simp) (by simp))
    (whisk_mem _ _ (mul_mem_cells m₂ a₂.counit_mem) rfl (by simp) (by simp)) w₃
  exact wordAct_append_of_eq h₃ a₁.act_right

end Translatable

variable {A B : List ℕ} {a b : ℕ}

/-- **The seam crossings of splits of `a`, `b`, `1`** are translatable, both ways. -/
theorem translatable_splitSeams_one (h : FitLabels n m (A ++ [a, b, 1] ++ B))
    (hab : a + b + 1 ≤ n) :
    Translatable k n m (A ++ [a + b + 1] ++ B) (splitRight A a b 1) (splitLeft A a b 1)
        (pieceCell k A (.coassoc a b 1) B) ∧
      Translatable k n m (A ++ [a + b + 1] ++ B) (splitLeft A a b 1) (splitRight A a b 1)
        (pieceCell k A (.assoc a b 1) B) := by
  have hL : FitLabels n m (A ++ [a, b] ++ 1 :: B) := by simpa using h
  have hR : FitLabels n m (A ++ [a] ++ [b, 1] ++ B) := by simpa using h
  have hL' : FitLabels n m (A ++ [a + b, 1] ++ B) := by simpa using hL.merge (by omega)
  have hR' : FitLabels n m (A ++ [a, b + 1] ++ B) := by simpa using hR.merge (by omega)
  have hT : FitLabels n m (A ++ [a + b + 1] ++ B) := by simpa using hL'.merge (by omega)
  have al := isWebAdjoint_mergeLeft (k := k) A a b 1 B hab
  have ar := isWebAdjoint_mergeRight (k := k) A a b 1 B hab
  rw [h.eraseZeros_eq, hT.eraseZeros_eq] at al ar
  obtain ⟨eD, eU⟩ := translatable_mergeSeams_one (k := k) h hab
  have a₁ := isWebAdjoint_merge (k := k) (n := n) A a b (1 :: B) (by omega)
  have a₂ := isWebAdjoint_merge (k := k) (n := n) A (a + b) 1 B hab
  have b₁ := isWebAdjoint_merge (k := k) (n := n) (A ++ [a]) b 1 B (by omega)
  have b₂ := isWebAdjoint_merge (k := k) (n := n) A a (b + 1) B (by omega)
  rw [hL.eraseZeros_eq, (hL.merge (by omega)).eraseZeros_eq] at a₁
  rw [hL'.eraseZeros_eq, hT.eraseZeros_eq] at a₂
  rw [hR.eraseZeros_eq, (hR.merge (by omega)).eraseZeros_eq] at b₁
  rw [hR'.eraseZeros_eq, (hR'.merge (by omega)).eraseZeros_eq, ← add_assoc] at b₂
  have zL := translatable_zip (k := k) hL (by omega)
  have zR := translatable_zip (k := k) hR (by omega)
  have zL' := translatable_zip (k := k) hL' hab
  have zR' := translatable_zip (k := k) hR' (by omega)
  have cL := translatable_cap (k := k) hL (by omega)
  have cR := translatable_cap (k := k) hR (by omega)
  have cL' := translatable_cap (k := k) hL' hab
  have cR' := translatable_cap (k := k) hR' (by omega)
  rw [← add_assoc] at cR'
  simp only [List.append_assoc, List.cons_append, List.nil_append]
    at h hab hL hR hL' hR' hT a₁ a₂ b₁ b₂ zL zR zL' zR' cL cR cL' cR' al ar eD eU ⊢
  have ηl : Translatable k n m _ [] (splitLeft A a b 1 ++ mergeLeft A a b 1)
      (mergeLeftUnit A a b 1 B k) := zL.unit_comp h a₁ a₂ zL'
  have ηr : Translatable k n m _ [] (splitRight A a b 1 ++ mergeRight A a b 1)
      (mergeRightUnit A a b 1 B k) := zR.unit_comp h b₁ b₂ zR'
  have εl : Translatable k n m _ (mergeLeft A a b 1 ++ splitLeft A a b 1) []
      (mergeLeftCounit A a b 1 B k) := cL.counit_comp hT a₁ a₂ cL'
  have εr : Translatable k n m _ (mergeRight A a b 1 ++ splitRight A a b 1) []
      (mergeRightCounit A a b 1 B k) := cR.counit_comp hT b₁ b₂ cR'
  have md := mergeCoassoc_mem (k := k) (n := n) A a b 1 B hab
  have mu := mergeAssoc_mem (k := k) (n := n) A a b 1 B hab
  have pd := pieceCell_coassoc_mem (k := k) (n := n) A a b 1 B
  have pu := pieceCell_assoc_mem (k := k) (n := n) A a b 1 B
  have pr := mergeCoassoc_pairing (k := k) (n := n) A a b 1 B hab
  have i₁ := mergeAssoc_mul_mergeCoassoc (k := k) (n := n) A a b 1 B hab
  have i₂ := assoc_mul_coassoc (k := k) (n := n) A a b 1 B hab
  simp only [List.append_assoc, List.cons_append, List.nil_append] at md mu pd pu pr i₁ i₂
  rw [h.eraseZeros_eq] at md mu i₁
  rw [hT.eraseZeros_eq] at pd pu pr i₂
  have ed := pr.eq_insert al ar pd
  have eu := (pr.symm_inverse al ar pd mu pu i₁ i₂).eq_insert ar al pu
  exact ⟨(Translatable.mate h al ar ηl εr md eD).congr hT ar.act_right al.act_right ed,
    (Translatable.mate h ar al ηr εl mu eU).congr hT al.act_right ar.act_right eu⟩

end FoamCat
