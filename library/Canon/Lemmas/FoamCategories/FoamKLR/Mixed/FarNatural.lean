/-
Foams commute with crossings of distant colours.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarColour

/-!
# Foams commute with crossings of distant colours

A foam between two webs of two rungs each, with a rung of a distant colour to one side, passes
the two crossings with this rung: the braid relation with a distant colour is the instance where
the foam is a crossing.

* `FoamCat.slideWords_eRung`: the slide of a rung between further labels is a crossing.
* `FoamCat.slideWords_two_rungs`, `FoamCat.slideWords_rung_two`: the slide of two rungs past
  one, and of one past two, is two crossings.
* `FoamCat.crossFarFoam_natural_left`, `FoamCat.crossFarFoam_natural_right`: foams pass them.
* `FoamCat.FoamEq.turn_outer`: the braid relation with the distant colour in the middle follows.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The braid square of three crossings with an inverse pair on either side. -/
theorem FoamEq.turn_outer {o : Option (List ℕ)} {x x₁ x₂ x₃ y₀ z : List WebStep}
    {S S' A B C C' T U : FoamCell k} (hA : A ∈ foamCells k n o x x₂)
    (hS' : S' ∈ foamCells k n o x₁ x) (hB : B ∈ foamCells k n o x₂ y₀)
    (hT : T ∈ foamCells k n o x₁ x₃) (hU : U ∈ foamCells k n o x₃ z)
    (hC' : C' ∈ foamCells k n o z y₀) (hS : FoamEq k n o x₁ x₁ (S' * S) 1)
    (hC : FoamEq k n o y₀ y₀ (C * C') 1) (h : FoamEq k n o x z (A * (B * C)) (S * (T * U))) :
    FoamEq k n o x₁ y₀ (S' * (A * B)) (T * (U * C')) := by
  have e₁ := (FoamEq.mul_left hS' h).mul_right hC'
  have e₂ := FoamEq.mul_left (mul_mem_cells hS' (mul_mem_cells hA hB)) hC
  have e₃ := hS.mul_right (mul_mem_cells hT (mul_mem_cells hU hC'))
  simp only [mul_one, one_mul, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₂.symm.trans (e₁.trans e₃)

/-- A rung is placed by the number of edges to its left. -/
theorem eRung_eq_of_length {A A' : List ℕ} (c d : ℕ)
    (h : (eraseZeros A).length = (eraseZeros A').length) : eRung A c d 1 = eRung A' c d 1 := by
  rw [← A.append_nil, ← A'.append_nil, ← eRung_map_shift A [], ← eRung_map_shift A' [], h]

/-- The slide of a rung past another one, both between further labels. -/
theorem slideWords_eRung {p q : List ℕ} {a b c d : ℕ} (ha : a + 1 ≤ n) (hc : c + 1 ≤ n)
    (L A B M C D R : List ℕ) (hp : p = eraseZeros (A ++ [a, b + 1] ++ B))
    (hq : q = eraseZeros (C ++ [c, d + 1] ++ D)) :
    FoamEq k n (some (eraseZeros (L ++ A ++ [a, b + 1] ++ (B ++ M ++ C) ++ [c, d + 1] ++ (D ++ R))))
      (eRung (L ++ A) a b 1 ++ eRung (L ++ A ++ [a, b + 1] ++ (B ++ M ++ C)) c d 1)
      (eRung (L ++ A ++ [a + 1, b] ++ (B ++ M ++ C)) c d 1 ++ eRung (L ++ A) a b 1)
      (slideWords k n (eraseZeros L) (eRung A a b 1) p (eraseZeros M) (eraseZeros R)
        (eRung C c d 1) q)
      (crossFarFoam k (L ++ A) a b c d (D ++ R) (B ++ M ++ C)) := by
  have h := crossFarFoam_eq (k := k) (L ++ A) a b (B ++ M ++ C) c d (D ++ R) ha hc
  have hA := eRung_map_shift A [] a b
  have hC := eRung_map_shift C [] c d
  rw [List.append_nil] at hA hC
  subst hp hq
  have e : slideWords k n (eraseZeros L) (eRung A a b 1) (eraseZeros (A ++ [a, b + 1] ++ B))
      (eraseZeros M) (eraseZeros R) (eRung C c d 1) (eraseZeros (C ++ [c, d + 1] ++ D)) =
      slideWords k n (eraseZeros (L ++ A)) (eRung [] a b 1) (eraseZeros [a, b + 1])
        (eraseZeros (B ++ M ++ C)) (eraseZeros (D ++ R)) (eRung [] c d 1)
        (eraseZeros [c, d + 1]) := by
    rw [← hA, ← hC]
    have wa := eRung_act (n := n) [] a b [] ha
    have wc := eRung_act (n := n) [] c d [] hc
    simp only [List.nil_append, List.append_nil] at wa wc
    simp only [eraseZeros_append]
    rw [slideWords_shift_left (eraseZeros L) wa,
      slideWords_shift_right (eraseZeros L ++ eraseZeros A) wa wc]
  rw [e]
  exact h

/-- The slide of two rungs past one is two crossings. -/
theorem slideWords_two_rungs {P : List ℕ} {a₁ b₁ a₂ b₂ c d : ℕ} (L A₁ B₁ A₂ B₂ K R : List ℕ)
    (ha₁ : a₁ + 1 ≤ n) (ha₂ : a₂ + 1 ≤ n) (hc : c + 1 ≤ n)
    (hP : eraseZeros P = eraseZeros (A₂ ++ [a₂, b₂ + 1] ++ B₂))
    (h₁₂ : eraseZeros (A₂ ++ [a₂ + 1, b₂] ++ B₂) = eraseZeros (A₁ ++ [a₁, b₁ + 1] ++ B₁)) :
    FoamEq k n (some (eraseZeros (L ++ P ++ K ++ [c, d + 1] ++ R)))
      (eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₂) a₂ b₂ 1 ++ eRung (L ++ P ++ K) c d 1)
      (eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1 ++
        (eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₂) a₂ b₂ 1))
      (slideWords k n (eraseZeros L) (eRung A₁ a₁ b₁ 1 ++ eRung A₂ a₂ b₂ 1) (eraseZeros P)
        (eraseZeros K) (eraseZeros R) (eRung [] c d 1) (eraseZeros [c, d + 1]))
      (whisk k (eRung (L ++ A₁) a₁ b₁ 1) []
          (crossFarFoam k (L ++ A₂) a₂ b₂ c d R (B₂ ++ K)) *
        whisk k [] (eRung (L ++ A₂) a₂ b₂ 1)
          (crossFarFoam k (L ++ A₁) a₁ b₁ c d R (B₁ ++ K))) := by
  have w₂ := eRung_act (n := n) A₂ a₂ b₂ B₂ ha₂
  have w₁ := eRung_act (n := n) A₁ a₁ b₁ B₁ ha₁
  rw [← hP] at w₂
  rw [← h₁₂] at w₁
  rw [slideWords_append_left (eraseZeros L) _ _ w₂ w₁]
  have e₂ := slideWords_eRung (k := k) ha₂ hc L A₂ B₂ K [] [] R hP
    (q := eraseZeros [c, d + 1]) (d := d) rfl
  have e₁ := slideWords_eRung (k := k) ha₁ hc L A₁ B₁ K [] [] R h₁₂
    (q := eraseZeros [c, d + 1]) (d := d) rfl
  have hst : wordAct (webAct n) (eRung (L ++ A₂) a₂ b₂ 1)
      (some (eraseZeros (L ++ P ++ K ++ [c, d + 1] ++ R))) =
      some (eraseZeros (L ++ A₁ ++ [a₁, b₁ + 1] ++ (B₁ ++ K) ++ [c, d + 1] ++ R)) := by
    have := eRung_act (n := n) (L ++ A₂) a₂ b₂ (B₂ ++ K ++ [c, d + 1] ++ R) ha₂
    have h₁ := congrArg (fun t => eraseZeros L ++ t ++ eraseZeros (K ++ [c, d + 1] ++ R)) hP
    have h₂ := congrArg (fun t => eraseZeros L ++ t ++ eraseZeros (K ++ [c, d + 1] ++ R)) h₁₂
    simp only [eraseZeros_append, List.append_assoc] at h₁ h₂ this ⊢
    rw [h₁, this, h₂]
  have h₁ := congrArg (fun t => eraseZeros L ++ t ++ eraseZeros (K ++ [c, d + 1] ++ R)) hP
  have hlen₁ := congrArg (fun t => (eraseZeros L ++ t ++ eraseZeros K).length) hP
  have hlen₂ := congrArg (fun t => (eraseZeros L ++ t ++ eraseZeros K).length) h₁₂
  simp only [eraseZeros_append, List.append_assoc, List.length_append] at h₁ hlen₁ hlen₂
  have hlo : eRung (L ++ P ++ K) c d 1 =
      eRung (L ++ A₂ ++ [a₂, b₂ + 1] ++ (B₂ ++ K ++ [])) c d 1 :=
    eRung_eq_of_length c d (by simpa only [eraseZeros_append, eraseZeros_nil, List.append_assoc,
      List.append_nil, List.length_append] using hlen₁)
  have hmid : eRung (L ++ A₁ ++ [a₁, b₁ + 1] ++ B₁ ++ K) c d 1 =
      eRung (L ++ A₂ ++ [a₂ + 1, b₂] ++ (B₂ ++ K ++ [])) c d 1 :=
    eRung_eq_of_length c d (by simpa only [eraseZeros_append, eraseZeros_nil, List.append_assoc,
      List.append_nil, List.length_append] using hlen₂.symm)
  have f₂ := e₂.whisk (eRung (L ++ A₁) a₁ b₁ 1) []
    (o := some (eraseZeros (L ++ P ++ K ++ [c, d + 1] ++ R)))
    (by simp only [wordAct_nil, eraseZeros_append, List.append_assoc, List.nil_append, h₁])
    (X := eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₂) a₂ b₂ 1 ++ eRung (L ++ P ++ K) c d 1)
    (Y := eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₁ ++ [a₁, b₁ + 1] ++ B₁ ++ K) c d 1 ++
      eRung (L ++ A₂) a₂ b₂ 1)
    (by rw [hlo]; simp)
    (by rw [hmid]; simp)
  have f₁ := e₁.whisk [] (eRung (L ++ A₂) a₂ b₂ 1) (hst.trans (by simp))
    (X := eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₁ ++ [a₁, b₁ + 1] ++ B₁ ++ K) c d 1 ++
      eRung (L ++ A₂) a₂ b₂ 1)
    (Y := eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1 ++
      (eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₂) a₂ b₂ 1))
    (by simp) (by simp)
  have g₁ := e₁.symm.mem_cells
    (by simpa [farWeb, farWeb'] using
      (crossFar_mem (k := k) (L ++ A₁) a₁ b₁ c d (B₁ ++ K) R ha₁ hc).1)
  have m₁ := whisk_mem (k := k) [] (eRung (L ++ A₂) a₂ b₂ 1) g₁ (hst.trans (by simp))
    (X := eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₁ ++ [a₁, b₁ + 1] ++ B₁ ++ K) c d 1 ++
      eRung (L ++ A₂) a₂ b₂ 1)
    (Y := eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1 ++
      (eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₂) a₂ b₂ 1))
    (by simp) (by simp)
  have g₂ := e₂.symm.mem_cells
    (by simpa [farWeb, farWeb'] using
      (crossFar_mem (k := k) (L ++ A₂) a₂ b₂ c d (B₂ ++ K) R ha₂ hc).1)
  have m₂ := f₂.mem_cells (whisk_mem (k := k) (eRung (L ++ A₁) a₁ b₁ 1) [] g₂
    (by simp only [wordAct_nil, eraseZeros_append, List.append_assoc, List.nil_append, h₁])
    (by rw [hlo]; simp)
    (by rw [hmid]; simp))
  simpa [map_mul, whisk_whisk, mul_assoc, ← List.length_append, ← eraseZeros_append,
    eRung_map_shift] using (f₂.mul_right m₁).trans (FoamEq.mul_left m₂ f₁)

/-- The slide of one rung past two is two crossings. -/
theorem slideWords_rung_two {P : List ℕ} {a₁ b₁ a₂ b₂ c d : ℕ} (L A₁ B₁ A₂ B₂ K R : List ℕ)
    (ha₁ : a₁ + 1 ≤ n) (ha₂ : a₂ + 1 ≤ n) (hc : c + 1 ≤ n)
    (hP : eraseZeros P = eraseZeros (A₂ ++ [a₂, b₂ + 1] ++ B₂))
    (h₁₂ : eraseZeros (A₂ ++ [a₂ + 1, b₂] ++ B₂) = eraseZeros (A₁ ++ [a₁, b₁ + 1] ++ B₁)) :
    FoamEq k n (some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R)))
      (eRung L c d 1 ++ (eRung (L ++ [c, d + 1] ++ K ++ A₁) a₁ b₁ 1 ++
        eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1))
      (eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1 ++
        eRung (L ++ [c + 1, d] ++ K ++ A₂) a₂ b₂ 1 ++ eRung L c d 1)
      (slideWords k n (eraseZeros L) (eRung [] c d 1) (eraseZeros [c, d + 1]) (eraseZeros K)
        (eraseZeros R) (eRung A₁ a₁ b₁ 1 ++ eRung A₂ a₂ b₂ 1) (eraseZeros P))
      (whisk k [] (eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1)
          (crossFarFoam k L c d a₁ b₁ (B₁ ++ R) (K ++ A₁)) *
        whisk k (eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1) []
          (crossFarFoam k L c d a₂ b₂ (B₂ ++ R) (K ++ A₂))) := by
  have w₂ := eRung_act (n := n) A₂ a₂ b₂ B₂ ha₂
  have w₁ := eRung_act (n := n) A₁ a₁ b₁ B₁ ha₁
  rw [← hP] at w₂
  rw [← h₁₂] at w₁
  have wz := eRung_act (n := n) [] c d [] hc
  simp only [List.nil_append, List.append_nil] at wz
  have e := slideWords_append_right (k := k) (M := eraseZeros K) (R := eraseZeros R)
    (eraseZeros L) wz w₂ w₁
  have e₂ := slideWords_eRung (k := k) hc ha₂ L [] [] K A₂ B₂ R (p := eraseZeros [c, d + 1])
    rfl hP
  have e₁ := slideWords_eRung (k := k) hc ha₁ L [] [] K A₁ B₁ R (p := eraseZeros [c, d + 1])
    rfl h₁₂
  have h₂ := congrArg (fun t => eraseZeros (L ++ [c, d + 1] ++ K) ++ t ++ eraseZeros R) hP
  have h₃ := congrArg (fun t => eraseZeros (L ++ [c, d + 1] ++ K) ++ t ++ eraseZeros R) h₁₂
  simp only [eraseZeros_append, List.append_assoc] at h₂ h₃
  have hst : wordAct (webAct n) (eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1)
      (some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R))) =
      some (eraseZeros (L ++ [] ++ [c, d + 1] ++ ([] ++ K ++ A₁) ++ [a₁, b₁ + 1] ++
        (B₁ ++ R))) := by
    have := eRung_act (n := n) (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ (B₂ ++ R) ha₂
    simp only [eraseZeros_append, List.nil_append, List.append_assoc] at this ⊢
    rw [h₂, this, h₃]
  have g₁ := e₁.symm.mem_cells
    (by simpa [farWeb, farWeb'] using
      (crossFar_mem (k := k) L c d a₁ b₁ (K ++ A₁) (B₁ ++ R) hc ha₁).1)
  have g₂ := e₂.symm.mem_cells
    (by simpa [farWeb, farWeb'] using
      (crossFar_mem (k := k) L c d a₂ b₂ (K ++ A₂) (B₂ ++ R) hc ha₂).1)
  have f₁ := e₁.whisk [] (eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1) hst
    (X := eRung L c d 1 ++ (eRung (L ++ [c, d + 1] ++ K ++ A₁) a₁ b₁ 1 ++
      eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1))
    (Y := eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1 ++
      eRung L c d 1 ++ eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1) (by simp) (by simp)
  have f₂ := e₂.whisk (eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1) []
    (o := some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R)))
    (X := eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1 ++
      eRung L c d 1 ++ eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1)
    (Y := eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1 ++
      eRung (L ++ [c + 1, d] ++ K ++ A₂) a₂ b₂ 1 ++ eRung L c d 1)
    (by simp only [wordAct_nil, eraseZeros_append, List.nil_append, List.append_assoc, h₂])
    (by simp) (by simp)
  have m₁ := f₁.mem_cells (whisk_mem (k := k) [] (eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1) g₁
    hst (by simp) (by simp))
  have m₂ := whisk_mem (k := k) (eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1) [] g₂
    (o := some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R)))
    (X := eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1 ++
      eRung L c d 1 ++ eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1)
    (Y := eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1 ++
      eRung (L ++ [c + 1, d] ++ K ++ A₂) a₂ b₂ 1 ++ eRung L c d 1)
    (by simp only [wordAct_nil, eraseZeros_append, List.nil_append, List.append_assoc, h₂])
    (by simp) (by simp)
  simp only [← List.length_append, ← eraseZeros_append, eRung_map_shift, List.nil_append,
    List.append_nil, List.map_append, List.append_assoc] at e f₁ f₂ m₁ m₂ ⊢
  exact e.trans ((f₁.mul_right m₂).trans (FoamEq.mul_left m₁ f₂))

/-- A foam between two webs of two rungs passes the crossings with a rung of a distant colour to
its right. -/
theorem crossFarFoam_natural_left {P : List ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c d : ℕ} {σ : FoamCell k}
    (L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ K R : List ℕ)
    (ha₁ : a₁ + 1 ≤ n) (ha₂ : a₂ + 1 ≤ n) (ha₃ : a₃ + 1 ≤ n) (ha₄ : a₄ + 1 ≤ n) (hc : c + 1 ≤ n)
    (hP : eraseZeros P = eraseZeros (A₂ ++ [a₂, b₂ + 1] ++ B₂))
    (h₁₂ : eraseZeros (A₂ ++ [a₂ + 1, b₂] ++ B₂) = eraseZeros (A₁ ++ [a₁, b₁ + 1] ++ B₁))
    (hP' : eraseZeros P = eraseZeros (A₄ ++ [a₄, b₄ + 1] ++ B₄))
    (h₃₄ : eraseZeros (A₄ ++ [a₄ + 1, b₄] ++ B₄) = eraseZeros (A₃ ++ [a₃, b₃ + 1] ++ B₃))
    (he : eraseZeros (A₁ ++ [a₁ + 1, b₁] ++ B₁) = eraseZeros (A₃ ++ [a₃ + 1, b₃] ++ B₃))
    (hσ : σ ∈ foamCells k n (some (eraseZeros P)) (eRung A₁ a₁ b₁ 1 ++ eRung A₂ a₂ b₂ 1)
      (eRung A₃ a₃ b₃ 1 ++ eRung A₄ a₄ b₄ 1)) :
    FoamEq k n (some (eraseZeros (L ++ P ++ K ++ [c, d + 1] ++ R)))
      (eRung (L ++ A₁) a₁ b₁ 1 ++ eRung (L ++ A₂) a₂ b₂ 1 ++ eRung (L ++ P ++ K) c d 1)
      (eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1 ++
        (eRung (L ++ A₃) a₃ b₃ 1 ++ eRung (L ++ A₄) a₄ b₄ 1))
      (whisk k [] (eRung (L ++ P ++ K) c d 1)
          (sheeted k (eraseZeros L) (eraseZeros (K ++ [c + 1, d] ++ R)) σ) *
        (whisk k (eRung (L ++ A₃) a₃ b₃ 1) []
            (crossFarFoam k (L ++ A₄) a₄ b₄ c d R (B₄ ++ K)) *
          whisk k [] (eRung (L ++ A₄) a₄ b₄ 1)
            (crossFarFoam k (L ++ A₃) a₃ b₃ c d R (B₃ ++ K))))
      (whisk k (eRung (L ++ A₁) a₁ b₁ 1) []
          (crossFarFoam k (L ++ A₂) a₂ b₂ c d R (B₂ ++ K)) *
        whisk k [] (eRung (L ++ A₂) a₂ b₂ 1)
          (crossFarFoam k (L ++ A₁) a₁ b₁ c d R (B₁ ++ K)) *
        whisk k (eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1) []
          (sheeted k (eraseZeros L) (eraseZeros (K ++ [c, d + 1] ++ R)) σ)) := by
  have w₂ := eRung_act (n := n) A₂ a₂ b₂ B₂ ha₂
  have w₁ := eRung_act (n := n) A₁ a₁ b₁ B₁ ha₁
  have w₄ := eRung_act (n := n) A₄ a₄ b₄ B₄ ha₄
  have w₃ := eRung_act (n := n) A₃ a₃ b₃ B₃ ha₃
  rw [← hP] at w₂
  rw [← h₁₂] at w₁
  rw [← hP'] at w₄
  rw [← h₃₄, ← he] at w₃
  have ww := wordAct_append_of_eq w₂ w₁
  have wy := wordAct_append_of_eq w₄ w₃
  have wz := eRung_act (n := n) [] c d [] hc
  have nat := slideWords_natural_left (k := k) (M := eraseZeros K) (R := eraseZeros R)
    (eraseZeros L) ww wy wz hσ
  have ew := slideWords_two_rungs (k := k) (d := d) L A₁ B₁ A₂ B₂ K R ha₁ ha₂ hc hP h₁₂
  have ey := slideWords_two_rungs (k := k) (d := d) L A₃ B₃ A₄ B₄ K R ha₃ ha₄ hc hP' h₃₄
  have hcy : eRung (L ++ A₃ ++ [a₃ + 1, b₃] ++ B₃ ++ K) c d 1 =
      eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1 := eRung_eq_of_length c d (by
    simpa only [eraseZeros_append, List.append_assoc, List.length_append] using
      (congrArg (fun t => (eraseZeros L ++ t ++ eraseZeros K).length) he).symm)
  have m₁ := whisk_mem (k := k) [] (eRung (L ++ P ++ K) c d 1)
    (sheeted_mem (eraseZeros L) (eraseZeros (K ++ [c + 1, d] ++ R)) ww hσ)
    (o := some (eraseZeros (L ++ P ++ K ++ [c, d + 1] ++ R)))
    (by simpa [eraseZeros_append] using eRung_act (n := n) (L ++ P ++ K) c d R hc) rfl rfl
  have m₂ := whisk_mem (k := k) (eRung (L ++ A₁ ++ [a₁ + 1, b₁] ++ B₁ ++ K) c d 1) []
    (sheeted_mem (eraseZeros L) (eraseZeros (K ++ [c, d + 1] ++ R)) ww hσ)
    (o := some (eraseZeros (L ++ P ++ K ++ [c, d + 1] ++ R)))
    (by simp [eraseZeros_append]) rfl rfl
  rw [hcy] at ey
  simp only [← List.length_append, ← eraseZeros_append, eRung_map_shift, List.nil_append,
    List.append_nil, List.map_append, List.append_assoc] at nat ew ey m₁ m₂ ⊢
  exact ((FoamEq.mul_left m₁ ey).symm.trans nat).trans (ew.mul_right m₂)

/-- A foam between two webs of two rungs passes the crossings with a rung of a distant colour to
its left. -/
theorem crossFarFoam_natural_right {P : List ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c d : ℕ}
    {σ : FoamCell k} (L A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ K R : List ℕ)
    (ha₁ : a₁ + 1 ≤ n) (ha₂ : a₂ + 1 ≤ n) (ha₃ : a₃ + 1 ≤ n) (ha₄ : a₄ + 1 ≤ n) (hc : c + 1 ≤ n)
    (hP : eraseZeros P = eraseZeros (A₂ ++ [a₂, b₂ + 1] ++ B₂))
    (h₁₂ : eraseZeros (A₂ ++ [a₂ + 1, b₂] ++ B₂) = eraseZeros (A₁ ++ [a₁, b₁ + 1] ++ B₁))
    (hP' : eraseZeros P = eraseZeros (A₄ ++ [a₄, b₄ + 1] ++ B₄))
    (h₃₄ : eraseZeros (A₄ ++ [a₄ + 1, b₄] ++ B₄) = eraseZeros (A₃ ++ [a₃, b₃ + 1] ++ B₃))
    (he : eraseZeros (A₁ ++ [a₁ + 1, b₁] ++ B₁) = eraseZeros (A₃ ++ [a₃ + 1, b₃] ++ B₃))
    (hσ : σ ∈ foamCells k n (some (eraseZeros P)) (eRung A₁ a₁ b₁ 1 ++ eRung A₂ a₂ b₂ 1)
      (eRung A₃ a₃ b₃ 1 ++ eRung A₄ a₄ b₄ 1)) :
    FoamEq k n (some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R)))
      (eRung L c d 1 ++ (eRung (L ++ [c, d + 1] ++ K ++ A₁) a₁ b₁ 1 ++
        eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1))
      (eRung (L ++ [c + 1, d] ++ K ++ A₃) a₃ b₃ 1 ++
        eRung (L ++ [c + 1, d] ++ K ++ A₄) a₄ b₄ 1 ++ eRung L c d 1)
      (whisk k (eRung L c d 1) []
          (sheeted k (eraseZeros (L ++ [c, d + 1] ++ K)) (eraseZeros R) σ) *
        (whisk k [] (eRung (L ++ [c, d + 1] ++ K ++ A₄) a₄ b₄ 1)
            (crossFarFoam k L c d a₃ b₃ (B₃ ++ R) (K ++ A₃)) *
          whisk k (eRung (L ++ [c + 1, d] ++ K ++ A₃) a₃ b₃ 1) []
            (crossFarFoam k L c d a₄ b₄ (B₄ ++ R) (K ++ A₄))))
      (whisk k [] (eRung (L ++ [c, d + 1] ++ K ++ A₂) a₂ b₂ 1)
          (crossFarFoam k L c d a₁ b₁ (B₁ ++ R) (K ++ A₁)) *
        whisk k (eRung (L ++ [c + 1, d] ++ K ++ A₁) a₁ b₁ 1) []
          (crossFarFoam k L c d a₂ b₂ (B₂ ++ R) (K ++ A₂)) *
        whisk k [] (eRung L c d 1)
          (sheeted k (eraseZeros (L ++ [c + 1, d] ++ K)) (eraseZeros R) σ)) := by
  have w₂ := eRung_act (n := n) A₂ a₂ b₂ B₂ ha₂
  have w₁ := eRung_act (n := n) A₁ a₁ b₁ B₁ ha₁
  have w₄ := eRung_act (n := n) A₄ a₄ b₄ B₄ ha₄
  have w₃ := eRung_act (n := n) A₃ a₃ b₃ B₃ ha₃
  rw [← hP] at w₂
  rw [← h₁₂] at w₁
  rw [← hP'] at w₄
  rw [← h₃₄, ← he] at w₃
  have ww := wordAct_append_of_eq w₂ w₁
  have wy := wordAct_append_of_eq w₄ w₃
  have wz := eRung_act (n := n) [] c d [] hc
  simp only [List.nil_append, List.append_nil] at wz
  have nat := slideWords_natural_right (k := k) (M := eraseZeros K) (R := eraseZeros R)
    (eraseZeros L) wz ww wy hσ
  have ew := slideWords_rung_two (k := k) (d := d) L A₁ B₁ A₂ B₂ K R ha₁ ha₂ hc hP h₁₂
  have ey := slideWords_rung_two (k := k) (d := d) L A₃ B₃ A₄ B₄ K R ha₃ ha₄ hc hP' h₃₄
  have m₁ := whisk_mem (k := k) (eRung L c d 1) []
    (sheeted_mem (eraseZeros (L ++ [c, d + 1] ++ K)) (eraseZeros R) ww hσ)
    (o := some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R)))
    (by simp only [wordAct_nil, eraseZeros_append, List.append_assoc]) rfl rfl
  have m₂ := whisk_mem (k := k) [] (eRung L c d 1)
    (sheeted_mem (eraseZeros (L ++ [c + 1, d] ++ K)) (eraseZeros R) ww hσ)
    (o := some (eraseZeros (L ++ [c, d + 1] ++ K ++ P ++ R)))
    (by simpa only [eraseZeros_append, List.append_assoc] using
      eRung_act (n := n) L c d (K ++ P ++ R) hc) rfl rfl
  simp only [← List.length_append, ← eraseZeros_append, eRung_map_shift, List.nil_append,
    List.append_nil, List.map_append, List.append_assoc] at nat ew ey m₁ m₂ ⊢
  exact ((FoamEq.mul_left m₁ ey).symm.trans nat).trans (ew.mul_right m₂)

end FoamCat
