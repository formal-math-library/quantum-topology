/-
Dots on facets of any label are translatable.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.PieceExpansions
import Canon.Lemmas.FoamCategories.BulletClosed.BasicCells
import Canon.Lemmas.FoamCategories.Foam.Layers

/-!
# Dots

A facet of label `a + 1` carries a blister with edges `a` and `1`, through which a dot migrates.

* `FoamCat.TranslatableCell.zero`, `FoamCat.TranslatableCell.sum`: zero and finite sums.
* `FoamCat.translatableCell_dot`: dots on facets of any label are translatable.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- Zero. -/
theorem TranslatableCell.zero {s t : List ℕ} {x y : List WebStep} (h : FitLabels n m s)
    (hx : wordAct (webAct n) x (some s) = some t) (hy : wordAct (webAct n) y (some s) = some t) :
    TranslatableCell k n m s t x y (0 : FoamCell k) :=
  ⟨h, hx, hy, zero_mem _, Translatable.zero⟩

/-- Finite sums. -/
theorem TranslatableCell.sum {s t : List ℕ} {x y : List WebStep} (h : FitLabels n m s)
    (hx : wordAct (webAct n) x (some s) = some t) (hy : wordAct (webAct n) y (some s) = some t)
    {ι : Type*} (S : Finset ι) {ρ : ι → FoamCell k}
    (e : ∀ i ∈ S, TranslatableCell k n m s t x y (ρ i)) :
    TranslatableCell k n m s t x y (∑ i ∈ S, ρ i) :=
  Finset.sum_induction _ (TranslatableCell k n m s t x y) (fun _ _ => TranslatableCell.add)
    (.zero h hx hy) e

/-- The elementary symmetric functions on a facet with translatable dots. -/
theorem translatableCell_elemSymm_of_dots {A B : List ℕ} {a : ℕ}
    (h : FitLabels n m (A ++ [a] ++ B))
    (hd : ∀ j : Fin a, TranslatableCell k n m (A ++ [a] ++ B) (A ++ [a] ++ B) [] []
      (pieceCell k A (.dot a j) B)) (z : ℤ) :
    TranslatableCell k n m (A ++ [a] ++ B) (A ++ [a] ++ B) [] []
      (facetDecor k A a B (elemSymm k a z)) := by
  unfold elemSymm
  split_ifs
  · rw [facetDecor_one]
    exact .one h rfl
  · rw [facetDecor_X]
    exact hd _
  · rw [show facetDecor k A a B 0 = 0 by simp [facetDecor]]
    exact .zero h rfl rfl

/-- **A dot.** -/
theorem translatableCell_dot {a : ℕ} : ∀ {A B : List ℕ}, FitLabels n m (A ++ [a] ++ B) →
    ∀ j : Fin a, TranslatableCell k n m (A ++ [a] ++ B) (A ++ [a] ++ B) [] []
      (pieceCell k A (.dot a j) B) := by
  induction a with
  | zero => exact fun _ j => j.elim0
  | succ a ih =>
    intro A B h j
    rcases a.eq_zero_or_pos with rfl | ha
    · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact translatableCell_dot_one h
    have hab := (h.1 (a + 1) (by simp)).2
    have h' : FitLabels n m (A ++ [a, 1] ++ B) := h.of_split ha one_pos
    have hF : FitLabels n m (A ++ [a] ++ 1 :: B) := by simpa using h'
    have hG : FitLabels n m (A ++ [a] ++ [1] ++ B) := by simpa using h'
    have hS := (wordAct_vertex h' hab).2
    have hM := (wordAct_vertex h' hab).1
    have hMS := wordAct_append_of_eq hS hM
    have hT := h.eraseZeros_eq
    -- the parts
    have cup := translatableCell_cup_one (k := k) h' hab
    have cap := translatableCell_cap (k := k) h' hab
    have eF := translatableCell_elemSymm_of_dots hF (ih hF)
    have eG := translatableCell_elemSymm_of_dots (k := k) hG
      fun i => by rw [Subsingleton.elim i 0]; exact translatableCell_dot_one hG
    have eD := (translatableCell_dot_one (k := k) hG).pow a
    rw [show A ++ [a] ++ 1 :: B = A ++ [a, 1] ++ B by simp] at eF
    rw [show A ++ [a] ++ [1] ++ B = A ++ [a, 1] ++ B by simp] at eG eD
    have dots := eD.whisk h hS hM
    have mig : TranslatableCell k n m (A ++ [a + 1] ++ B) (A ++ [a + 1] ++ B)
        (mergeWord A a 1 ++ splitWord A a 1) (mergeWord A a 1 ++ splitWord A a 1)
        (∑ i ∈ Finset.range ((j : ℕ) + 2), whisk k (mergeWord A a 1) (splitWord A a 1)
          (facetDecor k A a (1 :: B) (elemSymm k a i) *
            facetDecor k (A ++ [a]) 1 B (elemSymm k 1 ((j : ℕ) + 1 - (i : ℤ))))) :=
      .sum h hMS hMS _ fun i _ => by simpa using ((eF i).mul (eG _)).whisk h hS hM
    simp only [List.nil_append] at dots
    refine (((cup.mul mig).mul dots).mul cap).congr ?_
    -- the dot enters the blister
    have mρ : pieceCell k A (.dot (a + 1) j) B ∈
        foamCells k n (some (A ++ [a + 1] ++ B)) [] [] := by
      rw [← hT]
      exact pieceCell_dot_mem _ _ _ _
    have eb := (thinBlister_eq (k := k) A a B hab).symm
    rw [hT] at eb
    have e₁ := FoamEq.mul_left mρ eb
    have e₂ := FoamEq.exchange mρ (wordAct_nil _) cup.mem
    have e₃ := (dot_migration (k := k) (n := n) A B a 1 j).whisk
      (o := some (A ++ [a + 1] ++ B)) (mergeWord A a 1) [] (by rw [hT]; rfl)
      (X := mergeWord A a 1 ++ splitWord A a 1) (Y := mergeWord A a 1 ++ splitWord A a 1)
      (by simp) (by simp)
    simp only [whisk_nil, List.append_nil] at e₂
    simp only [map_sum, whisk_whisk, facetDecor_X, List.append_nil] at e₃
    have e₄ := (e₂.symm.trans (FoamEq.mul_left cup.mem e₃)).mul_right
      (mul_mem_cells dots.mem cap.mem)
    simp only [thinBlister, mul_one, mul_assoc] at e₁ e₄ ⊢
    exact e₁.trans e₄

end FoamCat
