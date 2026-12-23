/-
Nested blisters and their reassociation.
-/
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# Nested blisters

A blister is a digon that is cupped, decorated and capped. Its decorations commute, what passes
its split leaves it, and a blister on an edge of a blister may be moved to the other edge by the
seam crossings.

* `FoamCat.blisterFoam`, `FoamCat.blisterFoam_mem`, `FoamCat.FoamEq.blisterFoam`: blisters.
* `FoamCat.FoamEq.decor_comm`: decorations of a sequence of facets commute.
* `FoamCat.blisterFoam_mul_out`: a decoration leaves a blister.
* `FoamCat.blisterFoam_reassoc`: nested blisters reassociate.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- Decorations of a sequence of facets commute. -/
theorem FoamEq.decor_comm {o : Option (List ℕ)} {A B : FoamCell k}
    (hA : A ∈ foamCells k n o [] []) (hB : B ∈ foamCells k n o [] []) :
    FoamEq k n o [] [] (A * B) (B * A) := by
  simpa using FoamEq.exchange hB (wordAct_nil _) hA

/-- A digon that is cupped, decorated by `X` and capped. -/
noncomputable def blisterFoam (L : List ℕ) (a b : ℕ) (R : List ℕ) (X : FoamCell k) : FoamCell k :=
  pieceCell k L (.cup a b) R * whisk k (mergeWord L a b) (splitWord L a b) X *
    pieceCell k L (.cap a b) R

variable {L : List ℕ} {a b : ℕ} {R : List ℕ} {X X' : FoamCell k}

/-- A decoration inside a digon. -/
theorem digonDecor_mem (hX : X ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] []) :
    whisk k (mergeWord L a b) (splitWord L a b) X ∈
      foamCells k n (some (eraseZeros (L ++ [a + b] ++ R)))
        (mergeWord L a b ++ splitWord L a b) (mergeWord L a b ++ splitWord L a b) :=
  whisk_mem _ _ hX (wordAct_splitWord L a b R) (by simp) (by simp)

/-- A blister is a decoration of the thick facet. -/
theorem blisterFoam_mem (h : a + b ≤ n)
    (hX : X ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] []) :
    blisterFoam L a b R X ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R))) [] [] :=
  mul_mem_cells (mul_mem_cells (pieceCell_cup_mem L a b R h) (digonDecor_mem hX))
    (pieceCell_cap_mem L a b R h)

/-- Equal decorations give equal blisters. -/
theorem FoamEq.blisterFoam (h : a + b ≤ n)
    (hX : FoamEq k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [] X X') :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] [] (blisterFoam L a b R X)
      (blisterFoam L a b R X') :=
  (FoamEq.mul_left (pieceCell_cup_mem L a b R h) (hX.whisk (mergeWord L a b) (splitWord L a b)
    (wordAct_splitWord L a b R) (by simp) (by simp))).mul_right (pieceCell_cap_mem L a b R h)

/-- The empty blister. -/
theorem blisterFoam_zero : blisterFoam L a b R (0 : FoamCell k) = 0 := by
  simp [blisterFoam]

/-- Blisters are linear in the decoration. -/
theorem blisterFoam_smul (r : k) :
    blisterFoam L a b R (r • X) = r • blisterFoam L a b R X := by
  simp [blisterFoam]

/-- Blisters are linear in the decoration. -/
theorem blisterFoam_sum {ι : Type*} (s : Finset ι) (f : ι → FoamCell k) :
    blisterFoam L a b R (∑ i ∈ s, f i) = ∑ i ∈ s, blisterFoam L a b R (f i) := by
  simp [blisterFoam, Finset.mul_sum, Finset.sum_mul]

/-- A decoration that passes the split leaves the blister. -/
theorem blisterFoam_mul_out {E E' : FoamCell k} (h : a + b ≤ n)
    (hX : X ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [])
    (hE : E ∈ foamCells k n (some (eraseZeros (L ++ [a + b] ++ R))) [] [])
    (hpass : FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b)
      (whisk k (splitWord L a b) [] E) (whisk k [] (splitWord L a b) E')) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
      (blisterFoam L a b R (X * E')) (blisterFoam L a b R X * E) := by
  set o := some (eraseZeros (L ++ [a + b] ++ R))
  set M := mergeWord L a b
  set S := splitWord L a b
  have hcup := pieceCell_cup_mem (k := k) L a b R h
  have hcap := pieceCell_cap_mem (k := k) L a b R h
  have h₁ := hpass.symm.whisk M [] rfl (X := M ++ S) (Y := M ++ S) (by simp) (by simp)
  have h₂ : FoamEq k n o (M ++ S) []
      (pieceCell k L (.cap a b) R * E)
      (whisk k (M ++ S) [] E * pieceCell k L (.cap a b) R) := by
    simpa using FoamEq.exchange hE (wordAct_nil _) hcap
  simp only [whisk_whisk, List.append_nil] at h₁
  have e := (FoamEq.mul_left (mul_mem_cells hcup (digonDecor_mem hX))
    ((h₁.mul_right hcap).trans h₂.symm))
  simp only [blisterFoam, map_mul, mul_assoc] at e ⊢
  exact e

/-- The unit of adjoint webs followed by a mate is the unit of the other pair under the foam. -/
theorem unit_mul_whisk_foamMate {o o' : Option (List ℕ)} {S₁ S₂ M₁ M₂ : List WebStep}
    {η₁ η₂ ε₁ ε₂ σ : FoamCell k} (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hσ : σ ∈ foamCells k n o S₁ S₂) :
    FoamEq k n o [] (M₁ ++ S₂) (η₂ * whisk k [] S₂ (foamMate M₁ M₂ η₁ ε₂ σ))
      (η₁ * whisk k M₁ [] σ) := by
  have hB : η₁ * whisk k M₁ [] σ ∈ foamCells k n o [] (M₁ ++ S₂) :=
    mul_mem_cells (y := M₁ ++ S₁) h₁.unit_mem (whisk_mem _ _ hσ rfl (by simp) (by simp))
  have hx : FoamEq k n o ([] ++ []) ((M₁ ++ S₂) ++ (M₂ ++ S₂))
      (whisk k [] [] (η₁ * whisk k M₁ [] σ) * whisk k (M₁ ++ S₂) [] η₂)
      (whisk k [] [] η₂ * whisk k [] (M₂ ++ S₂) (η₁ * whisk k M₁ [] σ)) :=
    FoamEq.exchange h₂.unit_mem rfl hB
  have hz := h₂.zigzag_left.whisk M₁ [] rfl (X := M₁ ++ S₂) (Y := M₁ ++ S₂) (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have mε : whisk k M₁ S₂ ε₂ ∈ foamCells k n o (M₁ ++ S₂ ++ (M₂ ++ S₂)) (M₁ ++ S₂) :=
    whisk_mem _ _ h₂.counit_mem h₂.act_left (by simp) (by simp)
  have e₁ := hx.symm.mul_right mε
  have e₂ := FoamEq.mul_left hB hz
  simp only [foamMate, map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    mul_one, mul_assoc] at e₁ e₂ ⊢
  exact e₁.trans e₂

variable {c : ℕ}

/-- The nested unit on the left edge goes to the one on the right edge. -/
theorem splitLeftUnit_seams (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c] ++ R))) []
      (mergeRight L a b c ++ splitRight L a b c)
      (splitLeftUnit L a b c R k *
        (whisk k (mergeLeft L a b c) [] (pieceCell k L (.assoc a b c) R) *
          whisk k [] (splitRight L a b c) (mergeCoassoc k L a b c R)))
      (splitRightUnit L a b c R k) := by
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_splitRight (k := k) L a b c R h
  have ha := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hc := pieceCell_coassoc_mem (k := k) (n := n) L a b c R
  have hmC := mergeCoassoc_mem (k := k) (n := n) L a b c R h
  have hx := FoamEq.exchange ha hl.act_left hmC
  have mc : whisk k (mergeRight L a b c) [] (pieceCell k L (.assoc a b c) R) ∈
      foamCells k n (some (eraseZeros (L ++ [a + b + c] ++ R)))
        (mergeRight L a b c ++ splitLeft L a b c) (mergeRight L a b c ++ splitRight L a b c) :=
    whisk_mem _ _ ha rfl (by simp) (by simp)
  have e₁ := FoamEq.mul_left hl.unit_mem hx.symm
  have e₂ : FoamEq k n _ _ _ _ _ := (unit_mul_whisk_foamMate hr hl hc).mul_right mc
  have e₃ := FoamEq.mul_left hr.unit_mem ((coassoc_mul_assoc (k := k) L a b c R h).whisk
    (mergeRight L a b c) [] rfl (X := mergeRight L a b c ++ splitRight L a b c)
    (Y := mergeRight L a b c ++ splitRight L a b c) (by simp) (by simp))
  rw [← mergeCoassoc_eq_foamMate] at e₂
  simp only [map_mul, map_one, mul_one, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- The nested counit on the left edge is the one on the right edge after the seam crossings. -/
theorem mergeLeftCounit_seams (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c] ++ R)))
      (mergeLeft L a b c ++ splitLeft L a b c) []
      (mergeLeftCounit L a b c R k)
      (whisk k (mergeLeft L a b c) [] (pieceCell k L (.assoc a b c) R) *
        (whisk k [] (splitRight L a b c) (mergeCoassoc k L a b c R) *
          mergeRightCounit L a b c R k)) := by
  have hl := isWebAdjoint_mergeLeft (k := k) L a b c R h
  have ha := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have e₁ := FoamEq.mul_left (whisk_mem (X := mergeLeft L a b c ++ splitLeft L a b c)
    (Y := mergeLeft L a b c ++ splitRight L a b c) (mergeLeft L a b c) [] ha rfl
    (by simp) (by simp))
    (by simpa [IsSquareMate] using mergeCoassoc_closed_caps (k := k) (L := L) (R := R) h)
  have e₂ := ((assoc_mul_coassoc (k := k) L a b c R h).whisk (mergeLeft L a b c) [] rfl
    (X := mergeLeft L a b c ++ splitLeft L a b c) (Y := mergeLeft L a b c ++ splitLeft L a b c)
    (by simp) (by simp)).mul_right hl.counit_mem
  simp only [map_mul, map_one, one_mul, mul_assoc] at e₁ e₂ ⊢
  exact e₂.symm.trans e₁

/-- Nested blisters reassociate. -/
theorem blisterFoam_reassoc (h : a + b + c ≤ n)
    (hX : X ∈ foamCells k n (some (eraseZeros (L ++ [a, b, c] ++ R))) [] []) :
    FoamEq k n (some (eraseZeros (L ++ [a + b + c] ++ R))) [] []
      (blisterFoam L (a + b) c R (blisterFoam L a b (c :: R) X))
      (blisterFoam L a (b + c) R (blisterFoam (L ++ [a]) b c R X)) := by
  set o := some (eraseZeros (L ++ [a + b + c] ++ R))
  set mL := mergeLeft L a b c
  set sL := splitLeft L a b c
  set mR := mergeRight L a b c
  set sR := splitRight L a b c
  have hl := isWebAdjoint_splitLeft (k := k) L a b c R h
  have hr := isWebAdjoint_mergeRight (k := k) L a b c R h
  have ha := pieceCell_assoc_mem (k := k) (n := n) L a b c R
  have hmC := mergeCoassoc_mem (k := k) (n := n) L a b c R h
  have hx₁ := (FoamEq.exchange ha hl.act_left hX).whisk mL [] rfl (X := mL ++ sL) (Y := mL ++ sR)
    (by simp [mL, sL]) (by simp [mL, sR])
  have hx₂ := (FoamEq.exchange hX (wordAct_nil _) hmC).whisk [] sR hr.act_right
    (X := mL ++ sR) (Y := mR ++ sR) (by simp [mL]) (by simp [mR])
  have mA : whisk k mL [] (pieceCell k L (.assoc a b c) R) ∈
      foamCells k n o (mL ++ sL) (mL ++ sR) := whisk_mem _ _ ha rfl (by simp [sL]) (by simp [sR])
  have mC : whisk k [] sR (mergeCoassoc k L a b c R) ∈ foamCells k n o (mL ++ sR) (mR ++ sR) :=
    whisk_mem _ _ hmC hr.act_right (by simp [mL]) (by simp [mR])
  have mX : whisk k mL sL X ∈ foamCells k n o (mL ++ sL) (mL ++ sL) :=
    whisk_mem _ _ hX hl.act_left (by simp) (by simp)
  have mX' : whisk k mR sR X ∈ foamCells k n o (mR ++ sR) (mR ++ sR) :=
    whisk_mem _ _ hX hr.act_right (by simp) (by simp)
  simp only [map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append] at hx₁ hx₂
  have e₁ := FoamEq.mul_left (mul_mem_cells hl.unit_mem mX) (mergeLeftCounit_seams h)
  have e₂ := (FoamEq.mul_left hl.unit_mem hx₁).mul_right (mul_mem_cells mC hr.counit_mem)
  have e₃ := (FoamEq.mul_left (mul_mem_cells hl.unit_mem mA) hx₂.symm).mul_right hr.counit_mem
  have e₄ := (splitLeftUnit_seams h).mul_right (mul_mem_cells mX' hr.counit_mem)
  simp only [mL, sL, mR, sR, mul_assoc] at e₁ e₂ e₃ e₄
  have key := e₁.trans (e₂.trans (e₃.trans e₄))
  simp only [blisterFoam, splitLeftUnit, splitRightUnit, mergeLeftCounit, mergeRightCounit,
    mergeLeft, mergeRight, splitLeft, splitRight, map_mul, whisk_whisk, mul_assoc] at key ⊢
  exact key

end FoamCat
