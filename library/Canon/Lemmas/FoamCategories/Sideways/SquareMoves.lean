/-
The mates of the two squares.
-/
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# The mates of the squares `I` and `N`

The foam between the squares `N` and `I` has, for merges left adjoint to splits, the seam
crossing of splits as its mate, and the foam between `I` and `N`, for splits left adjoint to
merges, the seam crossing of merges.

* `FoamCat.isSquareMate_squareToI`: the mate of the foam from `N` to `I` is `assoc`.
* `FoamCat.isSquareMate_squareToN`: the mate of the foam from `I` to `N` is `mergeCoassoc`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {a c e : ℕ} {R : List ℕ}

/-- The foam from the square `I` to the square `N` has the reverse seam crossing of merges as
its mate. -/
theorem isSquareMate_squareToN (h : a + c + e ≤ n) :
    IsSquareMate k n (some (eraseZeros (L ++ [c, e, a] ++ R))) (splitWord L c (e + a))
      (mergeWord L c e) (mergeWord L (c + e) a) (mergeWord (L ++ [c]) e a)
      (pieceCell k L (.unzip c e) (a :: R)) (pieceCell k L (.unzip c (e + a)) R)
      (squareToN k L a c e R) (mergeCoassoc k L c e a R) := by
  have h₁ := isWebAdjoint_split (k := k) (n := n) L c e (a :: R) (by omega)
  have h₂ := isWebAdjoint_split (k := k) (n := n) L c (e + a) R (by omega)
  have hC := mergeCoassoc_mem (k := k) (n := n) L c e a R (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, mergeLeft, mergeRight,
    eraseZeros_append] at h₁ h₂ hC ⊢
  set o₁' := some (eraseZeros L ++ eraseZeros (c :: e :: a :: R))
  set o₁ := some (eraseZeros L ++ eraseZeros ((c + e) :: a :: R))
  set o₂' := some (eraseZeros L ++ eraseZeros (c :: (e + a) :: R))
  set o₂ := some (eraseZeros L ++ eraseZeros ((c + (e + a)) :: R))
  set η₁ := pieceCell k L (.cup c e) (a :: R)
  set ε₁ := pieceCell k L (.unzip c e) (a :: R)
  set ε₂ := pieceCell k L (.unzip c (e + a)) R
  set S₁ := splitWord L c e
  set S₂ := splitWord L c (e + a)
  set M₁ := mergeWord L c e
  set M₂ := mergeWord L c (e + a)
  set g := mergeWord L (c + e) a
  set h' := mergeWord (L ++ [c]) e a
  have hh : wordAct (webAct n) h' o₁' = o₂' := by
    have := wordAct_mergeWord (n := n) (L ++ [c]) e a R (by omega)
    simpa [o₁', o₂', List.append_assoc] using this
  have hg : wordAct (webAct n) g o₁ = o₂ := by
    have := wordAct_mergeWord (n := n) L (c + e) a R (by omega)
    simpa [o₁, o₂, add_assoc, List.append_assoc] using this
  have hsq : squareToN k L a c e R =
      whisk k (S₂ ++ g) [] η₁ * whisk k S₂ S₁ (mergeCoassoc k L c e a R) *
        whisk k [] (h' ++ S₁) ε₂ := by
    simp [squareToN, squareI, squareN, placed, Nat.add_comm a e, S₂, g, η₁, S₁, h', ε₂]
  rw [hsq]
  exact isSquareMate_transpose h₁ h₂ hg hh hC

/-- The foam from the square `N` to the square `I` has the seam crossing of splits as its
mate. -/
theorem isSquareMate_squareToI (h : a + c + e ≤ n) :
    IsSquareMate k n (some (eraseZeros (L ++ [c + (e + a)] ++ R))) (mergeWord (L ++ [c]) e a)
      (splitWord L (c + e) a) (splitWord L c e) (splitWord L c (e + a))
      (pieceCell k L (.cap (c + e) a) R) (pieceCell k (L ++ [c]) (.cap e a) R)
      (squareToI k L a c e R) (pieceCell k L (.assoc c e a) R) := by
  have h₁ := isWebAdjoint_merge (k := k) (n := n) L (c + e) a R (by omega)
  have h₂ := isWebAdjoint_merge (k := k) (n := n) (L ++ [c]) e a R (by omega)
  have hl := isWebAdjoint_mergeLeft (k := k) L c e a R (n := n) (by omega)
  have hmA := mergeAssoc_mem (k := k) (n := n) L c e a R (by omega)
  have hclosed := mergeAssoc_closed_caps (k := k) (n := n) (L := L) (a := c) (b := e) (c := a)
    (R := R) (by omega)
  have hz := isWebAdjoint_merge (k := k) (n := n) L c (e + a) R (by omega)
  have hA := pieceCell_assoc_mem (k := k) (n := n) L c e a R
  simp only [IsSquareMate, mergeLeft, mergeRight, splitLeft, splitRight, mergeLeftCounit,
    mergeRightCounit, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    eraseZeros_append, add_assoc] at h₁ h₂ hl hmA hclosed hz hA ⊢
  set o := some (eraseZeros L ++ eraseZeros ((c + (e + a)) :: R))
  set o₂ := some (eraseZeros L ++ eraseZeros (c :: e :: a :: R))
  set o₂' := some (eraseZeros L ++ eraseZeros (c :: (e + a) :: R))
  set ε₁ := pieceCell k L (.cap (c + e) a) R
  set ε₂ := pieceCell k (L ++ [c]) (.cap e a) R
  set ε := pieceCell k L (.cap c (e + a)) R
  set δ := pieceCell k L (.cap c e) (a :: R)
  set η := pieceCell k L (.zip c (e + a)) R
  set A := pieceCell k L (.assoc c e a) R
  set g := splitWord L c e
  set M₁ := splitWord L (c + e) a
  set S₁ := mergeWord L (c + e) a
  set S₂ := mergeWord (L ++ [c]) e a
  set M₂ := splitWord (L ++ [c]) e a
  set H := splitWord L c (e + a)
  set N := mergeWord L c (e + a)
  set T := mergeWord L c e
  have hsq : squareToI k L a c e R = whisk k [] (S₂ ++ g) η *
      whisk k H g (mergeAssoc k L c e a R) * whisk k (H ++ S₁) [] δ := by
    simp [squareToI, squareI, squareN, placed, Nat.add_comm a e, S₁, S₂, g, H, η, δ]
  have actS₂ : wordAct (webAct n) (S₂ ++ g ++ M₁) o = o₂' := by
    rw [List.append_assoc, wordAct_append, hl.act_right, h₂.act_left]
  -- close the seam crossing of merges by caps
  have a₁ : whisk k [] (S₂ ++ g ++ M₁) η ∈
      foamCells k n o (S₂ ++ g ++ M₁) (H ++ (N ++ S₂ ++ (g ++ M₁))) :=
    whisk_mem _ _ hz.unit_mem actS₂ (by simp) (by simp)
  have e₁ := FoamEq.mul_left a₁ (hclosed.symm.whisk H [] rfl
    (X := H ++ (N ++ S₂ ++ (g ++ M₁))) (Y := H) (by simp) (by simp))
  -- the seam crossing of splits comes first
  have hx₁ : FoamEq k n o ([] ++ (S₂ ++ g ++ M₁)) ((H ++ N) ++ (S₂ ++ M₂ ++ H))
      (whisk k [] (S₂ ++ g ++ M₁) η * whisk k (H ++ N) [] (whisk k S₂ [] A))
      (whisk k [] [] (whisk k S₂ [] A) * whisk k [] (S₂ ++ M₂ ++ H) η) :=
    FoamEq.exchange (whisk_mem S₂ [] hA rfl (by simp) (by simp)) actS₂ hz.unit_mem
  have a₂ : whisk k (H ++ N) [] (whisk k [] H ε₂) * whisk k H [] ε ∈
      foamCells k n o ((H ++ N) ++ (S₂ ++ M₂ ++ H)) H :=
    mul_mem_cells (y := H ++ N ++ H)
      (whisk_mem _ _ (whisk_mem (X := S₂ ++ M₂ ++ H) (Y := H) [] H h₂.counit_mem hz.act_right
        (by simp) (by simp)) rfl (by simp) (by simp))
      (whisk_mem H [] hz.counit_mem rfl (by simp) (by simp))
  have e₂ := hx₁.mul_right a₂
  -- the inner cap next, leaving a zigzag
  have hx₂ : FoamEq k n o ([] ++ (S₂ ++ M₂ ++ H)) ((H ++ N) ++ H)
      (whisk k [] (S₂ ++ M₂ ++ H) η * whisk k (H ++ N) [] (whisk k [] H ε₂))
      (whisk k [] [] (whisk k [] H ε₂) * whisk k [] H η) :=
    FoamEq.exchange (whisk_mem [] H h₂.counit_mem hz.act_right (by simp) (by simp))
      (by rw [List.append_assoc, wordAct_append, wordAct_append, hz.act_right, h₂.act_right,
        h₂.act_left]) hz.unit_mem
  have a₃ : whisk k S₂ [] A ∈ foamCells k n o (S₂ ++ g ++ M₁) (S₂ ++ M₂ ++ H) :=
    whisk_mem _ _ hA rfl (by simp) (by simp)
  have a₄ : whisk k H [] ε ∈ foamCells k n o ((H ++ N) ++ H) H :=
    whisk_mem _ _ hz.counit_mem rfl (by simp) (by simp)
  have e₃ := (FoamEq.mul_left a₃ hx₂).mul_right a₄
  have a₅ : whisk k S₂ [] A * whisk k [] H ε₂ ∈ foamCells k n o (S₂ ++ g ++ M₁) H :=
    mul_mem_cells a₃ (whisk_mem [] H h₂.counit_mem hz.act_right (by simp) (by simp))
  have e₄ := FoamEq.mul_left a₅ hz.zigzag_right
  simp only [hsq, map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc, mul_one] at e₁ e₂ e₃ e₄ ⊢
  exact (e₁.trans (e₂.trans (e₃.trans e₄))).symm

end FoamCat
