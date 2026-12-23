/-
The digon with an edge of label 1 is a sum of shifted identities in nFoam.
-/
import Canon.Lemmas.FoamCategories.Foamation.FoamRep
import Canon.Lemmas.FoamCategories.Foamation.RhoDigon

/-!
# The digon with the edges `r` and `1`

In `nFoam` the digon on a sequence that erases to `(r + 1)` is the sum of `r + 1` shifted identity
webs: the dotted caps and their dual cups are inverse to each other.

* `FoamCat.nonempty_hom_map_mat`: maps into the image of a finite formal sum.
* `FoamCat.nonempty_digon_iso_sum`: the decomposition.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace FoamCat

/-- Morphisms into the image, by an additive functor, of a finite formal sum are families of
morphisms into the images of its summands. -/
theorem nonempty_hom_map_mat {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D]
    [Preadditive D] (G : Mat_ C ⥤ D) [G.Additive] (M : Mat_ C) (X : D) :
    Nonempty ((X ⟶ G.obj M) ≃+ ∀ i : M.ι, X ⟶ G.obj ((Mat_.embedding C).obj (M.X i))) := by
  classical
  let f := fun i : M.ι => (Mat_.embedding C).obj (M.X i)
  let e := M.isoBiproductEmbedding
  exact ⟨{ toFun := fun u i => u ≫ G.map (e.hom ≫ Limits.biproduct.π f i)
           invFun := fun w => ∑ i, w i ≫ G.map (Limits.biproduct.ι f i ≫ e.inv)
           left_inv := fun u => by
             have h : ∑ i, e.hom ≫ Limits.biproduct.π f i ≫ Limits.biproduct.ι f i ≫ e.inv =
                 𝟙 M := by
               simp_rw [← Category.assoc (Limits.biproduct.π f _)]
               rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, Limits.biproduct.total,
                 Category.id_comp, Iso.hom_inv_id]
             simp only [Category.assoc, ← G.map_comp, ← Preadditive.comp_sum, ← G.map_sum]
             rw [Preadditive.comp_sum] at *
             rw [h, G.map_id, Category.comp_id]
           right_inv := fun w => funext fun j => by
             dsimp only
             rw [Preadditive.sum_comp, Finset.sum_eq_single j]
             · simp [← Functor.map_comp, f]
             · intro i _ hij
               simp [← Functor.map_comp, Limits.biproduct.ι_π_ne f hij]
             · simp
           map_add' := fun u v => funext fun i => Preadditive.add_comp .. }⟩

open FoamTwoCategory FoamHomogeneous

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The cap of a digon with `l` dots on its edge of label `1`. -/
def dottedDigonCap (r l : ℕ) : FoamCell k :=
  whisk k (mergeWord [] r 1) (splitWord [] r 1) (pieceCell k [r] (.dot 1 0) [] ^ l) *
    pieceCell k [] (.cap r 1) []

/-- The cup of a digon that is dual to the cap with `l` dots. -/
def dualDigonCup (r l : ℕ) : FoamCell k :=
  ((-1 : k) ^ (r - l)) • (pieceCell k [] (.cup r 1) [] *
    whisk k (mergeWord [] r 1) (splitWord [] r 1)
      (facetDecor k [] r [1] (elemSymm k r ((r - l : ℕ) : ℤ))))

/-- The decorated cups and caps are foams. -/
theorem digonCupCap_mem {r : ℕ} (h : r + 1 ≤ n) (l : ℕ) :
    dottedDigonCap (k := k) r l ∈ foamCells k n (some (eraseZeros [r + 1]))
        (mergeWord [] r 1 ++ splitWord [] r 1) [] ∧
      dualDigonCup (k := k) r l ∈ foamCells k n (some (eraseZeros [r + 1])) []
        (mergeWord [] r 1 ++ splitWord [] r 1) := by
  have hd : pieceCell k [r] (.dot 1 0) [] ∈ foamCells k n (some (eraseZeros [r, 1])) [] [] := by
    simpa using pieceCell_dot_mem (k := k) (n := n) [r] 1 0 []
  have hf : facetDecor k [] r [1] (elemSymm k r ((r - l : ℕ) : ℤ)) ∈
      foamCells k n (some (eraseZeros [r, 1])) [] [] := by
    simpa using facetDecor_mem (k := k) (n := n) [] r [1] (elemSymm k r ((r - l : ℕ) : ℤ))
  exact ⟨mul_mem_cells (whisk_mem _ _ (pow_mem_cells hd l) (wordAct_splitWord [] r 1 [])
    (by simp) (by simp)) (pieceCell_cap_mem [] r 1 [] h), Submodule.smul_mem _ _
    (mul_mem_cells (pieceCell_cup_mem [] r 1 [] h) (whisk_mem _ _ hf
      (wordAct_splitWord [] r 1 []) (by simp) (by simp)))⟩

/-- The degrees of the decorated cups and caps. -/
theorem isDeg_digonCupCap {r l : ℕ} (hl : l ≤ r) :
    IsDeg (dottedDigonCap (k := k) r l) (2 * (l : ℤ) - r) ∧
      IsDeg (dualDigonCup (k := k) r l) ((r : ℤ) - 2 * l) := by
  constructor
  · refine of_eq (isDeg_mul (isDeg_whisk _ _ (isDeg_pow (isDeg_pieceCell [r] (.dot 1 0) []) l))
      (isDeg_pieceCell [] (.cap r 1) [])) ?_
    simp [FoamGen.degree]
    ring
  · refine of_eq (isDeg_smul _ (isDeg_mul (isDeg_pieceCell [] (.cup r 1) [])
      (isDeg_whisk _ _ (isDeg_facetDecor [] r [1] (isWeightedHomogeneous_elemSymm r _))))) ?_
    simp [FoamGen.degree, Nat.cast_sub hl]
    ring

/-- The identity of the digon is the sum of the composites of the caps with their cups. -/
theorem sum_digonCap_mul_dualCup {r : ℕ} (h : r + 1 ≤ n) :
    FoamEq k n (some (eraseZeros [r + 1])) (mergeWord [] r 1 ++ splitWord [] r 1)
      (mergeWord [] r 1 ++ splitWord [] r 1)
      (∑ l ∈ Finset.range (r + 1), dottedDigonCap r l * dualDigonCup r l) 1 := by
  have e := (digon_eq_sum_left (k := k) (n := n) (L := []) (R := []) h).symm
  rw [Fin.sum_univ_eq_sum_range fun j => ((-1 : k) ^ (r - j)) •
    (whisk k (mergeWord [] r 1) (splitWord [] r 1) (pieceCell k ([] ++ [r]) (.dot 1 0) [] ^ j) *
      pieceCell k [] (.cap r 1) [] * pieceCell k [] (.cup r 1) [] *
      whisk k (mergeWord [] r 1) (splitWord [] r 1)
        (facetDecor k [] r [1] (elemSymm k r ((r - j : ℕ) : ℤ))))] at e
  refine (FoamEq.of_eq (Finset.sum_congr rfl fun l _ => ?_)).trans e
  simp [dottedDigonCap, dualDigonCup, mul_assoc]

/-- The cups and the caps are dual. -/
theorem dualCup_mul_digonCap {r : ℕ} (h : r + 1 ≤ n) {p l : ℕ} (hp : p < r + 1)
    (hl : l < r + 1) :
    FoamEq k n (some (eraseZeros [r + 1])) [] [] (dualDigonCup (k := k) r p * dottedDigonCap r l)
      (if l = p then 1 else 0) := by
  have hD : ∀ j, whisk k (mergeWord [] r 1) (splitWord [] r 1)
      (pieceCell k [r] (.dot 1 0) [] ^ j) ∈ foamCells k n (some (eraseZeros [r + 1]))
        (mergeWord [] r 1 ++ splitWord [] r 1) (mergeWord [] r 1 ++ splitWord [] r 1) := fun j =>
    whisk_mem _ _ (pow_mem_cells
      (by simpa using pieceCell_dot_mem (k := k) (n := n) [r] 1 0 []) j)
      (wordAct_splitWord [] r 1 []) (by simp) (by simp)
  have key : ∀ q j, pieceCell k [] (.cup r 1) [] *
      whisk k (mergeWord [] r 1) (splitWord [] r 1) (pieceCell k [r] (.dot 1 0) [] ^ q) *
        dottedDigonCap r j = blisterFoam [] r 1 [] (pieceCell k [r] (.dot 1 0) [] ^ (q + j)) :=
    fun q j => by simp [blisterFoam, dottedDigonCap, pow_add, mul_assoc]
  refine FoamEq.dual_of_caps (C := fun j => dottedDigonCap r j)
    (φ := fun j => dualDigonCup r j)
    (U := fun q => pieceCell k [] (.cup r 1) [] *
      whisk k (mergeWord [] r 1) (splitWord [] r 1) (pieceCell k [r] (.dot 1 0) [] ^ (r - q)))
    (fun j _ => (digonCupCap_mem h j).1) (fun j _ => (digonCupCap_mem h j).2)
    (fun q _ => mul_mem_cells (pieceCell_cup_mem [] r 1 [] h) (hD _))
    (fun q hq j hj => ?_) (fun q hq => ?_) (sum_digonCap_mul_dualCup h) hl p hp
  · rw [key]
    exact blisterFoam_low_front r [] [] _ h (by omega)
  · rw [key, show r - q + q = r by omega]
    exact blisterFoam_top_front [] r [] h

/-- In `nFoam` the digon with the edges `r` and `1` on a sequence that erases to `(r + 1)` is the
sum of the identity web shifted by `r, r - 2, …, -r`. -/
theorem nonempty_digon_iso_sum {r : ℕ} (hr : r + 1 ≤ n) (x : NFoamDiagrams k n)
    (h : eraseObject (label x) = some (eraseZeros [r + 1])) (g : x ⟶ x)
    (hg : word g = mergeWord [] r 1 ++ splitWord [] r 1) :
    let a : NFoam k n := FormalSums.of ⟨x⟩
    Nonempty ((Shifted.oneSum (Shifted.shift g 0) : a ⟶ a) ≅
      (⟨Fin (r + 1), fun l => Shifted.shift (𝟙 x) ((r : ℤ) - 2 * l)⟩ : a ⟶ a)) := by
  intro a
  classical
  let M : a ⟶ a := Shifted.oneSum (Shifted.shift g 0)
  let N : a ⟶ a := ⟨Fin (r + 1), fun l => Shifted.shift (𝟙 x) ((r : ℤ) - 2 * l)⟩
  have hC : ∀ l, dottedDigonCap (k := k) r l ∈ cellsBetween g (𝟙 x) := fun l => by
    rw [cellsBetween, hg, word_id, h]; exact (digonCupCap_mem hr l).1
  have hQ' : ∀ l, dualDigonCup (k := k) r l ∈ cellsBetween (𝟙 x) g := fun l => by
    rw [cellsBetween, hg, word_id, h]; exact (digonCupCap_mem hr l).2
  let P : M ⟶ N := fun _ (l : Fin (r + 1)) =>
    ⟨foam g (𝟙 x) (dottedDigonCap r l), NFoamDiagrams.foam_mem_deg
      (of_eq (isDeg_digonCupCap (Nat.le_of_lt_succ l.2)).1
        (show 2 * ((l : ℕ) : ℤ) - r = 0 - ((r : ℤ) - 2 * (l : ℕ)) by ring)).mem⟩
  let Q : N ⟶ M := fun (l : Fin (r + 1)) _ =>
    ⟨foam (𝟙 x) g (dualDigonCup r l), NFoamDiagrams.foam_mem_deg
      (of_eq (isDeg_digonCupCap (Nat.le_of_lt_succ l.2)).2
        (show (r : ℤ) - 2 * (l : ℕ) = ((r : ℤ) - 2 * (l : ℕ)) - 0 by ring)).mem⟩
  have hP : FoamRep P fun _ (l : Fin (r + 1)) => dottedDigonCap r l := fun _ l => ⟨hC l, rfl⟩
  have hQ : FoamRep Q fun (l : Fin (r + 1)) _ => dualDigonCup r l := fun l _ => ⟨hQ' l, rfl⟩
  refine ⟨⟨P, Q, (hP.comp hQ).ext (foamRep_id M) fun _ _ => ?_,
    (hQ.comp hP).ext (foamRep_id N) fun p l => ?_⟩⟩
  · show FoamEq k n (eraseObject (label x)) (word g) (word g) _ _
    rw [h, hg]
    have e := sum_digonCap_mul_dualCup (k := k) (n := n) hr
    rw [← Fin.sum_univ_eq_sum_range fun l => dottedDigonCap r l * dualDigonCup r l] at e
    simpa [oneMat, M, N] using e
  · show FoamEq k n (eraseObject (label x)) (word (𝟙 x)) (word (𝟙 x)) _ _
    rw [h, word_id]
    have e := dualCup_mul_digonCap (k := k) (n := n) hr p.2 l.2
    convert e using 1
    · simp [M]
    · simp [oneMat, N, Fin.val_inj, eq_comm]

end FoamCat

end
