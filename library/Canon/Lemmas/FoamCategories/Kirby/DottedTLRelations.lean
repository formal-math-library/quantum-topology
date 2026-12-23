import Canon.Lemmas.FoamCategories.Kirby.DottedSymmetrizer
import Canon.Lemmas.FoamCategories.Kirby.DottedTLDiagrams
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Canon.Lemmas.FoamCategories.Kirby.DottedTLTurnbacks
import Canon.Lemmas.TemperleyLieb.Presentation
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The relations of parallel strands in the dotted Temperley–Lieb category

In the endomorphism ring of `n + 1` parallel strands, the turnbacks `cap ≫ cup` of neighbouring
strands and the dots satisfy `FoamCat.Kirby.DottedTLTwo`. So the symmetrising idempotent exists
there with all its properties.

## Main results

* `FoamCat.DottedTL.dottedTLTwo`: the relations.
* `FoamCat.ShiftedDottedTL.tlTwo_turnback`: the relations between the turnbacks of degree zero.
-/

noncomputable section

namespace FoamCat.DottedTL

open CategoryTheory PresentedBicategory

variable {k : Type} [CommRing k] {n : ℕ}

/-- The turnbacks and the dots of parallel strands satisfy the dotted Temperley–Lieb relations. -/
theorem dottedTLTwo (k : Type) [CommRing k] (n : ℕ) :
    Kirby.DottedTLTwo (turnback (k := k) (n := n))
      (fun j : Fin (n + 1) => (dot j : End (obj k (n + 1)))) where
  sq i := by
    rw [two_mul]
    simp only [End.mul_def, turnback, Category.assoc]
    slice_lhs 2 3 => rw [cup_cap_self rfl rfl]
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, two_smul]
  zigzag_right i j h := by
    simp only [End.mul_def, turnback, Category.assoc]
    slice_lhs 2 3 => rw [cup_cap_left (by omega) (by omega)]
    slice_lhs 3 4 => rw [cup_cap_right (by omega) (by omega)]
    simp
  zigzag_left i j h := by
    simp only [End.mul_def, turnback, Category.assoc]
    slice_lhs 2 3 => rw [cup_cap_right (by omega) (by omega)]
    slice_lhs 3 4 => rw [cup_cap_left (by omega) (by omega)]
    simp
  comm i j h := by
    obtain ⟨q, hq⟩ : ∃ q, (j : ℕ) = i + 2 + q := ⟨j - i - 2, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, n - 1 - (j : ℕ) = r := ⟨_, rfl⟩
    have := j.isLt
    -- the four generators as they stand after one of the pairs has acted
    let cI := gen (k := k) (n := n - 1) (m := n - 3) .cap i (q + r)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    let uI := gen (k := k) (n := n - 3) (m := n - 1) .cup i (q + r)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    let cJ := gen (k := k) (n := n - 1) (m := n - 3) .cap (i + q) r
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    let uJ := gen (k := k) (n := n - 3) (m := n - 1) .cup (i + q) r
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
    simp only [End.mul_def, turnback, Category.assoc]
    -- the cup on the right meets the cap on the left
    slice_lhs 2 3 => rw [← gen_interchange (k := k) (m := n - 3) .cap .cup (a := i) (b := q + r)
      (a' := i + q) (b' := r) q r
      (by simp [DottedTLGen.dom]) (by simp [DottedTLGen.cod]) rfl
      (by simp [DottedTLGen.dom]; omega) (by omega) rfl (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)]
    slice_rhs 2 3 => rw [gen_interchange (k := k) (m' := n - 3) .cup .cap (c := i + q) (d := r)
      (c' := i) (d' := q + r) q r
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) (by omega)
      (by simp [DottedTLGen.dom]) rfl rfl (by simp [DottedTLGen.cod])
      _ _ _ _ (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)]
    -- both are now the two caps below the two cups
    have caps : gen (k := k) (n := n + 1) (m := n - 1) .cap j (n - 1 - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) ≫ cI =
        gen (k := k) (n := n + 1) (m := n - 1) .cap i (n - 1 - i)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) ≫ cJ :=
      (gen_interchange .cap .cap q r (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]) rfl (by simp [DottedTLGen.dom]; omega) (by omega) rfl
        (by simp [DottedTLGen.cod]) _ _ _ _ _ _ _ _).symm
    have cups : uJ ≫ gen (k := k) (n := n - 1) (m := n + 1) .cup i (n - 1 - i)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) =
        uI ≫ gen (k := k) (n := n - 1) (m := n + 1) .cup j (n - 1 - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) :=
      (gen_interchange .cup .cup q r (by simp [DottedTLGen.dom])
        (by simp [DottedTLGen.cod]; omega) (by omega) (by simp [DottedTLGen.dom]) rfl rfl
        (by simp [DottedTLGen.cod]; omega) _ _ _ _ _ _ _ _).symm
    slice_lhs 1 2 => erw [caps]
    slice_lhs 3 4 => erw [cups]
    simp only [Category.assoc]
    rfl
  dot_sq j := by
    simp only [End.mul_def]
    exact dot_dot_self _ _
  dot_comm i j := by
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · simp only [End.mul_def]
      exact (gen_interchange .dot .dot (j - i - 1) (n - j) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by omega) (by simp [DottedTLGen.dom]; omega)
        (by omega) rfl (by simp [DottedTLGen.cod]; omega) _ _ _ _ _ _ _ _).symm
    · rw [Fin.ext h]
    · simp only [End.mul_def]
      exact gen_interchange .dot .dot (i - j - 1) (n - i) (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by omega) (by simp [DottedTLGen.dom]; omega)
        (by omega) rfl (by simp [DottedTLGen.cod]; omega) _ _ _ _ _ _ _ _
  dot_e i := by
    simp only [End.mul_def, turnback, dot, Category.assoc]
    congr 1
    exact dot_slide_cup rfl (by simp; omega) (by simp) (by simp; omega) _ _ _ _ _ _
  e_dot i := by
    simp only [End.mul_def, turnback, dot, Fin.val_castSucc, Fin.val_succ]
    slice_lhs 1 2 => rw [dot_slide_cap rfl (by simp; omega) (a₂ := (i : ℕ) + 1)
      (b₂ := n - 1 - i) rfl rfl _ _ (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega)]
    rw [Category.assoc]
    congr 1
    exact gen_congr rfl (by omega) _ _ _ _
  neck i := by
    simp only [End.mul_def, turnback, dot, Category.assoc]
    exact neck_cut rfl (by simp; omega) (by simp) (by simp; omega) _ _ _ _ _ _ _ _
  far i j h₁ h₂ := by
    have hi := i.isLt
    have hj := j.isLt
    have h₁ : (j : ℕ) ≠ i := fun h => h₁ (Fin.ext h)
    have h₂ : (j : ℕ) ≠ i + 1 := fun h => h₂ (Fin.ext h)
    simp only [End.mul_def, turnback, dot, Category.assoc]
    rcases lt_or_gt_of_ne h₁ with h | h
    · -- the dot is on the left of the turnback
      rw [reassoc_of% gen_interchange (k := k) (m' := n - 1) .dot .cap (c := (i : ℕ))
          (d := n - 1 - i) (c' := (j : ℕ)) (d' := n - 2 - j) (i - j - 1) (n - 1 - i)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) (by omega)
          (by simp [DottedTLGen.dom]; omega) rfl rfl (by simp [DottedTLGen.cod]; omega)
          _ _ _ _ (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)]
      congr 1
      exact (gen_interchange .dot .cup (i - j - 1) (n - 1 - i)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) (by omega)
        (by simp [DottedTLGen.dom]; omega) (by omega) rfl (by simp [DottedTLGen.cod]; omega)
        _ _ _ _ _ _ _ _).symm
    · -- the dot is on the right of the turnback
      rw [← reassoc_of% gen_interchange (k := k) (m := n - 1) .cap .dot (a := (i : ℕ))
          (b := n - 1 - i) (a' := (j : ℕ) - 2) (b' := n - j) (j - i - 2) (n - j)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) rfl
          (by simp [DottedTLGen.dom]; omega) (by omega) rfl (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
          (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)]
      congr 1
      exact (gen_interchange .cup .dot (j - i - 2) (n - j)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) (by omega)
        (by simp [DottedTLGen.dom]; omega) (by omega) rfl (by simp [DottedTLGen.cod]; omega)
        _ _ _ _ _ _ _ _)

end FoamCat.DottedTL

namespace FoamCat.ShiftedDottedTL

open CategoryTheory TemperleyLiebB

variable {k : Type} [CommRing k] (t : ℤ) {n : ℕ}

/-- The turnbacks of degree zero satisfy the Temperley–Lieb relations at loop value `2`. -/
theorem tlElements_turnback : Kirby.TLElements (turnback (k := k) (n := n) t) where
  sq i := by
    rw [two_mul]
    exact Subtype.ext (((DottedTL.dottedTLTwo k n).sq i).trans (two_mul _))
  zigzag_right i j h := Subtype.ext ((DottedTL.dottedTLTwo k n).zigzag_right i j h)
  zigzag_left i j h := Subtype.ext ((DottedTL.dottedTLTwo k n).zigzag_left i j h)
  comm i j h := Subtype.ext ((DottedTL.dottedTLTwo k n).comm i j h)

/-- **The endomorphisms of degree zero of `n + 1` strands are the Temperley–Lieb algebra.** -/
theorem exists_algEquiv_turnback (k : Type) [CommRing k] (t : ℤ) (n : ℕ) :
    ∃ φ : PresentedTL k 2 (n + 1) ≃ₐ[k] End (obj k t (n + 1)),
      ∀ i : Fin n, φ (PresentedTL.gen k 2 (n + 1) i) = turnback t i := by
  have he := tlElements_turnback (k := k) t (n := n)
  obtain ⟨f, hf⟩ := PresentedTL.exists_algHom (k := k) (τ := 2) (n := n + 1)
    (A := End (obj k t (n + 1))) (turnback t)
    (fun i => by rw [he.sq, two_mul, two_smul])
    (fun i j h => h.elim (he.zigzag_right i j) (he.zigzag_left j i)) he.comm
  -- turnbacks to diagrams and diagrams to generators
  obtain ⟨F, hF⟩ := FurtherTheorems.KirbyColour.exists_algHom_diagram k t n
  obtain ⟨g, hg⟩ := TL.exists_algHom_of_relations (k := k) (δ := 2) (n := n + 1)
    (fun i => if hi : i < n then PresentedTL.gen k 2 (n + 1) ⟨i, hi⟩ else 0)
    (fun i hi => by
      rw [dif_pos (by omega : i < n)]
      exact PresentedTL.gen_mul_self _)
    (fun i j hi hj h => by
      rw [dif_pos (by omega : i < n), dif_pos (by omega : j < n)]
      exact PresentedTL.gen_mul_gen_mul_gen _ _ (h.symm.imp Eq.symm Eq.symm))
    (fun i j hi hj h => by
      rw [dif_pos (by omega : i < n), dif_pos (by omega : j < n)]
      exact PresentedTL.gen_mul_gen_comm _ _ h)
  have hgf : (g.comp F).comp f = AlgHom.id k _ := PresentedTL.algHom_ext fun i => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, hF, hg _ _, AlgHom.id_apply]
    exact dif_pos i.2
  refine ⟨.ofBijective f ⟨Function.LeftInverse.injective (g := g.comp F)
    (DFunLike.congr_fun hgf), ?_⟩, hf⟩
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_turnback t n, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hf i⟩

/-- The endomorphisms of degree zero are the Temperley–Lieb algebra with loop value `2`, and the
turnbacks are its generators. -/
theorem tlTwo_turnback : Kirby.TLTwo (turnback (k := k) (n := n) t) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv_turnback k t n
  exact .of_algEquiv φ hφ (map_ofNat (algebraMap k (End (obj k t (n + 1)))) 2).symm

end FoamCat.ShiftedDottedTL
