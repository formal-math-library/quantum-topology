import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.HomBasis
import Canon.Published2.TemperleyLieb.PartialTrace

/-!
# Closing the last strands of the Temperley–Lieb category

The proofs close the last strand of a morphism by an arc below it and an arc above it, and divide by
the loop value for each closed strand. Under the isomorphism of the two Temperley–Lieb categories
these are the official partial trace and the official conditional expectation.

## Main results

* `homEquiv_closeLast`: closing one strand is the official partial trace.
* `homEquiv_closeSlice`: closing `j` strands, each for one loop value, is the official conditional
  expectation.
-/

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

universe u

/-- The matching of a single arc between two top points is the official arc. -/
theorem matchingEquiv_nestedCup_one :
    matchingEquiv 0 2 (PlanarMatching.nestedCup 1) = TemperleyLiebB.Diagram.arcUp :=
  Subtype.ext (funext (by decide))

/-- The matching of a single arc between two bottom points is the official arc. -/
theorem matchingEquiv_nestedCap_one :
    matchingEquiv 2 0 (PlanarMatching.nestedCap 1) = TemperleyLiebB.Diagram.arcDown :=
  Subtype.ext (funext (by decide))

/-- The closure of the last strand of a morphism is its official partial trace over one strand, for
every ring of coefficients and every loop value. -/
theorem homEquiv_closeLast {R : Type u} [CommRing R] {δ : R} {n m : ℕ}
    (f : TLCat.of δ (n + 1) ⟶ TLCat.of δ (m + 1)) :
    homEquiv δ n m (TL.closeLast n m f) =
      Published2.TemperleyLieb.partialTrace δ n m 1 (homEquiv δ (n + 1) (m + 1) f) := by
  let a : TLCat.of δ n ⟶ TLCat.of δ (n + 1 + 1) :=
    TL.tensorHom δ (𝟙 (TLCat.of δ n)) (TL.diagram δ (PlanarMatching.nestedCup 1))
  let b : TLCat.of δ (m + 1 + 1) ⟶ TLCat.of δ m :=
    TL.tensorHom δ (𝟙 (TLCat.of δ m)) (TL.diagram δ (PlanarMatching.nestedCap 1))
  let g : TLCat.of δ (n + 1 + 1) ⟶ TLCat.of δ (m + 1 + 1) :=
    TL.tensorHom δ f (𝟙 (TLCat.of δ 1))
  have h : TL.closeLast n m f = a ≫ g ≫ b := by
    change 𝟙 (TLCat.of δ n) ≫ a ≫ (𝟙 (TLCat.of δ (n + 1 + 1)) ≫ g ≫ 𝟙 (TLCat.of δ (m + 1 + 1))) ≫
      b ≫ 𝟙 (TLCat.of δ m) = _
    simp only [Category.id_comp, Category.comp_id]
  have ha : homEquiv δ n (n + 1 + 1) a =
      Published2.TemperleyLieb.homBasis R δ n (n + 1 + 1)
        ((TemperleyLiebB.Diagram.id n).tensor TemperleyLiebB.Diagram.arcUp) := by
    rw [← matchingEquiv_nestedCup_one, ← matchingEquiv_id, ← matchingEquiv_tensor]
    exact (congrArg _ (TL.tensorHom_id_diagram _)).trans (homEquiv_diagram_eq_homBasis _)
  have hb : homEquiv δ (m + 1 + 1) m b =
      Published2.TemperleyLieb.homBasis R δ (m + 1 + 1) m
        ((TemperleyLiebB.Diagram.id m).tensor TemperleyLiebB.Diagram.arcDown) := by
    rw [← matchingEquiv_nestedCap_one, ← matchingEquiv_id, ← matchingEquiv_tensor]
    exact (congrArg _ (TL.tensorHom_id_diagram _)).trans (homEquiv_diagram_eq_homBasis _)
  have hg : homEquiv δ (n + 1 + 1) (m + 1 + 1) g =
      TemperleyLiebB.tensorLin (homEquiv δ (n + 1) (m + 1) f)
        (Published2.TemperleyLieb.homBasis R δ 1 1 (TemperleyLiebB.Diagram.id 1)) := by
    rw [← matchingEquiv_id, ← homEquiv_diagram_eq_homBasis, ← homEquiv_tensorHomBilin,
      ← TL.tensorHom_eq]
    rfl
  rw [h, homEquiv_comp, homEquiv_comp, ha, hb, hg]
  rfl

/-- The closure of the last `j` strands, each divided by the loop value, is the official partial
trace over `j` strands times the power `δ⁻¹ ^ j`, for every loop value of a field, where the inverse
of zero is zero. -/
theorem homEquiv_closeSlice_eq_smul {K : Type u} [Field K] {δ : K} (j : ℕ) {n m : ℕ}
    (f : TLCat.of δ (n + j) ⟶ TLCat.of δ (m + j)) :
    homEquiv δ n m (TL.closeSlice j f) =
      δ⁻¹ ^ j • Published2.TemperleyLieb.partialTrace δ n m j
        (homEquiv δ (n + j) (m + j) f) := by
  induction j generalizing n m with
  | zero => exact (one_smul K _).symm.trans (congrArg (· • _) (pow_zero δ⁻¹).symm)
  | succ j ih =>
    change homEquiv δ n m (δ⁻¹ • TL.closeSlice j (TL.closeLast (n + j) (m + j) f)) = _
    rw [map_smul, ih, homEquiv_closeLast, smul_smul, ← pow_succ']
    rfl

/-- **The conditional expectation of the Temperley–Lieb category.** At a loop value that is not
zero, the closure of the last `j` strands, each divided by the loop value, is the official
conditional expectation. -/
theorem homEquiv_closeSlice {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0) (j : ℕ) {n m : ℕ}
    (f : TLCat.of δ (n + j) ⟶ TLCat.of δ (m + j)) :
    homEquiv δ n m (TL.closeSlice j f) =
      Published2.TemperleyLieb.expectation (Units.mk0 δ hδ) n m j
        (homEquiv δ (n + j) (m + j) f) :=
  homEquiv_closeSlice_eq_smul j f

end Published2.Links.TemperleyLieb
