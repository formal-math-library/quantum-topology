/-
Composites of pairs of cells over a lifted family of ends.
-/
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Composable pairs over a lifted family of ends

Pairs of cells with a common end that move in such a way that the end of the first follows a
lifted family give homotopic composites.

## Main results

* `FusionFieldTheory.mk_composite_eq`: a lifted family of ends makes the composites homotopic.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace FusionFieldTheory

open HigherCat

/-- **A lifted family of ends makes composites homotopic.** Let `sL : L ⟶ X` and `sR : R ⟶ X` be
the free ends of two kinds of cells, `θ` a weak equivalence from a Kan complex `Q` of composable
pairs and `c` composition. Let `H` be a family of the first kind over the cylinder on `K` whose
end is the family `s` followed by `v`, and `Φ` a lift of `v` to cells of the second kind. Pairs
over the two ends of `H` and `s ≫ Φ` have homotopic composites. -/
theorem mk_composite_eq {K L R X W Q M : SSet.{u}} [SSet.KanComplex Q] {sL : L ⟶ X} {sR : R ⟶ X}
    [SSet.KanComplex (hoPullback sL sR)] {θ : Q ⟶ hoPullback sL sR} (hθ : IsWeakEquivalence θ)
    (c : Q ⟶ M) {v : W ⟶ X} {Φ : W ⟶ R} (hΦ : Φ ≫ sR = v) (s : K ⊗ Δ[1] ⟶ W)
    (H : K ⊗ Δ[1] ⟶ L) (hH : H ≫ sL = s ≫ v) {w w' : K ⟶ Q}
    (hw : HomotopyClass.mk (w ≫ θ) = HomotopyClass.mk (SSet.ι₀ ≫
      hoPullback.lift (a := H) (b := s ≫ Φ) (by rw [hH, Category.assoc, hΦ])))
    (hw' : HomotopyClass.mk (w' ≫ θ) = HomotopyClass.mk (SSet.ι₁ ≫
      hoPullback.lift (a := H) (b := s ≫ Φ) (by rw [hH, Category.assoc, hΦ]))) :
    HomotopyClass.mk (w ≫ c) = HomotopyClass.mk (w' ≫ c) := by
  let T := hoPullback.lift (a := H) (b := s ≫ Φ) (f := sL) (g := sR)
    (by rw [hH, Category.assoc, hΦ])
  have hT : HomotopyClass.mk (SSet.ι₀ ≫ T) = HomotopyClass.mk (SSet.ι₁ ≫ T) :=
    HomotopyClass.mk_eq_of_homotopy
      { h := T, h₀ := rfl, h₁ := rfl
        rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }
  obtain ⟨g, hg, -⟩ := hθ.exists_homotopyInverse
  have hθ' : ∀ u : K ⟶ Q, HomotopyClass.mk u = HomotopyClass.mk ((u ≫ θ) ≫ g) := fun u => by
    have := HomotopyClass.mk_comp_congr_right u hg
    simpa using this.symm
  refine HomotopyClass.mk_comp_congr_left ?_ c
  rw [hθ' w, hθ' w']
  exact HomotopyClass.mk_comp_congr_left (hw.trans (hT.trans hw'.symm)) g

end FusionFieldTheory
