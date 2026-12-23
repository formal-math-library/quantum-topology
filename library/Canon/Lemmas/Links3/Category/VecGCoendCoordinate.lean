/-
The coordinates of the coend of graded vector spaces.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterOfRep
import Canon.Lemmas.TensorCat.VecG.DualCoend

/-!
# The coordinates of the coend of graded vector spaces

For a finite group `G` the coend `∫^X X ⊗ X*` of the graded vector spaces has a basis vector of
degree `1` for every `g : G`.

* `Published3.coendCoord g`: the coordinate at `g`, a morphism to the unit object.
* `Published3.coendι_comp_coendCoord_eq_zero`: it vanishes on `L ⊗ L*` if `L` has no basis vector of
  degree `g`.
* `Published3.coendι_single_comp_coendCoord_ne_zero`: it does not vanish on `δ_g ⊗ δ_g*`.
* `Published3.eq_zero_of_comp_coendCoord_whiskerRight`: the coordinates separate the morphisms to
  `F ⊗ X`, where `F` is the coend.
-/

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

universe u

variable {k : Type u} [CommRing k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  [Fintype G] [DecidableEq G]

/-- The coordinate at `g` of the coend of graded vector spaces. -/
def coendCoord (g : G) : coendObj k ω ⟶ 𝟙_ (VecG k ω) :=
  ofMat (Matrix.of fun (h : G) (_ : PUnit) => if h = g then 1 else 0) fun _ _ h => (h rfl).elim

/-- The entries of the coordinate at `g`. -/
theorem mat_coendCoord (g h : G) (u : PUnit) :
    mat (coendCoord (ω := ω) (k := k) g) h u = if h = g then 1 else 0 := rfl

/-- The entries of the coordinate at `g` on `L ⊗ L*`. -/
theorem mat_coendι_comp_coendCoord (g : G) (L : VecG k ω) (p : L.ι × L.ι) (u : PUnit) :
    mat (X := L ⊗ dual L) (coendι L ≫ coendCoord g) p u =
      if p.1 = p.2 ∧ L.deg p.1 = g then 1 else 0 := by
  refine (mat_comp_apply (X := L ⊗ dual L) (coendι L) (coendCoord g) p u).trans ?_
  simp_rw [mat_coendι, mat_coendCoord]
  by_cases h : p.1 = p.2 <;> simp [h]

/-- The coordinate at `g` vanishes on `L ⊗ L*` if `L` has no basis vector of degree `g`. -/
theorem coendι_comp_coendCoord_eq_zero {g : G} {L : VecG k ω} (h : ∀ a, L.deg a ≠ g) :
    coendι L ≫ coendCoord g = 0 :=
  hom_ext fun p u => by
    rw [mat_coendι_comp_coendCoord, if_neg fun hp => h _ hp.2]
    rfl

/-- The coordinate at `g` does not vanish on `δ_g ⊗ δ_g*`. -/
theorem coendι_single_comp_coendCoord_ne_zero [Nontrivial k] (g : G) :
    coendι (single k ω g) ≫ coendCoord g ≠ 0 := fun h => by
  have h1 := mat_coendι_comp_coendCoord g (single k ω g) (PUnit.unit, PUnit.unit) PUnit.unit
  rw [h, if_pos ⟨rfl, rfl⟩] at h1
  exact zero_ne_one h1

/-- A morphism to `F ⊗ X` with vanishing coordinates is zero. -/
theorem eq_zero_of_comp_coendCoord_whiskerRight {X Y : VecG k ω} (f : Y ⟶ coendObj k ω ⊗ X)
    (h : ∀ g, f ≫ coendCoord g ▷ X = 0) : f = 0 :=
  hom_ext fun y p => by
    obtain ⟨g, u⟩ := p
    have h1 : mat (f ≫ coendCoord g ▷ X) y (PUnit.unit, u) = 0 := by
      rw [h g]
      rfl
    rw [mat_comp_tensor_apply] at h1
    simp_rw [mat_whiskerRight_apply, mat_coendCoord] at h1
    simpa [Finset.sum_ite_eq', eq_comm] using h1

end Published3

end
