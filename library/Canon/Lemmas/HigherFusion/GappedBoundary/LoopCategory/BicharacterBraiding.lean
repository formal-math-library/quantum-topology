/-
The braiding of double loops in the double delooping of a bicharacter.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.GridBraiding
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterLoopsSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.SelfBraiding
import Canon.Lemmas.FurtherNotions.CircleModels.AdditiveComparisons

/-!
# The braiding in the double delooping of a bicharacter

The double loops in the double delooping of a bicharacter `c` are the braided category of the
transposed bicharacter.  Two grids with the same rows in the other order show that no other
bicharacter can be their braiding.

* `HigherFusion.BicharacterLoops.loopComparisons`: the comparisons.
* `HigherFusion.BicharacterLoops.eq_flip_of_loopComparisons`: the bicharacter is determined.
-/

universe u

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace FurtherNotions.CircleModels

noncomputable section

namespace HigherFusion.BicharacterLoops

open HigherCat.Bicharacter
open SimplexCategory (δ)

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {c : A →+ A →+ B}

/-- The double loops in the double delooping of `c` are the braided category of the transposed
bicharacter. -/
def loopComparisons (c : A →+ A →+ B) : LoopComparisons (space c) (point c) (Labelled c.flip) :=
  (comparisons c).toLoopComparisonsOfSegal (isNFoldSegal_space c)

/-- A grid with one cell first along the object and composed last and one second along it and
composed first. -/
def antidiagonalGrid (g h : A) : Grid c ⦋2⦌ ⦋2⦌ :=
  ⟨Config.ofPotential ![1, Twisted.ofPotential ![0, 0, g],
    Twisted.ofPotential ![0, 0, g] * Twisted.ofPotential ![0, h, h]]
    fun p i => by fin_cases p <;> simp, Config.φ_self _⟩

/-- The two steps of the antidiagonal grid along the object. -/
theorem antidiagonalGrid_steps (g h : A) :
    (antidiagonalGrid (c := c) g h).obj.g 0 1 = Twisted.ofPotential ![0, 0, g] ∧
      (antidiagonalGrid (c := c) g h).obj.g 1 2 = Twisted.ofPotential ![0, h, h] :=
  ⟨(congrArg (· * _) inv_one).trans (one_mul _), inv_mul_cancel_left _ _⟩

/-- A cell on the first of two steps and one on the second have the same faces in the other
order. -/
theorem comap_ofPotential (g : A) (i : Fin 3) :
    Twisted.comap (δ i).toOrderHom (Twisted.ofPotential (c := c) ![0, g, g]) =
      Twisted.comap (δ i.rev).toOrderHom (Twisted.ofPotential ![0, 0, g]) := by
  refine Twisted.ext (funext fun a => funext fun b => ?_) rfl
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [SimplexCategory.δ] <;> rfl

/-- The diagonal and the antidiagonal grid have the same rows in the other order. -/
theorem row_diagonalGrid (g h : A) (i : Fin 3) :
    (gridRestrict (𝟙 ⦋2⦌) (δ i)).obj (diagonalGrid (c := c) g h) =
      (gridRestrict (𝟙 ⦋2⦌) (δ i.rev)).obj (antidiagonalGrid g h) := by
  have hg := comap_ofPotential (c := c) g i
  have hh := comap_ofPotential (c := c) h i.rev
  rw [Fin.rev_rev] at hh
  refine ObjectProperty.FullSubcategory.ext (Config.ext ((Config.isPairFun _).ext_of_root
    (Config.isPairFun _) (0 : Fin 3) fun p => ?_))
  change Twisted.comap _ (_⁻¹ * _) = Twisted.comap _ (_⁻¹ * _)
  fin_cases p
  · simp
  · simpa using hg
  · simp [hg, hh]

/-- A bicharacter whose braided category is that of the double loops in the double delooping of `c`,
composed through their cocycles, is the transpose of `c`. -/
theorem eq_flip_of_loopComparisons {b : A →+ A →+ B}
    (C : LoopComparisons (space c) (point c) (Labelled b)) (hr : C.realize = realizeLoops b)
    (hτ : ∀ T, Labelled.label (C.tensorIso.hom.app T) =
      -(((chainConfig ⦋2⦌).obj T).obj.g 0 1).φ 0 1 2) : b = c.flip := by
  have hl (s : Grid c ⦋1⦌ ⦋2⦌) : (readingSection c b).label C.toEndComparisons s =
      -(s.obj.g 0 1).φ 0 1 2 :=
    (hτ _).trans (congrArg (fun u => -(u.obj.g 0 1).φ 0 1 2)
      (Functor.congr_obj ((readingSection c b).chain_comp ⦋2⦌) s))
  ext g h
  obtain ⟨h₁, h₂⟩ := diagonalGrid_steps (c := c) h g
  obtain ⟨h₁', h₂'⟩ := antidiagonalGrid_steps (c := c) h g
  have key := (readingSection c b).label_braiding C hr (row_diagonalGrid h g) (by simp [h₁])
    (by simp [h₂]) ?_ ?_
  · obtain ⟨P, Q, hP, hQ, key⟩ := key
    rw [Labelled.label_braiding, hP, hQ, hl, hl] at key
    change b (((diagonalGrid h g).obj.g 0 2).x 1 2) (((diagonalGrid h g).obj.g 0 2).x 0 1) =
      -((diagonalGrid h g).obj.g 0 2).φ 0 1 2 - -((antidiagonalGrid h g).obj.g 0 2).φ 0 1 2 at key
    rw [← (diagonalGrid h g).obj.isPairFun 0 1 2, ← (antidiagonalGrid h g).obj.isPairFun 0 1 2, h₁,
      h₂, h₁', h₂'] at key
    simpa using key
  · rw [hl, hl]
    change -((diagonalGrid h g).obj.g 0 1).φ 0 1 2 = -((antidiagonalGrid h g).obj.g 0 1).φ 0 1 2
    simp [h₁, h₁']
  · rw [hl, hl]
    change -((diagonalGrid h g).obj.g 1 2).φ 0 1 2 = -((antidiagonalGrid h g).obj.g 1 2).φ 0 1 2
    simp [h₂, h₂']

end HigherFusion.BicharacterLoops
