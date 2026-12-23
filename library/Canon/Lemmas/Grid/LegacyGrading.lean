/-
Bridge between the two descriptions of the Maslov and Alexander functions of a grid diagram:
`Grid.maslov`, `GridDiagram.alexanderGrading` of `Canon/Topology/Knot/Grid`, which count pairs
of points with rational coordinates, and `Grid.Diagram.maslov`, `Grid.Diagram.alexander` of
`Canon/Grid/Grading.lean`, which count pairs of points with doubled natural coordinates.
-/
import Canon.Topology.Knot.Grid.AlexanderGrading
import Canon.Grid.Grading
import Canon.Lemmas.Grid.LegacyRect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Maslov and Alexander functions: the two descriptions agree

Halving both coordinates is a strictly increasing map from `ℕ × ℕ` to `ℚ × ℚ`, so it does not
change the counts `I(A, B)`; it takes the doubled points of a state and of the decorations to
their points in the fundamental domain.

## Main results

* `Grid.Legacy.countI_image_half`: `I` of the halved sets is `Grid.pairCount`.
* `Grid.Legacy.maslov_eq`: the two Maslov functions agree.
* `Grid.Legacy.alexanderGrading_eq`: the two Alexander functions agree.
-/

namespace Grid

namespace Legacy

variable {n : ℕ}

/-- The point of the plane with half the coordinates. -/
def half (p : ℕ × ℕ) : ℚ × ℚ := ((p.1 : ℚ) / 2, (p.2 : ℚ) / 2)

/-- Halving both coordinates of a point of `ℕ × ℕ` is an injective map. -/
theorem half_injective : Function.Injective half := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [half, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (a : ℚ) = c := by linarith
  have h2' : (b : ℚ) = d := by linarith
  exact Prod.ext (by exact_mod_cast h1') (by exact_mod_cast h2')

/-- Halving the coordinates does not change the number of pairs of points, one in each of two
finite sets, with the second above and to the right of the first. -/
theorem countI_image_half (A B : Finset (ℕ × ℕ)) :
    countI (A.image half) (B.image half) = pairCount A B := by
  unfold countI pairCount
  rw [← Finset.prodMap_image_product, Finset.filter_image,
    Finset.card_image_of_injective _ (half_injective.prodMap half_injective)]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  simp only [Prod.map_fst, Prod.map_snd, half]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (p.1.1 : ℚ) < p.2.1 := by linarith
    have h2' : (p.1.2 : ℚ) < p.2.2 := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  · rintro ⟨h1, h2⟩
    have h1' : (p.1.1 : ℚ) < p.2.1 := by exact_mod_cast h1
    have h2' : (p.1.2 : ℚ) < p.2.2 := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

/-- Halving the coordinates: the symmetrised count `J` is half of `Grid.symPairCount`. -/
theorem countJ_image_half (A B : Finset (ℕ × ℕ)) :
    countJ (A.image half) (B.image half) = (symPairCount A B : ℚ) / 2 := by
  unfold countJ symPairCount
  rw [countI_image_half, countI_image_half]
  push_cast
  rfl

/-- The points of a state are the halves of its doubled points. -/
theorem statePoints_eq (x : Equiv.Perm (Fin n)) :
    statePoints x = (statePointsB x).image half := by
  unfold statePoints statePointsB
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp [half]

/-- The decorations of the columns in `s`, at the centres of their squares, are the halves of
their doubled points. -/
theorem image_centre_eq (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    s.image (fun i : Fin n => (((i : ℕ) : ℚ) + 1 / 2, ((σ i : ℕ) : ℚ) + 1 / 2)) =
      (markPoints σ s).image half := by
  unfold markPoints
  rw [Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp only [Function.comp_apply, half, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Prod.mk.injEq]
  constructor <;> ring

/-- The `O`s of a grid diagram are the halves of their doubled points. -/
theorem oPoints_eq (G : GridDiagram n) :
    oPoints G = (markPoints (toDiagram G).O Finset.univ).image half :=
  image_centre_eq G.O Finset.univ

/-- **The two Maslov functions agree.** -/
theorem maslov_eq (G : GridDiagram n) (x : Equiv.Perm (Fin n)) :
    Grid.maslov G x = (toDiagram G).maslov x := by
  unfold Grid.maslov Diagram.maslov symPairCount
  rw [statePoints_eq, oPoints_eq, countI_image_half, countI_image_half, countI_image_half,
    countI_image_half]
  ring

/-- The components of the link of a grid diagram in the two descriptions: both are the classes
of columns under the same permutation, and a class goes to itself. -/
def componentEquiv (G : GridDiagram n) :
    {k : G.Component // ∃ c : Fin n, G.componentOf c = k} ≃ (toDiagram G).Component where
  toFun k := k.1
  invFun c := ⟨c, Quotient.exists_rep c⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence `componentEquiv G` sends the component of the column `i` of `G` to the component
`(toDiagram G).comp i` of the same column. -/
@[simp] theorem componentEquiv_componentOf (G : GridDiagram n) (i : Fin n) :
    componentEquiv G ⟨G.componentOf i, i, rfl⟩ = (toDiagram G).comp i := rfl

/-- The columns of a component are the same in the two descriptions. -/
theorem columns_eq (G : GridDiagram n)
    (k : {k : G.Component // ∃ c : Fin n, G.componentOf c = k}) :
    Finset.univ.filter (fun c => G.componentOf c = k.1) =
      (toDiagram G).columns (componentEquiv G k) :=
  rfl

/-- **The two Alexander functions agree.** -/
theorem alexanderGrading_eq (G : GridDiagram n) (x : Equiv.Perm (Fin n))
    (k : {k : G.Component // ∃ c : Fin n, G.componentOf c = k}) :
    G.alexanderGrading x k = (toDiagram G).alexander x (componentEquiv G k) := by
  unfold GridDiagram.alexanderGrading Diagram.alexander Diagram.numO
  simp only [columns_eq]
  have hX : ∀ s : Finset (Fin n), s.image G.xPoint = (markPoints (toDiagram G).X s).image half :=
    fun s => image_centre_eq G.X s
  have hO : ∀ s : Finset (Fin n), s.image G.oPoint = (markPoints (toDiagram G).O s).image half :=
    fun s => image_centre_eq G.O s
  rw [hX, hO, hX, statePoints_eq, oPoints_eq]
  simp only [countJ_image_half]
  rw [Rat.mkRat_eq_div]
  push_cast
  ring

end Legacy

end Grid
