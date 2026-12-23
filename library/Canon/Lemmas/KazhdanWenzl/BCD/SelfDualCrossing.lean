import Canon.Lemmas.KazhdanWenzl.BCD.Rotation
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The crossing and the duality of a self-dual object on three strands

Let `X` be an object of a braided monoidal category with an exact pairing with itself, with
coevaluation `η` and evaluation `ε`. Write `c` for the braiding of `X` with itself and
`e = ε ≫ η` for the composite endomorphism of `X ⊗ X`. On `(X ⊗ X) ⊗ X` there are two copies
of each, on the first two and on the last two factors.

* `KazhdanWenzl.SelfDual.capFirst`, `KazhdanWenzl.SelfDual.capLast`,
  `KazhdanWenzl.SelfDual.cupFirst`, `KazhdanWenzl.SelfDual.cupLast`: the four maps between `X`
  and `(X ⊗ X) ⊗ X` made of `η` and `ε`.
* `KazhdanWenzl.SelfDual.cupCap_first_last_first` and its companion: `e e' e = e` for the two
  copies.
* `KazhdanWenzl.SelfDual.capFirst_braiding` and its companions: the naturality of the braiding
  moves a cup or a cap past a strand, which gives `g g' e = e' e = e' g g'` for the copies `g`,
  `g'` of `c` (`KazhdanWenzl.SelfDual.cupCap_first_cLast_cFirst` and its three companions).
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory BraidedCategory
open TubaWenzl (cupcap)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace SelfDual

section Place

variable (X : C)

/-- An endomorphism of `X ⊗ X` on the first two factors of `(X ⊗ X) ⊗ X`. -/
def onFirst {X : C} (f : X ⊗ X ⟶ X ⊗ X) : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X :=
  f ▷ X

/-- An endomorphism of `X ⊗ X` on the last two factors of `(X ⊗ X) ⊗ X`. -/
def onLast {X : C} (f : X ⊗ X ⟶ X ⊗ X) : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X :=
  (α_ X X X).hom ≫ X ◁ f ≫ (α_ X X X).inv

variable [ExactPairing X X]

/-- The coevaluation on the first two factors: `X ⟶ (X ⊗ X) ⊗ X`. -/
def capFirst : X ⟶ (X ⊗ X) ⊗ X :=
  (λ_ X).inv ≫ η_ X X ▷ X

/-- The coevaluation on the last two factors: `X ⟶ (X ⊗ X) ⊗ X`. -/
def capLast : X ⟶ (X ⊗ X) ⊗ X :=
  (ρ_ X).inv ≫ X ◁ η_ X X ≫ (α_ X X X).inv

/-- The evaluation on the first two factors: `(X ⊗ X) ⊗ X ⟶ X`. -/
def cupFirst : (X ⊗ X) ⊗ X ⟶ X :=
  ε_ X X ▷ X ≫ (λ_ X).hom

/-- The evaluation on the last two factors: `(X ⊗ X) ⊗ X ⟶ X`. -/
def cupLast : (X ⊗ X) ⊗ X ⟶ X :=
  (α_ X X X).hom ≫ X ◁ ε_ X X ≫ (ρ_ X).hom

/-- `ε ≫ η` on the first two factors is a cup followed by a cap. -/
theorem onFirst_cupCap : onFirst (cupcap X) = cupFirst X ≫ capFirst X := by
  simp [onFirst, cupcap, cupFirst, capFirst]

/-- `ε ≫ η` on the last two factors is a cup followed by a cap. -/
theorem onLast_cupCap : onLast (cupcap X) = cupLast X ≫ capLast X := by
  simp [onLast, cupcap, cupLast, capLast]

/-- The first zigzag identity. -/
@[reassoc (attr := simp)]
theorem capLast_cupFirst : capLast X ≫ cupFirst X = 𝟙 X := by
  simp [capLast, cupFirst, ExactPairing.coevaluation_evaluation_assoc]

/-- The second zigzag identity. -/
@[reassoc (attr := simp)]
theorem capFirst_cupLast : capFirst X ≫ cupLast X = 𝟙 X := by
  simp [capFirst, cupLast, ExactPairing.evaluation_coevaluation_assoc]

/-- The two copies `P`, `Q` of `ε ≫ η` satisfy `P Q P = P`. -/
theorem cupCap_first_last_first :
    onFirst (cupcap X) ≫ onLast (cupcap X) ≫ onFirst (cupcap X) = onFirst (cupcap X) := by
  simp only [onFirst_cupCap, onLast_cupCap, Category.assoc, capFirst_cupLast_assoc,
    capLast_cupFirst_assoc]

/-- The two copies `P`, `Q` of `ε ≫ η` satisfy `Q P Q = Q`. -/
theorem cupCap_last_first_last :
    onLast (cupcap X) ≫ onFirst (cupcap X) ≫ onLast (cupcap X) = onLast (cupcap X) := by
  simp only [onFirst_cupCap, onLast_cupCap, Category.assoc, capFirst_cupLast_assoc,
    capLast_cupFirst_assoc]

end Place

section Braided

variable [BraidedCategory C] (X : C) [ExactPairing X X]

/-- A cap on the last two factors, moved past the first strand, is a cap on the first two. -/
@[reassoc]
theorem capLast_braiding :
    capLast X ≫ onFirst (β_ X X).hom ≫ onLast (β_ X X).hom = capFirst X := by
  have h := BraidedCategory.braiding_naturality_right X (η_ X X)
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  simp only [capLast, capFirst, onFirst, onLast, Category.assoc] at h ⊢
  rw [h]
  simp

/-- A cap on the first two factors, moved past the last strand, is a cap on the last two. -/
@[reassoc]
theorem capFirst_braiding :
    capFirst X ≫ onLast (β_ X X).hom ≫ onFirst (β_ X X).hom = capLast X := by
  have h := BraidedCategory.braiding_naturality_left (η_ X X) X
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  simp only [capLast, capFirst, onFirst, onLast, Category.assoc] at h ⊢
  rw [← cancel_mono (α_ X X X).hom]
  simp [h]

/-- A cup on the first two factors, moved past the last strand, is a cup on the last two. -/
@[reassoc]
theorem braiding_cupFirst :
    onFirst (β_ X X).hom ≫ onLast (β_ X X).hom ≫ cupFirst X = cupLast X := by
  have h := BraidedCategory.braiding_naturality_right X (ε_ X X)
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  simp only [cupLast, cupFirst, onFirst, onLast, Category.assoc] at h ⊢
  rw [← cancel_epi (α_ X X X).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [← cancel_mono (λ_ X).inv]
  simp [h]

/-- A cup on the last two factors, moved past the first strand, is a cup on the first two. -/
@[reassoc]
theorem braiding_cupLast :
    onLast (β_ X X).hom ≫ onFirst (β_ X X).hom ≫ cupLast X = cupFirst X := by
  have h := BraidedCategory.braiding_naturality_left (ε_ X X) X
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  simp only [cupLast, cupFirst, onFirst, onLast, Category.assoc] at h ⊢
  rw [← cancel_mono (ρ_ X).inv]
  simp [h]

/-- `g g' e = e' e` for the first copy `e` and the copies `g`, `g'` of the braiding. -/
theorem cupCap_first_cLast_cFirst :
    onFirst (cupcap X) ≫ onLast (β_ X X).hom ≫ onFirst (β_ X X).hom =
      onFirst (cupcap X) ≫ onLast (cupcap X) := by
  simp only [onFirst_cupCap, onLast_cupCap, Category.assoc, capFirst_cupLast_assoc,
    capFirst_braiding]

/-- `g g' e = e' e` for the last copy `e` and the copies `g`, `g'` of the braiding. -/
theorem cupCap_last_cFirst_cLast :
    onLast (cupcap X) ≫ onFirst (β_ X X).hom ≫ onLast (β_ X X).hom =
      onLast (cupcap X) ≫ onFirst (cupcap X) := by
  simp only [onFirst_cupCap, onLast_cupCap, Category.assoc, capLast_cupFirst_assoc,
    capLast_braiding]

/-- `e' g g' = e' e` for the first copy `e'` and the copies `g`, `g'` of the braiding. -/
theorem cFirst_cLast_cupCap_first :
    onFirst (β_ X X).hom ≫ onLast (β_ X X).hom ≫ onFirst (cupcap X) =
      onLast (cupcap X) ≫ onFirst (cupcap X) := by
  simp only [onFirst_cupCap, onLast_cupCap, Category.assoc, capLast_cupFirst_assoc,
    braiding_cupFirst_assoc]

/-- `e' g g' = e' e` for the last copy `e'` and the copies `g`, `g'` of the braiding. -/
theorem cLast_cFirst_cupCap_last :
    onLast (β_ X X).hom ≫ onFirst (β_ X X).hom ≫ onLast (cupcap X) =
      onFirst (cupcap X) ≫ onLast (cupcap X) := by
  simp only [onFirst_cupCap, onLast_cupCap, Category.assoc, capFirst_cupLast_assoc,
    braiding_cupLast_assoc]

omit [ExactPairing X X] in
/-- The Yang–Baxter equation for the two copies of the braiding. -/
theorem cFirst_cLast_cFirst :
    onFirst (β_ X X).hom ≫ onLast (β_ X X).hom ≫ onFirst (β_ X X).hom =
      onLast (β_ X X).hom ≫ onFirst (β_ X X).hom ≫ onLast (β_ X X).hom := by
  rw [← cancel_mono (α_ X X X).hom, ← cancel_epi (α_ X X X).inv]
  simpa [onFirst, onLast] using BraidedCategory.yang_baxter X X X

end Braided

end SelfDual

end KazhdanWenzl
