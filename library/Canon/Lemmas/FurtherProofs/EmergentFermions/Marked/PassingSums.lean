/-
Adjoints and sums of 1-morphisms that commute with cells between half-braidings.
-/
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SumNaturality

/-!
# Adjoints and sums of 1-morphisms that commute with cells

The 1-morphisms that commute with two cells over a 1-morphism between half-braided objects are
closed under adjoints, retracts and finite sums.

* `FurtherProofs.EmergentFermions.CellsCommute.rightAdjoint` and
  `FurtherProofs.EmergentFermions.CellsCommute.leftAdjoint`: adjoints.
* `FurtherProofs.EmergentFermions.CellsCommute.of_sum`: retracts and finite sums.
-/

universe w v u

open CategoryTheory Bicategory FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X X' : HalfBraided MD}
  {s : X.obj ⟶ X'.obj} {x y : D} {γ : CellAt X.braiding.app X'.braiding.app s x}
  {δ : CellAt X.braiding.app X'.braiding.app s y} {f : x ⟶ y}

/-- The right adjoint of a 1-morphism that commutes with cells does. -/
theorem CellsCommute.rightAdjoint {g : y ⟶ x} (adj : f ⊣ g)
    (h : CellsCommute X.braiding.squares X'.braiding.squares f γ δ) :
    CellsCommute X.braiding.squares X'.braiding.squares g δ γ :=
  (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_of_adjunction
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) adj
    ((cellsCommute_iff_naturality _ _ _).1 h))

/-- The left adjoint of a 1-morphism that commutes with cells does. -/
theorem CellsCommute.leftAdjoint {g : y ⟶ x} (adj : g ⊣ f)
    (h : CellsCommute X.braiding.squares X'.braiding.squares f γ δ) :
    CellsCommute X.braiding.squares X'.braiding.squares g δ γ :=
  (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_of_adjunction'
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) adj
    ((cellsCommute_iff_naturality _ _ _).1 h))

variable [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]

/-- A 1-morphism whose identity is a sum through 1-morphisms that commute with cells does. -/
theorem CellsCommute.of_sum (hD : MD.IsLinear k) {J : Type*} [Fintype J] {g : J → (x ⟶ y)}
    (i : ∀ j, f ⟶ g j) (r : ∀ j, g j ⟶ f) (h : ∑ j, i j ≫ r j = 𝟙 f)
    (hg : ∀ j, CellsCommute X.braiding.squares X'.braiding.squares (g j) γ δ) :
    CellsCommute X.braiding.squares X'.braiding.squares f γ δ := by
  have := hD.toLocallyLinear
  refine (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_of_sum
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) (s := Finset.univ) i r ?_
    fun j _ => (cellsCommute_iff_naturality _ _ _).1 (hg j))
  have h₁ := (map_sum (AddMonoidHom.mk' (fun t : f ⟶ f => MD.tensorHom₂ (𝟙 (𝟙 X.obj)) t)
    fun x y => by simpa using hD.map₂_add_smul_right (𝟙 (𝟙 X.obj)) x y 1) _ _).symm.trans
    ((congrArg (MD.tensorHom₂ (𝟙 (𝟙 X.obj))) h).trans (MD.tensor.map₂_id _))
  exact (LocallyLinear.sum_whiskerRight (k := k) _ _ _).symm.trans
    ((congrArg (· ▷ _) h₁).trans (id_whiskerRight _ _))

end FurtherProofs.EmergentFermions
