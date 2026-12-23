import Canon.Lemmas.Links3.Proofs.Category.FusionBases
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Published3.FusionCategory.RSymbols

/-!
# The scalars of a braiding in bases of the fusion spaces

The scalars of a braiding in the bases `Canon.FusionBases` of the fusion spaces are the official
R-symbols of the braiding in the official splitting bases with the same basis vectors.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.FusionBases

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {L : Type w}
  [Fintype L] {fusion : L → L → Finset L} {unit : L}

/-- **The R-symbols** agree: invertible scalars are those of the braiding in given bases of the
fusion spaces exactly when they are its official R-symbols in these bases. -/
theorem hasBraiding_iff (B : Canon.FusionBases k C fusion unit) (R : L → L → L → kˣ) :
    B.HasBraiding R ↔ (official B).HasRSymbols fun x y z => R x y z := by
  refine forall₃_congr fun x y z => ⟨fun h => ?_, fun h _ => h⟩
  by_cases hz : z ∈ fusion x y
  · exact h hz
  · have h1 : (official B).v x y z = 0 := B.incl_eq_zero hz
    have h2 : (official B).v y x z = 0 := B.incl_eq_zero fun h' => hz (B.fusion_comm x y ▸ h')
    rw [h1, h2, map_zero, smul_zero]

end Published3.Links.FusionBases
