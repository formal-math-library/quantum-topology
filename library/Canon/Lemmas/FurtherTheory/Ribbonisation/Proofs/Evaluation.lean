/-
The values of the lines of a foam with the networks drawn on its discs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Networks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerLabel

/-!
# The value of a line with the networks of discs on it

In a ribbonisation of the foam dual to a triangulation the networks drawn on its discs end on its
lines.  The value of the line dual to a triangle with the networks that end there is the product of
the actions of their points.

## Main definitions

* `FurtherTheory.Orbifold.lineExponent t f F`: the exponents of the weights of the discs whose
  networks end on the line dual to the triangle `F`.

## Main results

* `FurtherTheory.Orbifold.exists_lineWithNetworks_eq_lineWeight`: the value of the line dual to a
  triangle.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold

noncomputable section

universe w v u

namespace FurtherTheory.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  (t : BordismTriangulation W τ τ') (f : t.toTriangulation.Simplex 1 → t.toTriangulation.Simplex 2)
  (F : t.toTriangulation.Simplex 2)

/-- The exponents of the weights in the three regions beside the line dual to the triangle `F`, if
the network on the disc dual to the edge `e` ends on the line dual to the triangle `f e`. -/
def lineExponent (a : Fin 3) : ℕ :=
  if f (F.face (![1, 2, 0] a)) = F then dualWeight t (F.face (![1, 2, 0] a)).1 else 0

/-- **The line dual to a triangle**, with the networks of the discs that end there, is an expression
between two pieces of the line whose value is the product of the weights of these discs. -/
theorem exists_lineWithNetworks_eq_lineWeight {N : t.toTriangulation.Simplex 1 → RibbonDiagramB C
      (FreeMonoidalCategory.of (D.A, true)) (FreeMonoidalCategory.of (D.A, true))}
    (hN : ∀ e, IsNetwork (D.discLabel t e) (N e) 1) :
    ∃ E : RibbonDiagramB C (FreeMonoidalCategory.of (D.T, true))
        (FreeMonoidalCategory.of (D.T, true)),
      D.lineWithNetworks t f N ⟨D.T, D.bimodule⟩ F =
          (RibbonDiagramB.id _).comp (E.comp (RibbonDiagramB.id _)) ∧
        RibbonDiagramB.eval θ E = (lineWeight D (lineExponent t f F) : End D.T) := by
  obtain ⟨E, hE, hv⟩ := D.exists_lineWithNetworks_eq t f (fun e => isCentralEnd_psiPow D _) hN
    ⟨D.T, D.bimodule⟩ F
  refine ⟨E, hE, hv.trans ?_⟩
  have key (a : Fin 3) : (if f (F.face (![1, 2, 0] a)) = F then
        D.actOnLine ⟨D.T, D.bimodule⟩ (![1, 2, 0] a) (D.discLabel t (F.face (![1, 2, 0] a)))
      else 𝟙 D.T) = (regionWeight D a ^ lineExponent t f F a : End D.T) := by
    unfold lineExponent
    split_ifs
    · fin_cases a
      exacts [actLeftBy_psiPow D _, actRightBy_psiPow D 0 _, actRightBy_psiPow D 1 _]
    · exact (pow_zero (regionWeight D a)).symm
  have h := (regionWeight_commute D 1 0).pow_pow (lineExponent t f F 1) (lineExponent t f F 0)
  exact congrArg₂ (· ≫ ·) (key 2) ((congrArg₂ (· ≫ ·) (key 0) (key 1)).trans h.eq)

end FurtherTheory.Orbifold
