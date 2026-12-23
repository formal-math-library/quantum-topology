import Canon.Lemmas.LanglandsStatement.Whittaker.Character

/-!
# Characters of `Bun_{N,F}` with zeros

A point of `Bun_{N,F}` has a class in the first cohomology of the line `L_α` of every simple root
`α`. Maps `f_α : L_α → ω` send these classes to the first cohomology of `ω`, which is a line: the
sum of the results is a character of `Bun_{N,F}`. For `F = ρ(ω)` and isomorphisms `f_α` it is the
extension character.

## Main definitions

* `LanglandsStatement.IsCechTrace`: a trace on the first cohomology of `ω`, read on two charts.
* `LanglandsStatement.HasClassValue`: the value of a functional at the class of a point.
* `LanglandsStatement.IsCharacterOn`, `LanglandsStatement.IsCharacterOf`: the character of maps
  `f_α`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- A functional on the differentials on the intersection of two affine opens that cover the curve,
with kernel the differences of differentials on the two opens. -/
structure IsCechTrace (U₀ U₁ : C.left.Opens)
    (t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k) : Prop where
  isAffineOpen₀ : IsAffineOpen U₀
  isAffineOpen₁ : IsAffineOpen U₁
  sup_eq_top : U₀ ⊔ U₁ = ⊤
  map_add : ∀ x y, t (x + y) = t x + t y
  map_smul : ∀ (a : k) x, t ((show Γ(C.left, U₀ ⊓ U₁) from
    algebraMap k (overSections C.hom (U₀ ⊓ U₁)) a) • x) = a * t x
  surjective : Function.Surjective t
  eq_zero_iff : ∀ x, t x = 0 ↔
    ∃ p q, sectionRes (Scheme.canonicalBundle C.hom) inf_le_left p -
      sectionRes (Scheme.canonicalBundle C.hom) inf_le_right q = x

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {F : SchemeTorsor P.torusGroup C}

/-- The crossed functions of a point on the two pieces of its bundle differ by a combination of
sections of `L_α`; the functional `l` has the value `s` there. -/
def HasClassValue (ξ a : H ⧸ P.borel) {α : X} (U₀ U₁ : C.left.Opens)
    (l : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) → k) (A : BunUnipotentPoint P C F)
    (s : A.borel.algebra) : Prop :=
  ∃ (f₀ : borelFunctions A U₀) (f₁ : borelFunctions A U₁) (n : ℕ)
    (c : Fin n → Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁))
    (r : Fin n → A.borel.algebra),
    A.borel.torsor.IsCrossed ξ a (preimageOpen A U₀) f₀ ∧
      A.borel.torsor.IsCrossed ξ a (preimageOpen A U₁) f₁ ∧
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_left : U₀ ⊓ U₁ ≤ U₀)) f₀ -
          totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_right : U₀ ⊓ U₁ ≤ U₁))
            f₁ =
        ∑ j, scalarFunctions A (U₀ ⊓ U₁) (r j) * pullFixed A (U₀ ⊓ U₁) (lineFunction (c j)) ∧
      s = ∑ j, l (c j) • r j

variable (P : Pinning k H X) {F : SchemeTorsor P.toBorelTorus.torusGroup C}
  (f : ∀ α : P.simpleRoots,
    F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle C.hom)
  (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory)

/-- The character of `Bun_{N,F}` of maps `f_α : L_α → ω`, read on two charts with a trace. -/
def IsCharacterOn (U₀ U₁ : C.left.Opens) (t : Γ(Scheme.canonicalBundle C.hom, U₀ ⊓ U₁) → k) :
    Prop :=
  ∃ r : P.simpleRoots → ∀ A, A.borel.algebra,
    (∀ α : P.simpleRoots, ∃ ξ a : H ⧸ P.borel, IsSimpleRootCoordinate P α.1 ξ a ∧
      ∀ A, HasClassValue ξ a U₀ U₁ (fun c ↦ t ((f α).app (U₀ ⊓ U₁) c)) A (r α A)) ∧
      ∀ A, lineValue χ A = ∑ᶠ α : P.simpleRoots, r α A

/-- The character of `Bun_{N,F}` of maps `f_α : L_α → ω`. -/
def IsCharacterOf : Prop :=
  ∃ (U₀ U₁ : C.left.Opens) (t : _ → k), IsCechTrace U₀ U₁ t ∧ IsCharacterOn P f χ U₀ U₁ t

end LanglandsStatement

end
