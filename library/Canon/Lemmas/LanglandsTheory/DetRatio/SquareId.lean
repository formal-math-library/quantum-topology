import Canon.Lemmas.LanglandsTheory.DetRatio.ComparisonId
import Canon.Lemmas.LanglandsTheory.DetRatio.SideMaps
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareCompat

/-!
# The identity of a disc square

The identity of a disc square over the identity of the algebra, with the identities of its sides,
respects all lattices and is the identity of the stack, so readings follow it.

## Main definitions

* `LanglandsTheory.squareId`, `LanglandsTheory.sideId`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

/-- The identity of a disc square. -/
def squareId (c : DiscSquare H (X ⊗ testScheme R)) : DiscSquare.Hom (testHom (𝟙 R)) c c where
  π := 𝟙 c.D
  comm := by rw [whiskerLeft_testHom_id, Category.id_comp, Category.comp_id]
  ideal_le := by
    rw [whiskerLeft_testHom_id, Over.id_left, Scheme.IdealSheafData.comap_id]

variable {c : DiscSquare H (X ⊗ testScheme R)}

/-- The identity of a side. -/
def sideId (F : c.Side) : DiscSquare.Side.Hom (squareId c) F F where
  p := .idMap F.P (whiskerLeft_testHom_id R)
  q := .idMap F.Q rfl
  comm := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The identities of two sides respect the lattices. -/
theorem isLatticeHom_sideId {E F : c.Side} {V : FDComod.{u, u} k H} {M M' : ℕ}
    (hL : E.IsLattice F V M M') : IsLatticeHom (sideId E) (sideId F) V hL hL :=
  isLatticeHom_of_complement (sideId E) (sideId F) V (σ₀ := 𝟙 c.Y₀)
    (by rw [whiskerLeft_testHom_id, Category.id_comp, Category.comp_id]) (.idMap c.P₀ rfl)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [whiskerLeft_testHom_id, Over.id_left, Scheme.IdealSheafData.comap_id])

variable [Algebra.FiniteType k H]

omit [Algebra.FiniteType k H] in
/-- The identity of a side is the identity of its bundle. -/
theorem sideMap_sideId (F : c.Side) : sideMap (sideId F) = 𝟙 (sideObj F) :=
  BunPoint.Hom.ext rfl rfl

omit [Algebra.FiniteType k H] in
/-- A map of values corresponds to itself along identities. -/
theorem carries_sideId {L : StackLine (bunStack X (hopfGroup k H))} {F G : c.Side}
    (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)) :
    L.Carries (sideMap (sideId F)) (sideMap (sideId G)) a a := fun x => by
  rw [sideMap_sideId, sideMap_sideId, L.map_id, L.map_id]

variable [IsSeparated X.hom] {E F : c.Side} {M : ℕ} {T : Type u} [AddCommGroup T] [Module R T]

omit [IsSeparated X.hom] in
/-- The sections on the disc are kept. -/
theorem discSections_sideId (x : Γ(F.Q.associatedBundle (adjointComodule k H),
      (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)) :
    discSections (sideId F) x = x :=
  (comparisonHom_eq_res (adjointComodule k H) rfl _ rfl (discBase_le (squareId c) le_top) le_rfl
    x).trans (Scheme.Modules.res_self _)

omit [IsSeparated X.hom] in
/-- The identity follows the sections on the discs. -/
theorem isReadingMap_id {q : ∀ W : (testScheme R).left.affineOpens,
      T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W} :
    IsReadingMap (sideId F) q q (LinearMap.id : T →ₗ[R] T) := fun t x hx => by
  rw [discSections_sideId]
  exact hx

end LanglandsTheory

end
