import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Lattice

/-!
# Modifications along a disc, bundled

The square of a disc along an ideal sheaf, its punctured disc and the complement of the support,
with a torsor on the complement, and the torsors on the whole extending that one compatibly with
the square.  For two of these, exponents with the multiples of the first by the power of the ideal
partners in the second and containing the multiples of the second by another power.

## Main definitions

* `LanglandsSpectral.DiscSquare`, `LanglandsSpectral.DiscSquare.Side`
* `LanglandsSpectral.DiscSquare.Side.IsLattice`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k]

/-- The square of a disc along an ideal and the complement of its support, with a torsor on the
complement and its inverse image on the punctured disc. -/
structure DiscSquare (H : Type u) [CommRing H] [HopfAlgebra k H]
    (Y : Over (Spec (CommRingCat.of k))) where
  /-- The disc. -/
  D : Over (Spec (CommRingCat.of k))
  /-- The complement of the support. -/
  Y₀ : Over (Spec (CommRingCat.of k))
  /-- The punctured disc. -/
  D₀ : Over (Spec (CommRingCat.of k))
  /-- The disc maps to the space. -/
  j : D ⟶ Y
  /-- The inclusion of the complement. -/
  ι : Y₀ ⟶ Y
  /-- The inclusion of the punctured disc. -/
  κ : D₀ ⟶ D
  /-- The punctured disc maps to the complement. -/
  j₀ : D₀ ⟶ Y₀
  /-- The ideal. -/
  I : Y.left.IdealSheafData
  /-- The torsor on the complement. -/
  P₀ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₀
  /-- The torsor on the punctured disc. -/
  Q₀ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) D₀
  /-- The map of torsors over the map of the punctured disc. -/
  m₀ : MapOver j₀ Q₀ P₀
  isDiscAlong : IsDiscAlong j I
  isAffine : IsAffine D.left
  isOpenImmersion_ι : IsOpenImmersion ι.left
  isOpenImmersion_κ : IsOpenImmersion κ.left
  opensRange_ι : ι.left.opensRange = I.support.compl
  opensRange_κ : κ.left.opensRange = j.left ⁻¹ᵁ I.support.compl
  comm : j₀ ≫ ι = κ ≫ j

namespace DiscSquare

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Over (Spec (CommRingCat.of k))}

instance (c : DiscSquare H Y) : IsAffine c.D.left := c.isAffine

instance (c : DiscSquare H Y) : IsOpenImmersion c.ι.left := c.isOpenImmersion_ι

instance (c : DiscSquare H Y) : IsOpenImmersion c.κ.left := c.isOpenImmersion_κ

/-- A torsor on the whole that extends that on the complement, with its inverse image on the
disc. -/
structure Side (c : DiscSquare H Y) where
  /-- The torsor. -/
  P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y
  /-- Its inverse image on the disc. -/
  Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) c.D
  /-- The map from the inverse image. -/
  m : MapOver c.j Q P
  /-- The extension on the space. -/
  e : MapOver c.ι c.P₀ P
  /-- The extension on the disc. -/
  d : MapOver c.κ c.Q₀ Q
  comm : c.m₀.hom ≫ e.hom = d.hom ≫ m.hom

variable {c : DiscSquare H Y}

/-- The image on an affine open of the disc of the multiples by the power `M` of the ideal of the
sections of the first side. -/
abbrev Side.image (F F' : c.Side) (V : FDComod.{u, u} k H) (M : ℕ) (A : c.D.left.affineOpens) :
    Submodule Γ(c.D.left, A.1) Γ(F'.Q.associatedBundle V, A.1) :=
  discImage V F.d F'.d ((c.I ^ M).comap c.j.left) A

/-- Multiples of the first side by the power `M` of the ideal have partners in the second, which
contain the multiples of the second by the power `M'`. -/
structure Side.IsLattice (F F' : c.Side) (V : FDComod.{u, u} k H) (M M' : ℕ) : Prop where
  partner : ∀ n ∈ ((c.I ^ M).comap c.j.left).ideal ⟨⊤, isAffineOpen_top c.D.left⟩ •
    (⊤ : Submodule Γ(c.D.left, ⊤) Γ(F.Q.associatedBundle V, ⊤)),
    ∃ n', (n, n') ∈ partners F.d F'.d V ⊤
  contains : ∀ n' ∈ ((c.I ^ M').comap c.j.left).ideal ⟨⊤, isAffineOpen_top c.D.left⟩ •
    (⊤ : Submodule Γ(c.D.left, ⊤) Γ(F'.Q.associatedBundle V, ⊤)),
    n' ∈ F.image F' V M ⟨⊤, isAffineOpen_top c.D.left⟩

end DiscSquare

end LanglandsSpectral

end
