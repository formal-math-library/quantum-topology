/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Diagonal
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.AffineSchematic
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImageExists
import Canon.Lemmas.FurtherProofs.BasicBundle.SchematicDescent
import Canon.Lemmas.FurtherProofs.BundleQuotient.ModuliDirectImage

/-!
# Line bundles on the stack of semistable bundles have direct images

The families of an atlas of the stack of semistable bundles and their products over the stack have
affine bases, and its moduli space is separated.  So a line bundle on the stack has a direct image
there, also when it does not come from a line bundle on the moduli space.

## Main results

* `AlgebraicGeometry.StackModule.exists_isDirectImage_of_isAffine`: for stacks with an affine atlas.
* `BundleQuotient.exists_isDirectImage_of_isModuliSpace`: for the stack of semistable bundles.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands HopfAlgebra Polynomial
open RightComodule StatementNotions StackModule
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)

/-- Two families over affine schemes in a stack with affine diagonal have a product over an affine
scheme. -/
theorem CategoryTheory.Functor.HasSchematicDiagonal.exists_affine_product {B : Scheme.{u}}
    {Y : Type w} [Category.{u} Y] {π : Y ⥤ Over B} [π.IsFiberedInGroupoids]
    (hΔ : π.HasSchematicDiagonal @IsAffineHom) {x t : Y} [IsAffineHom (π.obj x).hom]
    [IsAffine (π.obj t).left] : ∃ (c : Y) (φ : c ⟶ x) (ψ : c ⟶ t), IsAffine (π.obj c).left ∧
      Nonempty (IsLimit (BinaryFan.mk φ ψ)) := by
  have h : π.IsSchematicAt ⊤ x := fun t => by
    obtain ⟨c, φ, ψ, h⟩ := hΔ.exists_product x t
    exact ⟨c, φ, ψ, h, trivial⟩
  obtain ⟨c, φ, ψ, hc, h, -⟩ := h.inf_isAffineHom hΔ t
  exact ⟨c, φ, ψ, isAffine_of_isAffineHom (π.map ψ).left, hc⟩

/-- **A line bundle on a stack with an affine atlas has a direct image** on a separated scheme. -/
theorem AlgebraicGeometry.StackModule.exists_isDirectImage_of_isAffine {k : Type u} [Field k]
    {Y : Type w} [Category.{u} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} [π.IsFiberedInGroupoids]
    {M : Cocone π} [IsSeparated M.pt.hom] {L : StackModule π} (hL : L.IsLineBundle) {I : Type u}
    [Finite I] {x : I → Y} (hx : ∀ (y : Y) (q : (π.obj y).left), ∃ (z : Y) (g : z ⟶ y) (i : I)
      (_ : z ⟶ x i), IsOpenImmersion (π.map g).left ∧ q ∈ Set.range (π.map g).left)
    (hxa : ∀ i, IsAffine (π.obj (x i)).left)
    (h : ∀ i j, ∃ (p : Y) (φ : p ⟶ x i) (ψ : p ⟶ x j), IsAffine (π.obj p).left ∧
      ∀ {z : Y} (f : z ⟶ x i) (g : z ⟶ x j), ∃ u, u ≫ φ = f ∧ u ≫ ψ = g) :
    ∃ (N : M.pt.left.Modules) (_ : N.IsQuasicoherent)
      (c : ofQuasicoherent M.ι.app M.w N ⟶ L), IsDirectImage c := by
  choose p φ ψ hp hφψ using h
  have key (y : Y) (hy : IsAffine (π.obj y).left) :
      QuasiCompact (toPoint M y) ∧ QuasiSeparated (toPoint M y) := by
    have : IsAffineHom (toPoint M y ≫ M.pt.hom) := isAffineHom_of_isAffine _
    have : IsAffineHom (toPoint M y) := .of_comp _ M.pt.hom
    exact ⟨inferInstance, inferInstance⟩
  exact exists_isDirectImage hL hx φ ψ (hφψ _ _) (fun i => key _ (hxa i))
    fun i j => key _ (hp i j)

namespace BundleQuotient

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} (hG : IsReductive ℂ H)
  (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve ℂ,
    ∃ F : TwoChartTorsor H C.toTwoChartCurve ℂ[X],
      Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
        Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T'))
  {V : BlockRepresentation ℂ H} (hV : V.IsIrreducible)

include hG hline hV

/-- **Line bundles on the stack of semistable bundles have direct images** on its moduli space. -/
theorem exists_isDirectImage_of_isModuliSpace
    {P : ObjectProperty (Bun X ((Spec (.of H)).asOver (Spec (.of ℂ))))}
    (hP : P = Bun.HasSemistableAdjoint) {c : Cocone (P.ι ⋙ Bun.toBase)} (hc : IsModuliSpace c)
    {L : StackModule (P.ι ⋙ Bun.toBase)} (hL : L.IsLineBundle) :
    ∃ (N : c.pt.left.Modules) (_ : N.IsQuasicoherent)
      (φ : StackModule.ofQuasicoherent c.ι.app c.w N ⟶ L), StackModule.IsDirectImage φ := by
  subst hP
  obtain ⟨K, _, _, ν, ι, _, A, Q, hν, hA, _, rfl⟩ :=
    exists_quotient_of_isModuliSpace hG hline hV hc
  have := Bun.isFiberedInGroupoids_hasSemistableAdjoint H X
  have : IsSeparated Q.pt.hom := Q.isSeparated hA hν
  have hxa (i : ι) : IsAffine ((ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
      Bun.toBase).obj (A.obj i)).left :=
    .of_isIso (A.toBase i)
  refine StackModule.exists_isDirectImage_of_isAffine (M := ⟨Q.pt, Q.q⟩) hL (x := A.obj)
    (fun y q => ?_) hxa fun i j => ?_
  · obtain ⟨i, z, g, f, h⟩ := hA.exists_hom y q
    exact ⟨z, g, i, f, h⟩
  · have hi : IsAffine (Bun.toBase.obj (A.obj i).obj).left := hxa i
    have hj : IsAffine (Bun.toBase.obj (A.obj j).obj).left := hxa j
    have : IsAffineHom (Bun.toBase.obj (A.obj i).obj).hom := isAffineHom_of_isAffine _
    obtain ⟨p, φ, ψ, hp, ⟨h⟩⟩ := Functor.HasSchematicDiagonal.exists_affine_product
      Bun.hasSchematicDiagonal_isAffineHom (x := (A.obj i).obj) (t := (A.obj j).obj)
    refine ⟨⟨p, (A.obj i).property.of_hom φ⟩, ObjectProperty.homMk φ, ObjectProperty.homMk ψ, hp,
      fun f g => ?_⟩
    obtain ⟨u, h₁, h₂⟩ := BinaryFan.IsLimit.lift' h f.hom g.hom
    exact ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩

end BundleQuotient
