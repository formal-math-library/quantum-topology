import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonSquare

/-!
# Comparisons of sections along squares and along open immersions

The comparisons of sections along maps of torsors commute with restriction and around squares.
Along an open immersion they are bijective on the opens of its range.

## Main results

* `LanglandsSpectral.comparisonHom_square`
* `LanglandsSpectral.bijective_comparisonHom`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  {f : Y' ⟶ Y} (m : MapOver f Q P) (V : FDComod.{u, u} k H)

/-- The restriction of a comparison is the comparison to the smaller open. -/
theorem res_comparisonHom_le {U : Y.left.Opens} {U' U'' : Y'.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ U)
    (h' : U'' ≤ U') (s : Γ(P.associatedBundle V, U)) :
    (Q.associatedBundle V).res h' (comparisonHom m V h s) = comparisonHom m V (h'.trans h) s :=
  Scheme.Modules.res_res (M := Q.associatedBundle V) h h' _

/-- The comparison of a restriction is the comparison from the larger open. -/
theorem comparisonHom_res {U W : Y.left.Opens} {U' : Y'.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ W)
    (h' : W ≤ U) (s : Γ(P.associatedBundle V, U)) :
    comparisonHom m V h ((P.associatedBundle V).res h' s) =
      comparisonHom m V (h.trans (f.left.preimage_mono h')) s :=
  (congrArg ((Q.associatedBundle V).presheaf.map (homOfLE h).op)
    (ConcreteCategory.congr_hom
      ((bundleComparison m V).mapPresheaf.naturality (homOfLE h').op) s)).trans
    (Scheme.Modules.res_res (M := Q.associatedBundle V) (f.left.preimage_mono h') h _)

/-- **Along an open immersion the comparison is bijective on the opens of its range.** -/
theorem bijective_comparisonHom [IsOpenImmersion f.left] {U : Y.left.Opens} {U' : Y'.left.Opens}
    (h : U' ≤ f.left ⁻¹ᵁ U) (hU : f.left ''ᵁ U' = U) :
    Function.Bijective (comparisonHom m V h) := by
  have := isIso_pullbackComparison m V
  have key : ∀ s, comparisonHom m V h s = (pullbackComparison m V).app U'
      (Scheme.Modules.pullbackSectionHom f.left (P.associatedBundle V) h s) := fun s => by
    refine (congrArg ((Q.associatedBundle V).presheaf.map (homOfLE h).op)
      (pullbackComparison_app_pullbackSec m V U s)).symm.trans ?_
    exact (ConcreteCategory.congr_hom
      ((pullbackComparison m V).mapPresheaf.naturality (homOfLE h).op)
      (Scheme.Modules.pullbackSec f.left (P.associatedBundle V) U s)).symm
  rw [show (comparisonHom m V h : Γ(P.associatedBundle V, U) → Γ(Q.associatedBundle V, U')) = _
    from funext key]
  exact (ConcreteCategory.bijective_of_isIso ((pullbackComparison m V).app U')).comp
    (Scheme.Modules.bijective_pullbackSection_of_isOpenImmersion f.left _ h hU)

section Square

variable {Y₁ Y₂ Z : Over (Spec (CommRingCat.of k))}
  {Q₁ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₁}
  {Q₂ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₂}
  {R : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Z}
  {a₁ : Y₁ ⟶ Y} {a₂ : Y₂ ⟶ Y} {b₁ : Z ⟶ Y₁} {b₂ : Z ⟶ Y₂}

/-- **The comparisons around a square of maps of torsors agree.** -/
theorem comparisonHom_square (m₁ : MapOver a₁ Q₁ P) (n₁ : MapOver b₁ R Q₁)
    (m₂ : MapOver a₂ Q₂ P) (n₂ : MapOver b₂ R Q₂) (hm : n₁.hom ≫ m₁.hom = n₂.hom ≫ m₂.hom)
    {U : Y.left.Opens} {U₁ : Y₁.left.Opens} {U₂ : Y₂.left.Opens} {W : Z.left.Opens}
    (h₁ : U₁ ≤ a₁.left ⁻¹ᵁ U) (h₁' : W ≤ b₁.left ⁻¹ᵁ U₁) (h₂ : U₂ ≤ a₂.left ⁻¹ᵁ U)
    (h₂' : W ≤ b₂.left ⁻¹ᵁ U₂) (s : Γ(P.associatedBundle V, U)) :
    comparisonHom n₁ V h₁' (comparisonHom m₁ V h₁ s) =
      comparisonHom n₂ V h₂' (comparisonHom m₂ V h₂ s) :=
  (comparisonHom_res n₁ V h₁' h₁ ((bundleComparison m₁ V).app U s)).trans
    ((bundleComparison_square m₁ n₁ m₂ n₂ hm V U (h₁'.trans (b₁.left.preimage_mono h₁))
      (h₂'.trans (b₂.left.preimage_mono h₂)) s).trans
        (comparisonHom_res n₂ V h₂' h₂ ((bundleComparison m₂ V).app U s)).symm)

end Square

end LanglandsSpectral

end
