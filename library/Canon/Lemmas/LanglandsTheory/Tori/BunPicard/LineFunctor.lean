import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.LineComparison
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.TorsorOfLine

/-!
# Bundles for the multiplicative group are line bundles

Sending a torsor of the multiplicative group on `X_R` to its line, and a map of torsors to the
adjoint of the comparison of lines, is a morphism of the stack of bundles to the Picard stack.

## Main definitions

* `LanglandsTheory.BunPicard.lineFunctor`: the functor on points.
* `LanglandsTheory.BunPicard.bunLineMap`: the morphism of stacks.

## Main results

* `LanglandsTheory.BunPicard.lineIso_comp`: the comparisons of lines compose.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped CategoryTheory.Bicategory

namespace LanglandsTheory.BunPicard

section SchemeTorsor

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle

variable {k : Type u} [Field k] {Y Y' Y'' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (multiplicativeGroup k) Y} {Q : SchemeTorsor (multiplicativeGroup k) Y'}
  {R : SchemeTorsor (multiplicativeGroup k) Y''} {f : Y' ⟶ Y} {g : Y'' ⟶ Y'}

/-- The inverse image of the line of the target along a map equal to that of the bases is the
line of the source; schemes, maps and lines are given up to equality. -/
def lineComparisonIso (m : MapOver f Q P) {S S' : Scheme.{u}} (hS : S = Y.left) (hS' : S' = Y'.left)
    {q : S' ⟶ S} (hq : HEq q f.left) {L : S.Modules} (hL : HEq L P.characterLine)
    {L' : S'.Modules} (hL' : HEq L' Q.characterLine) : (Scheme.Modules.pullback q).obj L ≅ L' := by
  subst hS hS'
  exact eqToIso (by rw [eq_of_heq hq, eq_of_heq hL]) ≪≫
    @asIso _ _ _ _ _ (isIso_adjoint_bundleComparison m) ≪≫ eqToIso (eq_of_heq hL').symm

/-- The identification of lines is the adjoint comparison. -/
theorem lineComparisonIso_hom (m : MapOver f Q P) :
    (lineComparisonIso m rfl rfl (HEq.refl f.left) HEq.rfl HEq.rfl).hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).symm
        (bundleComparison m (FDComod.character k (1 : ℤ))) := by
  simp [lineComparisonIso]

/-- The identifications of lines compose. -/
theorem lineComparisonIso_comp (e : MapOver g R Q) (e' : MapOver f Q P) {f' : Y'' ⟶ Y}
    (m : MapOver f' R P) (hm : m.hom = e.hom ≫ e'.hom) (w : g ≫ f = f') {S S' S'' : Scheme.{u}}
    (hS : S = Y.left) (hS' : S' = Y'.left) (hS'' : S'' = Y''.left)
    {q₁ : S'' ⟶ S'} {q₂ : S' ⟶ S} {q₃ : S'' ⟶ S}
    (h₁ : HEq q₁ g.left) (h₂ : HEq q₂ f.left) (h₃ : HEq q₃ f'.left)
    {L : S.Modules} (hL : HEq L P.characterLine) {L' : S'.Modules} (hL' : HEq L' Q.characterLine)
    {L'' : S''.Modules} (hL'' : HEq L'' R.characterLine) (wl : q₁ ≫ q₂ = q₃) :
    (lineComparisonIso m hS hS'' h₃ hL hL'').hom =
      (Scheme.Modules.pullbackCompCongrIso wl L).inv ≫
        (Scheme.Modules.pullback q₁).map (lineComparisonIso e' hS hS' h₂ hL hL').hom ≫
          (lineComparisonIso e hS' hS'' h₁ hL' hL'').hom := by
  subst hS hS' hS''
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hL'
  obtain rfl := eq_of_heq hL''
  obtain rfl : m = e.compOver e' w := MapOver.ext hm
  let V := FDComod.character k (1 : ℤ)
  refine composeMaps_congr wl (L := P.associatedBundle V) (L' := P.characterLine)
    (M := Q.associatedBundle V) (M' := Q.characterLine) (N := R.associatedBundle V)
    (N' := R.characterLine) rfl rfl rfl ?_ ?_ ?_ (adjoint_bundleComparison_compOver e e' w wl V)
  · exact heq_of_eq (lineComparisonIso_hom e').symm
  · exact heq_of_eq (lineComparisonIso_hom e).symm
  · exact heq_of_eq (lineComparisonIso_hom (e.compOver e' w)).symm

/-- The same with the composite as one map. -/
theorem lineComparisonIso_eq_composeMaps (e : MapOver g R Q) (e' : MapOver f Q P) {f' : Y'' ⟶ Y}
    (m : MapOver f' R P) (hm : m.hom = e.hom ≫ e'.hom) (w : g ≫ f = f') {S S' S'' : Scheme.{u}}
    (hS : S = Y.left) (hS' : S' = Y'.left) (hS'' : S'' = Y''.left)
    {q₁ : S'' ⟶ S'} {q₂ : S' ⟶ S} {q₃ : S'' ⟶ S}
    (h₁ : HEq q₁ g.left) (h₂ : HEq q₂ f.left) (h₃ : HEq q₃ f'.left)
    {L : S.Modules} (hL : HEq L P.characterLine) {L' : S'.Modules} (hL' : HEq L' Q.characterLine)
    {L'' : S''.Modules} (hL'' : HEq L'' R.characterLine) (wl : q₁ ≫ q₂ = q₃) :
    (lineComparisonIso m hS hS'' h₃ hL hL'').hom =
      composeMaps wl (lineComparisonIso e' hS hS' h₂ hL hL').hom
        (lineComparisonIso e hS' hS'' h₁ hL' hL'').hom :=
  lineComparisonIso_comp e e' m hm w hS hS' hS'' h₁ h₂ h₃ hL hL' hL'' wl

end SchemeTorsor

section ClassicalLanglands

open AlgebraicGeometry ClassicalLanglands

open AlgebraicGeometry.LineBundleTensor AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The products of `X` with affine schemes, as a functor of the affine schemes. -/
abbrev productScheme : Over (Spec (CommRingCat.of k)) ⥤ Scheme.{u} :=
  tensorLeft X ⋙ Over.forget _

/-- The line of a bundle as a module on the product of `X` with its affine scheme. -/
def lineModule (A : BunPoint X (multiplicativeGroup k)) :
    ((productScheme X).obj ((algSpec (CommRingCat.of k)).rightOp.obj
      ((BunPoint.toAlgebra X _).obj A)).unop).Modules :=
  A.torsor.characterLine

/-- The line of a bundle is the line of its torsor. -/
theorem lineModule_heq (A : BunPoint X (multiplicativeGroup k)) :
    HEq (lineModule X A) A.torsor.characterLine :=
  HEq.rfl

/-- The map of products of `X` with affine schemes under a map of bundles. -/
theorem lineBase_heq (A C : BunPoint X (multiplicativeGroup k)) (m : A ⟶ C) :
    HEq (LineBundleTensor.baseMap (F := productScheme X)
        (H := (algSpec (CommRingCat.of k)).rightOp) ((BunPoint.toAlgebra X _).map m))
      (X ◁ (algSpec (CommRingCat.of k)).map m.map.op).left :=
  HEq.rfl

/-- The scheme under a bundle. -/
theorem lineScheme_eq (A : BunPoint X (multiplicativeGroup k)) :
    (productScheme X).obj ((algSpec (CommRingCat.of k)).rightOp.obj
        ((BunPoint.toAlgebra X _).obj A)).unop =
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.algebra)).left :=
  rfl

/-- The adjoint comparison of lines along a map of bundles. -/
def lineIso (A C : BunPoint X (multiplicativeGroup k)) (m : A ⟶ C) :
    (Scheme.Modules.pullback (LineBundleTensor.baseMap (F := productScheme X)
      (H := (algSpec (CommRingCat.of k)).rightOp) ((BunPoint.toAlgebra X _).map m))).obj
        (lineModule X A) ≅ lineModule X C :=
  lineComparisonIso m.torsor (lineScheme_eq X A) (lineScheme_eq X C) (lineBase_heq X A C m)
    (lineModule_heq X A) (lineModule_heq X C)

/-- The adjoint comparisons of lines compose. -/
theorem lineIso_comp (A B C : BunPoint X (multiplicativeGroup k)) (m : A ⟶ B) (n : B ⟶ C)
    (w : LineBundleTensor.baseMap (F := productScheme X)
          (H := (algSpec (CommRingCat.of k)).rightOp) ((BunPoint.toAlgebra X _).map n) ≫
        LineBundleTensor.baseMap ((BunPoint.toAlgebra X _).map m) =
      LineBundleTensor.baseMap ((BunPoint.toAlgebra X _).map (m ≫ n))) :
    (lineIso X A C (m ≫ n)).hom =
      (Scheme.Modules.pullbackCompCongrIso w (lineModule X A)).inv ≫
        (Scheme.Modules.pullback (LineBundleTensor.baseMap ((BunPoint.toAlgebra X _).map n))).map
          (lineIso X A B m).hom ≫ (lineIso X B C n).hom :=
  lineComparisonIso_comp n.torsor m.torsor (m ≫ n).torsor rfl
    (show _ = X ◁ (algSpec (CommRingCat.of k)).map (m.map ≫ n.map).op by simp)
    (lineScheme_eq X A) (lineScheme_eq X B) (lineScheme_eq X C)
    (lineBase_heq X B C n) (lineBase_heq X A B m) (lineBase_heq X A C (m ≫ n))
    (lineModule_heq X A) (lineModule_heq X B) (lineModule_heq X C) w

/-- The line of a bundle is invertible. -/
theorem isInvertible_lineModule (A : BunPoint X (multiplicativeGroup k)) :
    Scheme.Modules.IsInvertible (lineModule X A) :=
  A.torsor.isInvertible_characterLine

/-- The functor on points: a torsor goes to its line. -/
def lineFunctor :
    BunPoint X (multiplicativeGroup k) ⥤ Pseudofunctor.Grothendieck
      (points (productScheme X) (algSpec (CommRingCat.of k)).rightOp) :=
  linesFunctor (BunPoint.toAlgebra X (multiplicativeGroup k)) (lineModule X)
    (isInvertible_lineModule X) (lineIso X) (lineIso_comp X)
    (fun R ↦ isGroupoid_picardPoints X R)

/-- The morphism of the stack of bundles to the Picard stack. -/
def bunLineMap :
    (bunStack X (multiplicativeGroup k)).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  ({ toFunctor := lineFunctor X, w := rfl } :
    (bunStack X (multiplicativeGroup k)).toBasedCategory ⥤ᵇ
      (ofPseudofunctor (points (productScheme X) (algSpec (CommRingCat.of k)).rightOp)
        fun R ↦ isGroupoid_picardPoints X R).toBasedCategory)

end ClassicalLanglands

end LanglandsTheory.BunPicard

end
