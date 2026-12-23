import Canon.Lemmas.LanglandsSatake.Convolution.CarriedSections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.LanglandsSatake.Fibre.PointUnitSections
import Canon.Lemmas.LanglandsSatake.Fibre.ProjectionComparison

/-!
# Inverse images along projections on sections

The comparison of `p^* M` with `p^* M ⊗ q^* O` takes `1 ⊗ m` to `m ⊠ 1`, and likewise on the other
side, so after maps of the functions it takes it to `m ⊠ n` for the images `n` of `1`.

## Main results

* `LanglandsSatake.carries_pairRightUnit`, `LanglandsSatake.carries_pairLeftUnit`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth X.hom] [Smooth Y.hom]

omit [Smooth Z.hom] [Smooth X.hom] in
/-- The inverse of evaluation takes `1` to `1 ⊗ 1`. -/
theorem transferPullbackEvalIso_inv_one (q : Z ⟶ Y) {W : Z.left.Opens} {V : Y.left.Opens}
    (hW : W ≤ q.left ⁻¹ᵁ V) :
    (transferPullbackEvalIso q).inv.val.app (op W) (oneSection Z W) =
      transferUnitOn q (structureModule Y) hW (oneSection Y V) := by
  have e : (transferPullbackEvalIso q).hom.val.app (op W)
      (transferUnitOn q (structureModule Y) hW (oneSection Y V)) = oneSection Z W :=
    (transferPullbackEval_transferUnitOn q hW (1 : Γ(Y.left, V))).trans
      (map_one (pullbackSections q hW))
  rw [← e]
  exact congrArg (fun g : transferPullback q (structureModule Y) ⟶
    transferPullback q (structureModule Y) => g.val.app (op W) _)
    (transferPullbackEvalIso q).hom_inv_id

variable (p : Z ⟶ X) (q : Z ⟶ Y)

/-- **`1 ⊗ m` goes to `m ⊠ n`** for the image `n` of `1`. -/
theorem carries_pairRightUnit {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (φ : structureModule Y ⟶ N)
    {U : X.left.Opens} {V : Y.left.Opens} (h : p.left ⁻¹ᵁ U ≤ q.left ⁻¹ᵁ V) (m : DSections M U)
    {n : DSections N V} (hn : φ.val.app (op V) (oneSection Y V) = n) :
    Carries p ((pairRightUnit p q).hom.app M ≫
        ((Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z)).obj
          M).map φ) m
      ((pairingOfMaps (transferUnit p M) (transferUnit q N)).app U V m n) := by
  refine ⟨le_inf le_rfl h, ?_⟩
  let W := p.left ⁻¹ᵁ U
  let P := (modulePullback p).obj M
  let Q := (modulePullback q).obj N
  let g : structureModule Z ⟶ Q := (transferPullbackEvalIso q).inv ≫ (modulePullback q).map φ
  let a : DSections P W := transferUnitOn p M le_rfl m
  have h₀ : ((tensorModules Z).map ((𝟙 P, g) : (P, structureModule Z) ⟶ (P, Q))).val.app (op W)
      (sectionTensor P (structureModule Z) W a (oneSection Z W)) =
      sectionTensor P Q W a (transferUnitOn q N h n) :=
    (tensorModules_map_sectionTensor (𝟙 P) g a (oneSection Z W)).trans
      (congrArg (fun b => sectionTensor P Q W a b)
        ((congrArg (((modulePullback q).map φ).val.app (op W))
          (transferPullbackEvalIso_inv_one q h)).trans
            ((transferPullback_map_transferUnitOn q φ h _).trans (congrArg _ hn))))
  refine ((congrArg (fun f => f.val.app (op W) a)
    (rightUnitComparison_comp_map (modulePullback p) (modulePullback q) (tensorModules Z)
      tensorFunctorUnit (transferPullbackEvalIso q) φ M)).trans h₀).trans ?_
  refine Eq.trans ?_ (sectionTensor_restrict (M := P) (N := Q)
    (le_inf le_rfl h : W ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) _ _)
  refine congrArg₂ (fun s t => sectionTensor P Q W s t) ?_ ?_
  · exact ((restrictDSection_restrictDSection (M := P) _ _ _).trans
      (restrict_transferUnitOn p M le_rfl le_rfl m)).symm
  · exact ((restrictDSection_restrictDSection (M := Q) _ _ _).trans
      (restrict_transferUnitOn q N le_rfl h n)).symm

/-- **`1 ⊗ n` goes to `m ⊠ n`** for the image `m` of `1`. -/
theorem carries_pairLeftUnit {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (φ : structureModule X ⟶ M)
    {U : X.left.Opens} {V : Y.left.Opens} (h : q.left ⁻¹ᵁ V ≤ p.left ⁻¹ᵁ U) (n : DSections N V)
    {m : DSections M U} (hm : φ.val.app (op U) (oneSection X U) = m) :
    Carries q ((pairLeftUnit p q).hom.app N ≫
        ((Functor.curry.obj ((modulePullback p).prod (modulePullback q) ⋙ tensorModules Z)).map
          φ).app N) n
      ((pairingOfMaps (transferUnit p M) (transferUnit q N)).app U V m n) := by
  refine ⟨le_inf h le_rfl, ?_⟩
  let W := q.left ⁻¹ᵁ V
  let P := (modulePullback p).obj M
  let Q := (modulePullback q).obj N
  let g : structureModule Z ⟶ P := (transferPullbackEvalIso p).inv ≫ (modulePullback p).map φ
  let b : DSections Q W := transferUnitOn q N le_rfl n
  have h₀ : ((tensorModules Z).map ((g, 𝟙 Q) : (structureModule Z, Q) ⟶ (P, Q))).val.app (op W)
      (sectionTensor (structureModule Z) Q W (oneSection Z W) b) =
      sectionTensor P Q W (transferUnitOn p M h m) b :=
    (tensorModules_map_sectionTensor g (𝟙 Q) (oneSection Z W) b).trans
      (congrArg (fun s => sectionTensor P Q W s b)
        ((congrArg (((modulePullback p).map φ).val.app (op W))
          (transferPullbackEvalIso_inv_one p h)).trans
            ((transferPullback_map_transferUnitOn p φ h _).trans (congrArg _ hm))))
  refine ((congrArg (fun f => f.val.app (op W) b)
    (leftUnitComparison_comp_map (modulePullback p) (modulePullback q) (tensorModules Z)
      tensorFunctorLeftUnit (transferPullbackEvalIso p) φ N)).trans h₀).trans ?_
  refine Eq.trans ?_ (sectionTensor_restrict (M := P) (N := Q)
    (le_inf h le_rfl : W ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) _ _)
  refine congrArg₂ (fun s t => sectionTensor P Q W s t) ?_ ?_
  · exact ((restrictDSection_restrictDSection (M := P) _ _ _).trans
      (restrict_transferUnitOn p M le_rfl h m)).symm
  · exact ((restrictDSection_restrictDSection (M := Q) _ _ _).trans
      (restrict_transferUnitOn q N le_rfl le_rfl n)).symm

end LanglandsSatake

end
