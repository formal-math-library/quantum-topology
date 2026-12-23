/-
Augmentations carried along tensoring on the left.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.AssocComposites
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PartialMonad
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TransSquare
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Transport

/-!
# Tensoring augmented objects on the left

Let `a` be an endomorphism with a multiplication and a unit of an object `e` of a tensor product
with an associator. An augmentation of `𝟙 Y ⊗ a` gives one of `𝟙 (c ⊗ Y) ⊗ a` by the associator,
and tensor products with compatible 1-morphisms are compatible.

## Main definitions and results

* `HigherFusion.Reduction.endMonad`: the pointwise monad `𝟙 Y ⊗ a` on `Y ↦ Y ⊗ e`.
* `HigherFusion.Reduction.tensorAlg`: the augmented object `c ⊗ Y`.
* `HigherFusion.Reduction.mem_tensorHom`: tensor products are compatible.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M) {e : M} {a : e ⟶ e}
  (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a)

/-- The pointwise monad `𝟙 Y ⊗ a` on `Y ↦ Y ⊗ e`. -/
abbrev endMonad : TransMonad (partialObj S.tensor e) :=
  partialMonad S.tensor a μ η

variable (a) in
/-- The endomorphism `((𝟙 c, 𝟙 Y), a)` of the triple `((c, Y), e)`. -/
abbrev tripleEnd (c Y : M) : ((c, Y), e) ⟶ ((c, Y), e) :=
  (𝟙 c ×ₘ 𝟙 Y) ×ₘ a

/-- Its multiplication. -/
abbrev tripleMul (c Y : M) : tripleEnd a c Y ≫ tripleEnd a c Y ⟶ tripleEnd a c Y :=
  ((λ_ (𝟙 c)).hom ×ₘ (λ_ (𝟙 Y)).hom) ×ₘ μ

/-- Its unit. -/
abbrev tripleOne (c Y : M) : 𝟙 ((c, Y), e) ⟶ tripleEnd a c Y :=
  (𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 Y)) ×ₘ η

variable (a) in
/-- The square of a 1-morphism of triples that is the identity on the last entry. -/
def tripleSquare {c c' Y Y' : M} (f : c ⟶ c') (g : Y ⟶ Y') :
    (((f ×ₘ g) ×ₘ 𝟙 e : ((c, Y), e) ⟶ ((c', Y'), e)) ≫ tripleEnd a c' Y') ≅
      (tripleEnd a c Y ≫ ((f ×ₘ g) ×ₘ 𝟙 e : ((c, Y), e) ⟶ ((c', Y'), e))) :=
  Iso.prod (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (ρ_ g ≪≫ (λ_ g).symm)) (λ_ a ≪≫ (ρ_ a).symm)

variable (a) in
/-- The image of the triple endomorphism bracketed on the left is `𝟙 (c ⊗ Y) ⊗ a`. -/
def leftTripleIso (c Y : M) :
    (tensorLeftAssoc S.tensor).map (tripleEnd a c Y) ≅
      S.tensorHom (𝟙 (S.tensorObj c Y)) a :=
  S.tensorHomIso (S.tensorIdIso c Y) (Iso.refl a)

/-- The multiplication of `(𝟙 c, 𝟙 Y ⊗ a)`. -/
abbrev pairMul (c Y : M) :
    ((𝟙 c ×ₘ S.tensorHom (𝟙 Y) a : (c, S.tensorObj Y e) ⟶ (c, S.tensorObj Y e)) ≫
      (𝟙 c ×ₘ S.tensorHom (𝟙 Y) a)) ⟶ (𝟙 c ×ₘ S.tensorHom (𝟙 Y) a) :=
  (λ_ (𝟙 c)).hom ×ₘ (endMonad S μ η).mul Y

/-- The augmentation of `(𝟙 c, 𝟙 Y ⊗ a)`. -/
abbrev pairAug (c : M) (m : (endMonad S μ η).Alg) :
    (𝟙 c ×ₘ S.tensorHom (𝟙 m.obj) a : (c, S.tensorObj m.obj e) ⟶ (c, S.tensorObj m.obj e)) ⟶
      𝟙 (c, S.tensorObj m.obj e) :=
  𝟙 (𝟙 c) ×ₘ m.aug

/-- The augmentation of `𝟙 c ⊗ (𝟙 Y ⊗ a)`. -/
abbrev rightAug (c : M) (m : (endMonad S μ η).Alg) :
    (tensorRightAssoc S.tensor).map (tripleEnd a c m.obj) ⟶
      𝟙 ((tensorRightAssoc S.tensor).obj ((c, m.obj), e)) :=
  S.tensor.map₂ (pairAug S μ η c m) ≫ (S.tensor.mapId _).hom

/-- The multiplication and the unit of the image bracketed on the right. -/
theorem rightTriple_eq (c Y : M) :
    ((tensorRightAssoc S.tensor).mapComp (tripleEnd a c Y) (tripleEnd a c Y)).inv ≫
        (tensorRightAssoc S.tensor).map₂ (tripleMul μ c Y) =
      (S.tensor.mapComp _ _).inv ≫ S.tensor.map₂ (pairMul S μ η c Y) ∧
    ((tensorRightAssoc S.tensor).mapId ((c, Y), e)).inv ≫
        (tensorRightAssoc S.tensor).map₂ (tripleOne η c Y) =
      (S.tensor.mapId _).inv ≫
        S.tensor.map₂ (f := 𝟙 (c, S.tensorObj Y e)) (g := 𝟙 c ×ₘ S.tensorHom (𝟙 Y) a)
          (𝟙 (𝟙 c) ×ₘ (endMonad S μ η).one Y) := by
  constructor
  · rw [rightAssoc_mapComp]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((S.tensor.map₂_comp _ _).symm.trans
      (congrArg S.tensor.map₂ (Prod.ext (Category.id_comp _) rfl))))
  · rw [rightAssoc_mapId]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((S.tensor.map₂_comp _ _).symm.trans
      (congrArg S.tensor.map₂ (Prod.ext (Category.id_comp _) rfl))))

/-- The augmentation bracketed on the right is an algebra augmentation. -/
theorem isAlgebra_rightAug (c : M) (m : (endMonad S μ η).Alg) :
    IsAlgebra
      (((tensorRightAssoc S.tensor).mapComp (tripleEnd a c m.obj) (tripleEnd a c m.obj)).inv ≫
        (tensorRightAssoc S.tensor).map₂ (tripleMul μ c m.obj))
      (((tensorRightAssoc S.tensor).mapId ((c, m.obj), e)).inv ≫
        (tensorRightAssoc S.tensor).map₂ (tripleOne η c m.obj)) (rightAug S μ η c m) := by
  rw [(rightTriple_eq S μ η c m.obj).1, (rightTriple_eq S μ η c m.obj).2]
  refine IsAlgebra.map S.tensor (ε := pairAug S μ η c m) ⟨?_, ?_⟩
  · exact Prod.ext (by simp) m.isAlgebra.one
  · exact Prod.ext (by simp [unitors_equal]) m.isAlgebra.mul

/-- The associator at `(c, Y, e)` as an equivalence. -/
def assocEquiv (c Y e : M) : Bicategory.Equivalence (S.tensorObj (S.tensorObj c Y) e)
    (S.tensorObj c (S.tensorObj Y e)) :=
  .mkOfAdjointifyCounit (S.assocUnitIso c Y e) (S.assocCounitIso c Y e)

variable (a) in
/-- The square of the associator. -/
abbrev assocSquare (c Y : M) :=
  transSquare S.associator.hom (tripleEnd a c Y)

/-- The augmentation bracketed on the left. -/
def leftAug (c : M) (m : (endMonad S μ η).Alg) :
    (tensorLeftAssoc S.tensor).map (tripleEnd a c m.obj) ⟶
      𝟙 ((tensorLeftAssoc S.tensor).obj ((c, m.obj), e)) :=
  pullAug (assocEquiv S c m.obj e) (assocSquare S a c m.obj) (rightAug S μ η c m)

/-- The associator is compatible with the two augmentations. -/
theorem compat_assocSquare (c : M) (m : (endMonad S μ η).Alg) :
    Compat (leftAug S μ η c m) (rightAug S μ η c m) (assocSquare S a c m.obj) :=
  compat_pullAug (assocEquiv S c m.obj e) _ _

/-- The augmentation bracketed on the left is an algebra augmentation. -/
theorem isAlgebra_leftAug (c : M) (m : (endMonad S μ η).Alg) :
    IsAlgebra
      (((tensorLeftAssoc S.tensor).mapComp (tripleEnd a c m.obj) (tripleEnd a c m.obj)).inv ≫
        (tensorLeftAssoc S.tensor).map₂ (tripleMul μ c m.obj))
      (((tensorLeftAssoc S.tensor).mapId ((c, m.obj), e)).inv ≫
        (tensorLeftAssoc S.tensor).map₂ (tripleOne η c m.obj)) (leftAug S μ η c m) :=
  (isAlgebra_rightAug S μ η c m).pull (assocEquiv S c m.obj e)
    (isMonadNatural_naturality S.associator.hom _ _) (compat_assocSquare S μ η c m)

/-- The augmented object `c ⊗ Y`. -/
def tensorAlg (c : M) (m : (endMonad S μ η).Alg) : (endMonad S μ η).Alg where
  obj := S.tensorObj c m.obj
  aug := (leftTripleIso S a c m.obj).inv ≫ leftAug S μ η c m
  isAlgebra := by
    refine (isAlgebra_leftAug S μ η c m).conj (leftTripleIso S a c m.obj) ?_ ?_
    · rw [leftAssoc_mapId]
      refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) ((map₂_pair_merge S.tensor _ _ _ _ _ _).trans
          (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))))
      · change _ ≫ S.tensor.map₂ (𝟙 (𝟙 (c, m.obj))) ≫ _ = _
        rw [S.tensor.map₂_id, Category.id_comp]
        exact Iso.inv_hom_id _
      · exact (Category.id_comp _).trans (Category.comp_id _)
    · rw [leftAssoc_mapComp]
      refine (((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) (map₂_pair_merge S.tensor _ _ _ _ _ _))).trans ?_
      refine Eq.trans ?_ ((congrArg (· ≫ _) (mapComp_inv_natural S.tensor _ _)).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
      refine (congrArg (_ ≫ ·) ((congrArg S.tensor.map₂ (Prod.ext ?_ ?_)).trans
        (S.tensor.map₂_comp _ _))).trans (Category.assoc _ _ _).symm
      · exact (mapId_mul S.tensor (c, m.obj)).trans (Category.assoc _ _ _).symm
      · change 𝟙 (a ≫ a) ≫ μ ≫ 𝟙 a = (𝟙 a ▷ a ≫ a ◁ 𝟙 a) ≫ μ
        simp

variable (a) in
/-- The naturality square of `f ⊗ g` is the image of the triple square. -/
theorem naturality_tensorHom {c c' Y Y' : M} (f : c ⟶ c') (g : Y ⟶ Y') :
    (endMonad S μ η).t.naturality (S.tensorHom f g) =
      conjSquare (F := (tensorLeftAssoc S.tensor).map
          ((f ×ₘ g) ×ₘ 𝟙 e : ((c, Y), e) ⟶ ((c', Y'), e)))
        (leftTripleIso S a c Y) (leftTripleIso S a c' Y')
        (mapSquare (tensorLeftAssoc S.tensor) (tripleSquare a f g)) := by
  ext
  simp only [conjSquare, mapSquare_hom, Iso.trans_hom]
  rw [leftAssoc_mapComp, leftAssoc_mapComp_hom]
  refine Eq.trans ?_ (mapComp_conj S.tensor
    (F := (S.tensor.map (f ×ₘ g) ×ₘ 𝟙 e :
      (S.tensorObj c Y, e) ⟶ (S.tensorObj c' Y', e)))
    (G := (S.tensor.map (f ×ₘ g) ×ₘ 𝟙 e :
      (S.tensorObj c Y, e) ⟶ (S.tensorObj c' Y', e)))
    (x := S.tensor.map (𝟙 c' ×ₘ 𝟙 Y') ×ₘ a) (x' := 𝟙 (S.tensorObj c' Y') ×ₘ a)
    (z := S.tensor.map (𝟙 c ×ₘ 𝟙 Y) ×ₘ a) (z' := 𝟙 (S.tensorObj c Y) ×ₘ a)
    ((S.tensor.mapId (c', Y')).inv ×ₘ 𝟙 a)
    ((S.tensor.mapComp (f ×ₘ g) (𝟙 c' ×ₘ 𝟙 Y')).inv ×ₘ 𝟙 (𝟙 e ≫ a))
    (S.tensor.map₂ (tripleSquare a f g).hom.1 ×ₘ (tripleSquare a f g).hom.2)
    ((S.tensor.mapComp (𝟙 c ×ₘ 𝟙 Y) (f ×ₘ g)).hom ×ₘ 𝟙 (a ≫ 𝟙 e))
    ((S.tensor.mapId (c, Y)).hom ×ₘ 𝟙 a)).symm
  refine congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg S.tensor.map₂ ?_))
  refine Prod.ext (map_unitor_swap S.tensor (f ×ₘ g)).symm ?_
  change (λ_ a).hom ≫ (ρ_ a).inv =
    𝟙 e ◁ 𝟙 a ≫ 𝟙 _ ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ 𝟙 _ ≫ 𝟙 a ▷ 𝟙 e
  simp

variable (a) in
/-- The triple square bracketed on the right. -/
theorem mapSquare_rightTriple {c c' Y Y' : M} (f : c ⟶ c') (g : Y ⟶ Y') :
    mapSquare (tensorRightAssoc S.tensor) (tripleSquare a f g) =
      mapSquare S.tensor
        (tX := (𝟙 c ×ₘ S.tensorHom (𝟙 Y) a : (c, S.tensorObj Y e) ⟶ (c, S.tensorObj Y e)))
        (tY := (𝟙 c' ×ₘ S.tensorHom (𝟙 Y') a : (c', S.tensorObj Y' e) ⟶ (c', S.tensorObj Y' e)))
        (F := (f ×ₘ S.tensorHom g (𝟙 e) : (c, S.tensorObj Y e) ⟶ (c', S.tensorObj Y' e)))
        (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) ((endMonad S μ η).t.naturality g)) := by
  ext
  rw [mapSquare_hom, mapSquare_hom, rightAssoc_mapComp, rightAssoc_mapComp_hom]
  exact (map₂_inner_merge S.tensor _ _ _ _ _).trans (congrArg (fun σ => _ ≫ σ ≫ _)
    (congrArg S.tensor.map₂ (Prod.ext ((Category.id_comp _).trans (Category.comp_id _)) rfl)))

/-- A tensor product with a compatible 1-morphism is compatible. -/
theorem mem_tensorHom {c c' : M} {m m' : (endMonad S μ η).Alg} (f : c ⟶ c')
    {g : m.obj ⟶ m'.obj} (hg : (endMonad S μ η).Mem m m' g) :
    (endMonad S μ η).Mem (tensorAlg S μ η c m) (tensorAlg S μ η c' m') (S.tensorHom f g) := by
  unfold TransMonad.Mem
  refine Eq.mpr (congrArg (Compat _ _) (naturality_tensorHom S a μ η f g)) ?_
  refine Compat.conj (leftTripleIso S a c m.obj) (leftTripleIso S a c' m'.obj) ?_
  refine Compat.cancel_right (assocEquiv S c' m'.obj e) (εX := rightAug S μ η c' m') ?_
    (compat_assocSquare S μ η c' m')
  refine Compat.of_iso (S.associator.hom.naturality ((f ×ₘ g) ×ₘ 𝟙 e))
    (isNatural_naturality S.associator.hom (tripleSquare a f g)) ?_
  refine (compat_assocSquare S μ η c m).comp ?_
  rw [mapSquare_rightTriple S a μ η f g]
  refine Compat.map S.tensor (εX := pairAug S μ η c m) (εY := pairAug S μ η c' m') ?_
  refine Prod.ext ?_ hg
  change f ◁ 𝟙 (𝟙 c') ≫ (ρ_ f).hom =
    ((ρ_ f).hom ≫ (λ_ f).inv) ≫ 𝟙 (𝟙 c) ▷ f ≫ (λ_ f).hom
  simp

end HigherFusion.Reduction
