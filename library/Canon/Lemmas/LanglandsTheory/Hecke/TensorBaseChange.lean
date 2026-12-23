import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators

/-!
# Base change of tensor products of push-forwards

A family of changes consists of a map `K ⟶ M` over the base and, for each of `n` indices, a map
`Kᵢ ⟶ Mᵢ` with maps `K ⟶ Kᵢ`, `M ⟶ Mᵢ` and a homotopy between the two composites.  It satisfies
base change of tensor products when, whenever arrows out of colours on the `Kᵢ` are universal for
pullback from the `Mᵢ`, the arrow between the tuples of their pullbacks to `K` and `M` is
universal over the merge.  For spaces with push-forwards this says that pushing the exterior
product pulled back to `K` forward to `M` gives the pullback of the product of the push-forwards.

## Main definitions and results

* `LanglandsTheory.Hecke.ChangeFamily`: families of changes, with `ChangeFamily.iso`.
* `LanglandsTheory.Hecke.ChangeFamily.IsTensorBaseChange`: the property.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {B : SSet.{w}}

/-- A map of spaces over the base with, for each index, a map of spaces, maps of the two spaces
to its ends and a homotopy between the composites. -/
structure ChangeFamily {K M : SSet.{w}} (k : K ⟶ B) (m : M ⟶ B) (n : ℕ) where
  /-- The spaces above. -/
  src : Fin n → SSet.{w}
  /-- Their base. -/
  srcBase : ∀ i, src i ⟶ B
  /-- The spaces below. -/
  tgt : Fin n → SSet.{w}
  /-- Their base. -/
  tgtBase : ∀ i, tgt i ⟶ B
  /-- The map changed. -/
  base : K ⟶ M
  /-- It lies over the base. -/
  base_over : base ≫ m = k
  /-- The maps to the spaces above. -/
  left : ∀ i, K ⟶ src i
  /-- They lie over the base. -/
  left_over : ∀ i, left i ≫ srcBase i = k
  /-- The maps of each index. -/
  push : ∀ i, src i ⟶ tgt i
  /-- They lie over the base. -/
  push_over : ∀ i, push i ≫ tgtBase i = srcBase i
  /-- The maps to the spaces below. -/
  right : ∀ i, M ⟶ tgt i
  /-- They lie over the base. -/
  right_over : ∀ i, right i ≫ tgtBase i = m
  /-- The homotopies. -/
  path : ∀ i, K ⊗ (Δ[1] : SSet.{w}) ⟶ tgt i
  /-- They lie over the base. -/
  path_over : ∀ i, path i ≫ tgtBase i = fst _ _ ≫ k
  /-- They start at the composite through the spaces above. -/
  ι₀_path : ∀ i, ι₀ ≫ path i = left i ≫ push i
  /-- They end at the composite through the map changed. -/
  ι₁_path : ∀ i, ι₁ ≫ path i = base ≫ right i

namespace ChangeFamily

variable {K M : SSet.{w}} {k : K ⟶ B} {m : M ⟶ B} {n : ℕ} (F : ChangeFamily k m n) {E : SSet.{w}}
  (p : E ⟶ B ⊗ NFin.{w}) [Quasicategory (B ⊗ NFin.{w})]

/-- Pullback to the start of a homotopy is pullback through the space above. -/
theorem path_comp_left (i : Fin n) :
    sectionsFunctor p (F.path i) (F.path_over i) ⋙
        sectionsFunctor p ι₀ (ι₀_fst_assoc (X := K) k) =
      sectionsFunctor p (F.push i) (F.push_over i) ⋙
        sectionsFunctor p (F.left i) (F.left_over i) :=
  (sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p (F.ι₀_path i) _ _).trans
    (sectionsFunctor_comp p _ _ _ _).symm)

/-- Pullback to the end of a homotopy is pullback through the map changed. -/
theorem path_comp_right (i : Fin n) :
    sectionsFunctor p (F.path i) (F.path_over i) ⋙
        sectionsFunctor p ι₁ (ι₁_fst_assoc (X := K) k) =
      sectionsFunctor p (F.right i) (F.right_over i) ⋙ sectionsFunctor p F.base F.base_over :=
  (sectionsFunctor_comp p _ _ _ _).trans ((sectionsFunctor_congr p (F.ι₁_path i) _ _).trans
    (sectionsFunctor_comp p _ _ _ _).symm)

variable {p} (hp : IsCoCartesianFibration p)

/-- The isomorphism of the two pullbacks given by a homotopy. -/
def iso (i : Fin n) :
    sectionsFunctor p (F.push i) (F.push_over i) ⋙
        sectionsFunctor p (F.left i) (F.left_over i) ≅
      sectionsFunctor p (F.right i) (F.right_over i) ⋙ sectionsFunctor p F.base F.base_over :=
  have := isEquivalence_sectionsFunctor_fst hp k
  factorsIso (sectionsFunctor p (fst K Δ[1]) rfl) (sectionsFunctor p (F.path i) (F.path_over i))
    (sectionsFunctor_fst_ends p _) (F.path_comp_left p i) (F.path_comp_right p i)

/-- The isomorphism, unfolded. -/
theorem iso_def (i : Fin n)
    [(sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ k = _)).IsEquivalence] :
    F.iso hp i = factorsIso (sectionsFunctor p (fst K Δ[1]) rfl)
      (sectionsFunctor p (F.path i) (F.path_over i)) (sectionsFunctor_fst_ends p _)
      (F.path_comp_left p i) (F.path_comp_right p i) :=
  rfl

/-- The component of the isomorphism at a tuple, between its two pullbacks. -/
def compare (i : Fin n) (z : SectionsHo p (F.tgtBase i)) :
    (sectionsFunctor p (F.left i) (F.left_over i)).obj
        ((sectionsFunctor p (F.push i) (F.push_over i)).obj z) ⟶
      (sectionsFunctor p F.base F.base_over).obj
        ((sectionsFunctor p (F.right i) (F.right_over i)).obj z) :=
  (F.iso hp i).hom.app z

/-- **Base change of tensor products**: for universal arrows on each index, the arrow between the
tuples of pullbacks is universal over the merge. -/
def IsTensorBaseChange [Quasicategory B] (hq : IsCoCartesianFamily p) : Prop :=
  ∀ (A : ∀ i, Colour (sectionsIndex p (F.srcBase i)))
    (Z : ∀ i, Colour (sectionsIndex p (F.tgtBase i)))
    (η : ∀ i, A i ⟶ (sectionsOperatorMap hq (F.push i) (F.push_over i)).colour (Z i)),
    (∀ i, (colourFunctor (isOperatorCategory_sectionsIndex hq (F.tgtBase i))
      (isOperatorCategory_sectionsIndex hq (F.srcBase i))
      (sectionsOperatorMap hq (F.push i) (F.push_over i))).IsUniversalArrowTo (η i)) →
    ∀ (a : SectionsHo p k) (π : ∀ i, a ⟶ (sectionsFunctor p (F.left i) (F.left_over i)).obj
        (A i).1) (y : SectionsHo p m)
      (π' : ∀ i, y ⟶ (sectionsFunctor p (F.right i) (F.right_over i)).obj (Z i).1),
    (sectionsIndex p k).obj a = FinPtd.of n → IsOperatorTuple (sectionsIndex p k) π →
    (sectionsIndex p m).obj y = FinPtd.of n → IsOperatorTuple (sectionsIndex p m) π' →
    ∀ θ : a ⟶ (sectionsFunctor p F.base F.base_over).obj y,
      (sectionsIndex p k).IsHomLift (𝟙 (FinPtd.of n)) θ →
      (∀ i, θ ≫ (sectionsFunctor p F.base F.base_over).map (π' i) =
        π i ≫ (sectionsFunctor p (F.left i) (F.left_over i)).map (η i).1 ≫
          F.compare hq.1 i (Z i).1) →
      IsUniversalOver (sectionsIndex p k) (sectionsIndex p m)
        (sectionsFunctor p F.base F.base_over) (𝟙 (FinPtd.of n)) (FinPtd.fold n) θ

end ChangeFamily

end LanglandsTheory.Hecke
