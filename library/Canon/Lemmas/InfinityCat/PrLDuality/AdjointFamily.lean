import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.PrLDuality.Mate

/-!
# Families of adjoint functors between presentable infinity-categories

An adjoint family over `K` consists of a family of cocontinuous functors, a family of accessible
functors preserving small limits, and a mate of the two.  Adjoint families restrict along maps of
the parameters.

## Main definitions

* `InfinityCat.AdjointFamily`, `InfinityCat.AdjointFamily.restrict`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K K' : SSet.{u}}

/-- The members of a restricted family are members of the family. -/
theorem isInvertibleFamily_restrict {F : C ⊗ K ⟶ D} (h : IsInvertibleFamily F) (φ : K' ⟶ K) :
    IsInvertibleFamily ((C ◁ φ) ≫ F) :=
  fun c e => h c (φ.app _ e)

/-- The objects of an arrow pushed along a map of the objects. -/
theorem comp_map_base {A Z Z' : SSet.{u}} {g : Z ⟶ C} {g' : Z' ⟶ C} (f : A ⟶ arrowsTo g')
    (i : Z' ⟶ Z) (h : i ≫ g = g') :
    (f ≫ arrowsTo.map i h) ≫ arrowsTo.base g = (f ≫ arrowsTo.base g') ≫ i := by
  rw [Category.assoc, arrowsTo.map_base, Category.assoc]

/-- Adjoint families over `K` between presentable infinity-categories: a family of cocontinuous
functors, a family of accessible functors preserving small limits, and their mate. -/
structure AdjointFamily (X Y : PresentableObj.{w, u}) (K : SSet.{u}) where
  /-- The left adjoints. -/
  left : X.carrier ⊗ K ⟶ Y.carrier
  /-- The right adjoints. -/
  right : Y.carrier ⊗ K ⟶ X.carrier
  /-- The mate. -/
  mate : arrowsTo right ⊗ Δ[1] ⟶ Y.carrier
  /-- The left adjoints invert the edges of the parameter. -/
  left_invertible : IsInvertibleFamily left
  /-- The left adjoints preserve small colimits. -/
  left_cocontinuous : ∀ k, PreservesSmallColimits.{w} (memberAt left k)
  /-- The right adjoints invert the edges of the parameter. -/
  right_invertible : IsInvertibleFamily right
  /-- The right adjoints are accessible and preserve small limits. -/
  right_isRightMap : ∀ k, IsRightMap.{w} (memberAt right k)
  /-- The mate is one of the two families. -/
  isMate : IsMate left right mate

namespace AdjointFamily

variable {X Y : PresentableObj.{w, u}} {K'' : SSet.{u}}

/-- Adjoint families with equal functors are equal when their mates agree on all arrows. -/
@[ext (iff := false)]
theorem ext' {a b : AdjointFamily X Y K} (hl : a.left = b.left) (hr : a.right = b.right)
    (hm : ∀ (A : SSet.{u}) (s : A ⟶ arrowsTo a.right) (t : A ⟶ arrowsTo b.right),
      s ≫ arrowsTo.base a.right = t ≫ arrowsTo.base b.right →
      arrowsTo.homotopy s = arrowsTo.homotopy t →
        (s ▷ Δ[1]) ≫ a.mate = (t ▷ Δ[1]) ≫ b.mate) : a = b := by
  obtain ⟨l, r, m⟩ := a
  obtain ⟨l', r', m'⟩ := b
  obtain rfl : l = l' := hl
  obtain rfl : r = r' := hr
  have h := hm _ (𝟙 _) (𝟙 _) rfl rfl
  rw [id_whiskerRight, Category.id_comp, Category.id_comp] at h
  subst h
  rfl

/-- The mates of equal adjoint families agree on all arrows. -/
theorem mate_congr {a b : AdjointFamily X Y K} (h : a = b) {A : SSet.{u}}
    (s : A ⟶ arrowsTo a.right) (t : A ⟶ arrowsTo b.right)
    (hb : s ≫ arrowsTo.base a.right = t ≫ arrowsTo.base b.right)
    (hh : arrowsTo.homotopy s = arrowsTo.homotopy t) :
    (s ▷ Δ[1]) ≫ a.mate = (t ▷ Δ[1]) ≫ b.mate := by
  subst h
  rw [arrowsTo.hom_ext hb hh]

/-- The restriction of an adjoint family along a map of the parameters. -/
noncomputable def restrict (a : AdjointFamily X Y K) (φ : K' ⟶ K) : AdjointFamily X Y K' where
  left := (X.carrier ◁ φ) ≫ a.left
  right := (Y.carrier ◁ φ) ≫ a.right
  mate := restrictMate a.mate φ
  left_invertible := isInvertibleFamily_restrict a.left_invertible φ
  left_cocontinuous k := by
    rw [memberAt_restrict]
    exact a.left_cocontinuous _
  right_invertible := isInvertibleFamily_restrict a.right_invertible φ
  right_isRightMap k := by
    rw [memberAt_restrict]
    exact a.right_isRightMap _
  isMate := a.isMate.restrict φ

/-- Restriction along an identity. -/
theorem restrict_id (a : AdjointFamily X Y K) : a.restrict (𝟙 K) = a := by
  have hl : (X.carrier ◁ 𝟙 K) ≫ a.left = a.left := by
    rw [whiskerLeft_id, Category.id_comp]
  have hr : (Y.carrier ◁ 𝟙 K) ≫ a.right = a.right := by
    rw [whiskerLeft_id, Category.id_comp]
  refine ext' hl hr fun A s t hb hh => ?_
  refine (comp_whiskerRight_assoc s _ Δ[1] a.mate).symm.trans
    (congrArg (fun y => (y ▷ Δ[1]) ≫ a.mate) ?_)
  refine arrowsTo.hom_ext ?_ ?_
  · exact (comp_map_base s _ _).trans ((congrArg ((s ≫ _) ≫ ·) (whiskerLeft_id _ _)).trans
      ((Category.comp_id _).trans hb))
  · exact (arrowsTo.homotopy_comp_map _ rfl s).trans hh

/-- Restrictions compose. -/
theorem restrict_comp (a : AdjointFamily X Y K) (φ : K' ⟶ K) (χ : K'' ⟶ K') :
    a.restrict (χ ≫ φ) = (a.restrict φ).restrict χ := by
  have hl : (X.carrier ◁ (χ ≫ φ)) ≫ a.left = (X.carrier ◁ χ) ≫ (X.carrier ◁ φ) ≫ a.left := by
    rw [whiskerLeft_comp, Category.assoc]
  have hr : (Y.carrier ◁ (χ ≫ φ)) ≫ a.right = (Y.carrier ◁ χ) ≫ (Y.carrier ◁ φ) ≫ a.right := by
    rw [whiskerLeft_comp, Category.assoc]
  refine ext' hl hr fun A s t hb hh => ?_
  refine (comp_whiskerRight_assoc s _ Δ[1] a.mate).symm.trans (Eq.trans ?_
    (comp_whiskerRight_assoc t _ Δ[1] _))
  refine Eq.trans (congrArg (fun y => (y ▷ Δ[1]) ≫ a.mate) ?_)
    (comp_whiskerRight_assoc _ _ Δ[1] a.mate)
  refine arrowsTo.hom_ext ?_ ?_
  · exact (comp_map_base s _ _).trans ((congrArg₂ (· ≫ ·) hb (whiskerLeft_comp _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (comp_map_base t _ _).symm).trans
        (comp_map_base _ _ _).symm)))
  · exact (arrowsTo.homotopy_comp_map _ rfl s).trans (hh.trans
      ((arrowsTo.homotopy_comp_map _ rfl _).trans (arrowsTo.homotopy_comp_map _ rfl t)).symm)

end AdjointFamily

end InfinityCat
