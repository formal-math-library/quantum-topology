import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.TwoPointSheaves
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.RightAdjointValueId
import Canon.Lemmas.LanglandsTheory.RankOne.PointZeroSheaf
import Canon.Lemmas.LanglandsTheory.RankOne.SkyscraperUnique
import Canon.Lemmas.LanglandsStatement.RankOne.BasePoint

/-!
# Skyscrapers on two points

Sheaves on the constant prestack with two points are pairs of sheaves on the point.  The pair of
the unit and a zero object is the skyscraper at the first point, and it is not the structure sheaf.

## Main results

* `LanglandsTheory.RankOne.exists_isRightAdjointValueAt_of_product`: the right adjoint of a
  projection from a product with a final object in the other factor.
* `LanglandsTheory.RankOne.exists_isSkyscraper_sect`: the skyscrapers of two points.
* `LanglandsTheory.RankOne.isEmpty_iso_structureSheaf_of_isSkyscraper_sect`: none is the structure
  sheaf.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

/-- A right adjoint of a projection from a product takes `d` to the pair of `d` and a final
object. -/
theorem exists_isRightAdjointValueAt_of_product {C D D' : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (F : C ⟶ D) (G : C ⟶ D') [IsIso (lift F G)] (d : D _⦋0⦌)
    {z : D' _⦋0⦌} (hz : IsStronglyFinal z) :
    ∃ c, IsRightAdjointValueAt F d c ∧ G.app _ c = z := by
  obtain ⟨v₀, hv₀, hbase₀⟩ := isRightAdjointValueAt_id d
  have := quasicategory_overObjects F d
  have := quasicategory_overObjects (𝟙 D) d
  have hfin₀ := (isStronglyFinal_iff_isHomTerminal v₀).2 hv₀
  let φ : C ⟶ D ⊗ D' := lift F G
  have hφF : inv φ ≫ F = fst D D' := by rw [IsIso.inv_comp_eq, lift_fst]
  have hφG : inv φ ≫ G = snd D D' := by rw [IsIso.inv_comp_eq, lift_snd]
  let t := altSliceOver.forget (SSet.yonedaEquiv.symm d)
  have hcond : (Limits.pullback.fst F t ≫ F) ≫ 𝟙 D = Limits.pullback.snd F t ≫ t := by
    rw [Category.comp_id, Limits.pullback.condition]
  let s : overObjects F d ⟶ overObjects (𝟙 D) d :=
    Limits.pullback.lift (Limits.pullback.fst F t ≫ F) (Limits.pullback.snd F t) hcond
  have hs₁ : s ≫ Limits.pullback.fst (𝟙 D) t = Limits.pullback.fst F t ≫ F :=
    Limits.pullback.lift_fst _ _ _
  have hs₂ : s ≫ Limits.pullback.snd (𝟙 D) t = Limits.pullback.snd F t :=
    Limits.pullback.lift_snd _ _ _
  have hmk : ∀ {W : SSet.{u}} (a : W ⟶ overObjects (𝟙 D) d) (b : W ⟶ D'),
      ∃ e : W ⟶ overObjects F d, e ≫ s = a ∧ e ≫ overObjects.base F d ≫ G = b := fun a b => by
    refine ⟨Limits.pullback.lift (lift (a ≫ Limits.pullback.fst (𝟙 D) t) b ≫ inv φ)
      (a ≫ Limits.pullback.snd (𝟙 D) t) ?_, Limits.pullback.hom_ext ?_ ?_, ?_⟩
    · rw [Category.assoc, hφF, lift_fst, Category.assoc, ← Limits.pullback.condition,
        Category.comp_id]
    · rw [Category.assoc, hs₁, ← Category.assoc, Limits.pullback.lift_fst, Category.assoc, hφF,
        lift_fst]
    · rw [Category.assoc, hs₂, Limits.pullback.lift_snd]
    · rw [overObjects.base, ← Category.assoc, Limits.pullback.lift_fst, Category.assoc, hφG,
        lift_snd]
  have hext : ∀ {W : SSet.{u}} {f g : W ⟶ overObjects F d}, f ≫ s = g ≫ s →
      f ≫ overObjects.base F d ≫ G = g ≫ overObjects.base F d ≫ G → f = g := by
    intro W f g h₁ h₂
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [← cancel_mono φ]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simpa only [φ, Category.assoc, lift_fst, hs₁] using h₁ =≫ Limits.pullback.fst (𝟙 D) t
      · simpa only [φ, Category.assoc, lift_snd, overObjects.base] using h₂
    · simpa only [Category.assoc, hs₂] using h₁ =≫ Limits.pullback.snd (𝟙 D) t
  obtain ⟨m, hm₁, hm₂⟩ := hmk (SSet.yonedaEquiv.symm v₀) (SSet.yonedaEquiv.symm z)
  let v := SSet.yonedaEquiv m
  have hsv : s.app _ v = v₀ := by
    rw [← SSet.yonedaEquiv_comp, hm₁, Equiv.apply_symm_apply]
  have hgv : (overObjects.base F d ≫ G).app _ v = z := by
    rw [← SSet.yonedaEquiv_comp, hm₂, Equiv.apply_symm_apply]
  refine ⟨_, ⟨v, (isStronglyFinal_iff_isHomTerminal v).1 fun n σ hσ => ?_, rfl⟩, hgv⟩
  obtain ⟨τ₁, hτ₁⟩ := hfin₀ n (σ ≫ s) ((congrArg (s.app _) hσ).trans hsv)
  obtain ⟨τ₂, hτ₂⟩ := hz n (σ ≫ overObjects.base F d ≫ G)
    ((congrArg ((overObjects.base F d ≫ G).app _) hσ).trans hgv)
  obtain ⟨τ, hτs, hτg⟩ := hmk τ₁ τ₂
  refine ⟨τ, hext ?_ ?_⟩
  · rw [Category.assoc, hτs, hτ₁]
  · rw [Category.assoc, hτg, hτ₂]

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Skyscrapers on two points**: the unit at the point named by `b` with a zero object at the
other, which is not the structure sheaf. -/
theorem exists_isSkyscraper_sect (b : Bool) :
    ∃ s, IsSkyscraper (twoPointPrestack.sect k b) s ∧
      IsZeroVertex (QCoh (point k) : SSet.{u + 1})
        ((underlyingPullback (twoPointPrestack.sect k !b)).app _ s) := by
  have := quasicategory_sheaves (point k)
  have := quasicategory_sheaves (twoPointPrestack k)
  have := isIso_lift_sect (k := k) b
  obtain ⟨z, hz⟩ := exists_isZeroVertex_point (k := k)
  obtain ⟨s, hs, hsz⟩ := exists_isRightAdjointValueAt_of_product
    (underlyingPullback (twoPointPrestack.sect k b))
    (underlyingPullback (twoPointPrestack.sect k !b)) (structureSheaf (point k))
    ((isStronglyFinal_iff_isHomTerminal z).2 hz.2)
  exact ⟨s, ⟨_, LanglandsStatement.BasePoint.isTensorOf_structureSheaf (point k) ![]
    fun i => i.elim0, hs⟩, hsz ▸ hz⟩

/-- No skyscraper at one of two points is the structure sheaf. -/
theorem isEmpty_iso_structureSheaf_of_isSkyscraper_sect [Nontrivial k] {b : Bool}
    {s : (QCoh (twoPointPrestack k) : SSet.{u + 1}) _⦋0⦌}
    (hs : IsSkyscraper (twoPointPrestack.sect k b) s) :
    IsEmpty (hoObj s ≅ hoObj (structureSheaf (twoPointPrestack k))) := ⟨fun i => by
  obtain ⟨s', hs', hz⟩ := exists_isSkyscraper_sect (k := k) b
  obtain ⟨j⟩ := nonempty_iso_skyscraper hs' hs
  obtain ⟨e⟩ := ZeroOnPoint.map_iso (underlyingPullback (twoPointPrestack.sect k !b)) ⟨j ≪≫ i⟩
  have h : (underlyingPullback (twoPointPrestack.sect k !b)).app _
      (structureSheaf (twoPointPrestack k)) = structureSheaf (point k) :=
    Subtype.ext (pullback_structureSheaf _)
  exact not_isZeroVertex_of_iso_structureSheaf (e ≪≫ eqToIso (congrArg hoObj h)) hz⟩

end LanglandsTheory.RankOne

end
