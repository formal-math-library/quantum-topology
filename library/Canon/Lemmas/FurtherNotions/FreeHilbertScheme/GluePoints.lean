import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Morphisms of varieties are given on points

Let `S` be a reduced scheme, locally of finite type over an algebraically closed field `K`.  A
morphism from `S` to any scheme is determined by its values at the `K`-points, and morphisms on the
members of an open cover of `S` glue if they agree there.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {K : Type u} [Field K] [IsAlgClosed K] {S Y : Scheme.{u}} (s : S ⟶ Spec (.of K))
  [LocallyOfFiniteType s] [IsReduced S]

include s in
/-- Two morphisms from a variety to any scheme are equal if they agree on the points. -/
theorem ext_of_point_comp_eq {f g : S ⟶ Y}
    (h : ∀ x : Spec (.of K) ⟶ S, x ≫ s = 𝟙 _ → x ≫ f = x ≫ g) : f = g := by
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace s
  have hmem (x : S) (hx : IsClosed {x}) : x ∈ Set.range (equalizer.ι f g) :=
    ⟨equalizer.lift _ (h _ (pointOfClosedPoint_comp s x hx)) default, by
      rw [← Scheme.Hom.comp_apply, equalizer.lift_ι, pointOfClosedPoint_apply]⟩
  have hsurj : Set.range (equalizer.ι f g) = Set.univ := by
    obtain ⟨U, C, hU, hC, h⟩ := (equalizer.ι f g).isLocallyClosed_range
    have key (Z : Set S) (hZ : IsLocallyClosed Z) (h0 : ∀ x ∈ Z, x ∉ Set.range (equalizer.ι f g)) :
        Z = ∅ := by
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.2 hne) hZ
      exact h0 x hx (hmem x hx')
    rw [h] at key ⊢
    rw [← compl_compl (U ∩ C), Set.compl_inter, key Uᶜ hU.isClosed_compl.isLocallyClosed
      fun x hx hx' => hx hx'.1, key Cᶜ hC.isOpen_compl.isLocallyClosed fun x hx hx' => hx hx'.2]
    simp
  have : IsClosedImmersion (equalizer.ι f g) :=
    IsClosedImmersion.of_isPreimmersion _ (hsurj ▸ isClosed_univ)
  have : Surjective (equalizer.ι f g) := ⟨Set.range_eq_univ.1 hsurj⟩
  have := isIso_of_isClosedImmersion_of_surjective (equalizer.ι f g)
  exact (cancel_epi (equalizer.ι f g)).1 (equalizer.condition f g)

/-- Morphisms on open subschemes that cover a variety glue if they agree on the points. -/
theorem existsUnique_glue_of_points {ι : Type*} {X : ι → Scheme.{u}} (u : ∀ i, X i ⟶ S)
    [∀ i, IsOpenImmersion (u i)] (hu : ∀ p, ∃ i x, u i x = p) (f : ∀ i, X i ⟶ Y)
    (h : ∀ i j (x : Spec (.of K) ⟶ X i) (y : Spec (.of K) ⟶ X j),
      x ≫ u i = y ≫ u j → x ≫ u i ≫ s = 𝟙 _ → x ≫ f i = y ≫ f j) :
    ∃! g : S ⟶ Y, ∀ i, u i ≫ g = f i := by
  let 𝒰 : S.OpenCover := Scheme.Cover.mkOfCovers ι X u hu
  have hf (i j : ι) : pullback.fst (u i) (u j) ≫ f i = pullback.snd (u i) (u j) ≫ f j := by
    have : IsReduced (pullback (u i) (u j)) :=
      isReduced_of_isOpenImmersion (pullback.fst (u i) (u j) ≫ u i)
    refine ext_of_point_comp_eq (pullback.fst (u i) (u j) ≫ u i ≫ s) fun x hx => ?_
    rw [← Category.assoc, ← Category.assoc]
    refine h i j _ _ ?_ ((Category.assoc _ _ _).trans hx)
    rw [Category.assoc, Category.assoc, pullback.condition]
  exact ⟨𝒰.glueMorphisms f hf, 𝒰.ι_glueMorphisms f hf, fun g hg =>
    𝒰.hom_ext _ _ fun i => (hg i).trans (𝒰.ι_glueMorphisms f hf i).symm⟩

end AlgebraicGeometry
