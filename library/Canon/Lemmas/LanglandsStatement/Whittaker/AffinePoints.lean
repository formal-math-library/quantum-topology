import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartPresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.InducedBundle

/-!
# Bundles with fixed torus bundle over algebras

A point of `Bun_{N,F}` over an algebra carries the induced `G`-bundle. When `F` has sections on
two charts, this bundle exists for every bundle with fixed torus bundle over an affine scheme, and
it imposes nothing on morphisms: a point is the same as such a bundle, the objects presented by
the cospan of the radical on the two charts.

## Main results

* `LanglandsStatement.BunUnipotentPoint.exists_inducedGroupTorsor`: the induced bundle exists.
* `LanglandsStatement.BunUnipotentPoint.existsUnique_hom`: a morphism of points is determined by,
  and may be given by, its morphism of `B`-bundles.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped MonObj

namespace LanglandsStatement.BunUnipotentPoint

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} [CharZero k]
  [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
  (c : TwoCharts X C F R₀ R₁ R a₀ a₁)

omit [CharZero k] [DecidableEq X] in
/-- The ambient group is locally of finite presentation over the field. -/
theorem locallyOfFinitePresentation_ambientGroup_hom :
    LocallyOfFinitePresentation P.ambientGroup.hom :=
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
    (RingHom.finitePresentation_algebraMap.mpr this)

include hA hinj hr c in
/-- The `G`-bundle induced from a bundle with fixed torus bundle over an affine scheme exists. -/
theorem exists_inducedGroupTorsor (b : BunPoint C P.borelGroup) {v : b.torsor.tot ⟶ F.tot}
    (hv : InducesTorusTorsor (fst C _) b.torsor F v) :
    ∃ (E : SchemeTorsor P.ambientGroup (C ⊗ (algSpec (CommRingCat.of k)).obj (op b.algebra)))
      (w : b.torsor.tot ⟶ E.tot), InducesGroupTorsor (𝟙 _) b.torsor E w := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_ambientGroup_hom (P := P)
  have : Flat P.ambientGroup.hom := inferInstance
  obtain ⟨g, x₀, x₁, hn⟩ := exists_transition_point hA hinj hr c hv
  obtain ⟨E, w, hw, hwa⟩ := SchemeTorsor.exists_inducedTorsor P.borelInclusion b.torsor
    (c.frame _).isPullback (c.frame _).isOpenPair hn.lift₀_proj hn.lift₁_proj hn.transition
  exact ⟨E, w, by rw [hw, Category.comp_id], hwa⟩

include hA hinj hr c in
/-- A map of `B`-bundles compatible with the maps to `F` comes from a unique morphism of
points. -/
theorem existsUnique_hom {A A' : BunUnipotentPoint P C F} (b : A.borel ⟶ A'.borel)
    (hb : b.torsor.hom ≫ A.toFixed = A'.toFixed) : ∃! m : A ⟶ A', m.borel = b := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_ambientGroup_hom (P := P)
  have : Flat P.ambientGroup.hom := inferInstance
  obtain ⟨g, x₀, x₁, hn⟩ := exists_transition_point hA hinj hr c A'.fixed
  obtain ⟨v, ⟨hv, hwv⟩, huniq⟩ := SchemeTorsor.existsUnique_inducedTorsor_desc P.borelInclusion
    A'.borel.torsor (c.frame _).isPullback (c.frame _).isOpenPair hn.lift₀_proj
    hn.lift₁_proj hn.transition (w := A'.toGroup)
    (by rw [A'.inducesGroup.comp_proj, Category.comp_id]) A'.inducesGroup.equivariant
    A.group.action (x := b.torsor.hom ≫ A.toGroup) (by
      rw [reassoc_of% b.torsor.act_hom, A.inducesGroup.equivariant, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, Category.assoc])
  have hp : v ≫ A.group.proj =
      A'.group.proj ≫ C ◁ (algSpec (CommRingCat.of k)).map b.map.op := by
    refine SchemeTorsor.induced_hom_ext P.borelInclusion A'.borel.torsor
      (c.frame _).isPullback (c.frame _).isOpenPair hn.lift₀_proj hn.lift₁_proj hn.transition
      (w := A'.toGroup) (by rw [A'.inducesGroup.comp_proj, Category.comp_id])
      A'.inducesGroup.equivariant ?_ ?_ ?_
    · rw [reassoc_of% hv, A.group.act_proj, lift_fst_assoc, Category.assoc]
    · rw [← Category.assoc, ← Category.assoc, A'.group.act_proj]
    · rw [reassoc_of% hwv, A.inducesGroup.comp_proj, Category.comp_id, b.torsor.isPullback.w,
        reassoc_of% A'.inducesGroup.comp_proj]
  refine ⟨{ borel := b
            group := ⟨b.map, ⟨v, SchemeTorsor.isPullback_of_equivariant v hp hv, hv⟩⟩
            group_map := rfl
            hom_toFixed := hb
            hom_toGroup := hwv.symm }, rfl, fun m hm => ?_⟩
  subst hm
  exact Hom.ext rfl (BunPoint.Hom.ext m.group_map
    (huniq _ ⟨m.group.torsor.act_hom, m.hom_toGroup.symm⟩))

end LanglandsStatement.BunUnipotentPoint
