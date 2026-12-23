import Canon.LanglandsStatement.BunUnipotent
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints

/-!
# Morphisms of points of `Bun_{N,F}` and their group bundles

A bundle of the Borel subgroup embeds in the group bundle that it induces. So a morphism of points
of `Bun_{N,F}` is determined by the morphism of the induced group bundles: the map from `Bun_{N,F}`
to the stack of group bundles is faithful.

## Main results

* `FurtherNotions.BunUnipotent.eq_of_inducesGroupTorsor`
* `FurtherNotions.BunUnipotent.hom_ext_group`
* `FurtherNotions.BunUnipotent.faithful_toBunGroup`
-/

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open scoped MonObj

namespace FurtherNotions.BunUnipotent

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- Two points of a bundle of the Borel subgroup over one point of the base agree if their images in
the induced group bundle do. -/
theorem eq_of_inducesGroupTorsor {Y Y' D : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {T : SchemeTorsor P.borelGroup Y'} {E : SchemeTorsor P.ambientGroup Y} {w : T.tot ⟶ E.tot}
    (hw : InducesGroupTorsor q T E w) {x y : D ⟶ T.tot} (hp : x ≫ T.proj = y ≫ T.proj)
    (h : x ≫ w = y ≫ w) : x = y := by
  obtain ⟨b, hb, -⟩ := T.existsUnique_translation x y hp
  have h₁ : lift (x ≫ w) (b ≫ P.borelInclusion) ≫ E.act = x ≫ w := by
    have := lift x b ≫= hw.equivariant
    rw [reassoc_of% hb, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, ← h] at this
    exact this.symm
  have h₂ : b ≫ P.borelInclusion = 1 :=
    (E.existsUnique_translation (x ≫ w) (x ≫ w) rfl).unique h₁ (E.action.act_one_point _)
  have h₃ : b = 1 := borelInclusion_cancel (h₂.trans (MonObj.one_comp _).symm)
  rw [← hb, h₃]
  exact (T.action.act_one_point x).symm

/-- A morphism of points of `Bun_{N,F}` is determined by its morphism of group bundles. -/
theorem hom_ext_group {A A' : BunUnipotentPoint P C F} {m n : A ⟶ A'} (h : m.group = n.group) :
    m = n := by
  have hmap : m.borel.map = n.borel.map := by rw [← m.group_map, ← n.group_map, h]
  refine BunUnipotentPoint.Hom.ext (BunPoint.Hom.ext hmap
    (eq_of_inducesGroupTorsor A.inducesGroup ?_ ?_)) h
  · rw [m.borel.torsor.isPullback.w, n.borel.torsor.isPullback.w, hmap]
  · rw [m.hom_toGroup, n.hom_toGroup, h]

/-- The map from `Bun_{N,F}` to the stack of group bundles is faithful. -/
theorem faithful_toBunGroup : (bunUnipotentToBunGroup P C F).toFunctor.Faithful where
  map_injective h := hom_ext_group h

end FurtherNotions.BunUnipotent
