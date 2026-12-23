/-
Lifting points of the chart of the stack of local systems along thickenings.
-/
import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Lifting

/-!
# Lifting points of a chart of local systems

Let the bundle `z` over `Spec R` be affine and smooth over the stack of bundles and let `U` be a
bundle with connection that is universal among those with a map from `z`: the maps out of `U` are
the maps of bundles out of `z`. Then over a nilpotent thickening every map out of `U` lifts, so
the chart of the stack of local systems given by `U` is formally smooth on the classical points.

## Main results

* `ClassicalLanglands.BunG.exists_bunPoint_lift`: maps of points out of `z` lift.
* `ClassicalLanglands.BunG.exists_localSystemPoint_lift`: maps out of `U` lift.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open AlgebraicGeometry

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}
  {z : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- A point of the stack of bundles as a bundle over its spectrum. -/
abbrev bunOfPoint (A : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
  ⟨(algSpec (CommRingCat.of k)).obj (op A.algebra), A.torsor⟩

/-- A map of points from its two components. -/
theorem exists_bunPoint_hom_comp_eq {A' A : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (m : A' ⟶ A) (f₀ : z ⟶ A) (g : z.algebra ⟶ A'.algebra)
    (e : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map g.op) A'.torsor z.torsor)
    (h₁ : g ≫ m.map = f₀.map) (h₂ : m.torsor.hom ≫ e.hom = f₀.torsor.hom) :
    ∃ f : z ⟶ A', f ≫ m = f₀ :=
  ⟨⟨g, e⟩, BunPoint.Hom.ext h₁ h₂⟩

/-- **Lifting of maps out of the chart of bundles**: a point over a nilpotent thickening lifts
every map from `z` to its restriction. -/
theorem exists_bunPoint_lift
    (hz : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) (bunOfPoint z))
    {A' A : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : A' ⟶ A)
    (hm : Function.Surjective m.map) (hm' : IsNilpotent (RingHom.ker m.map.hom))
    (f₀ : z ⟶ A) : ∃ f : z ⟶ A', f ≫ m = f₀ := by
  let r : bunOfPoint A ⟶ bunOfPoint A' := ⟨(algSpec (CommRingCat.of k)).map m.map.op, m.torsor⟩
  let q : bunOfPoint A ⟶ bunOfPoint z :=
    ⟨(algSpec (CommRingCat.of k)).map f₀.map.op, f₀.torsor⟩
  have e {S S' : CommAlgCat.{u} k} (g : S ⟶ S') :
      (algSpec (CommRingCat.of k)).map g.op = algHomEquivSpec g.hom :=
    Over.OverMorphism.ext rfl
  obtain ⟨φ, hφ⟩ := exists_lift_of_isSchematicAt hz m.map.hom hm hm' r (e m.map) q
  obtain ⟨g, hg⟩ := algHomEquivSpec.surjective φ.base
  have hg' : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom g).op = φ.base :=
    (e _).trans hg
  have h₂ : m.torsor.hom ≫ φ.map.hom = f₀.torsor.hom :=
    (Bun.comp_hom r φ).symm.trans (congrArg (fun v => (Bun.Hom.map v).hom) hφ)
  refine exists_bunPoint_hom_comp_eq m f₀ (CommAlgCat.ofHom g)
    ⟨φ.map.hom, by rw [hg']; exact φ.map.isPullback, φ.map.act_hom⟩ ?_ h₂
  refine CommAlgCat.hom_ext (algHomEquivSpec.injective ?_)
  have hb : r.base ≫ φ.base = q.base := (Bun.comp_base r φ).symm.trans (congrArg Bun.Hom.base hφ)
  exact (algHomEquivSpec_comp _ _).trans (((congrArg₂ (· ≫ ·) (e m.map).symm hg).trans hb).trans
    (e f₀.map))

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- **Lifting of maps out of a chart of local systems**: let `U` be universal among bundles with
connection with a map from `z`. A bundle with connection over a nilpotent thickening lifts every
map from `U` to its restriction. -/
theorem exists_localSystemPoint_lift
    (hz : Bun.toBase.IsSchematicAt (@IsAffineHom ⊓ @Smooth) (bunOfPoint z))
    {U : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (ι : z ⟶ U.toBunPoint)
    (hU : ∀ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (f : z ⟶ A.toBunPoint), ∃! n : U ⟶ A, ι ≫ n.toBunHom = f)
    {A' A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : A' ⟶ A)
    (hm : Function.Surjective m.toBunHom.map) (hm' : IsNilpotent (RingHom.ker m.toBunHom.map.hom))
    (n : U ⟶ A) : ∃ n' : U ⟶ A', n' ≫ m = n := by
  obtain ⟨f, hf⟩ := exists_bunPoint_lift hz m.toBunHom hm hm' (ι ≫ n.toBunHom)
  obtain ⟨n', hn', -⟩ := hU A' f
  refine ⟨n', (hU A (ι ≫ n.toBunHom)).unique ?_ rfl⟩
  change ι ≫ n'.toBunHom ≫ m.toBunHom = _
  rw [← Category.assoc, hn', hf]

end ClassicalLanglands.BunG

end
