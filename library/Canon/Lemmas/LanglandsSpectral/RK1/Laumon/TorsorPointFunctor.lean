import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsSpectral.RK1.PullbackPoints
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The torsors of a torsor at the points of its base

A torsor on a scheme under a smooth affine group gives a functor from the points of the scheme
over algebras to locally trivial torsors: the inverse images.  Maps of torsors over a map of
schemes give isomorphisms of these functors over algebras.

## Main definitions

* `LanglandsSpectral.RankOne.pointTorsors`: the functor.

## Main results

* `LanglandsSpectral.RankOne.exists_pointTorsors_natTrans`: it is natural in the torsor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction MapOver)

namespace LanglandsSpectral.RankOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {Y Y' : Over (Spec (CommRingCat.of k))}

/-- A point of a scheme over an algebra, from the spectrum of the algebra. -/
abbrev affinePoint (a : SchemePoint Y) : (Spec (.of a.1)).asOver (Spec (.of k)) ⟶ Y :=
  a.2

/-- It is natural. -/
theorem map_affinePoint {a b : SchemePoint Y} (f : a ⟶ b) :
    algHomEquivSpec f.1.hom ≫ affinePoint a = affinePoint b :=
  f.2

variable (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)

/-- The inverse image at a point. -/
abbrev pointRestriction (a : SchemePoint Y) : AffineRestriction P (affinePoint a) :=
  (SchemeTorsor.exists_affineRestriction P (affinePoint a)).some

/-- A map of points gives one map of the inverse images, compatible with their points. -/
theorem existsUnique_pointHom {a b : SchemePoint Y} (f : a ⟶ b) :
    ∃! φ : HopfAlgebra.AffineTorsor.Hom f.1.hom (pointRestriction P a).torsor
        (pointRestriction P b).torsor,
      algHomEquivSpec φ.toAlgHom ≫ (pointRestriction P a).point = (pointRestriction P b).point := by
  obtain ⟨φ, hφ⟩ := (pointRestriction P a).exists_hom (pointRestriction P b)
    (MapOver.idMap P rfl) ((map_affinePoint f).trans (Category.comp_id _).symm)
  rw [show (MapOver.idMap P rfl).hom = 𝟙 P.tot from rfl, Category.comp_id] at hφ
  exact ⟨φ, hφ, fun φ' h => (pointRestriction P a).hom_ext _ (h.trans hφ.symm)⟩

variable [Infinite k] [Algebra.Smooth k H]

/-- **The torsors of a torsor at the points of its base.** -/
def pointTorsors : SchemePoint Y ⥤ LocallyTrivialTorsor k H where
  obj a := ⟨a.1, (pointRestriction P a).torsor,
    HopfAlgebra.AffineTorsor.isLocallyTrivial_of_smooth _⟩
  map f := ⟨f.1, (existsUnique_pointHom P f).exists.choose⟩
  map_id a := by
    refine LocallyTrivialTorsor.Hom.ext rfl (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((existsUnique_pointHom P (𝟙 a)).unique (existsUnique_pointHom P (𝟙 a)).exists.choose_spec
        (y₂ := HopfAlgebra.AffineTorsor.Hom.id _) ?_))
    rw [HopfAlgebra.AffineTorsor.Hom.id_toAlgHom, algHomEquivSpec_id, Category.id_comp]
  map_comp {a b c} f g := by
    refine LocallyTrivialTorsor.Hom.ext rfl (congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
      ((existsUnique_pointHom P (f ≫ g)).unique
        (existsUnique_pointHom P (f ≫ g)).exists.choose_spec
        (y₂ := (existsUnique_pointHom P g).exists.choose.comp
          (existsUnique_pointHom P f).exists.choose fun _ => rfl) ?_))
    rw [HopfAlgebra.AffineTorsor.Hom.comp_toAlgHom, algHomEquivSpec_comp, Category.assoc,
      (existsUnique_pointHom P f).exists.choose_spec,
      (existsUnique_pointHom P g).exists.choose_spec]

/-- They lie over the algebras. -/
theorem pointTorsors_forget :
    pointTorsors P ⋙ LocallyTrivialTorsor.forget k H =
      CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj Y) :=
  rfl

variable {P} {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}

/-- **A map of torsors over a map of schemes gives a map of the torsors at the points**, over
the algebras. -/
theorem exists_pointTorsors_natTrans {h : Y' ⟶ Y} (e : MapOver h P' P) :
    ∃ θ : CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map h) ⋙
        pointTorsors P ⟶ pointTorsors P',
      Functor.whiskerRight θ (LocallyTrivialTorsor.forget k H) = 𝟙 _ := by
  let ι := CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map h)
  choose φ hφ using fun a : SchemePoint Y' =>
    (pointRestriction P (ι.obj a)).exists_hom (pointRestriction P' a) e
      (ψ := AlgHom.id k a.1)
      ((congrArg (· ≫ affinePoint (ι.obj a)) algHomEquivSpec_id).trans (Category.id_comp _))
  refine ⟨{ app := fun a => ⟨𝟙 _, φ a⟩, naturality := fun a b f => ?_ }, rfl⟩
  refine LocallyTrivialTorsor.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  change (φ b).toAlgHom.comp (existsUnique_pointHom P (ι.map f)).exists.choose.toAlgHom =
    (existsUnique_pointHom P' f).exists.choose.toAlgHom.comp (φ a).toAlgHom
  let c := (φ b).comp (existsUnique_pointHom P (ι.map f)).exists.choose
    (χ := f.1.hom) fun _ => rfl
  let c' := (existsUnique_pointHom P' f).exists.choose.comp (φ a) (χ := f.1.hom) fun _ => rfl
  refine congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom
    ((pointRestriction P (ι.obj a)).hom_ext (pointRestriction P' b) (φ := c) (φ' := c') ?_)
  simp only [c, c', HopfAlgebra.AffineTorsor.Hom.comp_toAlgHom, algHomEquivSpec_comp,
    Category.assoc]
  rw [(existsUnique_pointHom P (ι.map f)).exists.choose_spec, hφ a, hφ b,
    reassoc_of% (existsUnique_pointHom P' f).exists.choose_spec]

end LanglandsSpectral.RankOne

end
