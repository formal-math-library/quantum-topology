import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.LanglandsStatement.Hecke.AffineRestriction
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ChartRestrictions

/-!
# Affine restrictions of maps of torsors along a map of groups

A map of torsors along a map of groups restricts on every affine scheme over the base to exactly
one map of the affine torsors along the map of groups, with the same points.

## Main results

* `LanglandsSpectral.spec_act_point`: the action on the points of an affine restriction.
* `LanglandsSpectral.exists_homAlong_point`: the restriction of a map along a map of groups.
* `LanglandsSpectral.homAlong_toAlgHom_eq_of_point`: its uniqueness.
* `LanglandsSpectral.act_comp_along`: maps along carry the actions to each other.
* `LanglandsSpectral.exists_act_point_along`: maps along carry acted points to acted points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  WithConv
open scoped TensorProduct
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {S T : Type u} [CommRing S] [Algebra k S] [CommRing T]
  [Algebra k T] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}

/-- The action on a point of an affine restriction is the action on the torsor. -/
theorem spec_act_point (r : AffineRestriction P j) (x : r.torsor.A →ₐ[k] T)
    (g : WithConv (H →ₐ[k] T)) :
    algHomEquivSpec (r.torsor.isAlgebraCoaction.act x g) ≫ r.point =
      lift (algHomEquivSpec x ≫ r.point) (algHomEquivSpec g.ofConv) ≫ P.act := by
  have h := congrArg (· ≫ P.pullbackFst j) (r.isModel.lift_act x g)
  simp only [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc, lift_fst_assoc,
    lift_snd] at h
  exact h.symm

/-- An algebra map into a torsor of the smaller group lies along the map of groups when it commutes
with the action of the tautological point. -/
theorem coact_apply_of_act {U : AffineTorsor k H S} {U' : AffineTorsor k H' S}
    (φ : U.A →ₐ[k] U'.A)
    (h : (U'.isAlgebraCoaction.act Algebra.TensorProduct.includeLeft
        (toConv Algebra.TensorProduct.includeRight)).comp φ =
      U.isAlgebraCoaction.act
        ((Algebra.TensorProduct.includeLeft : U'.A →ₐ[k] U'.A ⊗[k] H').comp φ)
        (toConv (Algebra.TensorProduct.includeRight.comp (π : H →ₐ[k] H')))) (a : U.A) :
    U'.coaction.coact (φ a) =
      Algebra.TensorProduct.map φ (π : H →ₐ[k] H') (U.coaction.coact a) := by
  refine (DFunLike.congr_fun (RightComodule.IsAlgebraCoaction.algHom_eq_act U'.isAlgebraCoaction)
    (φ a)).trans ((DFunLike.congr_fun h a).trans ?_)
  refine (RightComodule.IsAlgebraCoaction.act_apply _ _ _ a).trans (DFunLike.congr_fun ?_ _)
  exact Algebra.TensorProduct.ext' fun x c ↦ by simp

/-- **A map of torsors along a map of groups restricts to one of affine torsors.** -/
theorem exists_homAlong_point (w : TorsorMapAlong π Q P) (r : AffineRestriction P j)
    (r' : AffineRestriction Q j) :
    ∃ φ : HomAlong π (AlgHom.id k S) r.torsor r'.torsor,
      algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ w.hom := by
  obtain ⟨φ, hφ, hS⟩ := r.exists_point_eq (r'.point ≫ w.hom)
    (ψ := IsScalarTower.toAlgHom k S r'.torsor.A)
    (by rw [Category.assoc, w.hom_proj, r'.point_proj])
  refine ⟨⟨φ, coact_apply_of_act φ ?_, DFunLike.congr_fun hS⟩, hφ⟩
  refine r.point_ext ?_ (AlgHom.ext fun s ↦ ?_)
  · rw [spec_act_point, algHomEquivSpec_comp_assoc, hφ, ← Category.assoc, spec_act_point,
      algHomEquivSpec_comp_assoc, hφ]
    simp only [Category.assoc, w.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc]
    rw [← algHomEquivSpec_comp]
  · have h₁ : φ (algebraMap S r.torsor.A s) = algebraMap S r'.torsor.A s :=
      DFunLike.congr_fun hS s
    show r'.torsor.isAlgebraCoaction.act _ _ (φ (algebraMap S r.torsor.A s)) =
      r.torsor.isAlgebraCoaction.act _ _ (algebraMap S r.torsor.A s)
    rw [h₁, RightComodule.IsAlgebraCoaction.act_apply_of_mem_invariants _ _ _
      (r.torsor.isTorsor.isInvariantOver s),
      RightComodule.IsAlgebraCoaction.act_apply_of_mem_invariants _ _ _
      (r'.torsor.isTorsor.isInvariantOver s), AlgHom.comp_apply, h₁]

/-- The restriction is determined by its points. -/
theorem homAlong_toAlgHom_eq_of_point {r : AffineRestriction P j} {U : AffineTorsor k H' S}
    {φ φ' : HomAlong π (AlgHom.id k S) r.torsor U}
    (h : algHomEquivSpec φ.toAlgHom ≫ r.point = algHomEquivSpec φ'.toAlgHom ≫ r.point) :
    φ.toAlgHom = φ'.toAlgHom :=
  r.point_ext h (AlgHom.ext fun s ↦ (φ.map_algebraMap s).trans (φ'.map_algebraMap s).symm)

/-- A map along a map of groups commutes with the action on points. -/
theorem act_comp_along {S' : Type u} [CommRing S'] [Algebra k S'] {ψ : S →ₐ[k] S'}
    {U : AffineTorsor k H S} {U' : AffineTorsor k H' S'} (φ : HomAlong π ψ U U')
    (χ : U'.A →ₐ[k] T) (g : WithConv (H' →ₐ[k] T)) :
    (U'.isAlgebraCoaction.act χ g).comp φ.toAlgHom = U.isAlgebraCoaction.act (χ.comp φ.toAlgHom)
      (toConv (g.ofConv.comp (π : H →ₐ[k] H'))) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [AlgHom.comp_apply, RightComodule.IsAlgebraCoaction.act_apply,
    RightComodule.IsAlgebraCoaction.act_apply, φ.coact_apply, ← AlgHom.comp_apply]
  exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun x c ↦ by simp) _

/-- A map along a map of groups carries an acted point to the acted image. -/
theorem exists_act_point_along {ψ : S →ₐ[k] S} {r : AffineRestriction P j}
    {r' : AffineRestriction Q j} (φ : HomAlong π ψ r.torsor r'.torsor)
    (χ : r'.torsor.A →ₐ[k] T) (g : WithConv (H' →ₐ[k] T)) :
    algHomEquivSpec (r'.torsor.isAlgebraCoaction.act χ g) ≫ algHomEquivSpec φ.toAlgHom ≫ r.point =
      lift (algHomEquivSpec χ ≫ algHomEquivSpec φ.toAlgHom ≫ r.point)
        (algHomEquivSpec g.ofConv ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ P.act := by
  rw [← algHomEquivSpec_comp_assoc, act_comp_along, spec_act_point, toConv_ofConv,
    algHomEquivSpec_comp_assoc, algHomEquivSpec_comp]

end LanglandsSpectral

end
