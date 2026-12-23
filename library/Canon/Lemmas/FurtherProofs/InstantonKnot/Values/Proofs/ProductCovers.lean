/-
Double covers of the product of a closed surface and the circle.
-/
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CircleCovers
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.GroupMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent

/-!
# Double covers of products with the circle

The homology of a closed oriented surface has no torsion, so its double covers come from maps to the
circle.  The value of a double cover of the product of the surface and the circle on a closed curve
is the parity of the degrees of such a map and of the projection to the circle.

## Main results

* `InstantonKnot.exists_zpowersHom_comp_eq`: maps of the group of a surface to the signs.
* `InstantonKnot.exists_toFun_circleLoop_eq`: the double covers of the product.
-/

open FundamentalGroup StatementNotions.NullType
open FurtherProofs.PropertyP (exists_form_expo_eq nonempty_fundamentalGroup_mulEquiv)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A map of the group of a closed surface to the signs is the parity of a map to the integers. -/
theorem exists_zpowersHom_comp_eq {n : ℕ} (ξ : PresentedGroup {Surface.surfaceRelator n} →* ℤˣ) :
    ∃ φ : PresentedGroup {Surface.surfaceRelator n} →* Multiplicative ℤ,
      (zpowersHom ℤˣ (-1)).comp φ = ξ := by
  choose e he using exists_neg_one_zpow_eq
  obtain ⟨v, hv⟩ := exists_form_expo_eq (FreeGroup.lift fun p => .ofAdd (e (ξ (.of p))))
  refine ⟨PresentedGroup.toGroup (f := fun p => .ofAdd (e (ξ (.of p)))) ?_,
    PresentedGroup.ext fun p => ?_⟩
  · rintro _ rfl
    refine Multiplicative.toAdd.injective ((hv _).trans ?_)
    rw [StableMappingClass.expo_surfaceRelator, map_zero, toAdd_one]
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of]
    exact he _

/-- **Double covers of the product of a closed surface and the circle** are given by a map of the
surface to the circle and a number. -/
theorem exists_toFun_circleLoop_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {n : ℕ} (hS : Surface.IsOfType S n 0 0) (ρ : PathTransport (S × Circle) ℤˣ) :
    ∃ (d : C(S, Circle)) (k : ℤ), ∀ γ : C(Circle, S × Circle), ρ.toFun (circleLoop γ) =
      (-1) ^ (Circle.degree (d.comp (ContinuousMap.fst.comp γ)) +
        k * Circle.degree (ContinuousMap.snd.comp γ)) := by
  have := hS.pathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨k, hk⟩ := exists_toFun_circleLoop_prod_eq ρ
  obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS x
  obtain ⟨φ, hφ⟩ := exists_zpowersHom_comp_eq
    (((ρ.comap (sliceLeft 1)).holonomyHom x).comp E.symm.toMonoidHom)
  obtain ⟨d, -, hd⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡 2)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S) (φ.comp E.toMonoidHom)
  refine ⟨d, k, fun γ => (hk γ).trans ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop x (ContinuousMap.fst.comp γ)
  have h1 : φ (E g) = .ofAdd (Circle.degree (d.comp (ContinuousMap.fst.comp γ))) :=
    (hd _).symm.trans ((Circle.representsLoop_iff _ _).1 (hg.map d))
  have h2 := DFunLike.congr_fun hφ (E g)
  rw [MonoidHom.comp_apply, h1, zpowersHom_apply] at h2
  rw [zpow_add, toFun_eq_holonomyHom _ hg]
  exact congrArg (· * _) ((congrArg _ (E.symm_apply_apply _)).symm.trans h2.symm)

end FurtherProofs.InstantonKnot
