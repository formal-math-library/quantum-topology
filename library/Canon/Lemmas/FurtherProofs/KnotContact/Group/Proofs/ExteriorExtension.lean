/-
Isomorphisms of knot groups that keep the boundary torus extend to the exteriors.
-/
import Canon.Bridge.Proofs.Knot.ExteriorIrreducible
import Canon.Bridge.Proofs.Knot.ExteriorMarking
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Mirror.BoundaryExtension

/-!
# Homeomorphisms of knot exteriors from isomorphisms of groups

An isomorphism of the groups of two knots that keeps the loops of the boundary tori of two tubes
comes from a homeomorphism of the exteriors that is the identity on the tori: the exteriors are
irreducible, so they are rigid relative to their boundaries.

## Main results

* `Knot.Tube.exists_homeomorph_knotExterior`: the homeomorphism of the exteriors.
* `Knot.Tube.exists_mulEquiv_torusToCompl`: powers of the meridian and the parallel of a tube as
  loops of its boundary torus.
-/

open Canon Metric Set Topology
open scoped Manifold

namespace Knot.Tube

private theorem map_eq_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) (α : FundamentalGroup X x) :
    FundamentalGroup.map f x α = FundamentalGroup.mapOfEq f rfl α :=
  ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm

private theorem exists_mulEquiv_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ Y) {x : X} {y : Y} (h : f x = y) :
    ∃ e : FundamentalGroup X x ≃* FundamentalGroup Y y,
      ∀ α, e α = FundamentalGroup.mapOfEq (f : C(X, Y)) h α := by
  subst h
  exact ⟨.ofBijective _ (FundamentalGroup.map_homeomorph_bijective f x), map_eq_mapOfEq _ x⟩

/-- An isomorphism of the groups of two tubes that keeps the loops of the boundary torus extends the
identity of the boundary tori to a homeomorphism of the exteriors. -/
theorem exists_homeomorph_knotExterior {σ σ' : SolidTorus → SphereThree} (hσ : Canon.IsTube σ)
    (hσ' : Canon.IsTube σ')
    (φ : FundamentalGroup ↥(tubeCore σ)ᶜ (hσ.torusToCompl 1) ≃*
      FundamentalGroup ↥(tubeCore σ')ᶜ (hσ'.torusToCompl 1))
    (hφ : ∀ α, φ (FundamentalGroup.mapOfEq hσ.torusToCompl rfl α) =
      FundamentalGroup.mapOfEq hσ'.torusToCompl rfl α) :
    ∃ e : knotExterior σ ≃ₜ knotExterior σ',
      ∀ t, e (hσ.isTubeFamily.boundaryTorus () t) = hσ'.isTubeFamily.boundaryTorus () t := by
  -- the isomorphism of the groups of the exteriors
  let e₀ := MulEquiv.ofBijective _
    (hσ.bijective_map_knotExteriorToCompl (hσ.isTubeFamily.boundaryTorus () 1))
  let e₀' := MulEquiv.ofBijective _
    (hσ'.bijective_map_knotExteriorToCompl (hσ'.isTubeFamily.boundaryTorus () 1))
  have hi {τ : SolidTorus → SphereThree} (hτ : Canon.IsTube τ) (α : FundamentalGroup Torus 1) :
      FundamentalGroup.map (knotExteriorToCompl τ) (hτ.isTubeFamily.boundaryTorus () 1)
          (FundamentalGroup.map ⟨_, hτ.continuous_boundaryTorus⟩ 1 α) =
        FundamentalGroup.mapOfEq hτ.torusToCompl rfl α := by
    rw [map_eq_mapOfEq, map_eq_mapOfEq]
    refine (mapOfEq_comp (knotExteriorToCompl τ) ⟨_, hτ.continuous_boundaryTorus⟩
      (z := hτ.torusToCompl 1) rfl rfl rfl α).trans ?_
    exact mapOfEq_congr (ContinuousMap.ext fun x => Subtype.ext rfl) _ _ _
  let i : C(Torus, knotExterior σ) := ⟨_, hσ.continuous_boundaryTorus⟩
  let i' : C(Torus, knotExterior σ') := ⟨_, hσ'.continuous_boundaryTorus⟩
  have hψ (α) : ((e₀.trans φ).trans e₀'.symm) (FundamentalGroup.map i 1 α) =
      FundamentalGroup.map i' 1 α :=
    e₀'.symm_apply_eq.2 (((congrArg φ (hi hσ α)).trans (hφ α)).trans (hi hσ' _).symm)
  obtain ⟨Θ⟩ := nonempty_boundaryPathIso (b := (Homeomorph.refl Torus : C(Torus, Torus)))
    (i := i) (i' := i') 1 ((e₀.trans φ).trans e₀'.symm) fun α => (hψ α).trans <| by
      induction α using Path.Homotopic.Quotient.ind with | mk p => rfl
  -- the exteriors are irreducible, so they are rigid relative to their boundaries
  have he {τ : SolidTorus → SphereThree} (hτ : Canon.IsTube τ) :
      IsEmbedding (hτ.isTubeFamily.boundaryTorus ()) :=
    (hτ.continuous_boundaryTorus.isClosedEmbedding fun _ _ h => SolidTorus.boundaryMap_injective
      (hτ.isEmbedding.injective (congrArg Subtype.val h))).isEmbedding
  have hX := manifoldInterior_sphereThree
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : ConnectedSpace SphereThree :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have := hσ.compactSpace_knotExterior
  have := hσ'.compactSpace_knotExterior
  have := hσ.pathConnectedSpace_knotExterior
  have := hσ'.pathConnectedSpace_knotExterior
  obtain ⟨H, hH, -⟩ := (hσ.isIrreducible_knotExterior
    (hσ.isTopologicalManifoldWithBoundary_knotExterior hX)).exists_homeomorph_of_boundaryPathIso
      (hσ'.isIrreducible_knotExterior (hσ'.isTopologicalManifoldWithBoundary_knotExterior hX))
      hσ.isOrientableManifold_knotExterior hσ'.isOrientableManifold_knotExterior (i := i) (i' := i')
      (b := Homeomorph.refl Torus) (he hσ) (hσ.manifoldBoundary_knotExterior hX).symm (he hσ')
      (hσ'.manifoldBoundary_knotExterior hX).symm Θ
  exact ⟨H, hH⟩

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The products of powers of the meridian and the parallel of a tube, read along a path, are the
loops of its boundary torus. -/
theorem exists_mulEquiv_torusToCompl (T : Tube K) {x : K.complement}
    (γ : Path (T.basePoint 0) x) :
    ∃ J : FundamentalGroup K.complement x ≃*
        FundamentalGroup ↥(tubeCore T.solidTorus)ᶜ (T.isTube_solidTorus.torusToCompl 1),
      ∀ p q, J (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0) ^ p *
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0) ^ q) =
        FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl (torusBaseClass p q) := by
  let h : ↥(tubeCore T.solidTorus)ᶜ ≃ₜ ↥K.complement :=
    Homeomorph.setCongr (congrArg compl ((T.range_circleTube_core 0).trans (by
      ext
      simp [Link.carrier, Fin.exists_fin_one])))
  let F : C(Torus, ↥K.complement) := (h : C(_, ↥K.complement)).comp T.isTube_solidTorus.torusToCompl
  have hF (x : Torus) : ((F x : ↥K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) := by
    refine Eq.trans ?_ (T.circleTube_exp 0 _ _)
    exact congrArg (fun a => T.circleTube 0 (a, (x.2 : ℂ))) (Circle.exp_arg x.1).symm
  have h1 : F 1 = T.basePoint 0 := Subtype.ext ((hF 1).trans (by simp [Tube.basePoint]))
  obtain ⟨j, hj⟩ := exists_mulEquiv_mapOfEq h
    (x := T.isTube_solidTorus.torusToCompl 1) (y := T.basePoint 0) h1
  have key (p q : ℤ) :
      j.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q))) =
        FundamentalGroup.mapOfEq T.isTube_solidTorus.torusToCompl rfl (torusBaseClass p q) := by
    refine j.symm_apply_eq.2 ?_
    rw [hj, ← T.mapOfEq_torusBaseClass_torusLoop F hF h1 p q]
    exact (mapOfEq_comp _ _ _ _ h1 _).symm
  have hm : j.symm (T.meridianClass 0) = FundamentalGroup.mapOfEq
      T.isTube_solidTorus.torusToCompl rfl (torusBaseClass 1 0) := key 1 0
  have hl : j.symm (T.parallelClass 0) = FundamentalGroup.mapOfEq
      T.isTube_solidTorus.torusToCompl rfl (torusBaseClass 0 1) := key 0 1
  refine ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.trans j.symm, fun p q => ?_⟩
  rw [map_mul, map_zpow, map_zpow, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hm, hl, ← map_zpow, ← map_zpow,
    ← map_mul, torusBaseClass_zpow, torusBaseClass_zpow, torusBaseClass_mul]
  simp

end Knot.Tube
