import Canon.Bridge.Proofs.Knot.TubeTransition
import Canon.Lemmas.Links3.Proofs.Knot.PeripheralPair
import Canon.Lemmas.Links3.Proofs.Knot.TopologicalTube

/-!
# Peripheral pairs of topological tubes

`Canon.IsTopologicalTube.IsPeripheralPair` says that two classes at a point of the boundary torus of
a topological tube of the 3-sphere are its meridian and its preferred longitude.  When the core of
the tube runs along a smooth knot, the official peripheral pairs of the knot, at any base point of
its complement, are those to which the paths in the complement take this pair.  The proof narrows
the tube to one with a collar, for which this is `Published3.Links.isPeripheralPair_agreement`.

## Main results

* `Published3.Links.TopologicalTubePair.isPeripheralPair_iff`: the agreement.
-/

noncomputable section

open Topology Canon
open scoped Manifold ContDiff

namespace Published3.Links.TopologicalTubePair

/-- A map of the torus, followed by another map, takes a loop on the torus at the point `p` to a
loop at the image of `p`. -/
theorem map_mapOfEq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (c : C(Y, Z))
    (G : C(Torus, Y)) {p : Torus} (k : C(Circle, Torus)) (hk : k 1 = p)
    (h : (G.comp k) 1 = G p) (g : FundamentalGroup Circle 1) :
    FundamentalGroup.map c (G p) (FundamentalGroup.mapOfEq (G.comp k) h g) =
      FundamentalGroup.map (c.comp G) p (FundamentalGroup.mapOfEq k hk g) := by
  rw [← FundamentalGroup.mapOfEq_rfl_apply, ← FundamentalGroup.mapOfEq_rfl_apply,
    mapOfEq_comp c (G.comp k) h rfl (congrArg c h), mapOfEq_comp (c.comp G) k hk rfl (congrArg c h)]
  rfl

variable {τ : SolidTorus → SphereThree}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A loop is null-homologous in the complement of the core exactly when it is so in the complement
of the knot. -/
theorem isNullHomologous_map_complementMap_iff
    (hK : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) {y : ↥(tubeCore τ)ᶜ}
    (g : FundamentalGroup ↥(tubeCore τ)ᶜ y) :
    IsNullHomologous (FundamentalGroup.map (complementMap hK) y g) ↔ IsNullHomologous g := by
  let φ : ↥(tubeCore τ)ᶜ ≃ₜ K.complement :=
    Homeomorph.setCongr (congrArg compl (tubeCore_eq_carrier hK))
  obtain ⟨e, he⟩ := exists_mulEquiv_mapOfEq φ (x := y) rfl
  rw [← isNullHomologous_mulEquiv_iff e, he, FundamentalGroup.mapOfEq_rfl_apply]
  rfl

/-- An orientation-preserving topological tube contains a tube with a collar about the same
parametrised core, and a path takes the loops on the boundary torus of the one to those of the
other. -/
theorem exists_tube (hτ : IsTopologicalTube τ)
    (hK : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) (p : Torus) :
    ∃ (ρ : SolidTorus → SphereThree) (hρ : IsTube ρ)
      (hρK : ∀ t : ℝ, ρ (SolidTorus.core (Circle.exp t)) = K 0 t)
      (δ : Path (complementMap hK (hτ.torusBasePoint p)) (complementMap hρK (hρ.torusBasePoint p))),
      IsOrientationPreservingTube ρ ∧ ∀ a b, FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map (complementMap hK) _ (hτ.peripheralClass p a b)) =
          FundamentalGroup.map (complementMap hρK) _ (hρ.peripheralClass p a b) := by
  have h := TopologicalTube.isPositiveTube_iff.2 ⟨hτ, rfl⟩
  obtain ⟨f, hf, hfτ, hfo⟩ := h.exists_openTube
  let ρ : SolidTorus → SphereThree := fun x => f (x.1, x.2)
  have hρo : IsOrientationPreservingTube ρ := ⟨f, hf, fun _ => rfl, hfo⟩
  have hρ := hρo.isTube
  have hρK : ∀ t : ℝ, ρ (SolidTorus.core (Circle.exp t)) = K 0 t := fun t => by
    rw [← hK t]
    refine (hfτ _ 0).2.trans ?_
    rw [smul_zero]
    exact solidTorusExtend_apply τ (SolidTorus.core (Circle.exp t))
  obtain ⟨R, hR, hT⟩ := h.homotopic_torus_openTube (C := K.carrier)
    (T := (complementMap hK).comp hτ.torusToCompl)
    (fun x hx => (tubeCore_eq_carrier hK).superset hx.2) (fun _ => rfl) hfτ one_pos
  obtain rfl : R = (complementMap hρK).comp hρ.torusToCompl :=
    ContinuousMap.ext fun q => Subtype.ext ((hR q).trans (by rw [one_smul]; rfl))
  obtain ⟨δ, hδ⟩ := FundamentalGroup.exists_map_eq_mulEquivOfPath_mapOfEq hT (x := p) rfl
  refine ⟨ρ, hρ, hρK, δ, hρo, fun a b => ?_⟩
  have hk : ((ContinuousMap.mk (p * ·) (continuous_const_mul p)).comp (torusCurve a b)) 1 = p := by
    simp [torusCurve, ← Prod.one_eq_mk]
  have h1 := map_mapOfEq (complementMap hK) hτ.torusToCompl _ hk (congrArg hτ.torusToCompl hk)
    (FundamentalGroup.fromPath ⟦circlePath⟧)
  have h2 := map_mapOfEq (complementMap hρK) hρ.torusToCompl _ hk (congrArg hρ.torusToCompl hk)
    (FundamentalGroup.fromPath ⟦circlePath⟧)
  exact (congrArg _ (h1.trans (FundamentalGroup.mapOfEq_rfl_apply _ _).symm)).trans
    ((hδ _).symm.trans h2.symm)

/-- **Peripheral pairs of topological tubes.** Let `K` be a smooth knot of the 3-sphere, `τ` an
orientation-preserving topological embedding of the solid torus whose core runs along `K`, and `p`
a point of its boundary torus.  The peripheral pairs of `K` in the sense of `Knot.IsPeripheralPair`,
at any base point, are the pairs to which paths in the complement take the meridian and the
preferred longitude of `τ` at `p`. -/
theorem isPeripheralPair_iff {hτ : IsTopologicalTube τ}
    (hK : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) (p : Torus) {x : K.complement}
    (μ ℓ : FundamentalGroup K.complement x) :
    Knot.IsPeripheralPair K μ ℓ ↔
      ∃ μ₀ ℓ₀, hτ.IsPeripheralPair p μ₀ ℓ₀ ∧
        ∃ γ : Path (complementMap hK (hτ.torusBasePoint p)) x,
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.map (complementMap hK) _ μ₀) = μ ∧
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.map (complementMap hK) _ ℓ₀) = ℓ := by
  obtain ⟨ρ, hρ, hρK, δ, hρo, hδ⟩ := exists_tube hτ hK p
  have hnull : ∀ a b, IsNullHomologous (hτ.peripheralClass p a b) ↔
      IsNullHomologous (hρ.peripheralClass p a b) := fun a b => by
    rw [← isNullHomologous_map_complementMap_iff hK, ← isNullHomologous_map_complementMap_iff hρK,
      ← hδ, isNullHomologous_mulEquiv_iff]
  rw [isPeripheralPair_agreement (hτ := hρ) hρo hρK p]
  constructor
  · rintro ⟨_, _, ⟨-, rfl, k, rfl, hk⟩, γ, rfl, rfl⟩
    refine ⟨_, _, ⟨rfl, k, rfl, (hnull _ _).2 hk⟩, δ.trans γ, ?_, ?_⟩ <;>
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hδ]
  · rintro ⟨_, _, ⟨rfl, k, rfl, hk⟩, γ, rfl, rfl⟩
    refine ⟨_, _, ⟨hρo, rfl, k, rfl, (hnull _ _).1 hk⟩, δ.symm.trans γ, ?_, ?_⟩ <;>
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← hδ,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

end Published3.Links.TopologicalTubePair
