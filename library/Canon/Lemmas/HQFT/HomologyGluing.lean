/-
The composition of weighted X-cobordisms with Lagrangian subspaces in homology.
-/
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.Lemmas.HQFT.CarriedSubspaces

/-!
# Composition of weighted X-cobordisms, in homology

The Lagrangian subspaces of extended X-surfaces lie in the first cohomology, those of the sources in
the first homology.  Poincaré duality on the three surfaces identifies the two descriptions of the
weight of a composite.

* `DefectTQFT.WeightedXCobordism.inHomology`, `DefectTQFT.WeightedXCobordism.outHomology`: the maps
  of the two bases on first homology.
* `DefectTQFT.WeightedXCobordism.isGluing_iff_homology`: the composition, in homology.
-/

open Manifold AlgebraicTopology HQFT Checks DefectTQFT.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace DefectTQFT.WeightedXCobordism

/-- The Maslov index of three subspaces of the first cohomology of a surface is that of their
Poincaré duals. -/
theorem maslovIndexB_homologyForm {S : BordismB.ClosedOrientedManifold 2}
    (D : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.carrier)
    (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1))
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    (homologyForm D β).maslovIndexB (L₁.map D.toLinearMap) (L₂.map D.toLinearMap)
      (L₃.map D.toLinearMap) = β.maslovIndexB L₁ L₂ L₃ := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (HomologyOne S.carrier) := D.finiteDimensional
  exact LinearMap.BilinForm.maslovIndexB_map (α := β) homologyForm_apply fun v hv => by
    rw [show v = 0 from D.injective (hv.trans (map_zero _).symm)]
    exact zero_mem _

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The map on first homology of the inclusion of the incoming base. -/
def inHomology (W : WeightedXCobordism X x) :
    HomologyOne W.toXCobordism.xBase₀.M →ₗ[ℝ] HomologyOne W.toXCobordism.W :=
  HomologyOne.map ⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩

/-- The map on first homology of the inclusion of the outgoing base. -/
def outHomology (W : WeightedXCobordism X x) :
    HomologyOne W.toXCobordism.xBase₁.M →ₗ[ℝ] HomologyOne W.toXCobordism.W :=
  HomologyOne.map ⟨W.toXCobordism.incl₁, W.toXCobordism.isClosedEmbedding₁.continuous⟩

variable {W₀ W₁ W : WeightedXCobordism X x}
  {DM : singularCohomologyB ℝ W₀.toXCobordism.xBase₀.M ℝ 1 ≃ₗ[ℝ]
    HomologyOne W₀.toXCobordism.xBase₀.M}
  {DN : singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1 ≃ₗ[ℝ]
    HomologyOne W₀.toXCobordism.xBase₁.M}
  {DP : singularCohomologyB ℝ W₁.toXCobordism.xBase₁.M ℝ 1 ≃ₗ[ℝ]
    HomologyOne W₁.toXCobordism.xBase₁.M}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1)}

/-- The subspace carried forwards through a weighted X-cobordism, in homology. -/
theorem map_pushLagrangian (hM : IsDuality (toClosedSurface W₀.toXCobordism.xBase₀) DM)
    (hN : IsDuality (toClosedSurface W₀.toXCobordism.xBase₁) DN) :
    W₀.pushLagrangian.map DN.toLinearMap =
      ((W₀.lagrangian₀.map DM.toLinearMap).map W₀.inHomology).comap W₀.outHomology := by
  have h := Checks.map_pushLagrangian (cobordismBordism W₀.toXCobordism) hM hN W₀.lagrangian₀
  have hi : (cobordismBordism W₀.toXCobordism).inEnd =
      ⟨W₀.toXCobordism.incl₀, W₀.toXCobordism.isClosedEmbedding₀.continuous⟩ :=
    ContinuousMap.ext (cobordismBordism_inCollar _)
  have ho : (cobordismBordism W₀.toXCobordism).outEnd =
      ⟨W₀.toXCobordism.incl₁, W₀.toXCobordism.isClosedEmbedding₁.continuous⟩ :=
    ContinuousMap.ext (cobordismBordism_outCollar _)
  rw [hi, ho] at h
  refine Eq.trans ?_ h
  rw [pushLagrangian_eq_map_comap]
  rfl

/-- The subspace carried back through a weighted X-cobordism, in homology. -/
theorem map_pullLagrangian (f : W₀.base₁.Iso W₁.base₀)
    (hN : IsDuality (toClosedSurface W₀.toXCobordism.xBase₁) DN)
    (hP : IsDuality (toClosedSurface W₁.toXCobordism.xBase₁) DP) :
    (W₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨f.toXHomeomorph.toDiffeomorph,
        f.toXHomeomorph.toDiffeomorph.continuous⟩)).map DN.toLinearMap =
      ((W₁.lagrangian₁.map DP.toLinearMap).map W₁.outHomology).comap
        (W₁.inHomology ∘ₗ HomologyOne.map ⟨f.toXHomeomorph.toDiffeomorph,
          f.toXHomeomorph.toDiffeomorph.continuous⟩) := by
  have h := Checks.map_pullLagrangian (attachedBordism f.toXHomeomorph) hN hP W₁.lagrangian₁
  let i : C(W₁.toXCobordism.xBase₀.M, W₁.toXCobordism.W) :=
    ⟨W₁.toXCobordism.incl₀, W₁.toXCobordism.isClosedEmbedding₀.continuous⟩
  let φ : C(W₀.toXCobordism.xBase₁.M, W₁.toXCobordism.xBase₀.M) :=
    ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩
  have hi : (attachedBordism f.toXHomeomorph).inEnd = i.comp φ :=
    ContinuousMap.ext fun y => cobordismBordism_inCollar _ _
  have ho : (attachedBordism f.toXHomeomorph).outEnd =
      ⟨W₁.toXCobordism.incl₁, W₁.toXCobordism.isClosedEmbedding₁.continuous⟩ :=
    ContinuousMap.ext (cobordismBordism_outCollar _)
  have e : HomologyOne.map (i.comp φ) = W₁.inHomology ∘ₗ HomologyOne.map φ := by
    rw [HomologyOne.map, TopCat.ofHom_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    rfl
  rw [hi, ho] at h
  refine Eq.trans ?_ (h.trans (congrArg (fun r => ((W₁.lagrangian₁.map DP.toLinearMap).map
    W₁.outHomology).comap r) e))
  refine congrArg (Submodule.map DN.toLinearMap) ?_
  refine (map_map_diffeomorph φ i (attachedBordism f.toXHomeomorph).inEnd
    (fun y => (ContinuousMap.congr_fun hi y).symm) _).trans ?_
  exact congrArg (fun r : C(W₁.toXCobordism.xBase₁.M, W₁.toXCobordism.W) =>
    (W₁.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 r)).map (singularCohomologyB.map ℝ ℝ 1
      (attachedBordism f.toXHomeomorph).inEnd)) ho.symm

/-- **Composition of weighted X-cobordisms, in homology**: the weight of a composite of `M₁` and
`M₂` is `n₁ + n₂ - μ(M₁_*(L₋), L, M₂^*(L₊))` for the Maslov index of three Lagrangian subspaces of
the first homology of the middle surface. -/
theorem isGluing_iff_homology (hM : IsDuality (toClosedSurface W₀.toXCobordism.xBase₀) DM)
    (hN : IsDuality (toClosedSurface W₀.toXCobordism.xBase₁) DN)
    (hP : IsDuality (toClosedSurface W₁.toXCobordism.xBase₁) DP)
    (hβ : (toClosedSurface W₀.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β)
    (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph) :
    W₀.IsGluing W₁ W f g ↔
      W.lagrangian₀.map (singularCohomologyB.map ℝ ℝ 1
          ⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩) = W₀.lagrangian₀ ∧
        W.lagrangian₁.map (singularCohomologyB.map ℝ ℝ 1
          ⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩) = W₁.lagrangian₁ ∧
        W.weight = W₀.weight + W₁.weight -
          (homologyForm (S := toClosedSurface W₀.toXCobordism.xBase₁) DN β).maslovIndexB
            (((W₀.lagrangian₀.map DM.toLinearMap).map W₀.inHomology).comap W₀.outHomology)
            (W₀.lagrangian₁.map DN.toLinearMap)
            (((W₁.lagrangian₁.map DP.toLinearMap).map W₁.outHomology).comap
              (W₁.inHomology ∘ₗ HomologyOne.map ⟨f.toXHomeomorph.toDiffeomorph,
                f.toXHomeomorph.toDiffeomorph.continuous⟩)) := by
  have e := (maslovIndexB_homologyForm (S := toClosedSurface W₀.toXCobordism.xBase₁) DN β
    W₀.pushLagrangian W₀.lagrangian₁ (W₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
      ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩))).symm.trans
    (congrArg₂ (fun A C => (homologyForm (S := toClosedSurface W₀.toXCobordism.xBase₁) DN
      β).maslovIndexB A (W₀.lagrangian₁.map DN.toLinearMap) C) (map_pushLagrangian hM hN)
        (map_pullLagrangian f hN hP))
  refine ⟨fun ⟨h₀, h₁, β', hβ', hw⟩ => ⟨h₀, h₁, ?_⟩, fun ⟨h₀, h₁, hw⟩ => ⟨h₀, h₁, β, hβ,
    hw.trans (congrArg (W₀.weight + W₁.weight - ·) e.symm)⟩⟩
  obtain rfl := hβ'.eq hβ
  exact hw.trans (congrArg (W₀.weight + W₁.weight - ·) e)

end DefectTQFT.WeightedXCobordism

end
