/-
Extension data over empty surfaces.
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.HQFT.CircleModels
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.ClosedValue
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Extension data over empty surfaces

The first cohomology of an empty surface is zero, so it carries one Lagrangian subspace, and no
Maslov index enters when weighted cobordisms are glued along it.

## Main results

* `DefectTQFT.ExtendedXSurface.emptyIso`: empty surfaces are isomorphic.
* `DefectTQFT.ExtendedXSurface.unionEmpty`: a surface is its disjoint union with an empty one.
* `DefectTQFT.WeightedXCobordism.isGluing_iff_of_isEmpty`: weights add.
* `DefectTQFT.WeightedXCobordism.ofClosed`, `DefectTQFT.WeightedXCobordism.sphere`,
  `DefectTQFT.WeightedXCobordism.empty`: closed manifolds, the sphere and the empty manifold, with a
  weight.
-/

open HQFT AlgebraicTopology

universe v

noncomputable section

namespace DefectTQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Two empty extended X-surfaces are isomorphic. -/
def ExtendedXSurface.emptyIso (M N : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M)
    (hN : IsEmpty N.toXManifold.M) : M.Iso N where
  toXHomeomorph := FieldTheoryResults.SurgeryHQFT.emptyHomeo _ _ hM hN
  map_lagrangian :=
    have : Subsingleton (singularCohomologyB ℝ M.toXManifold.M ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    Subsingleton.elim _ _

/-- An extended X-surface is its disjoint union with an empty one. -/
def ExtendedXSurface.unionEmpty (M N : ExtendedXSurface X x) (h : IsEmpty N.toXManifold.M) :
    M.DisjointUnion N M where
  toDisjointUnion := FieldTheoryResults.HQFTUnique.unionEmptyRight M.toXManifold N.toXManifold h
  lagrangian_eq := by
    have : Subsingleton (singularCohomologyB ℝ N.toXManifold.M ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    have hi : ∀ c, singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id M.toXManifold.M) c = c :=
      LinearMap.congr_fun (singularCohomologyB.map_id ℝ ℝ 1)
    refine SetLike.ext fun c => ⟨fun hc => Submodule.mem_inf.2 ⟨?_, ?_⟩, fun hc => ?_⟩
    · exact (congrArg (· ∈ M.lagrangian) (hi c)).mpr hc
    · exact (congrArg (· ∈ N.lagrangian) (Subsingleton.elim _ 0)).mpr N.lagrangian.zero_mem
    · exact (congrArg (· ∈ M.lagrangian) (hi c)).mp (Submodule.mem_inf.1 hc).1

/-- Weights add when weighted cobordisms are glued along an empty surface. -/
theorem WeightedXCobordism.isGluing_iff_of_isEmpty {W₀ W₁ W : WeightedXCobordism X x}
    {f : W₀.base₁.Iso W₁.base₀}
    {g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph}
    (h : IsEmpty W₀.toXCobordism.xBase₁.M) : WeightedXCobordism.IsGluing W₀ W₁ W f g ↔
      W.lagrangian₀.map (singularCohomologyB.map ℝ ℝ 1
          ⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩) = W₀.lagrangian₀ ∧
        W.lagrangian₁.map (singularCohomologyB.map ℝ ℝ 1
          ⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩) = W₁.lagrangian₁ ∧
        W.weight = W₀.weight + W₁.weight := by
  have hs : Subsingleton (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1) :=
    singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
  have hμ : ∀ (β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1))
      (L₁ L₂ L₃), β.maslovIndexB L₁ L₂ L₃ = 0 := fun β L₁ L₂ L₃ => by
    rw [Subsingleton.elim L₂ L₃]
    exact LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β L₁
      fun b _ c _ => (congrArg (β b) (hs.elim c 0)).trans (map_zero _)
  obtain ⟨β, hβ, -⟩ := W₀.isLagrangian₁
  have hz : ∀ m : ℤ, W₀.weight + W₁.weight - m = W₀.weight + W₁.weight ↔ m = 0 := fun m =>
    sub_eq_self
  refine and_congr_right' (and_congr_right' ⟨?_, fun hw => ⟨β, hβ, ?_⟩⟩)
  · rintro ⟨β, -, hw⟩
    exact hw.trans ((hz _).2 (hμ ..))
  · exact hw.trans ((hz _).2 (hμ ..)).symm

namespace WeightedXCobordism

/-- A closed X-cobordism with a weight. -/
def ofClosed (W : XCobordism.{0} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    (n : ℤ) : WeightedXCobordism X x where
  toXCobordism := W
  lagrangian₀ := ⊥
  isLagrangian₀ :=
    have : IsEmpty (toClosedSurface W.xBase₀).carrier := h₀
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  lagrangian₁ := ⊥
  isLagrangian₁ :=
    have : IsEmpty (toClosedSurface W.xBase₁).carrier := h₁
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  weight := n

variable (x) in
/-- The sphere with the constant map and a weight. -/
def sphere (n : ℤ) : WeightedXCobordism X x :=
  ofClosed (SphereCobordism.xCobordism x) (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)) n

instance (n : ℤ) : IsEmpty (sphere x n).toXCobordism.xBase₀.M :=
  inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)

instance (n : ℤ) : IsEmpty (sphere x n).toXCobordism.xBase₁.M :=
  inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)

variable (x) in
/-- The empty manifold with a weight. -/
def empty (n : ℤ) : WeightedXCobordism X x :=
  ofClosed (Model.emptyX X x 2).cylinderCobordism (inferInstanceAs (IsEmpty (Model.emptyX X x 2).M))
    (inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)) n

instance (n : ℤ) : IsEmpty (empty x n).toXCobordism.xBase₀.M :=
  inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)

instance (n : ℤ) : IsEmpty (empty x n).toXCobordism.xBase₁.M :=
  inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)

/-- It has no points. -/
theorem isEmpty_empty (n : ℤ) : IsEmpty (empty x n).toXCobordism.W :=
  ⟨fun p : InstantonFloer.OrientedCylinder.Space 2 (Model.emptyX X x 2).M =>
    isEmptyElim (Manifold.ProdOverHalfSpace.toProd p).2⟩

end WeightedXCobordism

end DefectTQFT

end
