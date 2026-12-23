/-
Weights and Lagrangian subspaces of the composite of the two cobordisms of a twice cut surface and a
filling of its spheres.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.FurtherNotions.FRSGluing.Composite

/-!
# The composite of a twice cut surface and a filling of its spheres

Let the surface `E` be cut twice, with `S` left beside the spheres `H`, and let `B` be a filling of
`H`.  In the composite of `S ≅ S ⊔ ∅`, a cylinder over `S` beside `B`, and the two cobordisms of the
cuts no Maslov corrections arise.

## Main results

* `FurtherNotions.SurfaceGluing.weight_composite`: its weight is the sum of those of the pieces.
* `FurtherNotions.SurfaceGluing.pullLagrangian_composite`: it carries the Lagrangian subspace of `E`
  back to that of `S`.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- If the second cobordism carries the Lagrangian subspace of its target back to that of its
source, weights add under gluing. -/
theorem weight_eq_of_pullLagrangian {R S T : DecoratedSurface C} {M : DecoratedCobordism R S}
    {N : DecoratedCobordism S T} {X : DecoratedCobordism R T} (h : M.IsGluing N X)
    (hN : N.toBordismB.pullLagrangian T.lagrangian = S.lagrangian) :
    X.weight = M.weight + N.weight := by
  obtain ⟨_, _, -, -, -, -, β, hβ, h⟩ := h
  obtain ⟨β', hβ', hL⟩ := S.isLagrangian
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [h, hN, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic, sub_zero]
  exact hβ.eq (k := 1) hβ' ▸ hL.1

/-- The identity cylinder carries every subspace back to itself. -/
theorem pullLagrangian_of_isMappingCylinder {S : DecoratedSurface C} {I : DecoratedCobordism S S}
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) :
    I.toBordismB.pullLagrangian S.lagrangian = S.lagrangian := by
  obtain ⟨ψ, hψ, -⟩ := hI
  refine (hψ.pullLagrangian_eq S.lagrangian).trans (Eq.trans ?_ (Submodule.map_id _))
  exact congrArg (Submodule.map · S.lagrangian) (singularCohomologyB.map_id ℝ ℝ 1)

variable {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U U' : ι → C} (T : TwiceCut E f ε U U' S H) {B : DecoratedCobordism DecoratedSurface.empty H}
  {L : DecoratedCobordism S (S.sum DecoratedSurface.empty)}
  (hL : L.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.surface).symm)
  {I : DecoratedCobordism S S} (hI : I.toBordismB.pullLagrangian S.lagrangian = S.lagrangian)
  {F : DecoratedCobordism (S.sum DecoratedSurface.empty) (S.sum H)} (hF : I.IsDisjointUnion B F)
  {G : DecoratedCobordism S (S.sum H)} (hG : L.IsGluing F G) {M : DecoratedCobordism (S.sum H) E}
  (hM : T.second.cobordism.IsGluing T.first.cobordism M) {N : DecoratedCobordism S E}
  (hN : G.IsGluing M N)

include hI hF in
/-- A cobordism from `S` to itself beside a filling carries the Lagrangian subspace back. -/
theorem pullLagrangian_union : F.toBordismB.pullLagrangian (S.sum H).lagrangian =
    (S.sum DecoratedSurface.empty).lagrangian := by
  obtain ⟨ψ, hψ, -⟩ := hF
  have h0 : Subsingleton
      (singularCohomologyB ℝ (DecoratedSurface.empty (C := C)).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_of_subsingleton ℝ _ ℝ one_ne_zero
  refine (hψ.pullLagrangian_eq _).symm.trans
    ((map_comap_map_outEnd_sum I.toBordismB B.toBordismB S.lagrangian H.lagrangian).trans ?_)
  exact congrArg₂ sumLagrangian hI (Subsingleton.elim _ _)

include hM in
/-- The two cobordisms of the cuts carry the Lagrangian subspace back. -/
theorem pullLagrangian_cuts :
    M.toBordismB.pullLagrangian E.lagrangian = (S.sum H).lagrangian := by
  obtain ⟨_, _, h, -⟩ := hM
  rw [BordismB.IsGluing.pullLagrangian_eq h, ← T.first.lagrangian, ← T.second.lagrangian]

include hL hI hF hG hM hN

/-- **The composite carries the Lagrangian subspace of `E` back to that of `S`.** -/
theorem pullLagrangian_composite : N.toBordismB.pullLagrangian E.lagrangian = S.lagrangian := by
  obtain ⟨_, _, hN, -⟩ := hN
  obtain ⟨_, _, hG, -⟩ := hG
  rw [BordismB.IsGluing.pullLagrangian_eq hN, pullLagrangian_cuts T hM,
    BordismB.IsGluing.pullLagrangian_eq hG, pullLagrangian_union hI hF]
  obtain ⟨ψ, hψ, -⟩ := hL
  rw [hψ.pullLagrangian_eq]
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb.1
  · intro ha
    obtain ⟨b, h1, h2⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 a
      (0 : singularCohomologyB ℝ (DecoratedSurface.empty (C := C)).surface.carrier ℝ 1)
    refine ⟨b, ⟨?_, ?_⟩, h1⟩
    · show singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl b ∈ S.lagrangian
      rwa [h1]
    · show singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr b ∈
        (DecoratedSurface.empty (C := C)).lagrangian
      rw [h2]
      exact zero_mem _

/-- **The weights of the pieces add.** -/
theorem weight_composite : N.weight = I.weight + B.weight := by
  rw [weight_eq_of_pullLagrangian hN (pullLagrangian_cuts T hM),
    weight_eq_of_pullLagrangian hG (pullLagrangian_union hI hF),
    weight_eq_of_pullLagrangian hM T.first.lagrangian.symm, T.first.weight, T.second.weight]
  obtain ⟨_, _, -, h1⟩ := hL
  obtain ⟨_, _, -, -, h2⟩ := hF
  rw [h1, h2]
  simp

end FurtherNotions.SurfaceGluing

end
