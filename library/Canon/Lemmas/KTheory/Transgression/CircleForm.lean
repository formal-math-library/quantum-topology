/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChernSimons.CircleLevel.WindingClass
import Canon.Lemmas.ChernSimons.FormUnique.Circle
import Canon.Lemmas.KTheory.Transgression.CircleRestriction
import Canon.Lemmas.KTheory.Transgression.UniversalBundle

/-!
# The invariant form of a level on a circle

On the velocity of a circle in a Lie group the invariant form of a level has the value of the level
on the circle.

## Main results

* `Supplements.apply_velocity_eq`: the value.
-/

open AlgebraicTopology Manifold TopGSpace CategoryTheory CircleLevel CircleLevel.TorusBundle
  ChernSimons ChernSimons.FormUnique
open scoped ContDiff Manifold

noncomputable section

namespace Supplements

attribute [local instance] pointAction continuousSMul_point

/-- The values on the four-torus of a class and of a multiple of it. -/
theorem sum_cubeChain_comp {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] (g : C(B', B))
    (γ : C(FlatTorus 4, B')) {α : singularCocyclesB ℤ B ℤ 4} {β : singularCocyclesB ℤ B' ℤ 4}
    {k : ℤ}
    (h : singularCohomologyB.map ℤ ℤ 4 g (Submodule.Quotient.mk α) = k • Submodule.Quotient.mk β) :
    (cubeChain.sum fun s m => m * singularCochainMap ℤ ℤ 4 (g.comp γ) α.1 s.toSingular) =
      k * cubeChain.sum fun s m => m * singularCochainMap ℤ ℤ 4 γ β.1 s.toSingular := by
  have hz : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 cubeChain) := by
    rw [toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  obtain ⟨b, hb⟩ : (singularCocycleMap ℤ ℤ 4 g α - k • β).1 ∈ singularCoboundariesB ℤ B' ℤ 4 :=
    singularCohomologyB.mk_eq_mk_iff.1 h
  have h₁ := sum_singularCochainMap_coboundary γ b (chainBoundary_eq_zero_of_isFundamentalCycle hz)
  have h₂ : singularCochainMap ℤ ℤ 4 (g.comp γ) α.1 =
      k • singularCochainMap ℤ ℤ 4 γ β.1 +
        singularCochainMap ℤ ℤ 4 γ (singularCoboundary ℤ B' ℤ 3 b) := by
    rw [hb, singularCochainMap_comp]
    show singularCochainMap ℤ ℤ 4 γ (singularCochainMap ℤ ℤ 4 g α.1) = _ +
      singularCochainMap ℤ ℤ 4 γ (singularCochainMap ℤ ℤ 4 g α.1 - k • β.1)
    rw [map_sub, map_smul, add_sub_cancel]
  simp only [h₂, Pi.add_apply, Pi.smul_apply, mul_add, Finsupp.sum_add, h₁, add_zero,
    smul_eq_mul, Finsupp.mul_sum, mul_left_comm]

/-- On the bundle over the four-torus that the loop of the circle twists the square of the generator
has the value two. -/
theorem sum_cubeChain_chern
    {γ : C(FlatTorus 4, Action.orbitSpace.obj CircleUniversalSphere.space.obj)}
    (hγ : letI : MulAction Circle circleLoop.bundle.E :=
        MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap Circle (orbitProj CircleUniversalSphere.space)
        circleLoop.bundle.proj γ)
    {β : singularCocyclesB ℤ (Action.orbitSpace.obj CircleUniversalSphere.space.obj) ℤ 4}
    (hβ : Submodule.Quotient.mk β = cupProductB (p := 2) (q := 2) (LinearMap.mul ℤ ℤ)
      CircleUniversalSphere.chern CircleUniversalSphere.chern) :
    (cubeChain.sum fun s m => m * singularCochainMap ℤ ℤ 4 γ β.1 s.toSingular) = 2 := by
  have hz : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 cubeChain) := by
    rw [toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  obtain ⟨f, hf⟩ := exists_equivariantMap_milnorJoin CircleUniversalSphere.isUniversalFree
  let g : C(Action.orbitSpace.obj CircleUniversalSphere.space.obj, MilnorJoin.Base Circle) :=
    ⟨Quot.lift (fun x => MilnorJoin.proj Circle (f x)) fun x y ⟨z, hz⟩ =>
        (MilnorJoin.proj_eq_proj_iff.2 ⟨z, (hf z x).symm.trans (congrArg f hz)⟩).symm,
      continuous_quot_lift _ (continuous_quotient_mk'.comp f.continuous)⟩
  have hc := isClassifyingMap_comp isUniversalPrincipalBundle_circle circleLoop
    (s := MonoidHom.id Circle) (fun _ => rfl) hγ f g hf fun _ => rfl
  have h₁ := isFormOfLevel_windingSquare.2 (FlatTorus 4) (FlatTorus.orientation 4) _
    circleLoop.bundle circleLoop.isSmooth circleLoop.connection circleLoop.isConnection
    squareForm pullback_squareForm _ hc _ hz _ rfl
  rw [chainIntegral_squareForm hz] at h₁
  obtain ⟨w, hw⟩ := exists_mk_windingSquare_eq_cup (MilnorJoin.isPrincipalBundle_proj (G := Circle))
  obtain ⟨i, hi⟩ := exists_eq_zsmul_chern (singularCohomologyB.map ℤ ℤ 2 g w)
  have h₂ : singularCohomologyB.map ℤ ℤ 4 g (Submodule.Quotient.mk
      (windingSquare (MilnorJoin.isPrincipalBundle_proj (G := Circle)))) =
        (i * i) • Submodule.Quotient.mk β := by
    rw [hw]
    refine (singularCohomologyB.map_cupProductB g w w).trans ?_
    rw [hi, hβ, CircleClassifying.zsmul_cup, map_zsmul, smul_smul]
    rfl
  rw [sum_cubeChain_comp g γ h₂] at h₁
  have h₃ : i * i *
      (cubeChain.sum fun s m => m * singularCochainMap ℤ ℤ 4 γ β.1 s.toSingular) = 2 := by
    exact_mod_cast h₁.symm
  have h₄ : i * i = 1 := by
    have h₅ := Int.le_of_dvd two_pos (Dvd.intro _ h₃)
    have h₆ : i * i ≠ 0 := fun h => by simp [h] at h₃
    have h₇ : i ≤ 1 := by nlinarith
    have h₈ : -1 ≤ i := by nlinarith
    interval_cases i <;> simp_all
  rwa [h₄, one_mul] at h₃

/-- Over a homomorphism of the circle to `G` there is a map of the universal spaces and one of the
classifying spaces. -/
theorem exists_classifyingMap_circle {G : Type} [Group G] [TopologicalSpace G] {EG : TopGSpace G}
    [ContractibleSpace EG.obj.V] {s : Circle →* G} (hs : Continuous s) :
    ∃ (f : C(CircleUniversalSphere.space.obj.V, EG.obj.V))
      (g : C(Action.orbitSpace.obj CircleUniversalSphere.space.obj, Action.orbitSpace.obj EG.obj)),
      (∀ z x, f ((CircleUniversalSphere.space.obj.ρ z).hom x) = (EG.obj.ρ (s z)).hom (f x)) ∧
      ∀ x, g (Action.orbitProjection CircleUniversalSphere.space.obj x) =
        Action.orbitProjection EG.obj (f x) := by
  have : ContractibleSpace (restrictAlong s hs EG).obj.V := ‹ContractibleSpace EG.obj.V›
  obtain ⟨F⟩ := CircleUniversalSphere.isUniversalFree.1.nonempty_hom (restrictAlong s hs EG)
  have hF : ∀ z x, F.hom.hom.hom ((CircleUniversalSphere.space.obj.ρ z).hom x) =
    (EG.obj.ρ (s z)).hom (F.hom.hom.hom x) := fun z x => Action.hom_apply_smul F z x
  exact ⟨F.hom.hom.hom, ⟨Quot.map F.hom.hom.hom fun x y ⟨z, hz⟩ => ⟨s z, by
      rw [← hz]
      exact (hF z x).symm⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp F.hom.hom.hom.continuous)⟩, hF, fun _ => rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G] {EG : TopGSpace G}
  {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
  {pol : LieGroup.InvariantQuadraticForm I G}

/-- **The form of a level on a circle**: on the velocity of a circle in `G` the invariant form of a
level has the value of the level on the circle. -/
theorem apply_velocity_eq (hEG : IsUniversalFree G EG)
    (h : IsFormOfLevel I G (orbitProj EG) lam pol) (σ : Loop I G) {s : Circle →* G}
    (hsc : Continuous s) (hs : ∀ t, s (circleLoop t) = σ t) {k : ℤ}
    (hk : IsCircleLevel s EG lam k) : pol.1 ![σ.velocity, σ.velocity] = k := by
  have := hEG.2
  let _ : MulAction Circle circleLoop.bundle.E :=
    MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
  obtain ⟨γ, hγ⟩ := CircleUniversalSphere.isUniversalFree.isUniversalPrincipalBundle
    |>.exists_isClassifyingMap circleLoop.bundle.isPrincipalBundle_inv
  obtain ⟨f, g, hf, hg⟩ := exists_classifyingMap_circle (EG := EG) hsc
  obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ lam
  obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective _ (cupProductB (p := 2) (q := 2)
    (LinearMap.mul ℤ ℤ) CircleUniversalSphere.chern CircleUniversalSphere.chern)
  have h₁ := two_mul_apply_velocity h σ (isClassifyingMap_comp h.1 σ hs hγ f g hf hg) hα
  have h₂ := hk _ CircleUniversalSphere.isUniversalFree f g hf hg _ exists_eq_zsmul_chern
  rw [← hα, ← hβ] at h₂
  rw [sum_cubeChain_comp g γ h₂, sum_cubeChain_chern hγ hβ] at h₁
  push_cast at h₁
  linarith

end Supplements
