/-
The universal differential cocycle of the first Chern class of the circle.
-/
import Canon.FurtherTheory.CharacteristicCocycle
import Canon.Lemmas.ChernSimons.CircleLevel.Periods
import Canon.Lemmas.Gauge.FormAlongMap
import Canon.Lemmas.MilnorJoin.Principal

/-!
# The first Chern class of the circle

On Milnor's classifying space of the circle the winding numbers of triangles are a cocycle, whose
class is the first Chern class. With the invariant form that is `1 / 2π` on the derivative of the
exponential it has a universal differential cocycle, in degree two.

## Main definitions

* `FurtherTheory.FirstChernClass.windingCocycle`, `FurtherTheory.FirstChernClass.chernClass`: the
  cocycle and its class.
* `FurtherTheory.FirstChernClass.chernForm`: the invariant form of degree one.

## Main results

* `FurtherTheory.FirstChernClass.exists_universalCocycle`: the universal differential cocycle.
-/

open Bundle Manifold CircleLevel AlgebraicTopology MeasureTheory Set
open scoped ContDiff Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.FirstChernClass

/-- The winding numbers of triangles, a two-cocycle. -/
def windingCocycle : singularCocyclesB ℤ (MilnorJoin.Base Circle) ℤ 2 :=
  ⟨windingNumber MilnorJoin.isPrincipalBundle_proj, LinearMap.mem_ker.2 (funext fun σ => by
    show ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) • windingNumber MilnorJoin.isPrincipalBundle_proj
      ((TopCat.toSSet.obj (TopCat.of (MilnorJoin.Base Circle))).δ i σ) = 0
    simpa only [δ_eq_restrictSimplex, smul_eq_mul] using
      sum_windingNumber_eq_zero MilnorJoin.isPrincipalBundle_proj σ)⟩

/-- The first Chern class, the class of the winding numbers. -/
def chernClass : singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 2 :=
  Submodule.Quotient.mk windingCocycle

/-- The invariant form that is `1 / 2π` on the derivative of the exponential. -/
def chernForm : LieGroup.invariantForms (𝓡 1) Circle 1 :=
  ⟨MultilinearMap.ofSubsingleton ℝ (GroupLieAlgebra (𝓡 1) Circle) ℝ (0 : Fin 1)
      ((1 / (2 * π)) • levelCoord).toLinearMap,
    fun σ x => by rw [Subsingleton.elim σ 1]; rfl,
    fun g x => congrArg (fun L : GroupLieAlgebra (𝓡 1) Circle →L[ℝ] GroupLieAlgebra (𝓡 1) Circle =>
      ((1 / (2 * π)) • levelCoord) (L (x 0))) (ChernSimons.CircleTorus.adjoint_circle g)⟩

/-- The values of the invariant form. -/
theorem chernForm_apply (x : Fin 1 → GroupLieAlgebra (𝓡 1) Circle) :
    chernForm.1 x = 1 / (2 * π) * levelCoord (x 0) :=
  rfl

variable {X : Type} [TopologicalSpace X] {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X] [IsManifold IX ∞ X]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} Circle X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX (𝓡 1) IP}
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle}

/-- The curvature of a connection along a map to the total space. -/
theorem levelCoord_curvatureForm (hΘ : P.IsConnection (𝓡 1) IP hP Θ) {k : ℕ}
    {s : (Fin k → ℝ) → P.E} (hs : ContMDiff 𝓘(ℝ, Fin k → ℝ) IP ∞ s) (x v w : Fin k → ℝ) :
    levelCoord (LieGroup.curvatureForm (𝓡 1) IP Θ (s x) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x v)
      (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s x w)) = curl (connForm Θ s) x v w := by
  have ha : DifferentiableAt ℝ (connForm Θ s) x :=
    (contDiff_connForm hΘ hs).differentiable (by simp) x
  have h (v w : Fin k → ℝ) : levelCoord (fderiv ℝ (fun y => @id (EuclideanSpace ℝ (Fin 1))
      (Θ (s y) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s y w))) x v) = fderiv ℝ (connForm Θ s) x v w := by
    rw [show (fun y => @id (EuclideanSpace ℝ (Fin 1))
        (Θ (s y) (mfderiv 𝓘(ℝ, Fin k → ℝ) IP s y w))) = fun y =>
        connForm Θ s y w • @id (EuclideanSpace ℝ (Fin 1)) expVector from
      funext fun y => eq_levelCoord_smul _,
      fderiv_smul_const (ha.clm_apply (differentiableAt_const w)),
      fderiv_clm_apply ha (differentiableAt_const w)]
    refine (map_smul levelCoord _ _).trans ?_
    erw [levelCoord_expVector]
    simp
  rw [LieGroup.curvatureForm_mfderiv hΘ.contMDiff (hs x) v w, lie_eq_zero, add_zero]
  exact (map_sub levelCoord _ _).trans (congrArg₂ (· - ·) (h v w) (h w v))

/-- The Chern–Weil form of degree two is the invariant form of the curvature. -/
theorem chernWeilForm_chernForm (p : P.E) (v : Fin 2 → TangentSpace IP p) :
    LieGroup.invariantForms.chernWeilForm (𝓡 1) IP chernForm Θ p v =
      1 / (2 * π) * levelCoord (LieGroup.curvatureForm (𝓡 1) IP Θ p (v 0) (v 1)) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  refine (ChernWeil.chernWeilForm_apply chernForm Θ p v).trans ?_
  rw [hu, Finset.sum_pair (by decide), Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp only [chernForm_apply]
  have h : levelCoord (LieGroup.curvatureForm (𝓡 1) IP Θ p (v 1) (v 0)) =
      -levelCoord (LieGroup.curvatureForm (𝓡 1) IP Θ p (v 0) (v 1)) :=
    (congrArg levelCoord (PrincipalBundle.curvatureForm_swap p _ _)).trans (map_neg _ _)
  show (2 ^ 1 : ℝ)⁻¹ * (((1 : ℤˣ) : ℤ) * (1 / (2 * π) *
      levelCoord (LieGroup.curvatureForm (𝓡 1) IP Θ p (v 0) (v 1))) + ((-1 : ℤˣ) : ℤ) *
        (1 / (2 * π) * levelCoord (LieGroup.curvatureForm (𝓡 1) IP Θ p (v 1) (v 0)))) = _
  rw [h]
  push_cast
  ring

/-- The integral over a triangle of a form that pulls back to the Chern–Weil form of degree two,
along a smooth lift. -/
theorem integral_eq_triangleFlux (hΘ : P.IsConnection (𝓡 1) IP hP Θ)
    {Ω : (x : X) → TangentSpace IX x [⋀^Fin 2]→L[ℝ] ℝ}
    (hΩ : Manifold.pullback IP IX P.proj Ω =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) IP chernForm Θ)
    {σ : SmoothSimplex IX X 2} {s : (Fin 2 → ℝ) → P.E} (hs : IsSmoothLift (IP := IP) σ s) :
    σ.integral IX Ω = 1 / (2 * π) * triangleFlux (connForm Θ s) := by
  rw [triangleFlux, ← integral_const_mul]
  refine setIntegral_congr_fun (AffineSimplex.isClosed 2).measurableSet fun x hx => ?_
  refine (σ.integrand_eq Ω isOpen_univ (subset_univ _)
    (hP.contMDiff_proj.comp hs.1).contMDiffOn (fun y hy => (hs.2 y hy).symm) hx).trans ?_
  refine Eq.trans ?_ (congrArg (1 / (2 * π) * ·) (levelCoord_curvatureForm hΘ hs.1 x _ _))
  refine Eq.trans ?_ (chernWeilForm_chernForm (Θ := Θ) (s x) fun i =>
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) IP s x (Pi.single i 1))
  refine Eq.trans ?_ (DFunLike.congr_fun (congrFun hΩ (s x)) _)
  refine (pullback_apply _ Ω x _).trans (congrArg (Ω (P.proj (s x))) (funext fun j => ?_))
  exact mfderiv_comp_apply x (hP.contMDiff_proj.mdifferentiableAt (by simp))
    (hs.1.mdifferentiableAt (by simp)) _

variable {lam : singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : ChernSimons.UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)

/-- **The universal differential cocycle of the first Chern class.** -/
theorem exists_universalCocycle :
    ∃ u : UniversalCocycle D chernClass, u.polynomial = .even chernForm := by
  obtain ⟨g, hg, -⟩ := D.cocycle_class
  obtain ⟨-, hb, f, hfe, hf⟩ := id hg
  have hq : IsPrincipalBundle Circle (MilnorJoin.proj Circle) := MilnorJoin.isPrincipalBundle_proj
  have hfe' (c : Circle) (p : D.bundle.E) : f (MulOpposite.op c • p) = c⁻¹ • f p := by
    have h := hfe c⁻¹ p
    change f (MulOpposite.op (c⁻¹)⁻¹ • p) = _ at h
    rwa [inv_inv] at h
  obtain ⟨t, ht⟩ := exists_fluxPotential (γ := g) (f := f) D.isConnection hb hq hf hfe'
  obtain ⟨Ω, -, hΩ⟩ := ChernWeil.exists_baseForm D.isConnection chernForm
  refine ⟨{
    classifies := fun IX _ _ _ _ _ _ _ _ _ _ _ IQ Q _ _ hQ A hA =>
      ⟨fun h => D.exists_connectionMap IX (Nat.le_trans h (by norm_num)) IQ Q hQ A hA,
        fun h => D.exists_homotopy IX (Nat.le_trans h (by norm_num)) IQ Q hQ A hA⟩
    polynomial := .even chernForm
    curvature := Ω
    pullback_curvature := hΩ
    cocycle := ⟨Finsupp.linearCombination ℤ fun σ => windingNumber hq (mapSimplex g σ), ?_⟩
    cocycle_class := ⟨g, hg, windingCocycle, rfl, ?_⟩
    cochain := (Finsupp.linearCombination ℤ fun e => 1 / (2 * π) * t e).toAddMonoidHom
    cochain_boundary := fun C => ?_ }, rfl⟩
  · refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    have h := sum_windingNumber_eq_zero hq (mapSimplex g σ)
    simp only [restrictSimplex_mapSimplex] at h
    show Finsupp.linearCombination ℤ _ (chainBoundary 2 (Finsupp.single σ 1)) = 0
    simpa [chainBoundary_single] using h
  · convert Submodule.zero_mem _ using 1
    exact sub_self _
  · show Finsupp.linearCombination ℤ (fun e => 1 / (2 * π) * t e) (chainBoundary 1 C) =
      chainIntegral D.IB Ω C -
        (Finsupp.linearCombination ℤ (fun σ => windingNumber hq (mapSimplex g σ)) C : ℝ)
    induction C using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [map_add, map_add, hc, hd, map_add, map_add]
      push_cast
      ring
    | single σ n =>
      obtain ⟨s, hs⟩ := exists_isSmoothLift (hP := D.isSmooth) hb σ
      have hσ : σ.integral D.IB Ω = windingNumber hq (mapSimplex g σ) +
          1 / (2 * π) * ∑ i : Fin 3, (-1 : ℝ) ^ (i : ℕ) * t (σ.comap i.succAbove) := by
        rw [integral_eq_triangleFlux D.isConnection hΩ hs, ht σ s hs]
        field_simp
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, chainIntegral_single,
        Int.cast_one, one_mul, hσ, chainBoundary_single]
      simp [Finset.mul_sum, mul_left_comm]

end FurtherTheory.FirstChernClass

end
