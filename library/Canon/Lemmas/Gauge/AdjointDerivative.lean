/-
The covariant exterior derivative of a one-form with values in the adjoint bundle.
-/
import Canon.Lemmas.Gauge.AdjointForms

/-!
# The covariant exterior derivative on the adjoint bundle

Let `Θ` be a connection on a smooth principal bundle `P → M` and `η` a translation of the space of
connections, the pullback of a one-form on `M` with values in `ad P`.  Then `dη + [Θ ∧ η]` is the
pullback of exactly one two-form on `M` with values in `ad P`, the covariant exterior derivative
`d_Θ η`; it is the exterior derivative of `η` on the horizontal parts of the vectors.

## Main results

* `PrincipalBundle.two_smul_covariantExtDerivOneForm`: twice the covariant exterior derivative is a
  difference of two curvatures.
* `PrincipalBundle.existsUnique_baseDerivative`: the derivative as a form on the base; the formal
  tangent space of the flat connections is its kernel.
* `PrincipalBundle.covariantExtDeriv_apply`: the derivative on horizontal parts.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace PrincipalBundle

open LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth IM I IP}
  {Θ η : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}

/-- Twice the covariant exterior derivative of `η` is the difference of the curvatures of `Θ + η`
and `Θ - η`. -/
theorem two_smul_covariantExtDerivOneForm (hΘ : Θ ∈ P.connections I IP hP)
    (hη : η ∈ (P.connections I IP hP).direction) (p : P.E) (v w : TangentSpace IP p) :
    (2 : ℝ) • covariantExtDerivOneForm I IP Θ η p v w =
      curvatureForm I IP (Θ + η) p v w - curvatureForm I IP (Θ - η) p v w := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : UniqueDiffWithinAt ℝ (range IP) (extChartAt IP p p) :=
    IP.uniqueDiffOn _ (mem_range_self _)
  have hd := differentiableWithinAt_formInChart_of_mem_connections hΘ p
  have hd' := differentiableWithinAt_formInChart_of_mem_direction hη p
  have h1 : extDerivWithin (formInChart I IP (Θ + η) p) (range IP) (extChartAt IP p p) =
      extDerivWithin (formInChart I IP Θ p) (range IP) (extChartAt IP p p) +
        extDerivWithin (formInChart I IP η p) (range IP) (extChartAt IP p p) := by
    rw [formInChart_add, extDerivWithin_add hu hd hd']
  have h2 : extDerivWithin (formInChart I IP (Θ - η) p) (range IP) (extChartAt IP p p) =
      extDerivWithin (formInChart I IP Θ p) (range IP) (extChartAt IP p p) +
        (-1 : ℝ) • extDerivWithin (formInChart I IP η p) (range IP) (extChartAt IP p p) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ η, formInChart_add, formInChart_smul,
      extDerivWithin_add hu hd (hd'.const_smul _), extDerivWithin_smul _ _ hu]
  have key (a b x y z t : GroupLieAlgebra I G) :
      (2 : ℝ) • (b + (⁅x, t⁆ - ⁅y, z⁆)) =
        (a + b + ⁅x + z, y + t⁆) - (a + (-1 : ℝ) • b + ⁅x - z, y - t⁆) := by
    rw [add_lie, lie_add, lie_add, sub_lie, lie_sub, lie_sub, ← lie_skew y z, two_smul,
      neg_one_smul]
    abel
  unfold covariantExtDerivOneForm curvatureForm
  rw [h1, h2]
  exact key _ _ _ _ _ _

/-- **The covariant exterior derivative on the base.**  Let `η` be a translation of the space of
connections, the pullback of a one-form on the base with values in `ad P`, and `Θ` a connection.
There is exactly one two-form on the base with values in `ad P` whose pullback to the total space
is `dη + [Θ ∧ η]`.  The formal tangent space of the flat connections at `Θ` consists of the `η`
for which it vanishes. -/
theorem existsUnique_baseDerivative (hΘ : Θ ∈ P.connections I IP hP)
    (hη : η ∈ (P.connections I IP hP).direction) :
    ∃ D : ∀ b : M, TangentSpace IM b [⋀^Fin 2]→ₗ[ℝ] P.adjointFiber I b,
      (∀ D' : ∀ b : M, TangentSpace IM b [⋀^Fin 2]→ₗ[ℝ] P.adjointFiber I b,
        (∀ (p : P.E) (v w : TangentSpace IP p),
          (D' (P.proj p) ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w]).1 ⟨p, rfl⟩ =
            covariantExtDerivOneForm I IP Θ η p v w) ↔ D' = D) ∧
      (η ∈ P.flatTangentSpace I IP hP Θ ↔ D = 0) := by
  obtain ⟨F₁, h₁, -⟩ := existsUnique_baseCurvature
    (show Θ + η ∈ P.connections I IP hP from by
      rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction hη hΘ)
  obtain ⟨F₂, h₂, -⟩ := existsUnique_baseCurvature
    (show Θ - η ∈ P.connections I IP hP from by
      rw [sub_eq_add_neg, add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.neg_mem _ hη) hΘ)
  have e₁ := (h₁ F₁).2 rfl
  have e₂ := (h₂ F₂).2 rfl
  have hD (p : P.E) (v w : TangentSpace IP p) :
      (((1 / 2 : ℝ) • (F₁ - F₂)) (P.proj p)
        ![mfderiv IP IM P.proj p v, mfderiv IP IM P.proj p w]).1 ⟨p, rfl⟩ =
          covariantExtDerivOneForm I IP Θ η p v w := by
    refine (congrArg ((1 / 2 : ℝ) • ·) ((congrArg₂ (· - ·) (e₁ p v w) (e₂ p v w)).trans
      (two_smul_covariantExtDerivOneForm hΘ hη p v w).symm)).trans ?_
    rw [smul_smul]
    norm_num
  refine ⟨(1 / 2 : ℝ) • (F₁ - F₂), fun D' ↦ ⟨fun h ↦ hP.adjointTwoForm_ext fun p v w ↦
    (h p v w).trans (hD p v w).symm, ?_⟩, fun h ↦ hP.adjointTwoForm_ext fun p v w ↦
      (hD p v w).trans (h.2 p v w), fun h ↦ ⟨hη, fun p v w ↦ ?_⟩⟩
  · rintro rfl
    exact hD
  · rw [← hD, h]
    rfl

/-- The covariant exterior derivative of a translation `η` of the space of connections is the
exterior derivative of `η` on the horizontal parts of the vectors. -/
theorem covariantExtDeriv_apply [FiniteDimensional ℝ EP] [CompleteSpace E]
    (hΘ : Θ ∈ P.connections I IP hP) (hη : η ∈ (P.connections I IP hP).direction) (p : P.E)
    (v w : TangentSpace IP p) :
    P.covariantExtDeriv I IP Θ (fun q ↦ .ofSubsingleton ℝ EP E 0 (η q)) p ![v, w] =
      @id E (covariantExtDerivOneForm I IP Θ η p v w) := by
  obtain ⟨D, hD, -⟩ := existsUnique_baseDerivative hΘ hη
  have e := (hD D).2 rfl
  let ι : E →L[ℝ] EP := mfderiv I IP (fun a : G ↦ op a • p) 1
  let h : EP → EP := fun u ↦ u - ι (Θ p u)
  have hΘh (u : EP) : Θ p (h u) = 0 := by
    refine (map_sub (Θ p) u (ι (Θ p u))).trans (sub_eq_zero.2 ?_)
    exact (hΘ.vertical p (Θ p u)).symm
  have hπh (u : EP) : mfderiv IP IM P.proj p (h u) = @id EM (mfderiv IP IM P.proj p u) := by
    refine (map_sub (mfderiv IP IM P.proj p) u (ι (Θ p u))).trans ?_
    exact (congrArg (mfderiv IP IM P.proj p u - ·) (hP.mfderiv_proj_orbit p (Θ p u))).trans
      (sub_zero _)
  have e1 : covariantExtDerivOneForm I IP Θ η p v w =
      covariantExtDerivOneForm I IP Θ η p (h v) (h w) :=
    (e p v w).symm.trans ((congrArg (fun u : Fin 2 → EM ↦ (D (P.proj p) u).1 ⟨p, rfl⟩)
      (congrArg₂ (fun a b : EM ↦ ![a, b]) (hπh v) (hπh w)).symm).trans (e p (h v) (h w)))
  have e2 : covariantExtDerivOneForm I IP Θ η p (h v) (h w) =
      @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I IP η p) (range IP)
        (extChartAt IP p p) ![h v, h w]) := by
    refine (congrArg₂ (fun a b : GroupLieAlgebra I G ↦ @id (GroupLieAlgebra I G)
      (extDerivWithin (formInChart I IP η p) (range IP) (extChartAt IP p p) ![h v, h w]) +
        (⁅a, η p (h w)⁆ - ⁅b, η p (h v)⁆)) (hΘh v) (hΘh w)).trans ?_
    rw [zero_lie, zero_lie, sub_zero, add_zero]
  refine Eq.trans ?_ (e1.trans e2).symm
  refine congrArg (extDerivWithin (formInChart I IP η p) (range IP) (extChartAt IP p p))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

end PrincipalBundle
