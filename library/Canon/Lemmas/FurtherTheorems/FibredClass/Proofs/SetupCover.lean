/-
The flow and the map to the circle of an integral class that is positive along a field.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.FurtherTheorems.FibredClass.LiftedFlow
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.HeightGrowth

/-!
# The flow at unit speed of an integral class

An integral class that is positive along a field tangent to the boundary is the class of a smooth
map to the circle that turns forward along the field, and at unit speed along a smooth flow.

## Main results

* `FurtherTheorems.FibredClass.IsPositiveAlong.exists_unitSpeed`: the map and the flow.
* `FurtherTheorems.FibredClass.exists_universalCovering`: the universal covering and its group.
* `FurtherTheorems.FibredClass.exists_isHeight`: every class has a height on the universal covering.
-/

open Set Manifold3
open scoped Manifold ContDiff Real

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **The flow at unit speed.**  An integral class that is positive along a smooth field tangent to
the boundary is the class of a smooth map to the circle that turns forward along the field, and at
unit speed along a smooth flow. -/
theorem IsPositiveAlong.exists_unitSpeed {X : (x : N) → TangentSpace (𝓡∂ 3) x}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : IsPositiveAlong X (realClass φ))
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0) :
    ∃ (f : C(N, Circle)) (Θ : ℝ → N → N),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (f y : ℂ)) ∧
      (∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) ∧
      (∀ x, 0 < Circle.angularSpeed (𝓡∂ 3) f x (X x)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun p : ℝ × N => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t) := by
  obtain ⟨f, hf, hpos, hfφ⟩ := hφ.exists_forward
  let a : N → ℝ := fun x => 2 * π * (Circle.angularSpeed (𝓡∂ 3) f x (X x))⁻¹
  have ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ) ∞ a := contMDiff_const.mul
    ((Circle.contMDiff_angularSpeed hf hX).inv₀ fun x => (hpos x).ne')
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘadd⟩ := exists_contMDiff_flow_of_tangent (ha.smul_section hX)
    fun x hx => (congrArg (a x * ·) (htan x hx)).trans (mul_zero _)
  refine ⟨f, Θ, hf, hfφ, hpos, hΘ, hΘ0, hΘadd, fun t x => ?_⟩
  have h1 := Circle.apply_eq_exp_mul_of_angularSpeed_eq_one (hf.of_le (by simp)) (fun y => ?_)
    ((hΘi x).comp_mul (2 * π)⁻¹) (2 * π * t)
  · have h2 : 2 * π * t * (2 * π)⁻¹ = t := by field_simp
    simpa only [Function.comp_apply, h2, zero_mul, hΘ0, mul_comm (f x)] using h1
  · refine (Circle.angularSpeed_smul f y _ _).trans ((congrArg _
      (Circle.angularSpeed_smul f y _ _)).trans ?_)
    have h2 := (hpos y).ne'
    simp only [a]
    field_simp

/-- A compact connected 3-manifold has a metrisable universal covering, with a group of deck
transformations. -/
theorem exists_universalCovering (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (Γ : Type) (_ : Group Γ) (_ : MulAction Γ Y)
      (p : C(Y, N)), SimplyConnectedSpace Y ∧ LocallyPathConnectedSpace Y ∧
      SecondCountableTopology Y ∧ TopologicalSpace.MetrizableSpace Y ∧
      IsQuotientCoveringMap p Γ := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hN := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨E, _, q, hq, hqs, _, _, _, _⟩ := exists_universalCover (N := N)
  obtain ⟨x₀⟩ : Nonempty N := inferInstance
  obtain ⟨e₀, he₀⟩ := hqs x₀
  obtain ⟨φ, -⟩ := UniversalCover.exists_homeomorph_of_simplyConnectedSpace hN hq he₀
  let _ := UniversalCover.mulAction x₀
  have hp := UniversalCover.isQuotientCoveringMap_proj (x₀ := x₀) hN
  exact ⟨UniversalCover N x₀, _, FundamentalGroup.Concat N x₀, _, _, ⟨_, hp.continuous⟩,
    UniversalCover.simplyConnectedSpace hN,
    hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace,
    φ.isEmbedding.secondCountableTopology, φ.isEmbedding.metrizableSpace, hp⟩

/-- Every class has a height on a simply connected space over the manifold. -/
theorem exists_isHeight {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (p : C(Y, N)) (v : RealFirstCohomology N x₀) :
    ∃ h, IsHeight p v h := by
  obtain ⟨-, h, -, hh, -⟩ := exists_represents_isHeight p (X := 0)
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 3) : N → Type)) v
  exact ⟨h, hh⟩

end FurtherTheorems.FibredClass
