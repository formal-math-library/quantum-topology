/-
The loop group space over the unit of the circle.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceModels
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceSum

/-!
# The loop group space over the unit of the circle

The connections with trivial holonomy on the circle are one orbit of the based loops. Their
holonomy manifold is a point, so the two-form of the orbit is minus the pullback of the form on the
connections, and it vanishes nowhere.

## Main results

* `FurtherNotions.exists_pointLoopSpace_form`: these properties of the orbit.
* `FurtherNotions.exists_pointLoopSpace_restrict`: the same for its invariant open subsets.
-/

open Function SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

open LieGroup

attribute [local instance 2000] chartedSpaceSelf

/-- The loop group space over the unit of the circle: one orbit of the based loops, on which the
two-form is minus the pullback of the form on the connections and vanishes at no point. -/
theorem exists_pointLoopSpace_form [Fact ((1 : ℝ) / 2 < 1)] :
    ∃ N : HamiltonianLoopSpace.{0} circleInner 1, IsProperMap N.momentMap ∧ Nonempty N.carrier ∧
      (∀ x y : N.carrier, ∃ γ ∈ SobolevLoop.basedSubgroup (EuclideanSpace ℝ (Fin 1)) Circle 1,
        γ • x = y) ∧
      N.form + Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) 1)
        N.momentMap (loopConnectionForm circleInner) = 0 ∧ ∀ x, N.form x ≠ 0 := by
  let := trivialAction Circle (EuclideanSpace ℝ (Fin 0))
  obtain ⟨F, i₁, i₂, i₃, K, t, t2, ch, mf, act, σ, Ψ, q₀, hN, hp, hne, hH, hi, hr, ht⟩ :=
    exists_pointLoopSpace (s := 1) (1 : Circle)
  let N : HamiltonianLoopSpace.{0} circleInner 1 := ⟨F, K, σ, Ψ, hN⟩
  let X : QuasiHamiltonianSpace.{0} circleInner 0 := ⟨EuclideanSpace ℝ (Fin 0), 0, fun _ => 1,
    isQuasiHamiltonian_of_central circleInner (𝓡 0)
      (fun g => by rw [mul_one, mul_inv_cancel]) fun _ _ => rfl⟩
  have hX : X.IsHolonomyManifoldOf N q₀ := hH
  refine ⟨N, hp, hne, fun x y =>
    (hX.1.eq_iff x y).1 (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _),
    hH.2.symm.trans (funext fun x => ?_), fun x h0 => ?_⟩
  · ext w
    exact (Manifold.pullback_apply q₀ _ x w).trans rfl
  obtain ⟨φ⟩ := HamiltonianLoopSpace.IsFibreProduct.nonempty_model_equiv (by simp)
    (N := N) (M := X) (q := q₀) ⟨hX.1.contMDiff, hi, hr, ht⟩ x
  obtain ⟨c, v, -, -, -, -, hv, -⟩ := exists_circle_winding
  have h1 : Vec.incl (sub_le_self (1 : ℝ) zero_le_one) (Vec.const (1 : ℝ) v) = 0 := by
    refine φ.symm.injective (Eq.trans ?_ (map_zero φ.symm).symm)
    exact N.isHamiltonian.eq_zero_of_forall x _ fun w => by rw [h0]; rfl
  have h2 := congrArg (fun y => loopPairing circleInner y (Vec.const (1 : ℝ) v)) h1
  simp only [loopPairing, map_zero,
    ← Vec.incl_bilin _ (Fact.out : (1 : ℝ) / 2 < 1) (LoopGauge.abs_sub_one_le Fact.out)
      (LoopGauge.abs_self_le Fact.out), Vec.mean_incl,
    Vec.mean_bilin_eq_integral (1 : ℝ) _ (Fact.out : (1 : ℝ) / 2 < 1) Fact.out,
    Vec.vals_const, intervalIntegral.integral_const, sub_zero, inv_one,
    one_smul] at h2
  exact hv (inner_self_eq_zero (𝕜 := ℝ).1 h2)

/-- On every invariant open subset of that space the same holds, and every two-form on a holonomy
manifold of the subset is pulled back to zero. -/
theorem exists_pointLoopSpace_restrict [Fact ((1 : ℝ) / 2 < 1)] :
    ∃ N : HamiltonianLoopSpace.{0} circleInner 1, IsProperMap N.momentMap ∧ Nonempty N.carrier ∧
      ∀ (V : TopologicalSpace.Opens N.carrier)
        (hV : ∀ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 1)) Circle 1), ∀ x ∈ V, γ • x ∈ V),
        (N.restrict V hV).form + Manifold.pullback 𝓘(ℝ, (N.restrict V hV).Model)
            𝓘(ℝ, LoopConnection (EuclideanSpace ℝ (Fin 1)) 1) (N.restrict V hV).momentMap
            (loopConnectionForm circleInner) = 0 ∧
          (∀ x, (N.restrict V hV).form x ≠ 0) ∧
          ∀ (d : ℕ) (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin d)) P]
            [IsManifold (𝓡 d) ∞ P] [MulAction Circle P] (Φ : P → Circle)
            (q : (N.restrict V hV).carrier → P),
            IsHolonomyManifold 𝓘(ℝ, (N.restrict V hV).Model) (𝓡 d) circleInner
              (N.restrict V hV).form (N.restrict V hV).momentMap Φ q →
            ∀ τ : (p : P) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ,
              Manifold.pullback 𝓘(ℝ, (N.restrict V hV).Model) (𝓡 d) q τ = 0 := by
  obtain ⟨N, hp, hne, htr, h0, h1⟩ := exists_pointLoopSpace_form
  have hv : ∀ V : TopologicalSpace.Opens N.carrier,
      MDifferentiable 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model) (Subtype.val : V → N.carrier) := fun V =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  refine ⟨N, hp, hne, fun V hV => ⟨?_, fun x hx => h1 x.1 ?_, fun d P _ _ _ _ Φ q hq τ => ?_⟩⟩
  · have h2 := congrArg (Manifold.pullback 𝓘(ℝ, N.Model) 𝓘(ℝ, N.Model)
      (Subtype.val : V → N.carrier)) h0
    rw [Manifold.pullback_add, Manifold.pullback_zero, ← Manifold.pullback_comp_form
      (N.isHamiltonian.contMDiff_momentMap.mdifferentiable (by simp)) (hv V)] at h2
    exact h2
  · ext w
    have h2 := congrArg (fun f => f w) hx
    refine Eq.trans (congrArg (N.form x.1) (funext fun i => ?_)) h2
    exact (DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val V x) (w i)).symm
  · funext x
    ext w
    have hc : q = fun _ => q x := funext fun y => (hq.eq_iff y x).2 <| by
      obtain ⟨γ, hγ, h⟩ := htr y.1 x.1
      exact ⟨γ, hγ, Subtype.ext h⟩
    rw [Manifold.pullback_apply, hc]
    simp only [mfderiv_const]
    exact (τ (q x)).map_coord_zero 0 rfl

end FurtherNotions

end
