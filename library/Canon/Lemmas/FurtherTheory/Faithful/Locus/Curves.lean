/-
Smooth curves of irreducible representations with a given velocity.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TangentMap
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology

/-!
# Curves of representations

Every tangent cocycle at an irreducible representation is the velocity of a smooth curve of
irreducible representations through it.

## Main result

* `FurtherTheory.Faithful.exists_curve`
-/

open Filter Topology Matrix FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- **Every cocycle is the velocity of a smooth curve of representations.** -/
theorem exists_curve (ρ : IrreducibleRep g n d) (c : ρ.tangentCocycles) :
    ∃ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ ∧ γ 0 = ρ ∧ velocity γ = c.1 := by
  have hirr := isIrreducible_tuple ρ
  have ha := (isIrreducible_iff hirr.1 _).1 hirr
  obtain ⟨χ, φ, -, hφ0, -, hφs, hχφ, -, hφd, -⟩ := exists_levelCoord
    (Q := fun X => FreeGroup.lift (moved (tuple ρ) X) (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift (tuple ρ) (FreeGroup.mk (surfaceWord g))) (exists_relatorChart ha)
  -- the representations over the kernel of the differential of the relator
  have hF : ∀ w, ∃ ρ' : IrreducibleRep g n d, IsIrreducible (moved (tuple ρ) (φ w)) →
      FreeGroup.lift (moved (tuple ρ) (φ w)) (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift (tuple ρ) (FreeGroup.mk (surfaceWord g)) →
      tuple ρ' = moved (tuple ρ) (φ w) := fun w => by
    by_cases h : IsIrreducible (moved (tuple ρ) (φ w)) ∧
      FreeGroup.lift (moved (tuple ρ) (φ w)) (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift (tuple ρ) (FreeGroup.mk (surfaceWord g))
    · obtain ⟨ρ', hρ'⟩ := exists_tuple_eq (d := d) h.1 (h.2.trans (lift_tuple ρ))
      exact ⟨ρ', fun _ _ => hρ'⟩
    · exact ⟨ρ, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose F hF using hF
  have hm : ∀ᶠ w in 𝓝 0, ∀ x, ContDiffAt ℝ ∞ (fun w => (moved (tuple ρ) (φ w) x).1) w :=
    hφs.mono fun w hw x => (contDiff_moved (tuple ρ) x).contDiffAt.comp w hw
  have ht : Tendsto (fun w => moved (tuple ρ) (φ w)) (𝓝 0) (𝓝 (tuple ρ)) := by
    refine isInducing_values.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun x => ?_)
    have h := (hm.self_of_nhds x).continuousAt.tendsto
    rwa [hφ0, moved_zero] at h
  have hFe : ∀ᶠ w in 𝓝 0, tuple (F w) = moved (tuple ρ) (φ w) := by
    filter_upwards [ht.eventually (eventually_isIrreducible hirr), hχφ] with w h1 h2
    exact hF w h1 h2.2
  have hval : ∀ (w) (x), (F w).holonomy (FreeGroup.of x) = (tuple (F w) x).1 := fun w x =>
    (values_tuple (F w) x).symm
  have hFs : ∀ᶠ w in 𝓝 0, IsSmoothFamilyAt 𝓘(ℝ, LinearMap.ker (relatorMap (tuple ρ))) F w := by
    filter_upwards [hm, hFe.eventually_nhds] with w h1 h2 x i j
    refine ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp w
      (h1 x)).contMDiffAt.congr_of_eventuallyEq (h2.mono fun w' hw' => ?_)
    simp only [hval, hw']
    rfl
  have hF0 : F 0 = ρ := injective_tuple (by rw [hFe.self_of_nhds, hφ0, moved_zero])
  -- the tangent vector of the cocycle
  let u : FreeGroup (Fin g × Fin 2) → suAlgebra n := fun w => ⟨c.1 w, c.2.1 w⟩
  let v : LinearMap.ker (relatorMap (tuple ρ)) := ⟨fun x => u (FreeGroup.of x), by
    exact (relatorMap_apply (a := tuple ρ) (u := u) fun w w' =>
      Subtype.ext (c.2.2.1 w w')).trans (Subtype.ext c.2.2.2)⟩
  obtain ⟨c₁, hc0, hcv, hc⟩ := exists_curve_of_isSmoothFamilyAt hFs v
  refine ⟨fun t => F (c₁ t), hc, (congrArg F hc0).trans hF0, ?_⟩
  have h : hc.velocityCocycle ((congrArg F hc0).trans hF0) = c := tangentCocycles_ext fun x => by
    have hct : Tendsto c₁ (𝓝 0) (𝓝 0) := by
      have h := hcv.continuousAt.tendsto
      rwa [hc0] at h
    have h1 : HasFDerivAt (fun w => (moved (tuple ρ) (φ w) x).1) _ 0 :=
      HasFDerivAt.comp (g := fun X => (moved (tuple ρ) X x).1) (f := φ) 0
        ((contDiff_moved (tuple ρ) x).differentiable (by simp) _).hasFDerivAt hφd
    have h2 := h1.comp_hasDerivAt_of_eq 0 hcv hc0.symm
    have h3 : ∀ i j, deriv (fun t => (F (c₁ t)).holonomy (FreeGroup.of x) i j) 0 =
        (c.1 (FreeGroup.of x) * (tuple ρ x).1) i j := fun i j => by
      have h4 : (fun t => (F (c₁ t)).holonomy (FreeGroup.of x) i j) =ᶠ[𝓝 0]
          fun t => (moved (tuple ρ) (φ (c₁ t)) x).1 i j := (hct.eventually hFe).mono fun t ht => by
        simp only [hval, ht]
      rw [h4.deriv_eq]
      refine ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        h2).deriv.trans ?_
      rw [hφ0]
      exact congrFun (congrFun (hasFDerivAt_moved (tuple ρ) x v.1) i) j
    show (Matrix.of fun i j => deriv (fun t => (F (c₁ t)).holonomy (FreeGroup.of x) i j) 0) *
      star ((F (c₁ 0)).holonomy (FreeGroup.of x)) = _
    rw [hc0, hF0, ← values_tuple]
    simp only [h3]
    exact (mul_assoc _ _ _).trans ((congrArg _ (su_mul_star (tuple ρ x))).trans (mul_one _))
  exact congrArg Subtype.val h

end FurtherTheory.Faithful
