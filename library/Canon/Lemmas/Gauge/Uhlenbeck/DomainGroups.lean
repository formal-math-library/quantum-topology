/-
Gauge fixing on the four-ball for the groups `SU(2)` and `SO(3)`, from gauge fixing in coordinates.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.DomainBridge
import Canon.Lemmas.Gauge.Uhlenbeck.Groups

/-!
# `SU(2)` and `SO(3)` on the closed four-ball

`SU(2)` is a group of complex matrices and `SO(3)` maps into the complex matrices entrywise, so
gauge fixing in coordinates for the two groups of complex matrices gives gauge fixing for the
connections on the closed ball with these structure groups, in the norms of the entries.

## Main results

* `Gauge.Uhlenbeck.exists_coulomb_specialUnitary`.
* `Gauge.Uhlenbeck.exists_coulomb_specialOrthogonal`.
-/

open Metric Matrix
open scoped ContDiff ENNReal NNReal Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Uhlenbeck

/-- Gauge fixing in coordinates for `SU(2)` gives gauge fixing for its connections on the closed
ball. -/
theorem exists_coulomb_specialUnitary
    (h : HasCoulombGauge (specialUnitaryGroup (Fin 2) ℂ)
      (Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)))) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ 0 < C ∧
      ∀ A : DomainConnection (specialUnitaryGroup (Fin 2) ℂ)
          (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        A.curvatureL2Norm < (ε : ℝ≥0∞) →
          ∃ a : DomainConnection (specialUnitaryGroup (Fin 2) ℂ)
              (ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
            A.GaugeEquivalentOn a ∧ a.IsCoulombGauge ∧
              a.sobolevNorm ≤ (C : ℝ≥0∞) * A.curvatureL2Norm := by
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_sq_norm_le_sum 2
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_sum_sq_le 2
  have hmap : (specialUnitaryGroup (Fin 2) ℂ).map (AlgHom.id ℝ (Matrix (Fin 2) (Fin 2) ℂ)) =
      specialUnitaryGroup (Fin 2) ℂ :=
    Submonoid.ext fun X => ⟨fun ⟨Y, hY, e⟩ => e ▸ hY, fun hX => ⟨X, hX, rfl⟩⟩
  obtain ⟨ε, C, hε, hC, hmain⟩ := exists_coulomb_of_hasCoulombGauge
    (G := specialUnitaryGroup (Fin 2) ℂ) (AlgHom.id ℝ (Matrix (Fin 2) (Fin 2) ℂ))
    Function.injective_id (by rw [hmap]; exact gaugeGroup_specialUnitaryGroup (Fin 2))
    (by rw [hmap]; exact coe_span_lieAlgebra_specialUnitaryGroup (Fin 2)) (by rw [hmap]; exact h)
    (q := fun X => ∑ p, ∑ q, ‖X p q‖ ^ 2) hc₁ (fun X => hc₁' X) hc₂ (fun X => hc₂' X)
  refine ⟨ε, C, hε, hC, fun A hA => ?_⟩
  have hL := curvatureL2Norm_eq A
  rw [hL] at hA
  obtain ⟨a, ha, hco, hnorm⟩ := hmain A hA
  exact ⟨a, ha, hco, by rw [sobolevNorm_eq, hL]; exact hnorm⟩

/-- Gauge fixing in coordinates for the rotation group inside the complex matrices gives gauge
fixing for `SO(3)` connections on the closed ball. -/
theorem exists_coulomb_specialOrthogonal
    (h : HasCoulombGauge
      ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      (Submodule.span ℝ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))))) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ 0 < C ∧
      ∀ A : DomainConnection (specialOrthogonalGroup (Fin 3) ℝ)
          (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        A.curvatureL2Norm < (ε : ℝ≥0∞) →
          ∃ a : DomainConnection (specialOrthogonalGroup (Fin 3) ℝ)
              (ball (0 : EuclideanSpace ℝ (Fin 4)) 1),
            A.GaugeEquivalentOn a ∧ a.IsCoulombGauge ∧
              a.sobolevNorm ≤ (C : ℝ≥0∞) * A.curvatureL2Norm := by
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_sq_norm_le_sum 3
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_sum_sq_le 3
  let φ : Matrix (Fin 3) (Fin 3) ℝ →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℂ := Complex.ofRealAm.mapMatrix
  have hmap : (specialOrthogonalGroup (Fin 3) ℝ).map φ = (specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) :=
    Submonoid.ext fun X => ⟨fun ⟨Y, hY, e⟩ => ⟨Y, hY, e⟩, fun ⟨Y, hY, e⟩ => ⟨Y, hY, e⟩⟩
  have hent : ∀ (X : Matrix (Fin 3) (Fin 3) ℝ) p q, ‖φ X p q‖ = ‖X p q‖ := fun X p q =>
    Complex.norm_real (X p q)
  have hspan : (Submodule.span ℝ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) : Set _) =
      lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)) := by
    refine Set.Subset.antisymm (fun X hX => ?_) Submodule.subset_span
    obtain ⟨hXs, hXr⟩ :=
      (mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff X).1 (SetLike.mem_coe.1 hX)
    refine (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff X).2 ⟨X.map Complex.re, ?_, ?_⟩
    · ext i j
      have := congrArg Complex.re (congrFun
        (congrFun ((mem_span_lieAlgebra_specialUnitaryGroup_iff X).1 hXs).1 i) j)
      simpa [star_apply] using this
    · ext i j
      exact Complex.conj_eq_iff_re.1 (congrFun (congrFun hXr i) j)
  obtain ⟨ε, C, hε, hC, hmain⟩ := exists_coulomb_of_hasCoulombGauge
    (G := specialOrthogonalGroup (Fin 3) ℝ) φ (Matrix.map_injective Complex.ofReal_injective)
    (by rw [hmap]; exact gaugeGroup_map_specialOrthogonalGroup_three)
    (by rw [hmap]; exact hspan) (by rw [hmap]; exact h)
    (q := fun X => ∑ p, ∑ q, ‖X p q‖ ^ 2) hc₁
    (fun X => by simpa only [hent] using hc₁' (φ X)) hc₂
    (fun X => by simpa only [hent] using hc₂' (φ X))
  refine ⟨ε, C, hε, hC, fun A hA => ?_⟩
  have hL := curvatureL2Norm_eq A
  rw [hL] at hA
  obtain ⟨a, ha, hco, hnorm⟩ := hmain A hA
  exact ⟨a, ha, hco, by rw [sobolevNorm_eq, hL]; exact hnorm⟩

end Gauge.Uhlenbeck
