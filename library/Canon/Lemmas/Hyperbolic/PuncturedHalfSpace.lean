import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Topology.PuncturedSpace

/-!
# Hyperbolic 3-space minus a point

The upper half-space is homeomorphic to `ℝ³`, by the coordinates `(Re z, Im z, log t)`. Hence the
complement of a point of it is homeomorphic to the space of the nonzero vectors of `ℝ³`, and is
simply connected.

## Main results

* `Hyperbolic.UpperHalfSpace.homeomorphPi`: the homeomorphism of the upper half-space with `ℝ³`.
* `Hyperbolic.UpperHalfSpace.simplyConnectedSpace_compl_singleton`: the complement of a point of
  the upper half-space is simply connected.
-/

open Real Topology

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The homeomorphism of the upper half-space with `ℝ³`: a point `(z, t)` has the coordinates
`(Re z, Im z, log t)`. -/
def homeomorphPi : UpperHalfSpace ≃ₜ (Fin 3 → ℝ) where
  toFun p := ![p.z.re, p.z.im, log p.t]
  invFun v := mk ⟨v 0, v 1⟩ (exp (v 2)) (exp_pos _)
  left_inv p := ext (Complex.ext rfl rfl) (exp_log p.t_pos)
  right_inv v := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact log_exp _
  continuous_toFun := by
    have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
    have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_re.comp hz
    · exact Complex.continuous_im.comp hz
    · exact ht.log fun p => p.t_pos.ne'
  continuous_invFun := by
    have h : Continuous fun v : Fin 3 → ℝ =>
        (⟨((⟨v 0, v 1⟩ : ℂ), exp (v 2)), exp_pos _⟩ : {q : ℂ × ℝ // 0 < q.2}) := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · have h01 : Continuous fun v : Fin 3 → ℝ => (v 0, v 1) :=
          (continuous_apply (0 : Fin 3)).prodMk (continuous_apply (1 : Fin 3))
        exact Complex.equivRealProdCLM.symm.continuous.comp h01
      · exact continuous_exp.comp (continuous_apply 2)
    exact homeomorphSubtype.symm.continuous.comp h

/-- The complement of a point of the upper half-space is homeomorphic to the space of the nonzero
vectors of `ℝ³`. -/
def homeomorphComplSingleton (p : UpperHalfSpace) :
    ({p}ᶜ : Set UpperHalfSpace) ≃ₜ {v : Fin 3 → ℝ // v ≠ 0} :=
  (homeomorphPi.trans (Homeomorph.addRight (-homeomorphPi p))).subtype fun q => by
    change q ∈ ({p}ᶜ : Set UpperHalfSpace) ↔ homeomorphPi q + -homeomorphPi p ≠ 0
    rw [Set.mem_compl_singleton_iff, ← sub_eq_add_neg, sub_ne_zero,
      homeomorphPi.injective.ne_iff]

/-- The complement of a point of hyperbolic 3-space is simply connected. -/
theorem simplyConnectedSpace_compl_singleton (p : UpperHalfSpace) :
    SimplyConnectedSpace ({p}ᶜ : Set UpperHalfSpace) :=
  haveI := simplyConnectedSpace_pi_ne_zero (n := 2) le_rfl
  (homeomorphComplSingleton p).toHomotopyEquiv.simplyConnectedSpace

/-- No point of hyperbolic 3-space is isolated. -/
instance punctured_nhds_neBot (p : UpperHalfSpace) : (𝓝[≠] p).NeBot := by
  have h : (Filter.map homeomorphPi (𝓝[≠] p)).NeBot := by
    rw [homeomorphPi.map_punctured_nhds_eq]
    infer_instance
  exact (Filter.map_neBot_iff _).1 h

end UpperHalfSpace

end Hyperbolic
