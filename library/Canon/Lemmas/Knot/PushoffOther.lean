/-
The push-off of one component along a field, seen from another component.
-/
import Canon.Lemmas.Knot.FramedTwistLinking

/-!
# Push-offs and the other components

A short push-off of a component along a nowhere tangent field links another component as the
component itself does.

## Main results

* `Knot.Link.eventually_linkingIntegral_pushOff_of_ne`: the push-off of another component.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

variable {n : ℕ}

/-- A short push-off along a nowhere tangent field has the same linking integral with another
component as the component pushed off. -/
theorem Link.eventually_linkingIntegral_pushOff_of_ne
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi))
    (hvT : ∀ j t (c : ℝ), v j t ≠ c • deriv (L j) t) {i j : Fin n} (hij : i ≠ j) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      linkingIntegral (L i) (fun t => L j t + ε • v j t) = linkingIntegral (L i) (L j) := by
  obtain ⟨δ, hδ, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ k => L k)
    (v := fun _ => v) Real.two_pi_pos
    (fun k => ((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun k => ((hv k).1.comp contDiff_snd).of_le ENat.LEInfty.out) (fun _ => L.periodic)
    (fun _ k => (hv k).2) (fun _ _ _ _ _ _ h => L.injective h)
    (fun _ _ k t => (LinearIndependent.pair_iff' (L.deriv_ne_zero k t)).2
      fun c h => hvT k t c h.symm)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have h := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
    (g₂ := fun u t => L j t + (Real.smoothTransition u * ε) • v j t)
    (((L.contDiff i).comp contDiff_snd).of_le ENat.LEInfty.out)
    ((((L.contDiff j).comp contDiff_snd).add (((Real.smoothTransition.contDiff.comp
      contDiff_fst).mul contDiff_const).smul ((hv j).1.comp contDiff_snd))).of_le
        ENat.LEInfty.out)
    (fun _ => L.periodic i) (fun u t => by simp only [L.periodic j t, (hv j).2 t])
    (fun u s t h => hij ((hband 0 ⟨le_rfl, zero_le_one⟩).1 i j s t 0
      (Real.smoothTransition u * ε) (by simpa using hδ.le)
      (by rw [abs_of_nonneg (mul_nonneg (hσ u).1 hε.1.le)]
          exact (mul_le_of_le_one_left hε.1.le (hσ u).2).trans hε.2.le)
      (by simpa using h)).1) 1 0
  simpa using h

end Knot
