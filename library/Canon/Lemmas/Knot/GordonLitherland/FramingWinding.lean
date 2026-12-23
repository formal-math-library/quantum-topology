/-
The winding of the Seifert framing about another field and the linking numbers with its push-off.
-/
import Canon.Lemmas.Knot.FramedWinding
import Canon.Lemmas.Knot.GordonLitherland.SeifertFraming
import Canon.Lemmas.Knot.PushoffOther

/-!
# Winding and linking

Along a link the normal of an oriented surface winds about any nowhere tangent field `v`.  As
the push-offs along the normal have total linking number zero with the link, the total winding
is minus the total linking number of the link with its push-off along `v`.

## Main results

* `Knot.sum_integral_angVel_framing_eq`: the total winding.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **Winding is linking.**  Along a link with an oriented surface the normal winds about a
nowhere tangent field, in total, `-2π` times the linking number of the link with its push-off
along the field. -/
theorem sum_integral_angVel_framing_eq {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν) (hνs : ContDiff ℝ ∞ ν)
    (hνT : ∀ j t, ‖ν (L j t)‖ = 1 ∧ ⟪ν (L j t), deriv (L j) t⟫_ℝ = 0)
    {v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi))
    (hvT : ∀ j t (c : ℝ), v j t ≠ c • deriv (L j) t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ j, ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
          (fun t => ⟪ν (L j t), normalPart (deriv (L j) t) (v j t)⟫_ℝ)
          (fun t => ⟪ν (L j t), normalQuarter (deriv (L j) t)
            (normalPart (deriv (L j) t) (v j t))⟫_ℝ) t =
        -(2 * Real.pi * ((∑ i, ∑ j, curveLinkingNumber (L i)
          (fun t => L j t + ε • v j t) : ℤ) : ℝ)) := by
  have hνtan : ∀ j t (c : ℝ), ν (L j t) ≠ c • deriv (L j) t := fun j t c h => by
    have h1 := (hνT j t).2
    rw [h, inner_smul_left, conj_trivial] at h1
    rcases mul_eq_zero.1 h1 with rfl | h2
    · have h3 := (hνT j t).1
      simp [h] at h3
    · exact L.deriv_ne_zero j t (inner_self_eq_zero.1 h2)
  let K : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
    { toLink := L
      framing := fun j t => ν (L j t)
      contDiff_framing' := fun j => hνs.comp (L.contDiff j)
      periodic_framing' := fun j t => congrArg ν (L.periodic j t)
      not_tangent' := hνtan }
  let K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
    { toLink := L
      framing := v
      contDiff_framing' := fun j => (hv j).1
      periodic_framing' := fun j => (hv j).2
      not_tangent' := hvT }
  obtain ⟨k, hiso, hk⟩ := FramedLink.exists_isotopic_twist_integral K K' fun _ _ => rfl
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := K'.exists_pos_forall_linkingIntegral_pushoff_twist k
  have hcross : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      linkingIntegral (L i) (fun t => L j t + ε • ν (L j t)) =
        linkingIntegral (L i) (fun t => L j t + ε • v j t) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h => absurd hij h
    filter_upwards [L.eventually_linkingIntegral_pushOff_of_ne (v := fun j t => ν (L j t))
      (fun j => ⟨hνs.comp (L.contDiff j), fun t => congrArg ν (L.periodic j t)⟩) hνtan hij,
      L.eventually_linkingIntegral_pushOff_of_ne hv hvT hij] with ε e1 e2 _
    rw [e1, e2]
  obtain ⟨δ, hδ, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ k => L k)
    (v := fun _ => v) Real.two_pi_pos
    (fun k => ((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun k => ((hv k).1.comp contDiff_snd).of_le ENat.LEInfty.out) (fun _ => L.periodic)
    (fun _ k => (hv k).2) (fun _ _ _ _ _ _ h => L.injective h)
    (fun _ _ k t => (LinearIndependent.pair_iff' (L.deriv_ne_zero k t)).2
      fun c h => hvT k t c h.symm)
  have hsums : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : Fin n,
      ∑ i, linkingIntegral (L i) (fun t => L j t + ε • ν (L j t)) = 0 :=
    eventually_all.2 fun j =>
      (hS.eventually_sum_linkingIntegral_pushOff j).mono fun _ h => h.2
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (lt_min hε₁ hε₂)), hcross, hsums]
    with ε hε hcr hsum
  have hε1 : ε ≤ ε₁ := hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdiag : ∀ j, linkingIntegral (L j) (fun t => L j t + ε • ν (L j t)) =
      linkingIntegral (L j) (fun t => L j t + ε • v j t) + 4 * Real.pi * k j := fun j =>
    (h1 ε hε.1 hε1 j).trans (h2 ε hε.1 hε2 j)
  have hint : ∀ i j, linkingIntegral (L i) (fun t => L j t + ε • v j t) =
      4 * Real.pi * curveLinkingNumber (L i) (fun t => L j t + ε • v j t) := fun i j => by
    obtain ⟨m, hm⟩ := Knot.exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out)
      (((L.contDiff j).add ((hv j).1.const_smul ε)).of_le ENat.LEInfty.out) (L.periodic i)
      (fun t => by simp only [L.periodic j t, (hv j).2 t]) fun s t h => by
        have h3 := ((hband 0 ⟨le_rfl, zero_le_one⟩).1 i j s t 0 ε (by simpa using hδ.le)
          (by rw [abs_of_pos hε.1]; exact hε.2.le.trans (min_le_left _ _))
          (by simpa using h)).2.1
        linarith [hε.1]
    rw [Link.curveLinkingNumber_eq_of_linkingIntegral_eq hm, hm]
  rw [Finset.sum_congr rfl fun j _ => hk j, Finset.sum_comm]
  push_cast
  rw [← Finset.sum_mul, mul_comm (∑ j, (k j : ℝ))]
  suffices h : ∑ j, ((∑ i, (curveLinkingNumber (L i) (fun t => L j t + ε • v j t) : ℝ)) +
      (k j : ℝ)) = 0 by
    rw [Finset.sum_add_distrib] at h
    rw [show ∑ j, (k j : ℝ) =
      -∑ j, ∑ i, (curveLinkingNumber (L i) (fun t => L j t + ε • v j t) : ℝ) by linarith]
    ring
  refine Finset.sum_eq_zero fun j _ => ?_
  have h4 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  refine (mul_eq_zero.1 ?_).resolve_left h4
  rw [mul_add, Finset.mul_sum, ← hsum j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← hint, hdiag j]
  rw [Finset.sum_congr rfl fun i hi => (hint i j).symm.trans
    (hcr i j (Finset.ne_of_mem_erase hi)).symm]
  ring

end Knot
