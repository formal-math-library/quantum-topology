/-
Two lifts of a map of the moduli space to the prequantum line bundle differ by a rotation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Connection
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ParallelMap

/-!
# Uniqueness of the lifts

Two lifts of one map of the moduli space, such as a mapping class or a twist, to the prequantum line
bundle differ by a locally constant rotation, as they preserve the connection.

## Main results

* `FurtherTheory.Faithful.exists_lift_eq_smul_of_proj_eq`
* `FurtherTheory.Faithful.exists_lift_eq_smul`
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

attribute [local instance] irrAction

/-- **Two lifts of one map of the moduli space differ by a rotation**, where the bundle over the
irreducible locus is connected. -/
theorem exists_lift_eq_smul_of_proj_eq [PreconnectedSpace (IrrTotal Q)]
    {R : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop} (Ψ Ψ' : Q.BundleLift R)
    (hproj : ∀ p : IrrTotal Q, Q.proj (Ψ.restrict p).1 = Q.proj (Ψ'.restrict p).1) :
    ∃ c : Circle, ∀ p : IrrTotal Q, c • Ψ.restrict p = Ψ'.restrict p := by
  let _ := Q.charted
  have := Q.isManifold
  have hcc := isCircleConnection Q.toPrequantumModuli
  choose c hc using fun p => (hcc.proj_eq_iff_smul (Ψ.restrict p) (Ψ'.restrict p)).1
    (Subtype.ext (hproj p))
  have hloc : IsLocallyConstant c := by
    refine (IsLocallyConstant.iff_eventually_eq c).2 fun p₀ => ?_
    obtain ⟨a, ha, hae⟩ := hcc.exists_angle (J := 𝓡 (moduliDim g n + 1)) (by simp)
      (.of_forall fun p => Ψ.contMDiff_restrict.contMDiffAt)
      (.of_forall fun p => Ψ'.contMDiff_restrict.contMDiffAt) (x₀ := p₀)
      (.of_forall fun p => Subtype.ext (hproj p))
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (ha.and hae.eventually_nhds)
    have hd : ∀ p ∈ U, mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) a p = 0 := fun p hp =>
      ContinuousLinearMap.ext fun v => by
        have e := (form_mfderiv_congr (θ := Q.θ) (J := 𝓡 (moduliDim g n + 1))
          (hU p hp).2 v).symm.trans (hcc.form_smul ((hU p hp).1.mdifferentiableAt (by simp))
            (Ψ.contMDiff_restrict.mdifferentiableAt (by simp)) v)
        exact add_eq_right.1 (((congrArg (_ + ·) (Ψ.map_θ p v)).symm.trans e.symm).trans
          (Ψ'.map_θ p v))
    have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡 (moduliDim g n + 1)) hUo
      (fun p hp => (hU p hp).1.mdifferentiableAt (by simp)) hd hpU
    have he : ∀ p, Circle.exp (a p) • Ψ.restrict p = Ψ'.restrict p → c p = Circle.exp (a p) :=
      fun p h => inv_mul_eq_one.1 (hcc.eq_one_of_smul_eq _ (Ψ.restrict p) (by
        rw [mul_smul, h, ← hc p, inv_smul_smul]))
    filter_upwards [hae, key] with p h1 h2
    rw [he p h1, he p₀ hae.self_of_nhds, h2]
  rcases isEmpty_or_nonempty (IrrTotal Q) with h | ⟨⟨p₀⟩⟩
  · exact ⟨1, fun p => isEmptyElim p⟩
  · exact ⟨c p₀, fun p => by rw [← hc p, hloc.apply_eq_of_preconnectedSpace p p₀]⟩

/-- **Two lifts of one mapping class differ by a rotation**, where the bundle over the irreducible
locus is connected. -/
theorem exists_lift_eq_smul [PreconnectedSpace (IrrTotal Q)] {α : SurfaceGroupExtension.centreAut g}
    (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) :
    ∃ c : Circle, ∀ p : IrrTotal Q, c • Ψ.restrict p = Ψ'.restrict p :=
  exists_lift_eq_smul_of_proj_eq Ψ Ψ' fun p => by
    rw [Ψ.restrict_apply, Ψ'.restrict_apply, Ψ.rel_proj, Ψ'.rel_proj]

end FurtherTheory.Faithful

end
