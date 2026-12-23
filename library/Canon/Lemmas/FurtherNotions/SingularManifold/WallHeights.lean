import Canon.Lemmas.FurtherNotions.SingularManifold.LinkVectors
import Canon.Lemmas.FurtherNotions.SingularManifold.WallIdentification

/-!
# The distances on the walls

On a wall of a cut-open stratum the distance from a less deep stratum is the radial coordinate of
the link.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {i : Fin k} {j : Fin (k + 1)} {h : (j : ℕ) ≤ i}
  {v : TangentBundle (𝓡 (n - (i.succ : ℕ))) (S.Stratum i.succ)} {q : PointVector}
  {w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j)}

/-- On a wall the stretched distance from a less deep stratum is the radial coordinate of the
link. -/
theorem IsWallVector.levelOff_height (hS : S.IsSingularManifold) (hw : C.IsWallVector h v q w)
    (hq : (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h)) {i' : Fin k}
    (hi' : (j : ℕ) ≤ i') (hi : i' < i) :
    stretch C.a (levelOff C.a (C.height i' j w.1)) = levelOff C.a (q.1 (radialCoord i i')) ∧
      mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (fun y => levelOff C.a (C.height i' j y)) w.1 w.2 =
        deriv (levelOff C.a) (q.1 (radialCoord i i')) * q.2 (radialCoord i i') := by
  have ha := C.pos
  obtain ⟨⟨hs, hy⟩, hz⟩ := hw
  have ho := offWalls_mem_openLinkPoints h (fun _ => nonneg_of_mem_linkVectors hq) hs
  have h1 := (C.height_link i i' j hi' hi _ ho _ (by linarith) (by linarith) w.1 hy).1
  set τ := q.1 (radialCoord i i') with hτ
  have h2 : C.offWalls (i - j) q.1 (radialCoord i i') = squeeze C.a τ :=
    if_pos (radialCoord_lt_sub (i := ⟨i', hi⟩) hi')
  have hcont := C.continuous_height i' j hi'
  simp only [h2] at h1
  rcases lt_or_ge τ (4 * C.a) with h4 | h4
  · have h5 : squeeze C.a τ < 4 * C.a := by
      rcases lt_or_ge τ C.a with h | h
      · linarith [squeeze_lt h]
      · rwa [squeeze_of_le h]
    rw [min_eq_left h5.le] at h1
    have hd : HasDerivAt (levelOff C.a) (deriv (levelOff C.a) τ) (C.height i' j w.1) := by
      rw [h1]
      rcases lt_or_ge τ C.a with h | h
      · have key : ∀ t < C.a, HasDerivAt (levelOff C.a) 1 t := fun t ht => by
          refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds ht] with s hs
          exact levelOff_of_le ha (by linarith [mem_Iio.1 hs])
        rw [(key τ h).deriv]
        exact key _ (squeeze_lt h)
      · rw [squeeze_of_le h]
        exact (contDiff_levelOff.differentiable (by simp) τ).hasDerivAt
    constructor
    · rw [h1]
      rcases lt_or_ge τ C.a with h | h
      · rw [levelOff_of_le ha (by linarith [squeeze_lt h]), stretch_squeeze,
          levelOff_of_le ha (by linarith)]
      · rw [squeeze_of_le h, stretch_of_le ((le_levelOff_iff ha (by linarith)).2 h)]
    · have h6 := (mfderiv_height_link hS C hi' hi ho (h2.trans_lt h5) (by linarith)
        (by linarith) hy hz).1
      have h7 : MDifferentiableAt (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (C.height i' j) w.1 :=
        ((C.smooth_height i' j hi').contMDiffAt ((isOpen_lt hcont continuous_const).mem_nhds
          (h1.trans_lt h5))).mdifferentiableAt (by simp)
      refine (mfderiv_comp_apply w.1 hd.differentiableAt.mdifferentiableAt h7 w.2).trans ?_
      rw [h6, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
      exact mul_comm (q.2 (radialCoord i i')) (deriv (levelOff C.a) τ)
  · have h5 : C.height i' j w.1 = 4 * C.a := by
      rw [h1, squeeze_of_le (by linarith), min_eq_right h4]
    have e1 : (fun y => levelOff C.a (C.height i' j y)) =ᶠ[𝓝 w.1] fun _ => 3 * C.a := by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
        (show 3 * C.a < C.height i' j w.1 by linarith)] with x hx
      exact levelOff_of_three_mul_le ha (le_of_lt hx)
    have e2 : levelOff C.a =ᶠ[𝓝 τ] fun _ => 3 * C.a := by
      filter_upwards [Ioi_mem_nhds (show 3 * C.a < τ by linarith)] with t ht
      exact levelOff_of_three_mul_le ha (le_of_lt ht)
    refine ⟨?_, ?_⟩
    · rw [e1.eq_of_nhds, e2.eq_of_nhds, stretch_of_le (by linarith)]
    · rw [e1.mfderiv_eq, e2.deriv_eq, mfderiv_const, deriv_const, zero_mul]
      rfl

end ConeMaps.CollarSystem

end CobordismSingularities
