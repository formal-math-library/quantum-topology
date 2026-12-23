/-
The turns of lifts along graphs in one band.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.SpinClass.GraphTurns

/-!
# Lines in one band

A lift of a field transverse to a band turns alike, against the velocity, along all periodic
graphs of the band that are joined through graphs in its domain.  So the turns along the lines
beside a graph, read in the band sheared about it, are those along lines of the band itself.

## Main results

* `FloerTheory.NegativeDefinite.winds_graph_iff`: the homotopy.
* `FloerTheory.NegativeDefinite.triple_bandVel_shear`: the sign in the sheared band.
* `FloerTheory.NegativeDefinite.hasSideTurns_shear_iff`: the lines beside a graph.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
private theorem isBand_shear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {Γ : ℝ × ℝ → S}

omit [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] in
/-- The velocity of a graph with the vertical vector spans as the coordinates do. -/
theorem triple_bandVel_graph (N : ℝ × ℂ) (p : ℝ × ℝ) (a c : ℝ) :
    triple N (bandVel ι L Γ p (1, a)) (bandVel ι L Γ p (0, c)) =
      c * triple N (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1)) := by
  simp only [← bandVelMap_apply]
  rw [triple_linearMap]
  simp

variable (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
  (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hΓ : IsBand Γ)
include hι hLc hΓ

/-- **Graphs joined in the band.**  Along the two ends of a family of periodic graphs in the
domain of a lift of a field transverse to the band the lift turns alike. -/
theorem winds_graph_iff {n : M → ℝ × ℂ} {P : Set M} {r : M → ℂ × ℂ} (hr : ContinuousOn r P)
    (hrp : ∀ q ∈ P, IsSpinor (n q) (r q) ∧ r q ≠ 0) {G A : ℝ → ℝ → ℝ}
    (hG : Continuous (uncurry G)) (hA : Continuous (uncurry A))
    (hGp : ∀ τ, Periodic (G τ) (2 * π)) (hAp : ∀ τ, Periodic (A τ) (2 * π))
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ι (Γ (t, G τ t)) ∈ P)
    (hn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, triple (n (ι (Γ (t, G τ t))))
      (bandVel ι L Γ (t, G τ t) (1, 0)) (bandVel ι L Γ (t, G τ t) (0, 1)) ≠ 0) {m : ℤ} :
    Winds (fun t => normal (r (ι (Γ (t, G 0 t)))) (bandVel ι L Γ (t, G 0 t) (1, A 0 t))) m ↔
      Winds (fun t => normal (r (ι (Γ (t, G 1 t)))) (bandVel ι L Γ (t, G 1 t) (1, A 1 t))) m := by
  have hq : Continuous fun z : ℝ × ℝ => (z.2, G z.1 z.2) := continuous_snd.prodMk hG
  have hqc : Continuous fun z : ℝ × ℝ => ι (Γ (z.2, G z.1 z.2)) :=
    (hι.comp hΓ.contMDiff).continuous.comp hq
  have hGc : ContinuousOn (fun z : ℝ × ℝ =>
      normal (r (ι (Γ (z.2, G z.1 z.2)))) (bandVel ι L Γ (z.2, G z.1 z.2) (1, A z.1 z.2)))
      (Icc 0 1 ×ˢ univ) :=
    continuous_normal.comp_continuousOn
      (f := fun z : ℝ × ℝ =>
        (r (ι (Γ (z.2, G z.1 z.2))), bandVel ι L Γ (z.2, G z.1 z.2) (1, A z.1 z.2)))
      ((hr.comp hqc.continuousOn fun z hz => hP z.1 hz.1 z.2).prodMk
        ((continuous_bandVel hι hLc hΓ).comp (hq.prodMk (continuous_const.prodMk hA))).continuousOn)
  refine winds_iff_of_homotopy
    (G := fun τ t => normal (r (ι (Γ (t, G τ t)))) (bandVel ι L Γ (t, G τ t) (1, A τ t))) hGc
    (fun τ hτ t => ?_) fun τ _ t => ?_
  · have hne := hn τ hτ t
    have hY : triple (n (ι (Γ (t, G τ t)))) (bandVel ι L Γ (t, G τ t) (1, A τ t))
        (bandVel ι L Γ (t, G τ t) (0, 1)) ≠ 0 := by rwa [triple_bandVel_graph, one_mul]
    exact normal_ne_zero (fun e => hne (by simp [e, triple])) (hrp _ (hP τ hτ t)).1
      (hrp _ (hP τ hτ t)).2 (ne_smul_of_triple_ne_zero hY)
  · have e := bandVel_periodic (ι := ι) (L := L) hΓ (p := (t, G τ t)) 1 (1, A τ t)
    simp only [Int.cast_one, one_mul] at e
    simp only [hGp τ t, hAp τ t, hΓ.periodic, e]

variable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfp : Periodic f (2 * π)) {c : ℝ} (hc : 0 < c)
  (hfc : ∀ t, |f t| + c ≤ 1)
include hf hfp hc hfc

omit hι hLc [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] in
/-- The vectors of a band sheared about a graph. -/
theorem bandVel_shear (p v : ℝ × ℝ) :
    bandVel ι L (fun q => Γ (q.1, f q.1 + c * q.2)) p v =
      bandVel ι L Γ (p.1, f p.1 + c * p.2) (v.1, deriv f p.1 * v.1 + c * v.2) := by
  have h₁ : HasDerivAt (fun u : ℝ => p + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp1 : HasDerivAt (fun u : ℝ => p.1 + u * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hp2 : HasDerivAt (fun u : ℝ => p.2 + u * v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hfd : HasDerivAt f (deriv f p.1) (p.1 + 0 * v.1) := by
    simpa using ((hf.differentiable (by simp)) p.1).hasDerivAt
  have h₂ := hp1.prodMk ((hfd.comp (0 : ℝ) hp1).add (hp2.const_mul c))
  have e₁ := (isBand_shear hΓ hf hfp hc hfc).curveVelocity_eq h₁
    (γ := fun u : ℝ => Γ (p.1 + u * v.1, f (p.1 + u * v.1) + c * (p.2 + u * v.2)))
    (Eventually.of_forall fun u => by simp)
  have e₂ := hΓ.curveVelocity_eq h₂
    (γ := fun u : ℝ => Γ (p.1 + u * v.1, f (p.1 + u * v.1) + c * (p.2 + u * v.2)))
    (Eventually.of_forall fun u => rfl)
  simp only [zero_smul, add_zero, zero_mul, Pi.add_apply, comp_apply] at e₁ e₂
  show L _ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι _ _) = L _ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι _ _)
  rw [← e₁, e₂]

omit hι hLc [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] in
/-- The sheared band has the sign of the band. -/
theorem triple_bandVel_shear (N : ℝ × ℂ) (p : ℝ × ℝ) :
    triple N (bandVel ι L (fun q => Γ (q.1, f q.1 + c * q.2)) p (1, 0))
      (bandVel ι L (fun q => Γ (q.1, f q.1 + c * q.2)) p (0, 1)) =
      c * triple N (bandVel ι L Γ (p.1, f p.1 + c * p.2) (1, 0))
        (bandVel ι L Γ (p.1, f p.1 + c * p.2) (0, 1)) := by
  simp only [bandVel_shear hΓ hf hfp hc hfc, mul_one, mul_zero, add_zero, zero_add]
  exact triple_bandVel_graph ..

/-- **The lines beside a graph.**  The turns in the sheared band at the height `d` are those in
the band at the height `h` when the graphs between the lines are in the domain of the lift. -/
theorem hasSideTurns_shear_iff {ξ : ℤ} {d h : ℝ} {n : M → ℝ × ℂ} {P : Set M} {r : M → ℂ × ℂ}
    (hr : ContinuousOn r P) (hrp : ∀ q ∈ P, IsSpinor (n q) (r q) ∧ r q ≠ 0)
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s : ℤ, s = 1 ∨ s = -1 →
      ι (Γ (t, (1 - τ) * (f t + c * (s * d)) + τ * (s * h))) ∈ P)
    (hn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s : ℤ, s = 1 ∨ s = -1 →
      triple (n (ι (Γ (t, (1 - τ) * (f t + c * (s * d)) + τ * (s * h)))))
        (bandVel ι L Γ (t, (1 - τ) * (f t + c * (s * d)) + τ * (s * h)) (1, 0))
        (bandVel ι L Γ (t, (1 - τ) * (f t + c * (s * d)) + τ * (s * h)) (0, 1)) ≠ 0) :
    HasSideTurns ι L (fun q => Γ (q.1, f q.1 + c * q.2)) ξ d r ↔
      HasSideTurns ι L Γ ξ h r := by
  refine forall₂_congr fun s hs => ?_
  have hfd := hf.continuous_deriv (by simp)
  have hfdp : Periodic (deriv f) (2 * π) := fun t => by
    rw [← deriv_comp_add_const, funext hfp]
  have key := winds_graph_iff hι hLc hΓ hr hrp
    (G := fun τ t => (1 - τ) * (f t + c * (s * d)) + τ * (s * h))
    (A := fun τ t => (1 - τ) * deriv f t)
    (show Continuous fun z : ℝ × ℝ => (1 - z.1) * (f z.2 + c * (s * d)) + z.1 * (s * h) by
      have := hf.continuous
      fun_prop)
    (show Continuous fun z : ℝ × ℝ => (1 - z.1) * deriv f z.2 by fun_prop)
    (fun τ t => by simp only [hfp t]) (fun τ t => by simp only [hfdp t])
    (fun τ hτ t => hP τ hτ t s hs) (fun τ hτ t => hn τ hτ t s hs) (m := -(s * ξ))
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  simpa only [bandVel_shear hΓ hf hfp hc hfc, mul_one, mul_zero, add_zero] using key

end FloerTheory.NegativeDefinite

end
