/-
The stage of a squeezed shell move and the sheets onto which it carries the flat discs.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.TubeFun
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy
import Canon.Lemmas.Lasagna.TwoHandle.Standard
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Schedule

/-!
# The stage of a squeezed shell move

The end of the stretch after the inverse of the end of a shell move fixes a small ball of the
0-handle and carries the flat discs, as far as they come into the larger ball, onto points that
move in the shell with the radius as time.

## Main definitions and results

* `Lasagna.HandleChart.IsSweep`: the properties of such a diffeomorphism.
* `Lasagna.HandleChart.exists_isSweep`: the stage of a squeezed shell move has them.
* `Lasagna.HandleChart.tangentMap_push_of_curve`: its differential read on curves.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

namespace HandleChart

variable (H : HandleChart o g η T)

/-- The diffeomorphism `Ψ` fixes `g (r' B)`, and carries the points over `z` at the distance
`dist r` from the cocores to the points of radius `ρ r` over `Φ i (τ r) z`; the distance falls as
the radius grows, and nothing else of the discs up to the distance `2 - r'` reaches `g (ρ B)`. -/
structure IsSweep (Ψ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (r' ρ R' : ℝ) (Φ : Fin m → ℝ → ℂ → ℂ)
    (τ dist : ℝ → ℝ) : Prop where
  /-- The motions are families of the disc. -/
  supported : ∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Φ i)
  /-- The time is smooth. -/
  contDiff_time : ContDiff ℝ ∞ τ
  /-- The small ball is fixed. -/
  apply_ball : ∀ p : E4, ‖p‖ ≤ r' → Ψ (g p) = g p
  /-- The discs go to the moving points. -/
  apply_disc : ∀ i (r t : ℝ) (z : ℂ), 0 < r → ρ * r < 1 → ‖z‖ < 1 → ‖z‖ < R' →
    Ψ (H i ((dist r : ℂ) * Complex.exp (t * Complex.I), z)) =
      g (ρ • r • tubeFun T i (t, Φ i (τ r) z))
  /-- The distance is positive and falls. -/
  hasDerivAt_dist : ∀ r, 0 < r → ρ * r < 1 →
    0 < dist r ∧ ∃ d < 0, HasDerivAt dist d r
  /-- Over the shell it stays up to `2 - r'`. -/
  dist_le : ∀ r ∈ Icc (r' / ρ) 1, dist r ≤ 2 - r'
  /-- What comes into the ball comes from the shell. -/
  exists_of_eq : ∀ i (w z : ℂ) (p : E4), ‖w‖ ≤ 2 - r' → ‖z‖ < 1 → ‖z‖ < R' → ‖p‖ ≤ 1 →
    Ψ (H i (w, z)) = g (ρ • p) →
      ∃ r ∈ Icc (r' / ρ) 1, ∃ t : ℝ, p = r • tubeFun T i (t, Φ i (τ r) z)

variable {H}

/-- The differential of the stage on the velocity of a curve in a chart. -/
theorem tangentMap_push_of_curve {Ψ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} {b : Ball o} {i : Fin m}
    {c : ℝ → ℂ × ℂ} {c' : ℂ × ℂ} {γ : ℝ → E4} {γ' : E4} {s : ℝ} (hc : HasDerivAt c c' s)
    (hγ : HasDerivAt γ γ' s) (hcs : c s ∈ handleDomain) (hγs : γ s ∈ closedBall (0 : E4) 1)
    (he : ∀ᶠ u in 𝓝 s, Ψ (H i (c u)) = b.toFun (γ u)) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) Ψ (H.push i (c s) c') =
      tangentMap (𝓡 4) (𝓡∂ 4) b.toFun (⟨γ s, γ'⟩ : TangentBundle (𝓡 4) E4) := by
  have hb := b.mdifferentiableAt_toFun hγs
  have hfd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (Ψ.symm ∘ b.toFun) (γ s) :=
    (Ψ.symm.mdifferentiable (by simp) _).comp _ hb
  rw [H.push_eq_of_curve (J := 𝓡 4) (f := Ψ.symm ∘ b.toFun) i hc hγ.hasFDerivAt.hasMFDerivAt hfd
    hcs (he.mono fun u hu => (Ψ.toEquiv.eq_symm_apply).2 hu)]
  rw [tangentMap_comp_at _ (Ψ.symm.mdifferentiable (by simp) _) hb]
  exact (tangentMap_symm_tangentMap Ψ.symm _).trans (congrArg _ (congrArg
    (fun v => (⟨γ s, v⟩ : TangentBundle (𝓡 4) E4)) (one_smul ℝ γ')))

/-- **The stage of a squeezed shell move.**  It is a sweep; the moving points start at rest and
end at the points of the inverse permutation as translations near them. -/
theorem exists_isSweep (hm : IsHandleMaps o T g η) {σ : CablePerm k} {δ δ' : ℝ}
    {Θ : Fin m → ℝ → ℂ → ℂ} {β : ℝ → ℝ} {Q : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hQ : H.IsShellMove σ δ Θ β Q) (hδ : δ' ≤ δ) {C : Set W} {r' r₀ R' ρ : ℝ} {h : ℝ → ℝ}
    {S : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hS : H.IsSqueeze r₀ R' δ' ρ C h S) (hr'0 : 0 < r')
    (hr : r' ≤ r₀) (hΘ : ∀ i t x, R' ≤ ‖x‖ → Θ i t x = x) :
    ∃ (Φ : Fin m → ℝ → ℂ → ℂ) (π : CablePerm k) (τ dist : ℝ → ℝ),
      H.IsSweep ((Q 1).symm.trans (S 1)) r' ρ R' Φ τ dist ∧ τ (r' / ρ) = 0 ∧
      (∀ᶠ r in 𝓝 1, τ r = 1) ∧
      (∀ a : Strand k, Φ a.1 1 a.point = (π.onStrands a).point) ∧
      ∀ a : Strand k, fderiv ℝ (Φ a.1 1) a.point Complex.I = Complex.I := by
  obtain ⟨Φ, π, hΦ, hΘΦ, hΦR, hΦ1, hdΦ1⟩ := hQ.exists_inverse hΘ
  obtain ⟨hδ0, hδ1, -, -, hβs, hβ1, hβ0, -, hQact, hQoff⟩ := hQ
  obtain ⟨-, hρ, hρ1, hSg, hhs, hhpos, hh0, -, hhid, hhδ, hSact, -⟩ := hS
  have hr'ρ : r' < ρ := hr.trans_lt hρ
  have hρ0 : 0 < ρ := hr'0.trans hr'ρ
  have hr'1 : r' < 1 := hr'ρ.trans hρ1
  obtain ⟨Sinv, hSl, hSr, hSs⟩ := exists_stretchInverse hhs hhpos hh0 hhid
  have hmono : StrictMono h := strictMono_of_deriv_pos hhpos
  set Ψ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := (Q 1).symm.trans (S 1)
  have hΨ : ∀ x, Ψ (Q 1 x) = S 1 x := fun x => symm_trans_apply (Q 1) (S 1) x
  have hΨH : ∀ i (w z : ℂ), ‖w‖ < 2 → ‖z‖ < 1 → ‖z‖ < R' →
      Ψ (H i (w, z)) = H i (((h ‖w‖ / ‖w‖ : ℝ) : ℂ) * w, Φ i (β ‖w‖) z) :=
    fun i w z hw hz hzR => by
      have hq : Q 1 (H i (w, Φ i (β ‖w‖) z)) = H i (w, z) := by
        rw [hQact 1 i _ ⟨mem_ball_zero_iff.2 hw, (hΦ i).mapsTo _ (mem_ball_zero_iff.2 hz)⟩]
        simp only [one_mul, hΘΦ]
      rw [← hq, hΨ, hSact i w _ hw (hΦR i _ z hzR).le]
  set τ : ℝ → ℝ := fun r => if 0 < 2 - ρ * r then β (Sinv (2 - ρ * r)) else 1 with hτ
  have hτ1 : ∀ r, 2 - ρ * r < h δ' → τ r = 1 := fun r hy => by
    by_cases hp : 0 < 2 - ρ * r
    · simp only [hτ, if_pos hp]
      refine hβ1 _ (le_trans (le_of_lt (hmono.lt_iff_lt.1 ?_)) hδ)
      rwa [hSr _ hp.le]
    · simp only [hτ, if_neg hp]
  have hτs : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun r => by
    have hcont : Continuous fun r : ℝ => 2 - ρ * r := by fun_prop
    by_cases hp : 0 < 2 - ρ * r
    · refine (hβs.contDiffAt.comp r ((hSs _ hp).1.comp r
        (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))).congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hp)] with s hs
      exact if_pos hs
    · refine contDiffAt_const (c := (1 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hcont.continuousAt.eventually
        (Iio_mem_nhds (show 2 - ρ * r < h δ' by linarith))] with s hs
      exact hτ1 s hs
  have hkey : ∀ i r (t : ℝ) (z : ℂ), 0 < r → ρ * r < 1 → ‖z‖ < 1 → ‖z‖ < R' →
      Ψ (H i ((Sinv (2 - ρ * r) : ℂ) * Complex.exp (t * Complex.I), z)) =
        g (ρ • r • tubeFun T i (t, Φ i (τ r) z)) := fun i r t z hr0 hr1 hz hzR => by
    have hy0 : 0 < 2 - ρ * r := by linarith
    have hy : h (Sinv (2 - ρ * r)) = 2 - ρ * r := hSr _ hy0.le
    set s := Sinv (2 - ρ * r)
    have hs0 : 0 < s := hmono.lt_iff_lt.1 (by rw [hh0, hy]; exact hy0)
    have hs2 : s < 2 := hmono.lt_iff_lt.1 (by
      rw [hy, hhid 2 (by linarith)]
      linarith [mul_pos hρ0 hr0])
    have hn : ‖(s : ℂ) * Complex.exp (t * Complex.I)‖ = s := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs0.le]
    rw [hΨH i _ z (by rwa [hn]) hz hzR, hn, hy, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hs0.ne', show β s = τ r by simp only [hτ, if_pos hy0, s],
      H.apply_polar i t (by linarith) (by linarith [mul_pos hρ0 hr0])
        (mem_ball_zero_iff.1 ((hΦ i).mapsTo _ (mem_ball_zero_iff.2 hz))), sub_sub_cancel, smul_smul]
    rfl
  refine ⟨Φ, π, τ, fun r => Sinv (2 - ρ * r), ⟨hΦ, hτs, fun p hp => ?_, hkey, fun r hr0 hr1 => ?_,
    fun r hr' => ?_, fun i w z p hw hz hzR hp he => ?_⟩, ?_, ?_, hΦ1, hdΦ1⟩
  · have hq : Q 1 (g p) = g p := hQoff 1 _ fun i => by
      rintro ⟨⟨w, x⟩, ⟨hw, hx⟩, e⟩
      exact H.notMem_ball' i w x ((mem_ball_zero_iff.1 hw).le.trans hδ1)
        (mem_ball_zero_iff.1 hx) ⟨p, mem_ball_zero_iff.2 (hp.trans_lt hr'1), e.symm⟩
    calc Ψ (g p) = Ψ (Q 1 (g p)) := by rw [hq]
      _ = S 1 (g p) := hΨ _
      _ = g p := hSg 1 p (mem_closedBall_zero_iff.2 (hp.trans hr))
  · have hy0 : 0 < 2 - ρ * r := by linarith
    obtain ⟨-, d, hd, hd'⟩ := hSs _ hy0
    refine ⟨hmono.lt_iff_lt.1 (by rw [hh0, hSr _ hy0.le]; exact hy0), -(ρ * d),
      neg_lt_zero.2 (mul_pos hρ0 hd),
      (hd'.comp r (((hasDerivAt_id r).const_mul ρ).const_sub 2)).congr_deriv (by ring)⟩
  · have h1 := (div_le_iff₀ hρ0).1 hr'.1
    refine hmono.le_iff_le.1 ?_
    rw [hSr _ (by nlinarith [hr'.2]), hhid (2 - r') (by linarith)]
    linarith
  · have hw2 : ‖w‖ < 2 := by linarith
    have hH := hΨH i w z hw2 hz hzR
    have hh2 : h ‖w‖ ≤ 2 - r' := (hmono.monotone hw).trans_eq (hhid _ (by linarith))
    have hh0' : 0 ≤ h ‖w‖ := hh0 ▸ hmono.monotone (norm_nonneg w)
    have hρp : ‖ρ • p‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le hp).trans_lt hρ1
    have h1 : 1 < h ‖w‖ := by
      by_contra hle
      refine H.notMem_ball' i _ _ ?_
        (mem_ball_zero_iff.1 ((hΦ i).mapsTo (β ‖w‖) (mem_ball_zero_iff.2 hz)))
        ⟨ρ • p, mem_ball_zero_iff.2 hρp, he.symm.trans hH⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hh0' (norm_nonneg w))]
      rcases (norm_nonneg w).eq_or_lt with e | e
      · rw [← e, mul_zero]; norm_num
      · rw [div_mul_cancel₀ _ e.ne']; exact not_lt.1 hle
    set r := (2 - h ‖w‖) / ρ
    have hρr : ρ * r = 2 - h ‖w‖ := mul_div_cancel₀ _ hρ0.ne'
    have hr0 : 0 < r := div_pos (by linarith) hρ0
    have hk := hkey i r (Complex.arg w) z hr0 (by linarith) hz hzR
    rw [hρr, sub_sub_cancel, hSl, Complex.norm_mul_exp_arg_mul_I, he] at hk
    have hpx : p = r • tubeFun T i (Complex.arg w, Φ i (τ r) z) := by
      refine smul_right_injective _ hρ0.ne'
        (hm.injOn_ball (mem_closedBall_zero_iff.2 hρp.le) ?_ hk)
      rw [mem_closedBall_zero_iff, norm_smul, norm_smul, norm_tubeFun, mul_one,
        Real.norm_of_nonneg hρ0.le, Real.norm_of_nonneg hr0.le, hρr]
      linarith
    refine ⟨r, ⟨?_, ?_⟩, Complex.arg w, hpx⟩
    · rw [div_le_iff₀ hρ0, div_mul_cancel₀ _ hρ0.ne']
      linarith
    · have := congrArg norm hpx
      rw [norm_smul, norm_tubeFun, mul_one, Real.norm_of_nonneg hr0.le] at this
      linarith
  · have hρc : ρ * (r' / ρ) = r' := mul_div_cancel₀ r' hρ0.ne'
    simp only [hτ, hρc, if_pos (show 0 < 2 - r' by linarith)]
    rw [← hhid (2 - r') (by linarith), hSl]
    exact hβ0 _ (by linarith)
  · have hcont : Continuous fun r : ℝ => 2 - ρ * r := by fun_prop
    exact (hcont.continuousAt.eventually
      (Iio_mem_nhds (show 2 - ρ * 1 < h δ' by rw [mul_one]; exact hhδ))).mono hτ1

end HandleChart

end Lasagna

end
