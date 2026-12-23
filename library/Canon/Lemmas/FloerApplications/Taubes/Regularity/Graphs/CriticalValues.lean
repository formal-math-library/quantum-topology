/-
The values at the critical points of a map near a holomorphic curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Equation

/-!
# The values at the critical points

The critical values of a holomorphic curve are moved to any points near them by a small motion along
finitely many sections.

## Main results

* `FarFloer.Taubes.IsLineAddition.exists_apply_eq`: points near a given one are reached by the local
  addition.
* `FarFloer.Taubes.IsCriticalFamily.exists_apply_eq`: points near the critical values are reached by
  a motion.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
    ℝ × EuclideanSpace ℝ (Fin N)}
  {P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)} {K ρ : ℝ}

/-- **Points near a given one** are reached by the local addition. -/
theorem IsLineAddition.exists_apply_eq (hG : IsLineAddition ι E G P K ρ) (hE : IsLocalAddition E)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (s : ℝ) (x : M) :
    ∃ C t : ℝ, 0 ≤ C ∧ 0 < t ∧ ∀ q : ℝ × M, ‖(q.1, ι q.2) - (s, ι x)‖ < t →
      ∃ w : ℝ × Space, ‖w‖ ≤ C * ‖(q.1, ι q.2) - (s, ι x)‖ ∧
        G ((s, ι x), ambientVector ι x w) = (q.1, ι q.2) := by
  obtain ⟨L₀, hL₀⟩ := (ambientVector ι x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (ambientVector_injective hι2 x))
  set L := L₀.toContinuousLinearMap
  have hL (w : ℝ × Space) : L (ambientVector ι x w) = w := DFunLike.congr_fun hL₀ w
  set H := fun w : ℝ × Space => L (P x (G ((s, ι x), ambientVector ι x w) - (s, ι x)))
  have h0 : H 0 = 0 := by
    simp only [H, map_zero, hG.apply_zero hE, sub_self]
  have hρ : ‖ambientVector ι x 0‖ < ρ := by rw [map_zero, norm_zero]; exact hG.pos
  have hH : HasStrictFDerivAt H ((ContinuousLinearEquiv.refl ℝ (ℝ × Space) :
      (ℝ × Space) ≃L[ℝ] ℝ × Space) : ℝ × Space →L[ℝ] ℝ × Space) 0 := by
    have h1 := (hG.contDiffAt s x hρ).hasStrictFDerivAt (by simp)
    have h2 := (L.comp (P x)).hasStrictFDerivAt.comp (0 : ℝ × Space) ((h1.comp (0 : ℝ × Space)
      ((hasStrictFDerivAt_const (s, ι x) (0 : ℝ × Space)).prodMk
        (ambientVector ι x).hasStrictFDerivAt)).sub_const (s, ι x))
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have h3 := hG.norm_fderiv_sub_le s x hρ (0, ambientVector ι x w)
    rw [map_zero, norm_zero, mul_zero, zero_mul, zero_add, hG.apply_vector] at h3
    change L (P x (fderiv ℝ G ((s, ι x), ambientVector ι x 0) (0, ambientVector ι x w))) = w
    rw [map_zero, sub_eq_zero.1 (norm_le_zero_iff.1 h3), hG.apply_vector, hL]
  -- the inverse
  have h1 := hH.eventually_right_inverse
  have h2 := hH.to_localInverse.hasFDerivAt.isBigO_sub
  have h3 := hH.localInverse_continuousAt
  have h4 := hH.localInverse_apply_image
  set H' := hH.localInverse H _ 0
  rw [h0] at h1 h2 h3 h4
  rw [h4] at h2
  obtain ⟨C, hC, h5⟩ := h2.exists_pos
  have h6 : ContinuousAt (fun y => (G ((s, ι x), ambientVector ι x (H' y))).2) 0 := by
    refine (ContinuousAt.comp (g := fun m => G ((s, ι x), m)) ?_
      ((ambientVector ι x).continuous.continuousAt.comp h3)).snd
    rw [Function.comp_apply, h4]
    exact (hG.contDiffAt s x hρ).continuousAt.comp (Continuous.prodMk_right _).continuousAt
  have h7 : ∀ᶠ y in 𝓝 0, ‖(G ((s, ι x), ambientVector ι x (H' y))).2 - ι x‖ < ρ := by
    refine (h6.sub continuousAt_const).norm.eventually_lt_const ?_
    change ‖(G ((s, ι x), ambientVector ι x (H' 0))).2 - ι x‖ < ρ
    rw [h4, map_zero, hG.apply_zero hE, sub_self, norm_zero]
    exact hG.pos
  obtain ⟨ε, hε, h8⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h5.bound.and h7))
  set Q := L.comp (P x)
  have hQ := norm_nonneg Q
  refine ⟨C * ‖Q‖, min ρ (ε / (‖Q‖ + 1)), by positivity, lt_min hG.pos (by positivity),
    fun q hq => ?_⟩
  have h9 := Q.le_opNorm ((q.1, ι q.2) - (s, ι x))
  have h10 : ‖Q ((q.1, ι q.2) - (s, ι x))‖ < ε := by
    have h11 := (lt_div_iff₀ (by positivity)).1 (hq.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg ((q.1, ι q.2) - (s, ι x))]
  obtain ⟨h11, h12, h13⟩ := h8 _ (mem_ball_zero_iff.2 h10)
  rw [sub_zero, sub_zero] at h12
  refine ⟨_, h12.trans (by rw [mul_assoc]; gcongr), ?_⟩
  set w := H' (Q ((q.1, ι q.2) - (s, ι x)))
  have h14 := hG.apply_eq s x w
  obtain ⟨w', hw'⟩ := hG.exists_eq x (G ((s, ι x), ambientVector ι x w) - (q.1, ι q.2))
  have h15 : w' = 0 := by
    have h16 : Q (G ((s, ι x), ambientVector ι x w) - (s, ι x)) = Q ((q.1, ι q.2) - (s, ι x)) :=
      h11
    rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right] at h16
    rw [← hL w', ← hw']
    exact h16
  rw [h15, map_zero, h14] at hw'
  rw [h14] at h13 ⊢
  exact congrArg (fun q : ℝ × M => (q.1, ι q.2)) (hG.eq_of_apply_eq_zero x (q := (_, _)) h13
    ((norm_snd_le _).trans_lt (hq.trans_le (min_le_left _ _))) hw')

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}

/-- The vectors at the critical points are combinations of the sections, with bounds. -/
theorem IsCriticalFamily.exists_forall_eq (hτ : IsCriticalFamily α J v e X τ)
    (hfin : (v.interior \ immersedPart v).Finite) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (η : v.Domain → ℝ × Space) (s : ℝ), 0 ≤ s →
        (∀ x ∈ v.interior \ immersedPart v, ‖η x‖ ≤ s) →
        ∃ (κ : EuclideanSpace ℝ (Fin k)) (U : v.Domain → ℂ), ‖κ‖ ≤ C * s ∧
          ∀ x ∈ v.interior \ immersedPart v, ‖U x‖ ≤ C * s ∧
            η x = complexLine α J (v.map x).2 (e x) (U x) + ∑ i, κ i • τ i x := by
  classical
  have : Finite ↥(v.interior \ immersedPart v) := hfin
  have := Fintype.ofFinite ↥(v.interior \ immersedPart v)
  let Λ : EuclideanSpace ℝ (Fin k) × (↥(v.interior \ immersedPart v) → ℂ) →ₗ[ℝ]
      ↥(v.interior \ immersedPart v) → ℝ × Space :=
    { toFun := fun p x => complexLine α J (v.map x).2 (e x) (p.2 x) + ∑ i, p.1 i • τ i x
      map_add' := fun p q => by
        funext x
        simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, PiLp.add_apply, map_add, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun c p => by
        funext x
        simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, PiLp.smul_apply, map_smul,
          smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, RingHom.id_apply] }
  have hΛ : Function.Surjective Λ := fun η => by
    obtain ⟨κ, f, h⟩ := hτ.exists_eq fun x =>
      if hx : x ∈ v.interior \ immersedPart v then η ⟨x, hx⟩ else 0
    refine ⟨(WithLp.toLp 2 κ, fun x => f x), funext fun x => ?_⟩
    have h1 := h x x.2
    rw [dif_pos x.2] at h1
    exact h1.symm
  obtain ⟨Q₀, hQ₀⟩ := Λ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hΛ)
  set Q := Q₀.toContinuousLinearMap
  refine ⟨‖Q‖, norm_nonneg Q, fun η s hs hη => ?_⟩
  set p := Q fun x => η x
  have hp : ‖p‖ ≤ ‖Q‖ * s := (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hs).2 fun x => hη x x.2) (norm_nonneg Q))
  refine ⟨p.1, fun x => if hx : x ∈ v.interior \ immersedPart v then p.2 ⟨x, hx⟩ else 0,
    (norm_fst_le p).trans hp, fun x hx => ?_⟩
  beta_reduce
  rw [dif_pos hx]
  refine ⟨(norm_le_pi_norm p.2 ⟨x, hx⟩).trans ((norm_snd_le p).trans hp), ?_⟩
  exact (congrFun (DFunLike.congr_fun hQ₀
    fun x : ↥(v.interior \ immersedPart v) => η x) ⟨x, hx⟩).symm

/-- **The values at the critical points**: near the curve every family of values is reached by a
motion. -/
theorem IsCriticalFamily.exists_apply_eq (hG : IsLineAddition ι E G P K ρ) (hE : IsLocalAddition E)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hτ : IsCriticalFamily α J v e X τ)
    (hfin : (v.interior \ immersedPart v).Finite) : ∃ C t : ℝ, 0 ≤ C ∧ 0 < t ∧
      ∀ (q : v.Domain → ℝ × M) (s : ℝ), 0 ≤ s → s < t → (∀ x ∈ v.interior \ immersedPart v,
        ‖((q x).1, ι (q x).2) - ambientCurve ι v x‖ ≤ s) →
        ∃ (κ : EuclideanSpace ℝ (Fin k)) (U : v.Domain → ℂ), ‖κ‖ ≤ C * s ∧
          ∀ x ∈ v.interior \ immersedPart v, ‖U x‖ ≤ C * s ∧ ((q x).1, ι (q x).2) =
            G (ambientCurve ι v x, ambientFrame ι α J v e x (U x) +
              ∑ i, κ i • ambientVector ι (v.map x).2 (τ i x)) := by
  obtain ⟨C, hC, h1⟩ := hτ.exists_forall_eq hfin
  choose C' t hC' ht h2 using fun x : v.Domain =>
    hG.exists_apply_eq hE hι2 (v.map x).1 (v.map x).2
  obtain ⟨C'', hC''⟩ := ((eventually_all_finite hfin).2 fun x _ =>
    eventually_ge_atTop (C' x)).exists
  obtain ⟨t', ht', ht''⟩ := (((eventually_all_finite hfin).2 fun x _ =>
    nhdsWithin_le_nhds (Iio_mem_nhds (ht x))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨C * |C''|, t', by positivity, ht'', fun q s hs hst hq => ?_⟩
  have h3 (x : v.Domain) : ∃ w : ℝ × Space, x ∈ v.interior \ immersedPart v → ‖w‖ ≤ |C''| * s ∧
      G (ambientCurve ι v x, ambientVector ι (v.map x).2 w) = ((q x).1, ι (q x).2) := by
    by_cases hx : x ∈ v.interior \ immersedPart v
    · obtain ⟨w, h3, h4⟩ := h2 x (q x) (((hq x hx).trans_lt hst).trans (ht' x hx))
      exact ⟨w, fun _ => ⟨h3.trans (mul_le_mul ((hC'' x hx).trans (le_abs_self _)) (hq x hx)
        (norm_nonneg _) (abs_nonneg _)), h4⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose η hη using h3
  obtain ⟨κ, U, h4, h5⟩ := h1 η (|C''| * s) (by positivity) fun x hx => (hη x hx).1
  refine ⟨κ, U, h4.trans_eq (mul_assoc _ _ _).symm, fun x hx =>
    ⟨(h5 x hx).1.trans_eq (mul_assoc _ _ _).symm, ?_⟩⟩
  rw [← (hη x hx).2, (h5 x hx).2, map_add, map_sum]
  simp only [map_smul]
  rfl

end FarFloer.Taubes
