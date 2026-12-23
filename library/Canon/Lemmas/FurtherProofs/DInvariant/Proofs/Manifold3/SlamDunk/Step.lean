import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.LinkingDeterminant
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SlamDunk.Exchange

/-!
# Meridians and rational coefficients

For links of space, seen in the 3-sphere, with zero-framed tubes: the coefficient `(a c - d) / c`
on a component may be traded for `a / 1` on it and `c / d` on a meridian, also after an isotopy,
and integral coefficients give the surgery on the framed link.
-/

open scoped Manifold ContDiff

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

variable {n : ℕ} {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- In the sphere, a zero-framed surgery with coefficient `(a c - d) / c` at `j` is one on the
link with a meridian of `j` added, `a / 1` at `j` and `c / d` at the meridian. -/
theorem IsOrientedDehnSurgery.exists_of_isZeroFramed_slamDunk
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (hT : T.IsZeroFramed)
    (j : Fin n) {a c d : ℤ} (hp : p j = a * c - d) (hq : q j = c)
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (hL : ∀ i t, L' (Fin.castSucc i) t = L i t)
    (hm : ∀ t : ℝ, L' (Fin.last n) t = T j (0, Complex.exp (t * Complex.I) / 2)) :
    ∃ T' : Knot.Tube L', T'.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T'
        (Fin.snoc (Function.update p j a) c) (Fin.snoc (Function.update q j 1) d) oM := by
  obtain ⟨T', hT', ⟨θ₀, z₀, -, hpar⟩, hs⟩ := h.exists_slamDunk j hp hq hL hm
  refine ⟨T', ?_, hs⟩
  rw [Knot.Tube.isZeroFramed_iff_sphereLinkingNumber_corePair] at hT ⊢
  refine Fin.lastCases ?_ (fun i => ?_)
  · set P := T'.corePair (Fin.last n)
    have hcore : ∀ t : ℝ, P 0 t = T j (0, Complex.exp (t * Complex.I) / 2) := fun t =>
      (T'.corePair_zero _ t).trans (hm t)
    have hpar' : ∀ t : ℝ, P 1 t = T j (θ₀, z₀ * Complex.exp (t * Complex.I)) := fun t =>
      (T'.corePair_one _ t).trans (hpar t)
    have hcd : ∀ (θ : ℝ) (z : ℂ),
        ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : ℂ => T j (θ, z * w) := fun θ z =>
      (T.contMDiff_self j).comp
        (show ContDiff ℝ ∞ fun w : ℂ => (θ, z * w) from
          contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contMDiff
    rcases lt_or_ge ‖z₀‖ (1 / 2) with hz | hz
    · refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc P 0 1 (hcd θ₀ z₀)
        (fun t => (hpar' t).symm) fun w hw => ?_
      rintro ⟨t, ht⟩
      rw [hcore] at ht
      have h1 := congrArg (fun v : ℂ => ‖v‖) (T.injective ht).2.1
      simp only [norm_div, Complex.norm_exp_ofReal_mul_I, norm_mul, RCLike.norm_ofNat] at h1
      have h2 : ‖w‖ ≤ 1 := by simpa using hw
      nlinarith [norm_nonneg z₀, norm_nonneg w]
    · rw [Knot.Link.sphereLinkingNumber_symm]
      refine Knot.Link.sphereLinkingNumber_eq_zero_of_disc P 1 0 (hcd 0 (1 / 2))
        (fun t => by rw [hcore]; congr 2; ring) fun w hw => ?_
      rintro ⟨t, ht⟩
      rw [hpar'] at ht
      have h1 := congrArg (fun v : ℂ => ‖v‖) (T.injective ht).2.1
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, one_div, norm_inv,
        RCLike.norm_ofNat] at h1
      have h2 : ‖w‖ ≤ 1 := by simpa using hw
      have hw1 : ‖w‖ = 1 := by linarith
      have h4 : P 1 t = P 0 (Complex.arg w) := by
        rw [hpar', ht, hcore]
        congr 2
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw1]
        simp only [Complex.ofReal_one, one_mul]
        ring
      exact absurd (P.injective h4).1 (by decide)
  · have hS : ∀ i, 0 ≤ Pi.single (M := fun _ => ℝ) j 16 i := fun i => by
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    rw [show T'.corePair (Fin.castSucc i) = (T.squash _ hS).corePair i from
      Knot.Link.ext fun k t => hT' i t _]
    rw [Knot.Tube.sphereLinkingNumber_corePair_squash]
    exact hT i

end FurtherProofs.DInvariant.Manifold3

end
