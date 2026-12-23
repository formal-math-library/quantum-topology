/-
The holonomies of a flat connection round the orbits of a motion which ends in the group of a twist.
-/
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.OrbitHolonomy

/-!
# Holonomies round circles

Let a motion of an open part of a framed manifold lead after the time one to an element `g` of the
group of a twist.  If a connection is flat on this part, then its holonomies round the orbits are a
parallel section of the twisted bundle.  If some element of the group anticommutes with `g` in the
twist, the values of this section are imaginary.  The twisted functions which are nearly parallel
along the orbits nearly commute with it.

## Main results

* `FurtherProofs.PropertyP.exists_parallel_of_velocity`: the parallel section.
* `FurtherProofs.PropertyP.exists_parallel_of_motion`: motions along a field of the frame.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **The parallel section of a circle.**  The motion `Θ` ends in an element `g` of the group, which
anticommutes with `h` in the twist.  The functions `c` are the components of its velocity. -/
theorem exists_parallel_of_velocity (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O) (hOG : ∀ (k : G), ∀ x ∈ O, k • x ∈ O)
    {Θ : ℝ → M → M} {c : ι → M → ℝ} {g h : G}
    (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O))
    (hΘO : ∀ s, ∀ x ∈ O, Θ s x ∈ O) (h0 : ∀ x ∈ O, Θ 0 x = x) (h1 : ∀ x ∈ O, Θ 1 x = g • x)
    (hΘG : ∀ (k : G) s, ∀ x ∈ O, Θ s (k • x) = k • Θ s x)
    (hv : ∀ s, ∀ x ∈ O,
      mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = ∑ k, c k (Θ s x) • e k (Θ s x))
    (hgh : q h * q g = -(q g * q h)) {B : ι → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (hF : ∀ x ∈ O, ∀ i j, curvature he B i j x = 0) :
    ∃ n : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ n O ∧ (∀ x ∈ O, n x * n x = -1) ∧
      (∀ x ∈ O, ∀ i, covDeriv e B n i x = 0) ∧
      (∀ (k : G) (ε : ℝ), q k * q g = ε • (q g * q k) →
        ∀ x ∈ O, n (k • x) = ε • (q k * n x * (q k)⁻¹)) ∧
      ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        (∀ x, f (g • x) = q g * f x * (q g)⁻¹) → ∀ x ∈ O, ‖f x - n x * f x * (n x)⁻¹‖ ≤
          ∫ s in (0 : ℝ)..1, ‖∑ k, c k (Θ s x) • covDeriv e B f k (Θ s x)‖ := by
  obtain ⟨n, hn, hn1, hcov, hnk, hf⟩ := exists_holonomy_of_velocity he ht hO hΘ h0 h1 hΘG hv hB
  have hcov0 : ∀ x ∈ O, ∀ i, covDeriv e B n i x = 0 := fun x hx i => by
    refine norm_le_zero_iff.1 ((hcov x hx i).trans_eq ?_)
    simp [orbitCurvature, hF _ (hΘO _ x hx)]
  have hre : ∀ x ∈ O, (n x).re = 0 := fun x hx => by
    have h2 : ∀ y ∈ O, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) n y := fun y hy =>
      (hn.contMDiffAt (hO.mem_nhds hy)).mdifferentiableAt (by simp)
    have h3 := eq_of_mfderiv_eq_zero_of_isPreconnected (I := I) hO hOc
      (s := fun x => realPart (n x))
      (fun y hy => realPart.differentiableAt.mdifferentiableAt.comp y (h2 y hy))
      (fun y hy => ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ y)).ext fun i => by
        rw [he.toBasisAt_coe]
        refine (frameDeriv_clm_apply e i realPart (h2 y hy)).trans ?_
        rw [eq_neg_of_add_eq_zero_left (hcov0 y hy i), Ring.lie_def, realPart_apply,
          Quaternion.re_neg, Quaternion.re_sub, re_mul_comm, sub_self, neg_zero]
        rfl)) hx (hOG h x hx)
    have h4 := congrArg QuaternionAlgebra.re (hnk h (-1) (by rw [hgh, neg_one_smul]) x hx)
    rw [neg_one_smul, Quaternion.re_neg, re_mul_comm, inv_mul_cancel_left₀ (ht.ne_zero h)] at h4
    have h5 : (n x).re = (n (h • x)).re := h3
    linarith
  refine ⟨n, hn, fun x hx => ?_, hcov0, hnk, hf⟩
  have h2 := Quaternion.self_mul_star (n x)
  rw [Quaternion.star_eq_neg.2 (hre x hx), Quaternion.normSq_eq_norm_mul_self, hn1 x hx, mul_neg,
    mul_one, Quaternion.coe_one] at h2
  exact neg_eq_iff_eq_neg.1 h2

/-- **The parallel section of a circle** which is tangent to the field `p` of the frame. -/
theorem exists_parallel_of_motion (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O) (hOG : ∀ (k : G), ∀ x ∈ O, k • x ∈ O)
    {Θ : ℝ → M → M} {p : ι} {ℓ : ℝ} {g h : G}
    (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O))
    (hΘO : ∀ s, ∀ x ∈ O, Θ s x ∈ O) (h0 : ∀ x ∈ O, Θ 0 x = x) (h1 : ∀ x ∈ O, Θ 1 x = g • x)
    (hΘG : ∀ (k : G) s, ∀ x ∈ O, Θ s (k • x) = k • Θ s x)
    (hv : ∀ s, ∀ x ∈ O, mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = ℓ • e p (Θ s x))
    (hgh : q h * q g = -(q g * q h)) {B : ι → M → ℍ[ℝ]} (hB : IsConnection I q B)
    (hF : ∀ x ∈ O, ∀ i j, curvature he B i j x = 0) :
    ∃ n : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ n O ∧ (∀ x ∈ O, n x * n x = -1) ∧
      (∀ x ∈ O, ∀ i, covDeriv e B n i x = 0) ∧
      (∀ (k : G) (ε : ℝ), q k * q g = ε • (q g * q k) →
        ∀ x ∈ O, n (k • x) = ε • (q k * n x * (q k)⁻¹)) ∧
      ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        (∀ x, f (g • x) = q g * f x * (q g)⁻¹) → ∀ x ∈ O, ‖f x - n x * f x * (n x)⁻¹‖ ≤
          |ℓ| * ∫ s in (0 : ℝ)..1, ‖covDeriv e B f p (Θ s x)‖ := by
  classical
  obtain ⟨n, h2, h3, h4, h5, h6⟩ := exists_parallel_of_velocity
    (c := fun k _ => if k = p then ℓ else 0) he ht hO hOc hOG hΘ hΘO h0 h1 hΘG
      (fun s x hx => by simp [hv s x hx, ite_smul]) hgh hB hF
  refine ⟨n, h2, h3, h4, h5, fun f hf hfg x hx => (h6 f hf hfg x hx).trans_eq ?_⟩
  simp [ite_smul, norm_smul]

end FurtherProofs.PropertyP
