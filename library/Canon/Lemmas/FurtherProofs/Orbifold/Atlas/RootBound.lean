/-
The derivatives of an equation on the branched double cover of another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverRoots

/-!
# Derivatives of equations on branched double covers

On the double cover which is branched along the zeros of an equation, each equation of the same
submanifold vanishes to second order.  So its derivatives are bounded by its square root.

## Main result

* `FurtherProofs.Orbifold.IsRootAt.exists_norm_frameDeriv_sq_le`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {y z : N} {ι : Type*} {X : ι → (z : N) → TangentSpace I z} {i : ι}

/-- The derivative of `a w²`. -/
private theorem frameDeriv_mul_sq {a w : N → ℂ} (ha : MDifferentiableAt I 𝓘(ℝ, ℂ) a z)
    (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w z) :
    MDifferentiableAt I 𝓘(ℝ, ℂ) (fun z => a z * w z ^ 2) z ∧
      frameDeriv X i (fun z => a z * w z ^ 2) z =
        w z * (2 * a z * frameDeriv X i w z + frameDeriv X i a z * w z) := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun z => w z * w z) z :=
    (hw.hasMFDerivAt.mul' hw.hasMFDerivAt).mdifferentiableAt
  simp only [sq]
  refine ⟨(ha.hasMFDerivAt.mul' h1.hasMFDerivAt).mdifferentiableAt, ?_⟩
  rw [frameDeriv_fun_mul X i ha h1, frameDeriv_fun_mul X i hw hw]
  ring

/-- The derivative of `a w² + b w̄²` is bounded by `w`. -/
private theorem norm_frameDeriv_le {a b w k : N → ℂ} (ha : MDifferentiableAt I 𝓘(ℝ, ℂ) a z)
    (hb : MDifferentiableAt I 𝓘(ℝ, ℂ) b z) (hw : MDifferentiableAt I 𝓘(ℝ, ℂ) w z)
    (hk : k =ᶠ[𝓝 z] fun z => a z * w z ^ 2 + b z * conj (w z) ^ 2) :
    ‖frameDeriv X i k z‖ ≤ ‖w z‖ * (2 * (‖a z‖ + ‖b z‖) * ‖frameDeriv X i w z‖ +
      (‖frameDeriv X i a z‖ + ‖frameDeriv X i b z‖) * ‖w z‖) := by
  have hc : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun z => conj (w z)) z :=
    (Complex.conjCLE.hasFDerivAt.hasMFDerivAt.comp z hw.hasMFDerivAt).mdifferentiableAt
  have h1 : frameDeriv X i (fun z => conj (w z)) z = conj (frameDeriv X i w z) :=
    frameDeriv_clm_apply X i Complex.conjCLE.toContinuousLinearMap hw
  obtain ⟨h2, h3⟩ := frameDeriv_mul_sq (X := X) (i := i) ha hw
  obtain ⟨h4, h5⟩ := frameDeriv_mul_sq (X := X) (i := i) hb hc
  have h6 : frameDeriv X i k z = _ := (congrArg (fun L : TangentSpace I z →L[ℝ] ℂ => L (X i z))
    hk.mfderiv_eq).trans (frameDeriv_fun_add X i h2 h4)
  rw [h6, h3, h5, h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans_eq ?_
  simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M] {f g : M → ℂ}
  {x : M} [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M] {p : N → M} {w : N → ℂ}
  [IsManifold I ∞ N]

/-- **The derivatives of a second equation** on the branched double cover are bounded by its square
root. -/
theorem IsRootAt.exists_norm_frameDeriv_sq_le (h : IsRootAt I J p f w y)
    (hX : ContMDiffAt I I.tangent ∞ (fun z => (⟨z, X i z⟩ : TangentBundle I N)) y)
    (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x)
    (hfs : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y)))
    (hg : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x)
    (hgs : g (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) g (p y)))
    (h0 : ∀ᶠ x in 𝓝 (p y), f x = 0 ↔ g x = 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, ‖frameDeriv X i (g ∘ p) z‖ ^ 2 ≤ C * ‖g (p z)‖ := by
  have hp := h.eventually_contMDiffAt_proj.self_of_nhds
  have hX' {a : N → ℂ} (ha : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y) : ContinuousAt (frameDeriv X i a) y :=
    (InstantonKnot.contMDiffAt_frameDeriv hX ha).continuousAt
  have hk : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g ∘ p) y := hg.self_of_nhds.comp y hp
  obtain hgy | hgy := eq_or_ne (g (p y)) 0
  · have hfy := h0.self_of_nhds.2 hgy
    obtain ⟨α, β, h1, h2⟩ := exists_eq_mul_add_mul_conj hg hf (hfs hfy) (h0.mono fun x hx => hx.1)
    obtain ⟨hα, hβ⟩ := h1.self_of_nhds
    have h3 := norm_ne_norm (hα.mdifferentiableAt (by simp)) (hβ.mdifferentiableAt (by simp))
      (hf.self_of_nhds.mdifferentiableAt (by simp)) hfy h2 (hgs hgy)
    have ha := hα.comp y hp
    have hb := hβ.comp y hp
    have hw := h.eventually_contMDiffAt.self_of_nhds
    set m : N → ℝ := fun z => 2 * (‖α (p z)‖ + ‖β (p z)‖) * ‖frameDeriv X i w z‖ +
      (‖frameDeriv X i (α ∘ p) z‖ + ‖frameDeriv X i (β ∘ p) z‖) * ‖w z‖
    have hm : ContinuousAt m y := ((continuousAt_const.mul
      (ha.continuousAt.norm.add hb.continuousAt.norm)).mul (hX' hw).norm).add
        (((hX' ha).norm.add (hX' hb).norm).mul hw.continuousAt.norm)
    set δ := |‖α (p y)‖ - ‖β (p y)‖|
    have hδ : 0 < δ := abs_pos.2 (sub_ne_zero.2 h3)
    have h4 := (ha.continuousAt.norm.sub hb.continuousAt.norm).abs.eventually_const_lt
      (half_lt_self hδ)
    have h5 : ∀ᶠ z in 𝓝 y, g (p z) = α (p z) * w z ^ 2 + β (p z) * conj (w z) ^ 2 := by
      filter_upwards [hp.continuousAt.eventually h2, h.eventually_sq] with z h5 h6
      rw [h5, ← h6, map_pow]
    refine ⟨(m y + 1) ^ 2 / (δ / 2), ?_⟩
    filter_upwards [h4, h5.eventually_nhds, hm.eventually_lt_const (lt_add_one _),
      hp.continuousAt.eventually h1, h.eventually_contMDiffAt, h.eventually_contMDiffAt_proj]
      with z h6 h7 h8 h9 h10 h11
    have h12 : ‖frameDeriv X i (g ∘ p) z‖ ≤ ‖w z‖ * m z :=
      norm_frameDeriv_le ((h9.1.comp z h11).mdifferentiableAt (by simp))
        ((h9.2.comp z h11).mdifferentiableAt (by simp)) (h10.mdifferentiableAt (by simp)) h7
    have h13 : δ / 2 * ‖w z‖ ^ 2 ≤ ‖g (p z)‖ := by
      have h14 := abs_norm_sub_norm_le (α (p z) * w z ^ 2) (-(β (p z) * conj (w z) ^ 2))
      rw [sub_neg_eq_add, ← h7.self_of_nhds, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_conj, ← sub_mul, abs_mul, abs_pow, abs_norm] at h14
      exact (mul_le_mul_of_nonneg_right h6.le (by positivity)).trans h14
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hδ)]
    calc ‖frameDeriv X i (g ∘ p) z‖ ^ 2 * (δ / 2) ≤ (‖w z‖ * (m y + 1)) ^ 2 * (δ / 2) := by
          gcongr
          exact h12.trans (by gcongr)
      _ = (m y + 1) ^ 2 * (δ / 2 * ‖w z‖ ^ 2) := by ring
      _ ≤ (m y + 1) ^ 2 * ‖g (p z)‖ := by gcongr
  · have h1 := norm_pos_iff.2 hgy
    refine ⟨(‖frameDeriv X i (g ∘ p) y‖ + 1) ^ 2 / (‖g (p y)‖ / 2), ?_⟩
    filter_upwards [hk.continuousAt.norm.eventually_const_lt (half_lt_self h1),
      (hX' hk).norm.eventually_lt_const (lt_add_one _)] with z h2 h3
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos h1)]
    gcongr
    exact h2.le

end FurtherProofs.Orbifold
