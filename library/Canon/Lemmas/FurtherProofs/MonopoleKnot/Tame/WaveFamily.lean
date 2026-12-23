/-
Tame perturbations that vanish at the zeros of a function.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineTameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SecondOrder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveTangent

/-!
# Tame perturbations that vanish at the zeros of a function

Let `H` be a gauge invariant integral of cosines without negative values.  Its square times other
such integrals `f p` is again an integral of cosines.  The sums of countably many of them give a
family of tame perturbations that vanishes at the zeros of `H` with its first two derivatives.  If
the functions `f p` are waves, then a path of variations which is orthogonal to all perturbations is
tangent to the path of pairs modulo gauge where `H` does not vanish.

## Main results

* `FurtherProofs.MonopoleKnot.IsCosineFamily.exists_flat_tameFamily_of_mem`,
  `FurtherProofs.MonopoleKnot.IsCosineFamily.exists_flat_tameFamily`: the family.
* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_timeDeriv_add_of_fieldInner`: the paths.
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A dense sequence of points of a set. -/
theorem exists_seq_subset_closure {L : Type*} [PseudoMetricSpace L] [SecondCountableTopology L]
    {K : Set L} (hK : K.Nonempty) : ∃ p : ℕ → L, (∀ j, p j ∈ K) ∧ K ⊆ closure (range p) := by
  have : Nonempty K := hK.to_subtype
  refine ⟨fun j => TopologicalSpace.denseSeq K j, fun j => Subtype.coe_prop _, fun x hx => ?_⟩
  have h := TopologicalSpace.denseRange_denseSeq K ⟨x, hx⟩
  rwa [closure_subtype, ← range_comp] at h

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu

section Family

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  {H f : L → MonopoleFloer.Field Y → ℝ} (hH : IsCosineFamily e H) (hf : IsCosineFamily e f)
  (hHg : ∀ p, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H p (gaugeField he u g x) = H p x)
  (hfg : ∀ p, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f p (gaugeField he u g x) = f p x)
  (h0 : ∀ p x, IsSmoothField x → 0 ≤ H p x) {K : Set L} (hK : IsCompact K)
include hH hf hHg hfg h0 hK

/-- **Tame perturbations that vanish at the zeros of the functions `H p`** with their derivatives up
to the second order, with a parameter in `ℓ¹`, for a sequence of functions. -/
theorem IsCosineFamily.exists_flat_tameFamily_of_mem {p : ℕ → L} (hp : ∀ j, p j ∈ K) :
    ∃ Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1),
      (∀ j, IsGradientOf e (fun x => H (p j) x * H (p j) x * f (p j) x)
        (Q.map (lp.single 1 j 1))) ∧
      ∀ ε s x, (∀ j, ε j ≠ 0 → H (p j) = H s) → IsSmoothField x → H s x = 0 → ∀ m ≤ 2,
        ∀ hs : Fin m → MonopoleFloer.Field Y, (∀ i, IsSmoothField (hs i)) →
          fieldDerivative (Q.map ε) hs x = 0 := by
  obtain ⟨Q, hQ⟩ := ((hH.mul he hH).mul he hf).exists_tameFamily he hu hK hp
    fun j g hg x hx => by rw [hHg _ g hg x hx, hfg _ g hg x hx]
  refine ⟨Q, fun j => ?_, fun ε s x hε hx hx0 m hm hs hhs => ?_⟩
  · convert hQ (lp.single 1 j 1) using 2 with x
    refine .trans ?_ (tsum_eq_single j fun i hi => ?_).symm
    · rw [lp.single_apply_self, one_mul]
    · rw [lp.single_apply_ne _ _ _ hi, zero_mul]
  · obtain ⟨B, hB⟩ := hf.exists_abs_le
    refine fieldDerivative_eq_zero_of_isGradientOf he (Q.isTame ε).smooth (hQ ε) (fun z hz =>
      hH.contDiff he (contDiff_const (c := s)) hz) (h0 s) ⟨∑' j, |ε j| * B, fun x hx => ?_⟩ hx hx0
        hm hhs
    have hε' : Summable fun j => |ε j| := by simpa using (lp.memℓp ε).summable one_pos
    have h1 (j : ℕ) : ‖ε j * (H (p j) x * H (p j) x * f (p j) x)‖ ≤ |ε j| * B * H s x ^ 2 := by
      rcases eq_or_ne (ε j) 0 with h | h
      · simp [h]
      rw [hε j h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul_self, ← sq,
        mul_comm (H s x ^ 2), ← mul_assoc]
      gcongr
      exact hB _ _ hx
    rw [← tsum_mul_right]
    exact tsum_of_norm_bounded ((hε'.mul_right B).mul_right _).hasSum h1

end Family

variable {H : MonopoleFloer.Field Y → ℝ} (hH : IsCosineFamily e fun _ : ℝ × ℝ => H)
include hH

/-- **Tame perturbations that vanish at the zeros of `H`**, for a dense sequence of functions. -/
theorem IsCosineFamily.exists_flat_tameFamily {f : ℝ × ℝ → MonopoleFloer.Field Y → ℝ}
    (hf : IsCosineFamily e f)
    (hHg : ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → H (gaugeField he u g x) = H x)
    (hfg : ∀ p, ∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f p (gaugeField he u g x) = f p x)
    (h0 : ∀ x, IsSmoothField x → 0 ≤ H x) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hK0 : K.Nonempty) :
    ∃ (Q : TameFamily he u (lp (fun _ : ℕ => ℝ) 1)) (p : ℕ → ℝ × ℝ), K ⊆ closure (range p) ∧
      (∀ j, IsGradientOf e (fun x => H x * H x * f (p j) x) (Q.map (lp.single 1 j 1))) ∧
      ∀ ε x, IsSmoothField x → H x = 0 → ∀ m ≤ 2, ∀ hs : Fin m → MonopoleFloer.Field Y,
        (∀ i, IsSmoothField (hs i)) → fieldDerivative (Q.map ε) hs x = 0 := by
  obtain ⟨p, hp, hpK⟩ := exists_seq_subset_closure hK0
  obtain ⟨Q, hQ, hQ0⟩ := hH.exists_flat_tameFamily_of_mem he hu hf (fun _ => hHg) hfg (fun _ => h0)
    hK hp
  exact ⟨Q, p, hpK, hQ, fun ε x => hQ0 ε 0 x fun _ _ => rfl⟩

/-- **A path of variations which is orthogonal to the perturbations** is tangent to the path of
pairs modulo gauge, where the latter does not meet the zeros of `H`. -/
theorem PhaseAtlas.exists_eq_timeDeriv_add_of_fieldInner (P : PhaseAtlas e)
    (V : DenseCurve Y P.Test) {p : ℕ → ℝ × ℝ} (hp : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range p))
    {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : ∀ j, IsGradientOf e (fun x => H x * H x * P.wave he u V (p j) x) (q j))
    {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hw : IsSmoothFamily w)
    {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hzx : TendsToField e atBot z x) (hzy : TendsToField e atTop z y)
    (hi : Integrable fun t => H (z t) * fieldNorm e 0 (w t))
    (h : ∀ j, ∫ t, fieldInner e (q j (z t)) (w t) = 0)
    (hinj : ∀ s t, ∀ g ∈ gaugeGroup Y, z s = gaugeField he u g (z t) → s = t)
    (himm : ∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → timeDeriv 1 z t ≠ orbitDirection he u (z t) f)
    {t : ℝ} (h0 : (z t).2 ≠ 0) (hHt : H (z t) ≠ 0)
    (hends : ∀ g ∈ gaugeGroup Y, z t ≠ gaugeField he u g x ∧ z t ≠ gaugeField he u g y) :
    ∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      w t = r • timeDeriv 1 z t + orbitDirection he u (z t) f := by
  have hzs := fun t => isSmoothField_slice hz t
  have hws := fun t => isSmoothField_slice hw t
  have hHH := hH.mul he hH
  obtain ⟨R, hR⟩ := exists_forall_fieldNorm_le he hz hx hy hzx hzy 0
  obtain ⟨B, hB⟩ := hH.exists_abs_le
  obtain ⟨C, hC⟩ := hH.exists_abs_deriv_le he (isCompact_singleton (x := 0))
  obtain ⟨C', hC'⟩ := exists_mul_le he hz hR C
  have hd (t : ℝ) : deriv (fun a : ℝ => H (z t + a • w t) * H (z t + a • w t)) 0 =
      2 * H (z t) * deriv (fun a : ℝ => H (z t + a • w t)) 0 := by
    have h1 := (((hH.contDiff he (s := fun _ => 0) contDiff_const (isSmoothFamily_add_smul (hzs t)
      (hws t))).differentiable (by simp)) 0).hasDerivAt
    have h2 := (h1.fun_mul h1).deriv
    simp only [zero_smul, add_zero] at h2
    linear_combination h2
  have hi₁ : Integrable fun t => H (z t) * H (z t) * fieldNorm e 0 (w t) := by
    have h1 : Continuous fun t => H (z t) :=
      (hH.contDiff he (s := fun _ => 0) contDiff_const hz).continuous
    simpa only [mul_assoc] using
      hi.bdd_mul h1.aestronglyMeasurable (ae_of_all _ fun t => hB 0 _ (hzs t))
  have hi₂ : Integrable fun t => deriv (fun a : ℝ => H (z t + a • w t) * H (z t + a • w t)) 0 := by
    refine (hi.abs.const_mul (2 * C')).mono' ((hHH.continuous_deriv he hz hw).comp
      (Continuous.prodMk_left (0 : ℝ))).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h0 : |fieldNorm e 0 (w t)| = fieldNorm e 0 (w t) := abs_of_nonneg (Real.sqrt_nonneg _)
    rw [hd, norm_mul, norm_mul, Real.norm_ofNat, abs_mul, h0]
    have h1 := (hC 0 rfl _ _ (hzs t) (hws t)).trans (hC' t _ (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by rw [Real.norm_eq_abs]; ring)
  refine P.exists_eq_timeDeriv_add he hu hz V hHH hw hx hy hzx hzy hi₁ hi₂
    (P.integral_eq_zero_of_orthogonal he hHH hz hw hu V hx hy hzx hzy hi₁ hi₂ hp fun j =>
      (integral_congr_ae (ae_of_all _ fun t => ?_)).trans (h j)) hinj himm h0
        (mul_self_ne_zero.2 hHt) hends
  exact (hq j (z t) (w t) (hzs t) (hws t)).deriv

end FurtherProofs.MonopoleKnot
