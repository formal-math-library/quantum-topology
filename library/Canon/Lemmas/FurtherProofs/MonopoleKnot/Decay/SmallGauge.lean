/-
Gauge transformations near the identity remove the part of a variation along the gauge orbit.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.TameEstimates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms

/-!
# Gauge transformations near the identity

In the orders from the second on the Sobolev norms on a closed three-manifold are those of an
algebra, so sine and cosine of a small function are its Taylor polynomials up to terms of higher
order.  Hence a gauge transformation near the identity moves a pair along its orbit, up to terms of
second order.

## Main results

* `FurtherProofs.MonopoleKnot.exists_jetNorm_cos_sin_le`: sine and cosine of a small function.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_gaugeField_sub_le`: the part of a variation along
  the orbit is removed.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Sine and its argument. -/
theorem abs_sin_sub_le {t : ℝ} (ht : |t| ≤ 1) : |Real.sin t - t| ≤ |t| * |t| := by
  have key : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → |Real.sin t - t| ≤ t * t := fun h0 h1 => by
    rw [abs_le]
    constructor
    · nlinarith [Real.sin_ge_sub_cube h0, mul_nonneg h0 h0, pow_nonneg h0 3]
    · nlinarith [Real.sin_le h0]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact key h ht
  · rw [abs_of_nonpos h] at ht ⊢
    have := key (neg_nonneg.2 h) ht
    rwa [Real.sin_neg, ← neg_sub', abs_neg] at this

/-- Cosine and one. -/
theorem abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ |t| * |t| := by
  rw [abs_mul_abs_self, abs_of_nonpos (by linarith [Real.cos_le_one t])]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := t), mul_self_nonneg t]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- **Sine and cosine of a small function** up to terms of second order. -/
theorem exists_jetNorm_cos_sin_le [ConnectedSpace Y] {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → jetNorm e (k + 1) f ≤ δ →
      jetNorm e k (fun y => Real.cos (f y) - 1) + jetNorm e k (fun y => Real.sin (f y) - f y) ≤
        C * jetNorm e (k + 1) f ^ 2 := by
  obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le he finrank_euclideanSpace_fin
    (ContinuousLinearMap.mul ℝ ℝ) k hk
  obtain ⟨S, hS0, hS⟩ := exists_norm_le_jetNorm (V := ℝ) he finrank_euclideanSpace_fin
  refine ⟨1 / (6 * P + S + 1), by positivity, 4 * S + 6 * P, by positivity, fun f hf hδ => ?_⟩
  set N := jetNorm e (k + 1) f with hN
  have hN0 : 0 ≤ N := jetNorm_nonneg _ _
  have hδ1 : N * (6 * P + S + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 hδ
  have hfS : ∀ y, |f y| ≤ S * N := fun y => (hS f hf y).trans
    (mul_le_mul_of_nonneg_left (jetNorm_mono (by omega) f) hS0)
  have hf1 : ∀ y, |f y| ≤ 1 := fun y => (hfS y).trans (by nlinarith [mul_nonneg hN0 hP0])
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.cos (f y) - 1 :=
    (Real.contDiff_cos.sub contDiff_const).comp_contMDiff hf
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (f y) - f y :=
    (Real.contDiff_sin.sub contDiff_id).comp_contMDiff hf
  have hm : ∀ g : Y → ℝ, (∀ y, |g y| ≤ |f y| * |f y|) → meanNorm e g ≤ S * N ^ 2 := fun g hg => by
    refine (meanNorm_le_mul he hf.continuous (mul_nonneg hS0 hN0) fun y => (hg y).trans
      (mul_le_mul_of_nonneg_right (hfS y) (abs_nonneg _))).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm _ _) (mul_nonneg hS0 hN0)
  have hd : ∀ i, jetNorm e k (frameDeriv e i f) ≤ N := jetNorm_frameDeriv_le k f
  have hfi := fun i => contMDiff_frameDeriv' he i hf
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set A := jetNorm e (m + 1) fun y => Real.cos (f y) - 1
  set D := jetNorm e (m + 1) fun y => Real.sin (f y) - f y
  have hA0 : 0 ≤ A := jetNorm_nonneg _ _
  have hD0 : 0 ≤ D := jetNorm_nonneg _ _
  have hmul : ∀ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ i,
      jetNorm e m (fun y => g y * frameDeriv e i f y) ≤ P * (jetNorm e (m + 1) g * N) :=
    fun g hg i => (jetNorm_mono m.le_succ _).trans ((hP g hg _ (hfi i)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd i) (jetNorm_nonneg _ _)) hP0))
  have hF : ∀ {F : ℝ → ℝ} {F' : ℝ} {y : Y}, HasDerivAt F F' (f y) → ∀ i,
      frameDeriv e i (fun y => F (f y)) y = F' * frameDeriv e i f y := fun {F F' y} hF i => by
    have h := (hF.hasFDerivAt.hasMFDerivAt.comp y
      (hf.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt).mfderiv
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y)) h).trans (mul_comm _ _)
  have hcos : ∀ i, frameDeriv e i (fun y => Real.cos (f y) - 1) =
      fun y => (-Real.sin (f y)) * frameDeriv e i f y := fun i => funext fun y =>
    hF ((Real.hasDerivAt_cos (f y)).sub_const 1) i
  have hsin : ∀ i, frameDeriv e i (fun y => Real.sin (f y) - f y) =
      fun y => (Real.cos (f y) - 1) * frameDeriv e i f y := fun i => funext fun y =>
    hF ((Real.hasDerivAt_sin (f y)).sub (hasDerivAt_id _)) i
  have hsf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (f y) :=
    Real.contDiff_sin.comp_contMDiff hf
  have h1 : jetNorm e (m + 1) (fun y => -Real.sin (f y)) ≤ D + N := by
    have h := jetNorm_add_le he (m + 1) hs hf
    rw [show (fun y => Real.sin (f y) - f y) + f = fun y => Real.sin (f y) from
      funext fun y => sub_add_cancel _ _] at h
    have h' := jetNorm_clm_le he (-ContinuousLinearMap.id ℝ ℝ) (m + 1) hsf
    rw [norm_neg, ContinuousLinearMap.norm_id, one_mul] at h'
    exact h'.trans (h.trans (add_le_add le_rfl (jetNorm_mono (m + 1).le_succ f)))
  have hsum : ∀ {g u : Y → ℝ} {K : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → jetNorm e (m + 1) g ≤ K →
      (∀ y, |u y| ≤ |f y| * |f y|) → (∀ i, frameDeriv e i u = fun y => g y * frameDeriv e i f y) →
        jetNorm e (m + 1) u ≤ S * N ^ 2 + 3 * (P * (K * N)) := fun {g u K} hg hK hu hd => by
    refine (add_le_add (hm _ hu) (Finset.sum_le_sum (g := fun _ => P * (K * N))
      fun i _ => ?_)).trans_eq (by simp)
    rw [hd]
    exact (hmul g hg i).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hN0) hP0)
  have hA : A ≤ S * N ^ 2 + 3 * (P * ((D + N) * N)) :=
    hsum hsf.neg h1 (fun y => abs_cos_sub_one_le _) hcos
  have hD : D ≤ S * N ^ 2 + 3 * (P * (A * N)) :=
    hsum hc le_rfl (fun y => abs_sin_sub_le (hf1 y)) hsin
  have h2 : 3 * P * N ≤ 1 / 2 := by nlinarith [mul_nonneg hN0 hS0]
  nlinarith [mul_le_mul_of_nonneg_right h2 (add_nonneg hA0 hD0)]

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}

/-- A variation is removed by the gauge transformation with its part along the orbit, up to terms of
second order. -/
theorem exists_fieldNorm_gaugeField_sub_le [ConnectedSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hx : IsSmoothField x) {k : ℕ}
    (hk : 2 ≤ k) : ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : MonopoleFloer.Field Y) (f : Y → ℝ),
      IsSmoothField v → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → jetNorm e (k + 1) f ≤ δ →
        fieldNorm e k (gaugeField he u (fun y => Complex.exp ((-1 * f y : ℝ) * Complex.I))
          (x + (orbitDirection he u x f + v)) - x - v) ≤ C * jetNorm e (k + 1) f *
            (jetNorm e (k + 1) f + fieldNorm e k (orbitDirection he u x f + v)) := by
  obtain ⟨δ, hδ, B, hB0, hB⟩ := exists_jetNorm_cos_sin_le he hk
  obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le he finrank_euclideanSpace_fin
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) k hk
  set J : Y → ℍ[ℝ] → ℍ[ℝ] := fun y => spinorSMul (direction he u y) Complex.I with hJ
  have hJs : ∀ φ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => J y (φ y) := fun φ hφ =>
    contMDiff_spinorSMul hn contMDiff_const hφ
  obtain ⟨Q, hQ0, hQ⟩ : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ φ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      jetNorm e k (fun y => J y (φ y)) ≤ Q * jetNorm e k φ := by
    obtain ⟨Q, hQ0, hQ⟩ := exists_jetNorm_clm_le he k (Z := fun y =>
      (-(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ∘L imQCLM) (direction he u y))
        ((-(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip ∘L imQCLM).contMDiff.comp hn)
    refine ⟨Q, hQ0, fun φ hφ => ?_⟩
    convert hQ φ hφ using 3 with y
    simp [hJ, spinorSMul, imQCLM_apply]
  set X := jetNorm e k x.2
  have hX0 : 0 ≤ X := jetNorm_nonneg _ _
  refine ⟨min δ 1, lt_min hδ one_pos, (k + 1) * (P * (B * X * (1 + Q) + 2 ^ k * (B + (B + 1) * Q))),
    by positivity, fun v f hv hf hfδ => ?_⟩
  set h := orbitDirection he u x f + v with hh
  set N := jetNorm e (k + 1) f
  have hN0 : 0 ≤ N := jetNorm_nonneg _ _
  have hN1 : N ≤ 1 := hfδ.trans (min_le_right _ _)
  have ho := isSmoothField_orbitDirection hf hn hx
  have hhs : IsSmoothField h := ⟨ho.1.add hv.1, ho.2.add hv.2⟩
  set H := fieldNorm e k h
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.cos (f y) - 1 :=
    (Real.contDiff_cos.sub contDiff_const).comp_contMDiff hf
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (f y) - f y :=
    (Real.contDiff_sin.sub contDiff_id).comp_contMDiff hf
  have hsf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (f y) :=
    Real.contDiff_sin.comp_contMDiff hf
  have hR : gaugeField he u (fun y => Complex.exp ((-1 * f y : ℝ) * Complex.I)) (x + h) - x - v =
      (0, (fun y => (Real.cos (f y) - 1) • (x.2 + h.2) y) -
        (fun y => (Real.sin (f y) - f y) • J y (x.2 y)) -
          fun y => Real.sin (f y) • J y (h.2 y)) := by
    rw [gaugeField_exp hf]
    refine Prod.ext (funext fun y => funext fun j => ?_) (funext fun y => ?_)
    · simp [orbitPath, hh, orbitDirection]
      ring
    · have h1 : J y (x.2 y + h.2 y) = J y (x.2 y) + J y (h.2 y) := by
        simp only [hJ, spinorSMul, add_mul]
      have h2 : h.2 y = f y • J y (x.2 y) + v.2 y := rfl
      show Real.cos (-1 * f y) • (x.2 y + h.2 y) + Real.sin (-1 * f y) • J y (x.2 y + h.2 y) -
        x.2 y - v.2 y = (Real.cos (f y) - 1) • (x.2 y + h.2 y) -
          (Real.sin (f y) - f y) • J y (x.2 y) - Real.sin (f y) • J y (h.2 y)
      rw [h1, neg_one_mul, Real.cos_neg, Real.sin_neg, eq_sub_of_add_eq' h2.symm]
      module
  set r₁ : Y → ℍ[ℝ] := fun y => (Real.cos (f y) - 1) • (x.2 + h.2) y
  set r₂ : Y → ℍ[ℝ] := fun y => (Real.sin (f y) - f y) • J y (x.2 y)
  set r₃ : Y → ℍ[ℝ] := fun y => Real.sin (f y) • J y (h.2 y)
  have hxh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (x.2 + h.2) := hx.2.add hhs.2
  have s1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ r₁ := hc.smul hxh
  have s2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ r₂ := hs.smul (hJs _ hx.2)
  have s3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ r₃ := hsf.smul (hJs _ hhs.2)
  have h2 : jetNorm e k h.2 ≤ 2 ^ k * H := (jetNorm_component_le he hhs k).1
  have b := hB f hf (hfδ.trans (min_le_left _ _))
  have b1 := (le_add_of_nonneg_right (jetNorm_nonneg _ _)).trans b
  have b2 := (le_add_of_nonneg_left (jetNorm_nonneg _ _)).trans b
  have hN2 : N ^ 2 ≤ N := by nlinarith
  have b3 : jetNorm e k (fun y => Real.sin (f y)) ≤ (B + 1) * N := by
    have h := jetNorm_add_le he k hs hf
    rw [show (fun y => Real.sin (f y) - f y) + f = fun y => Real.sin (f y) from
      funext fun y => sub_add_cancel _ _] at h
    have h' : jetNorm e k f ≤ N := jetNorm_mono k.le_succ f
    nlinarith
  have c1 : jetNorm e k r₁ ≤ P * (B * N ^ 2 * (X + 2 ^ k * H)) :=
    (hP _ hc _ hxh).trans (mul_le_mul_of_nonneg_left (mul_le_mul b1
      ((jetNorm_add_le he k hx.2 hhs.2).trans (add_le_add le_rfl h2)) (jetNorm_nonneg _ _)
        (by positivity)) hP0)
  have c2 : jetNorm e k r₂ ≤ P * (B * N ^ 2 * (Q * X)) :=
    (hP _ hs _ (hJs _ hx.2)).trans (mul_le_mul_of_nonneg_left (mul_le_mul b2 (hQ _ hx.2)
      (jetNorm_nonneg _ _) (by positivity)) hP0)
  have c3 : jetNorm e k r₃ ≤ P * ((B + 1) * N * (Q * (2 ^ k * H))) :=
    (hP _ hsf _ (hJs _ hhs.2)).trans (mul_le_mul_of_nonneg_left (mul_le_mul b3
      ((hQ _ hhs.2).trans (mul_le_mul_of_nonneg_left h2 hQ0)) (jetNorm_nonneg _ _)
        (by positivity)) hP0)
  have h0 : jetNorm e k (fun _ : Y => (0 : ℝ)) ≤ 0 := by
    simpa using jetNorm_clm_le he (0 : ℝ →L[ℝ] ℝ) k hf
  rw [hR, mul_assoc, mul_assoc (k + 1 : ℝ)]
  refine (fieldNorm_le_jetNorm he ⟨contMDiff_const, (s1.sub s2).sub s3⟩ k).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have d1 := (jetNorm_sub_le he k (s1.sub s2) s3).trans
    (add_le_add (jetNorm_sub_le he k s1 s2) le_rfl)
  have d2 : ∑ i : Fin 3, jetNorm e k (fun p => (0 : Y → Fin 3 → ℝ) p i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => h0
  have e1 : B * N ^ 2 * (X + 2 ^ k * H) + B * N ^ 2 * (Q * X) + (B + 1) * N * (Q * (2 ^ k * H)) ≤
      (B * X * (1 + Q) + 2 ^ k * (B + (B + 1) * Q)) * (N * (N + H)) := by
    have e2 : B * 2 ^ k * H * N ^ 2 ≤ B * 2 ^ k * H * N :=
      mul_le_mul_of_nonneg_left hN2 (by positivity)
    have e3 : 0 ≤ B * X * (1 + Q) * (N * H) := by positivity
    have e4 : 0 ≤ 2 ^ k * (B + (B + 1) * Q) * (N * N) := by positivity
    nlinarith
  refine (add_le_add d1 d2).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left e1 hP0]

end FurtherProofs.MonopoleKnot
