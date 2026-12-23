/-
The surface shifted to where the crossing function of a slab vanishes.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Slab
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabBlend
import Canon.Lemmas.Sutured.Decomposition.FibreGerm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The surface of a slab's crossing function

On the closed slab the crossing function `s + c g` is not positive on the side `-c`, not negative
on the side `c` and increases along every fibre, as `c ∂g/∂s` is small.  With the cutoff of the
slab it extends to a motion along the fibres, and the surface moved by the inverse motion is where
the function vanishes.  It has the same decomposition and the same outer structures, as it keeps
its points on the sutures, where `g = 0`.

## Main results

* `FarFloer.Sutured.exists_saturation`: a coordinate that is constant far out.
* `FarFloer.Sutured.exists_slabShift`: the shifted surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured MeasureTheory

noncomputable section

namespace FarFloer.Sutured

/-- Some smooth function is the identity on `[-1, 1]`, bounded by two and has its derivative
between zero and one. -/
theorem exists_saturation : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, |t| ≤ 1 → k t = t) ∧
    (∀ t, |k t| ≤ 2) ∧ ∀ t, deriv k t ∈ Icc (0 : ℝ) 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hd : ∀ t, HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, χ r) (χ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (χ.continuous.intervalIntegrable _ _)
      (χ.continuous.stronglyMeasurableAtFilter _ _) χ.continuous.continuousAt
  have hk0 : (∫ r in (0 : ℝ)..0, χ r) = 0 := intervalIntegral.integral_same
  have hlip : ∀ s t, |(∫ r in (0 : ℝ)..t, χ r) - ∫ r in (0 : ℝ)..s, χ r| ≤ |t - s| := fun s t => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
      (f := fun t => ∫ r in (0 : ℝ)..t, χ r) (fun r _ => (hd r).hasDerivWithinAt)
      (fun r _ => by rw [Real.norm_eq_abs, abs_of_nonneg χ.nonneg]; exact χ.le_one)
      (mem_univ s) (mem_univ t)
  have hfar : ∀ J : Set ℝ, Convex ℝ J → (∀ r ∈ J, 2 ≤ |r|) → ∀ s ∈ J, ∀ t ∈ J,
      (∫ r in (0 : ℝ)..t, χ r) = ∫ r in (0 : ℝ)..s, χ r := fun J hJ hJ2 s hs t ht => by
    have h1 := hJ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (f := fun t => ∫ r in (0 : ℝ)..t, χ r) (fun r _ => (hd r).hasDerivWithinAt)
      (fun r hr => by
        rw [χ.zero_of_le_dist (show χ.rOut ≤ dist r 0 by simpa [χ] using hJ2 r hr), norm_zero])
      hs ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩,
    fun t ht => ?_, fun t => ?_, fun t => (hd t).deriv ▸ ⟨χ.nonneg, χ.le_one⟩⟩
  · rw [show deriv (fun t => ∫ r in (0 : ℝ)..t, χ r) = χ from funext fun t => (hd t).deriv]
    exact χ.contDiff
  · rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun r hr =>
      χ.one_of_mem_closedBall ?_]
    · simp
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_sub_left_of_mem_uIcc hr).trans_eq' (by rw [sub_zero]) |>.trans (by simpa using ht)
  · rcases le_or_gt |t| 2 with h | h
    · simpa [hk0] using (hlip 0 t).trans (by simpa using h)
    rcases lt_abs.1 h with h | h
    · rw [hfar (Ici 2) (convex_Ici 2) (fun r hr => (show (2 : ℝ) ≤ r from hr).trans (le_abs_self r))
        2 self_mem_Ici t h.le]
      simpa [hk0] using hlip 0 2
    · rw [hfar (Iic (-2)) (convex_Iic _)
        (fun r hr => (le_neg.1 (show r ≤ -2 from hr)).trans (neg_le_abs r)) (-2) self_mem_Iic t
        (show t ≤ -2 by linarith)]
      simpa [hk0] using hlip 0 (-2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {c : ℝ} {g : M → ℝ}
  {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {V : ∀ p : S.Surface × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} {a h : S.Surface → ℝ}
  {X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x} {U : Set M} {Z : Set S.Surface}

/-- **The shifted surface.**  Some surface with the same decomposition and outer structures has
product coordinates that read the crossing function `s + c g` on the closed slab, with middle
inside it. -/
theorem exists_slabShift (hs : S.IsSlab c g w V a h X U Z) (hT : γ.tori = ∅) :
    ∃ (τ σ : S.Surface × ℝ → ℝ) (hσ : IsDecomposingTube γ fun p => S.tube (p.1, σ p)),
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ τ ∧
      (∀ p : S.Surface × ℝ, |p.2| ≤ c → τ p = p.2 + c * g (S.tube p)) ∧
      (∀ x t, τ (x, σ (x, t)) = t) ∧ (∀ x t, σ (x, τ (x, t)) = t) ∧
      (∀ x, |σ (x, 0)| ≤ c) ∧
      (∀ s, (S.withTube _ hσ).IsOuter s ↔ S.IsOuter s) ∧
      ∀ {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
        [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
        {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'},
        (S.withTube _ hσ).IsDecomposition γ' ↔ S.IsDecomposition γ' := by
  have hc := hs.pos
  have := S.t2Space_surface
  obtain ⟨ψ, hψ, hψ1, hψ0, hψI, hψd⟩ := hs.exists_cutoff
  obtain ⟨k, hk, hk1, hk2, hkd⟩ := exists_saturation
  let κ : ℝ → ℝ := fun t => c * k (t / c)
  have hκb : ∀ t, |κ t| ≤ 2 * c := fun t => by
    rw [show |κ t| = c * |k (t / c)| by simp [κ, abs_mul, abs_of_pos hc]]
    calc c * |k (t / c)| ≤ c * 2 := mul_le_mul_of_nonneg_left (hk2 _) hc.le
      _ = 2 * c := mul_comm _ _
  have hκd : ∀ t, HasDerivAt κ (deriv k (t / c)) t := fun t => by
    refine (((hk.differentiable (by simp)) _).hasDerivAt.comp t
      ((hasDerivAt_id t).div_const c)).const_mul c |>.congr_deriv ?_
    simp only [id]
    field_simp
  let φ : ℝ → S.Surface × ℝ → ℝ := fun u p =>
    p.2 + Real.smoothTransition u * (c * (ψ p.2 * g (S.tube (p.1, κ p.2))))
  have hφ : IsFibreMotion φ := by
    refine ⟨?_, fun p => by simp [φ], fun u x t => ?_, fun u x t ht => ?_⟩
    · exact (contMDiff_snd.comp contMDiff_snd).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (contMDiff_const.mul
          ((hψ.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)).mul
            (hs.contMDiff_height.comp (S.isDecomposingTube.1.comp
              ((contMDiff_fst.comp contMDiff_snd).prodMk
                ((contDiff_const.mul (hk.comp (contDiff_id.div_const c))).contMDiff.comp
                  (contMDiff_snd.comp contMDiff_snd))))))))
    · set G : ℝ := (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (g ∘ S.tube) (x, κ t)
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))
      have hg : HasDerivAt (fun r => g (S.tube (x, r))) G (κ t) := by
        have hF : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun r : ℝ => (x, r)) (κ t)
            ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
          (hasMFDerivAt_const x (κ t)).prodMk (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (κ t))
        have h1 := hasMFDerivAt_iff_hasFDerivAt.1
          ((((hs.contMDiff_height.comp S.isDecomposingTube.1) (x, κ t)).mdifferentiableAt
            (by simp)).hasMFDerivAt.comp (κ t) hF)
        exact HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℝ) h1
      have hd : HasDerivAt (fun r => φ u (x, r)) (1 + Real.smoothTransition u * (c *
          (deriv ψ t * g (S.tube (x, κ t)) + ψ t * (G * deriv k (t / c))))) t :=
        (hasDerivAt_id t).add ((((hψ.differentiable (by simp) t).hasDerivAt.mul
          (hg.comp t (hκd t))).const_mul c).const_mul _)
      rw [hd.deriv]
      have h1 : |c * (deriv ψ t * g (S.tube (x, κ t)))| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hc]
        calc c * (|deriv ψ t| * |g (S.tube (x, κ t))|) ≤ c * (|deriv ψ t| * 1) := by
              gcongr
              exact abs_le.2 (hs.mem_Icc _)
          _ ≤ 1 / 4 := by linarith [hψd t]
      have h2 : |c * (ψ t * (G * deriv k (t / c)))| ≤ 1 / 4 := by
        have hG : |G| * c ≤ 1 / 4 := hs.fibre_bound (x, κ t) (hκb t)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg (hψI t).1,
          abs_of_nonneg (hkd (t / c)).1]
        calc c * (ψ t * (|G| * deriv k (t / c))) ≤ c * (1 * (|G| * 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ hc.le
              exact mul_le_mul (hψI t).2 (mul_le_mul_of_nonneg_left (hkd _).2 (abs_nonneg G))
                (mul_nonneg (abs_nonneg G) (hkd _).1) one_pos.le
          _ ≤ 1 / 4 := by linarith
      have hS := Real.smoothTransition.nonneg u
      have hS' := Real.smoothTransition.le_one u
      have h3 := (abs_le.1 h1).1
      have h4 := (abs_le.1 h2).1
      have h5 : -(1 / 2 : ℝ) ≤ c * (deriv ψ t * g (S.tube (x, κ t)) +
          ψ t * (G * deriv k (t / c))) := by rw [mul_add]; linarith
      nlinarith
    · show t + _ = t
      rw [hψ0 t ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans ht)]
      ring
  obtain ⟨χ, hχ, hφχ, hχφ⟩ := hφ.exists_symm
  have hval : ∀ p : S.Surface × ℝ, |p.2| ≤ c → φ 1 p = p.2 + c * g (S.tube p) := fun p hp => by
    have h1 : κ p.2 = p.2 := by
      show c * k (p.2 / c) = p.2
      rw [hk1 _ (by rw [abs_div, abs_of_pos hc, div_le_one hc]; exact hp)]
      field_simp
    show p.2 + Real.smoothTransition 1 * (c * (ψ p.2 * g (S.tube (p.1, κ p.2)))) = _
    rw [Real.smoothTransition.one, h1, hψ1 _ (hp.trans (by linarith)), one_mul, one_mul]
  have hzero : ∀ x, |χ 1 (x, 0)| ≤ c := fun x => by
    have hb := fun r => abs_le.1 (abs_le.2 (hs.mem_Icc r))
    have hl : φ 1 (x, -c) ≤ φ 1 (x, χ 1 (x, 0)) := by
      rw [hφχ, hval (x, -c) (by rw [abs_neg, abs_of_pos hc])]
      nlinarith [(hb (S.tube (x, -c))).2]
    have hu : φ 1 (x, χ 1 (x, 0)) ≤ φ 1 (x, c) := by
      rw [hφχ, hval (x, c) (abs_of_pos hc).le]
      nlinarith [(hb (S.tube (x, c))).1]
    exact abs_le.2 ⟨(hφ.strictMono 1 x).le_iff_le.1 hl, (hφ.strictMono 1 x).le_iff_le.1 hu⟩
  obtain ⟨hσ, hout, hdec⟩ := S.exists_shift hT hχ fun x _ i z hz => by
    rcases hz with hz | hz
    · have h1 : φ 1 (x, 0) = 0 := by
        rw [hval (x, 0) (by simpa using hc.le), hz, hs.eq_suture i z, mul_zero, add_zero]
      conv_lhs => rw [← h1, hχφ]
    · have h1 := hφχ 1 x 0
      rw [hval _ (hzero x), hz, hs.eq_suture i z, mul_zero, add_zero] at h1
      exact h1
  exact ⟨φ 1, χ 1, hσ, hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id), hval, hφχ 1, hχφ 1,
    hzero, hout, hdec⟩

end FarFloer.Sutured
