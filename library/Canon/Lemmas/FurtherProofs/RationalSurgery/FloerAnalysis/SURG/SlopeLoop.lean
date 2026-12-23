/-
The circle of a slope on the boundary torus of a tube.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Filling

/-!
# The circle of a slope

The circle `slopeLoop T p q r s f` of the boundary torus is smoothly embedded when `f` is smooth
and `s p - q r = 1`, and the torus without it is connected: in the coordinates `(t, θ)` of the
slope it is what lies between two translates of the graph of `f`.

## Main results

* `FloerAnalysis.Surgery.isSmoothEmbedding_slopeLoop`.
* `FloerAnalysis.Surgery.isConnected_boundaryTorus_diff_range_slopeLoop`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {p q r s : ℤ} {f : Circle → ℝ}

/-- The point of the boundary torus with the coordinates `(t, θ)` of a slope. -/
def slopePoint (T : Knot.Tube K) (p q r s : ℤ) (x : ℝ × ℝ) : Y :=
  T 0 ((q : ℝ) * x.2 + (s : ℝ) * x.1, (Circle.exp ((p : ℝ) * x.2 + (r : ℝ) * x.1) : ℂ))

/-- The coordinates of a slope are smooth. -/
theorem contMDiff_slopePoint :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (slopePoint T p q r s) := by
  refine (T.contMDiff 0).comp (ContMDiff.prodMk ?_ ?_)
  · exact (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (q : ℝ) * x.2 + (s : ℝ) * x.1).contMDiff
  · simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.comp (((Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => (p : ℝ) * x.2 + (r : ℝ) * x.1)).mul
      contDiff_const))).contMDiff

/-- **Two coordinates of a slope give one point exactly when they differ by periods.** -/
theorem slopePoint_eq_iff (hdet : s * p - q * r = 1) {x y : ℝ × ℝ} :
    slopePoint T p q r s x = slopePoint T p q r s y ↔
      (∃ k : ℤ, x.1 - y.1 = k * (2 * π)) ∧ ∃ m : ℤ, x.2 - y.2 = m * (2 * π) := by
  have hd : (s : ℝ) * p - q * r = 1 := by exact_mod_cast hdet
  rw [slopePoint, slopePoint, T.apply_eq_iff]
  rw [show (∀ a b : Circle, (a : ℂ) = b ↔ a = b) from fun a b => Subtype.coe_injective.eq_iff,
    Circle.exp_eq_exp]
  simp only [true_and]
  constructor
  · rintro ⟨⟨m, hm⟩, k, hk⟩
    refine ⟨⟨p * k - q * m, ?_⟩, ⟨s * m - r * k, ?_⟩⟩ <;> push_cast
    · linear_combination (p : ℝ) * hk - (q : ℝ) * hm - (x.1 - y.1) * hd
    · linear_combination (s : ℝ) * hm - (r : ℝ) * hk - (x.2 - y.2) * hd
  · rintro ⟨⟨k, hk⟩, m, hm⟩
    refine ⟨⟨p * m + r * k, ?_⟩, q * m + s * k, ?_⟩ <;> push_cast
    · linear_combination (p : ℝ) * hm + (r : ℝ) * hk
    · linear_combination (q : ℝ) * hm + (s : ℝ) * hk

/-- The coordinates of a slope cover the boundary torus. -/
theorem range_slopePoint (hdet : s * p - q * r = 1) :
    range (slopePoint T p q r s) = T.boundaryTorus 0 := by
  have hd : (s : ℝ) * p - q * r = 1 := by exact_mod_cast hdet
  refine subset_antisymm (range_subset_iff.2 fun x =>
    T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩) ?_
  rintro _ ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
  obtain ⟨b, hb⟩ := Circle.exp_surjective ⟨w, hw⟩
  refine ⟨((p : ℝ) * a - q * b, (s : ℝ) * b - r * a), ?_⟩
  rw [slopePoint, show (q : ℝ) * ((s : ℝ) * b - r * a) + s * ((p : ℝ) * a - q * b) = a by
      linear_combination a * hd,
    show (p : ℝ) * ((s : ℝ) * b - r * a) + r * ((p : ℝ) * a - q * b) = b by
      linear_combination b * hd, hb]

/-- The circle of a slope is the graph in the coordinates of the slope. -/
theorem slopeLoop_exp (hdet : s * p - q * r = 1) (f : Circle → ℝ) (θ : ℝ) :
    slopeLoop T p q r s f (Circle.exp θ) = slopePoint T p q r s (f (Circle.exp θ), θ) :=
  (slopePoint_eq_iff hdet
    (x := (f (Circle.exp θ), Complex.arg (Circle.exp θ : ℂ))) (y := (f (Circle.exp θ), θ))).2
    ⟨⟨0, by simp⟩, by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
      exact ⟨m, by simp only; linarith⟩⟩

/-- Where the circle of a slope passes, in its coordinates. -/
theorem mem_range_slopeLoop_iff (hdet : s * p - q * r = 1) {x : ℝ × ℝ} :
    slopePoint T p q r s x ∈ range (slopeLoop T p q r s f) ↔
      ∃ k : ℤ, x.1 - f (Circle.exp x.2) = k * (2 * π) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [slopeLoop_exp hdet, eq_comm, slopePoint_eq_iff hdet] at hu
    obtain ⟨⟨k, hk⟩, m, hm⟩ := hu
    refine ⟨k, ?_⟩
    rw [show Circle.exp x.2 = Circle.exp θ from Circle.exp_eq_exp.2 ⟨m, by simp at hm; linarith⟩]
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨Circle.exp x.2, ?_⟩
    rw [slopeLoop_exp hdet, slopePoint_eq_iff hdet]
    exact ⟨⟨-k, by push_cast; linarith⟩, 0, by simp⟩

/-- **The boundary torus without the circle of a slope is connected.** -/
theorem isConnected_boundaryTorus_diff_range_slopeLoop (hdet : s * p - q * r = 1)
    (hf : Continuous f) :
    IsConnected (T.boundaryTorus 0 \ range (slopeLoop T p q r s f)) := by
  have hπ : 0 < 2 * π := by positivity
  set g : ℝ × ℝ → Y := fun x => slopePoint T p q r s (f (Circle.exp x.2) + x.1, x.2) with hg
  have hgc : Continuous g := contMDiff_slopePoint.continuous.comp
    (((hf.comp (Circle.exp.continuous.comp continuous_snd)).add continuous_fst).prodMk
      continuous_snd)
  have hset : T.boundaryTorus 0 \ range (slopeLoop T p q r s f) = g '' (Ioo 0 (2 * π) ×ˢ univ) := by
    rw [← range_slopePoint hdet]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ (x.1 - f (Circle.exp x.2)) 0
      rw [zero_add, zsmul_eq_mul] at hk
      refine ⟨(x.1 - f (Circle.exp x.2) - k * (2 * π), x.2), ⟨⟨hk.1.lt_of_ne fun h => hx ?_,
        hk.2⟩, mem_univ _⟩, (slopePoint_eq_iff hdet).2 ⟨⟨-k, by push_cast; ring⟩, 0, by simp⟩⟩
      exact (mem_range_slopeLoop_iff hdet).2 ⟨k, by linarith⟩
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      refine ⟨mem_range_self _, fun h => ?_⟩
      obtain ⟨k, hk⟩ := (mem_range_slopeLoop_iff hdet).1 h
      simp only [add_sub_cancel_left] at hk
      rw [hk] at hx
      have h0 : (0 : ℝ) < k := pos_of_mul_pos_left hx.1 hπ.le
      have h1 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hx.2]) hπ.le
      have h0' : 0 < k := by exact_mod_cast h0
      have h1' : k < 1 := by exact_mod_cast h1
      omega
  rw [hset]
  exact ((isConnected_Ioo hπ).prod isConnected_univ).image _ hgc.continuousOn

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y]

/-- **The circle of a smooth slope is smoothly embedded.** -/
theorem isSmoothEmbedding_slopeLoop (hdet : s * p - q * r = 1)
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (slopeLoop T p q r s f) := by
  have hd : (s : ℝ) * p - q * r = 1 := by exact_mod_cast hdet
  set F : ℝ → ℝ := fun θ => f (Circle.exp θ) with hFd
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.1 (hf.comp contMDiff_circleExp)
  set γ : ℝ → Y := fun θ => slopePoint T p q r s (F θ, θ) with hγd
  have hper : Periodic γ (2 * π) := fun θ => by
    rw [hγd, slopePoint_eq_iff hdet]
    exact ⟨⟨0, by simp [hFd, Circle.periodic_exp θ]⟩, 1, by simp⟩
  have hpair : ContDiff ℝ ∞ fun θ => (F θ, θ) := hF.prodMk contDiff_id
  have heq : slopeLoop T p q r s f = Manifold.circleDescent γ := by
    funext u
    simp only [Manifold.circleDescent, hγd, hFd, Circle.exp_arg]
    rfl
  rw [heq]
  refine Manifold.isSmoothEmbedding_circleDescent (by simp)
    (contMDiff_slopePoint.comp hpair.contMDiff) hper (fun θ h0 => ?_) fun a b hab => ?_
  · set z : ℝ → ℂ := fun x => (Circle.exp ((p : ℝ) * x + (r : ℝ) * F x) : ℂ) with hz
    set a : ℝ → ℝ := fun x => (q : ℝ) * x + (s : ℝ) * F x with ha
    have hFd' : HasDerivAt F (deriv F θ) θ := ((hF.differentiable (by simp)) θ).hasDerivAt
    have hA : HasDerivAt a ((q : ℝ) + s * deriv F θ) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (q : ℝ)).fun_add (hFd'.const_mul (s : ℝ))
    have hZ : HasDerivAt z (z θ * (((p : ℝ) + r * deriv F θ : ℝ) * Complex.I)) θ := by
      have h1 : HasDerivAt (fun x => (p : ℝ) * x + (r : ℝ) * F x) ((p : ℝ) + r * deriv F θ) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (p : ℝ)).fun_add (hFd'.const_mul (r : ℝ))
      simpa only [hz, Circle.coe_exp] using (h1.ofReal_comp.mul_const Complex.I).cexp
    have hP : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun x => (a x, z x)) θ
        ((ContinuousLinearMap.toSpanSingleton ℝ ((q : ℝ) + s * deriv F θ)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ
            (z θ * (((p : ℝ) + r * deriv F θ : ℝ) * Complex.I)))) :=
      hA.hasFDerivAt.hasMFDerivAt.prodMk hZ.hasFDerivAt.hasMFDerivAt
    have hcomp := ((T.contMDiff 0).mdifferentiable (by simp) (a θ, z θ)).hasMFDerivAt.comp θ hP
    have hv := DFunLike.congr_fun (hcomp.mfderiv.symm.trans h0) (1 : ℝ)
    have hv' := T.mfderiv_injective 0 (a θ, z θ) (hv.trans (map_zero _).symm)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv'
    replace h1 : (1 : ℝ) • ((q : ℝ) + s * deriv F θ) = 0 := h1
    replace h2 : (1 : ℝ) • (z θ * (((p : ℝ) + r * deriv F θ : ℝ) * Complex.I)) = 0 := h2
    rw [one_smul] at h1 h2
    have h3 : (p : ℝ) + r * deriv F θ = 0 := by
      simp only [mul_eq_zero, hz, Circle.coe_ne_zero, false_or, Complex.I_ne_zero, or_false] at h2
      exact_mod_cast h2
    have h4 : (q : ℝ) + s * deriv F θ = 0 := h1
    nlinarith [congrArg (fun x => (s : ℝ) * x) h3, congrArg (fun x => (r : ℝ) * x) h4]
  · obtain ⟨-, m, hm⟩ := (slopePoint_eq_iff hdet).1 hab
    exact ⟨m, hm⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
