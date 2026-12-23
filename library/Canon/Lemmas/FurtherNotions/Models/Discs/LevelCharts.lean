/-
Planar levels of links from their vectors, and in other charts.
-/
import Canon.Lemmas.Knot.ProductCurve
import Canon.Lemmas.Lasagna.Twist.Winding.Agree
import Canon.Lemmas.Lasagna.Twist.Winding.Pictures

/-!
# Planar levels from vectors, and changes of the chart

A framed link has one direction and one framing vector at each of its points.  So in a chart it is
the planar level of a function as soon as it has the zeros for points, and at each of them one
direction and one vector that are right.  Hence a planar level is one in every chart that differs
by an oriented change of the plane.

## Main results

* `Lasagna.SphereLink.mem_tangents_iff_exists_smul`, `Lasagna.SphereLink.eq_of_mem_framing`:
  directions and framing vectors at one point.
* `Lasagna.SphereLink.isPlanarLevel_of_mem`: a level from its vectors.
* `Lasagna.SphereLink.IsPlanarLevel.comp`: a level in another chart.
* `Lasagna.SphereLink.IsPlanarLevel.extend`: a level in a bigger domain.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.SphereLink

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K : SphereLink} {q : Slice → S3} {V : Set Slice} {f : ℂ → ℝ}

/-- **The directions of a link at one point** are the positive multiples of one of them. -/
theorem mem_tangents_iff_exists_smul {v v' : TangentBundle (𝓡 3) S3} (hv : v ∈ K.tangents)
    (h : v.proj = v'.proj) :
    v' ∈ K.tangents ↔ ∃ c : ℝ, 0 < c ∧ v' = ⟨v.proj, c • v.2⟩ := by
  obtain ⟨n, L, ν, -, -, -, -, hT, -⟩ := K.exists_parametrization'
  rw [hT] at hv ⊢
  obtain ⟨i, t, a, ha, rfl⟩ := hv
  constructor
  · rintro ⟨j, s, b, hb, rfl⟩
    obtain ⟨rfl, k, hk⟩ := L.injective h
    set c : ℝ := (-k : ℤ) * (2 * Real.pi)
    obtain rfl : s = t + c := by simp only [c]; push_cast; linarith
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (t + c)) := by
      have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + c) t
          (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id t).add_const c).hasMFDerivAt
      have h₂ := (((L.contMDiff i).mdifferentiable (by simp)) (t + c)).hasMFDerivAt.comp t h₁
      rwa [show L i ∘ (fun u => u + c) = L i from
        funext fun u => (L.periodic i).int_mul (-k) u] at h₂
    refine ⟨b / a, div_pos hb ha, Bundle.TotalSpace.ext h.symm (heq_of_eq ?_)⟩
    show b • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (t + c) (1 : ℝ) =
      (b / a) • a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)
    rw [smul_smul, div_mul_cancel₀ _ ha.ne', hd.mfderiv]
    rfl
  · rintro ⟨c, hc, rfl⟩
    exact ⟨i, t, c * a, mul_pos hc ha, Bundle.TotalSpace.ext rfl (heq_of_eq (smul_smul c a _))⟩

/-- **A link has one framing vector at a point.** -/
theorem eq_of_mem_framing {v v' : TangentBundle (𝓡 3) S3} (hv : v ∈ K.framing)
    (hv' : v' ∈ K.framing) (h : v.proj = v'.proj) : v = v' := by
  obtain ⟨n, L, ν, -, hper, hp, -, -, hF⟩ := K.exists_parametrization'
  rw [hF] at hv hv'
  obtain ⟨i, t, rfl⟩ := hv
  obtain ⟨j, s, rfl⟩ := hv'
  rw [hp, hp] at h
  obtain ⟨rfl, k, hk⟩ := L.injective h
  rw [show t = s + k * (2 * Real.pi) by linarith]
  exact (hper i).int_mul k s

/-- The vectors on which a form of the plane vanishes and which have its positive side on their left
are positive multiples of each other. -/
theorem exists_pos_mul_eq {A : ℂ →L[ℝ] ℝ} {u u' : ℂ} (hu : A u = 0) (hl : 0 < A (Complex.I * u))
    (hu' : A u' = 0) (hl' : 0 < A (Complex.I * u')) : ∃ c : ℝ, 0 < c ∧ u' = c • u := by
  have h0 : u ≠ 0 := fun h => by simp [h] at hl
  have he : u' = (u' / u).re • u + (u' / u).im • (Complex.I * u) := by
    conv_lhs => rw [← div_mul_cancel₀ u' h0, ← Complex.re_add_im (u' / u)]
    simp only [Complex.real_smul]
    ring
  have him : (u' / u).im = 0 := by
    rw [he, map_add, map_smul, map_smul, hu, smul_zero, zero_add, smul_eq_mul] at hu'
    exact (mul_eq_zero.1 hu').resolve_right hl.ne'
  rw [him, zero_smul, add_zero] at he
  refine ⟨_, ?_, he⟩
  rw [he, mul_smul_comm, map_smul, smul_eq_mul] at hl'
  exact pos_of_mul_pos_left hl' hl.le

/-- **A planar level from its vectors.** -/
theorem isPlanarLevel_of_mem
    (hc : ∀ p ∈ V, q p ∈ K.carrier ↔ p.2 = 0 ∧ f p.1 = 0)
    (ht : ∀ w : ℂ, ((w, 0) : Slice) ∈ V → f w = 0 → ∃ u : ℂ, fderiv ℝ f w u = 0 ∧
      0 < fderiv ℝ f w (Complex.I * u) ∧ tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(w, (0 : ℝ)), (u, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) ∈ K.tangents)
    (hf : ∀ w : ℂ, ((w, 0) : Slice) ∈ V → f w = 0 → tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(w, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) ∈ K.framing) :
    K.IsPlanarLevel q V f := by
  have hzero : ∀ {p : Slice} {v : TangentBundle (𝓡 3) S3}, p ∈ V → q p = v.proj →
      v.proj ∈ K.carrier → ∃ w : ℂ, p = (w, 0) ∧ f w = 0 := fun {p v} hp hpv hv => by
    obtain ⟨h2, h1⟩ := (hc p hp).1 (hpv ▸ hv)
    exact ⟨p.1, Prod.ext rfl h2, h1⟩
  have hsmul : ∀ (w u : ℂ) (c : ℝ), tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
      (⟨(w, (0 : ℝ)), (c • u, (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) =
      ⟨q (w, 0), c • mfderiv 𝓘(ℝ, Slice) (𝓡 3) q (w, 0) ((u, (0 : ℝ)) : Slice)⟩ := fun w u c => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have h := map_smul (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q (w, 0)) c ((u, (0 : ℝ)) : Slice)
    rw [show c • ((u, (0 : ℝ)) : Slice) = (c • u, (0 : ℝ)) from
      Prod.ext rfl (smul_zero c)] at h
    exact h
  refine ⟨hc, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨p, hp, hpv⟩ := hv
    constructor
    · intro h
      obtain ⟨w, rfl, hw⟩ := hzero hp hpv ⟨v, h, rfl⟩
      obtain ⟨u, hu, hl, hu'⟩ := ht w hp hw
      obtain ⟨c, hc, rfl⟩ := (mem_tangents_iff_exists_smul hu' hpv).1 h
      refine ⟨w, c • u, hp, hw, by rw [map_smul, hu, smul_zero], ?_, (hsmul w u c).symm⟩
      rw [mul_smul_comm, map_smul, smul_eq_mul]
      exact mul_pos hc hl
    · rintro ⟨w, u, hw, hw0, hu, hl, rfl⟩
      obtain ⟨u₀, hu₀, hl₀, h⟩ := ht w hw hw0
      obtain ⟨c, hc, rfl⟩ := exists_pos_mul_eq hu₀ hl₀ hu hl
      exact (mem_tangents_iff_exists_smul h (by rfl)).2 ⟨c, hc, hsmul w u₀ c⟩
  · obtain ⟨p, hp, hpv⟩ := hv
    constructor
    · intro h
      obtain ⟨w, rfl, hw⟩ := hzero hp hpv (K.proj_mem_carrier_of_mem_framing h)
      exact ⟨w, hp, hw, eq_of_mem_framing h (hf w hp hw) hpv.symm⟩
    · rintro ⟨w, hw, hw0, rfl⟩
      exact hf w hw hw0

/-- **A planar level in another chart** that differs by an oriented change of the plane.  The
function may be changed by a positive factor. -/
theorem IsPlanarLevel.comp (h : K.IsPlanarLevel q V f) (hV : IsOpen V)
    (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) (hinj : InjOn q V) (hf : Differentiable ℝ f)
    {q' : Slice → S3} {V' : Set Slice} (hV' : IsOpen V') {φ : ℂ → ℂ} {P g : ℂ → ℝ}
    (hφ : ∀ w, ((w, 0) : Slice) ∈ V' → DifferentiableAt ℝ φ w)
    (hdet : ∀ w, ((w, 0) : Slice) ∈ V' → 0 < (fderiv ℝ φ w).det)
    (hmaps : ∀ p ∈ V', ((φ p.1, p.2) : Slice) ∈ V) (hq' : ∀ p ∈ V', q' p = q (φ p.1, p.2))
    (hP : ∀ w, ((w, 0) : Slice) ∈ V' → DifferentiableAt ℝ P w ∧ 0 < P w)
    (hg : ∀ w, ((w, 0) : Slice) ∈ V' → g w = P w * f (φ w)) :
    K.IsPlanarLevel q' V' g := by
  have hmove : ∀ w : ℂ, ((w, 0) : Slice) ∈ V' → ∀ v : Slice, tangentMap 𝓘(ℝ, Slice) (𝓡 3) q'
      (⟨(w, 0), v⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) = tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
        (⟨(φ w, 0), (fderiv ℝ φ w v.1, v.2)⟩ : TangentBundle 𝓘(ℝ, Slice) Slice) := fun w hw v => by
    have hΦ : HasFDerivAt (fun p : Slice => ((φ p.1, p.2) : Slice))
        (((fderiv ℝ φ w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
          (ContinuousLinearMap.snd ℝ ℂ ℝ)) (w, 0) :=
      ((hφ w hw).hasFDerivAt.comp (w, (0 : ℝ)) hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hqm := ((hq.contMDiffAt (hV.mem_nhds (hmaps _ hw))).mdifferentiableAt (by simp))
    have he : q' =ᶠ[𝓝 (w, 0)] q ∘ fun p : Slice => ((φ p.1, p.2) : Slice) := by
      filter_upwards [hV'.mem_nhds hw] with x hx using hq' x hx
    have hd := (hqm.hasMFDerivAt.comp (w, (0 : ℝ)) hΦ.hasMFDerivAt).congr_of_eventuallyEq he
    refine Bundle.TotalSpace.ext (hq' _ hw) (heq_of_eq ?_)
    exact congrArg (fun A => A v) hd.mfderiv
  have h0 : ∀ w, ((w, 0) : Slice) ∈ V' → (g w = 0 ↔ f (φ w) = 0) := fun w hw => by
    rw [hg w hw, mul_eq_zero, or_iff_right (hP w hw).2.ne']
  have hd : ∀ w, ((w, 0) : Slice) ∈ V' → f (φ w) = 0 → ∀ z, fderiv ℝ g w z =
      P w * fderiv ℝ f (φ w) (fderiv ℝ φ w z) := fun w hw hw0 z => by
    have he : g =ᶠ[𝓝 w] fun w => P w * f (φ w) := by
      filter_upwards [(hV'.preimage (continuous_id.prodMk continuous_const)).mem_nhds hw]
        with x hx using hg x hx
    have h₁ := (hP w hw).1.hasFDerivAt.mul ((hf (φ w)).hasFDerivAt.comp w (hφ w hw).hasFDerivAt)
    rw [he.fderiv_eq, show fderiv ℝ (fun w => P w * f (φ w)) w = _ from h₁.fderiv]
    simp [hw0]
  refine isPlanarLevel_of_mem (fun p hp => ?_) (fun w hw hw0 => ?_) fun w hw hw0 => ?_
  · rw [hq' p hp, h.mem_carrier _ (hmaps p hp)]
    refine and_congr_right fun hp2 => (h0 p.1 ?_).symm
    rwa [← show p.2 = 0 from hp2]
  · rw [h0 w hw] at hw0
    obtain ⟨v, hv, hvp⟩ := (h.mem_carrier _ (hmaps _ hw)).2 ⟨rfl, hw0⟩
    obtain ⟨w₁, u₁, hw₁, -, hu₁, hl₁, rfl⟩ := (h.mem_tangents v ⟨_, hmaps _ hw, hvp.symm⟩).1 hv
    obtain rfl : w₁ = φ w := congrArg Prod.fst (hinj hw₁ (hmaps _ hw) hvp)
    have hsurj : ∀ z, ∃ u, fderiv ℝ φ w u = z :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ φ w : ℂ →ₗ[ℝ] ℂ) (hdet w hw).ne').surjective
    obtain ⟨u, rfl⟩ := hsurj u₁
    obtain ⟨u₂, hu₂⟩ := hsurj (Complex.I * fderiv ℝ φ w u)
    have hu0 : u ≠ 0 := fun e => by simp [e] at hl₁
    obtain ⟨a, b, ha, rfl⟩ := Winding.exists_turn_of_det_pos (hdet w hw) hu0 hu₂
    refine ⟨u, by rw [hd w hw hw0, hu₁, mul_zero], ?_, (hmove w hw _).symm ▸ hv⟩
    rw [← hu₂, ← Complex.real_smul, ← Complex.real_smul, map_add, map_smul, map_smul, map_add,
      map_smul, map_smul, hu₁, smul_zero, add_zero, smul_eq_mul] at hl₁
    rw [hd w hw hw0]
    exact mul_pos (hP w hw).2 (pos_of_mul_pos_right hl₁ ha.le)
  · rw [hmove w hw, map_zero]
    exact (h.mem_framing _ ⟨_, hmaps _ hw, rfl⟩).2 ⟨φ w, hmaps _ hw, (h0 w hw).1 hw0, rfl⟩

/-- **A planar level in a bigger domain** that has no other points and no other zeros. -/
theorem IsPlanarLevel.extend (h : K.IsPlanarLevel q V f) {V' : Set Slice} (hV : V ⊆ V')
    (hinj : InjOn q V') (hK : ∀ p ∈ V' \ V, q p ∉ K.carrier)
    (hf : ∀ w : ℂ, ((w, 0) : Slice) ∈ V' → f w = 0 → ((w, 0) : Slice) ∈ V) :
    K.IsPlanarLevel q V' f := by
  refine isPlanarLevel_of_mem (fun p hp => ?_) (fun w hw hw0 => ?_) fun w hw hw0 => ?_
  · by_cases hpV : p ∈ V
    · exact h.mem_carrier p hpV
    · refine iff_of_false (hK p ⟨hp, hpV⟩) fun ⟨h2, h1⟩ => hpV ?_
      have e : ((p.1, 0) : Slice) = p := by rw [← h2]
      exact e ▸ hf p.1 (e.symm ▸ hp) h1
  · have hwV := hf w hw hw0
    obtain ⟨v, hv, hvp⟩ := (h.mem_carrier _ hwV).2 ⟨rfl, hw0⟩
    obtain ⟨w₁, u, hw₁, -, hu, hl, rfl⟩ := (h.mem_tangents v ⟨_, hwV, hvp.symm⟩).1 hv
    obtain rfl : w₁ = w := congrArg Prod.fst (hinj (hV hw₁) hw hvp)
    exact ⟨u, hu, hl, hv⟩
  · exact (h.mem_framing _ ⟨_, hf w hw hw0, rfl⟩).2 ⟨w, hf w hw hw0, hw0, rfl⟩

/-- The differential of the level of the unit circle. -/
theorem fderiv_circle (w u : ℂ) :
    fderiv ℝ (fun w : ℂ => ‖w‖ ^ 2 - 1) w u = 2 * (w.re * u.re + w.im * u.im) := by
  rw [((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1).fderiv]
  simp
  ring

/-- **The unit circle of a chart as a framed link**, directed clockwise. -/
theorem exists_unitCircle (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) :
    ∃ M : SphereLink, M.carrier ⊆ range q ∧ M.IsPlanarLevel q univ fun w => ‖w‖ ^ 2 - 1 := by
  have hγ : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => ((Complex.exp ((-t : ℝ) * Complex.I), (0 : ℝ)) : Slice))
      (-(Complex.exp ((-t : ℝ) * Complex.I) * Complex.I), (0 : ℝ)) t := fun t => by
    have h := (Knot.Tube.hasDerivAt_cexp_mul_I (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    exact h.prodMk (hasDerivAt_const t (0 : ℝ))
  obtain ⟨M, hMt, hMf⟩ := Winding.exists_link_of_curve hq hinj himm
    (γ := fun t : ℝ => (Complex.exp ((-t : ℝ) * Complex.I), 0))
    (w := fun _ => ((0 : ℂ), (1 : ℝ)))
    ((Knot.Tube.contDiff_cexp_mul_I.comp contDiff_neg).prodMk contDiff_const) contDiff_const
    (fun t => by
      simp only [neg_add, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
        Complex.ofReal_ofNat, add_mul, neg_mul, Complex.exp_add, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one, mul_one])
    (fun _ => rfl) (fun t h => by
      rw [(hγ t).deriv] at h
      simpa using congrArg Prod.fst h)
    (fun t c h => by
      rw [(hγ t).deriv] at h
      simpa using congrArg Prod.snd h) fun s t h => by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h)
      refine ⟨-k, ?_⟩
      have h2 := congrArg Complex.im hk
      simp at h2
      push_cast
      linarith
  have hcirc : ∀ w : ℂ, ‖w‖ ^ 2 - 1 = 0 ↔ ∃ t : ℝ, w = Complex.exp ((-t : ℝ) * Complex.I) :=
    fun w => by
    constructor
    · intro h
      have h1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
      exact ⟨-w.arg, by conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w, h1, Complex.ofReal_one,
        one_mul, ← neg_neg w.arg]⟩
    · rintro ⟨t, rfl⟩
      rw [Complex.norm_exp_ofReal_mul_I]
      norm_num
  have hmem : ∀ x, x ∈ M.carrier ↔ ∃ t : ℝ, x = q (Complex.exp ((-t : ℝ) * Complex.I), 0) :=
    fun x => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨t, a, -, rfl⟩ := (hMt v).1 hv
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, (hMt _).2 ⟨t, 1, one_pos, rfl⟩, rfl⟩
  refine ⟨M, fun x hx => ?_, isPlanarLevel_of_mem (fun p _ => ?_) (fun w _ hw => ?_)
    fun w _ hw => ?_⟩
  · obtain ⟨t, rfl⟩ := (hmem x).1 hx
    exact mem_range_self _
  · rw [hmem, hcirc]
    constructor
    · rintro ⟨t, e⟩
      rw [hinj e]
      exact ⟨rfl, t, rfl⟩
    · rintro ⟨h2, t, h1⟩
      exact ⟨t, congrArg q (Prod.ext h1 h2)⟩
  · obtain ⟨t, rfl⟩ := (hcirc w).1 hw
    refine ⟨-(Complex.exp ((-t : ℝ) * Complex.I) * Complex.I), ?_, ?_,
      (hMt _).2 ⟨t, 1, one_pos, ?_⟩⟩
    · rw [fderiv_circle]
      simp
      ring
    · have h1 : Complex.normSq (Complex.exp ((-t : ℝ) * Complex.I)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      rw [Complex.normSq_apply] at h1
      rw [fderiv_circle]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im]
      linarith
    · rw [one_smul, (hγ t).deriv]
  · obtain ⟨t, rfl⟩ := (hcirc w).1 hw
    exact (hMf _).2 ⟨t, rfl⟩

end Lasagna.SphereLink

end
