/-
The bundle of a model connection is twisted along the link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.SingularFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OddCircle
import Canon.Lemmas.FurtherProofs.SingularForms.ParallelSections
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# Model connections are twisted along the link

Once around the link a parallel frame of a model connection is conjugated by a quaternion with the
square `-1`.  So the two sheets of the double cover have different parallel frames near a point of
the link, and the isotropy of the orbifold acts on the fibres over the link.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.isParallelAt`: parallel frames are parallel sections.
* `FurtherProofs.Orbifold.DoubleCover.frequently_smul_ne`: the two sheets.
* `FurtherProofs.Orbifold.IsSphere.isTwistedAt`: the fibres over the link.
-/

open scoped ContDiff Topology Quaternion Real
open Set Manifold Metric SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {r : N → automorphisms} {y : N}

/-- **Parallel frames** of the adjoint bundle on the sphere are parallel sections. -/
theorem IsReading.isParallelAt (h : IsReading V G A R F p) (hy : p y ∈ V)
    (hA : ∀ a, (A a (p y)).re = 0) (hr : IsAdjointFrame (radialForm A) p r y) (q : ℍ[ℝ]) :
    F.IsParallelAt (fun z => (r z).1 q) y := by
  obtain ⟨O, W, g, hO, hyO, hW, hr⟩ := hr
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  have h1 : ContDiffAt ℝ ∞ W (p y) := hW.contDiffOn.contDiffAt (hO.mem_nhds hyO)
  have h2 := (h1.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨h3, h4⟩ := h.deriv_comp_eq_zero_of_fderiv (ψ := fun x => W x * g.1 q * star (W x)) hy
    ((h1.mul contDiffAt_const).mul ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp _ h1))
    fun a => by
      have h5 : fderiv ℝ W (p y) (p y * imUnit a) =
          -(radialForm A (p y) (p y * imUnit a) * W (p y)) := hW.fderiv_eq _ _ hyO
      rw [radialForm_frame A a (h.norm_eq_one y), ← neg_mul] at h5
      refine (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (p y * imUnit a))
        ((h2.mul_const' (g.1 q)).mul' h2.star).fderiv).trans ?_
      simp [h5, Quaternion.star_eq_neg.2 (hA a), mul_assoc, sub_eq_add_neg]
  refine MetricBundle.IsParallelAt.congr_of_eventuallyEq ⟨h3, PiLp.ext h4⟩ ?_
  filter_upwards [hr] with z hz using hz q

end InstantonKnot

namespace Orbifold

open OrbifoldSpace
open InstantonKnot (automorphisms IsAdjointFrame IsAdjointFrameNear)

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G R : Gram} {A : Form}

/-- A quaternion with the square `-1` does not commute with all quaternions. -/
private theorem exists_mul_mul_star_ne {h : ℍ[ℝ]} (hh : h * h = -1) :
    ∃ q, h * q * star h ≠ q := by
  by_contra! h0
  have h1 : h * star h = 1 := by simpa using h0 1
  have hn : h ≠ 0 := by
    rintro rfl
    simp at hh
  have h2 : star h = -h := mul_left_cancel₀ hn (by rw [h1, mul_neg, hh, neg_neg])
  refine hn (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie (Quaternion.star_eq_neg.1 h2)
    fun q => ?_)
  have h3 := congrArg (· * h) (h0 q)
  beta_reduce at h3
  rw [h2, mul_assoc, neg_mul, hh, neg_neg, mul_one] at h3
  rw [Ring.lie_def, h3, sub_self]

/-- **The two sheets** have different parallel frames near the link. -/
theorem DoubleCover.frequently_smul_ne {ζ : ℍ[ℝ] → ℂ} (hA : IsSingularModel Γ A)
    (hζ : IsDefiningFunction Γ ζ) {y : DoubleCover hζ.simpleFunction} (hy : y.root = 0)
    {r : DoubleCover hζ.simpleFunction → automorphisms}
    (hr : IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r y) :
    ∃ᶠ z in 𝓝 y, z.point ∈ Γ.complement ∧ r ((-1 : ℤˣ) • z) ≠ r z := by
  intro hn
  obtain ⟨η, Ψ, hyΨ, hΨ, hs⟩ := hζ.simpleFunction.exists_coordinates y.norm_point
    (by rw [← y.root_sq, hy, zero_pow two_ne_zero])
  obtain ⟨e, hes, hev, het⟩ := exists_chart hΨ y
  have hye : y ∈ e.source := hes ▸ hyΨ
  have hey : e y = (η y.point, 0) := by rw [hev, hy]
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_target.eventually_mem (e.map_source hye)).and
      ((e.tendsto_symm hye).eventually (hr.and hn)))
  rw [hey] at hb
  -- a point of the link which is not an end of the arc
  obtain ⟨t, ht, htne⟩ := ((infinite_of_mem_nhds (η y.point) (ball_mem_nhds _ hε)).sdiff
    (toFinite {η (toQuaternion (Γ.arcCoe 0)), η (toQuaternion (Γ.arcCoe 1))})).nonempty
  have hbt {z : ℂ} (hz : ‖z‖ < ε) := hb (t, z) (by
    rw [← ball_prod_same]
    exact ⟨ht, mem_ball_zero_iff.2 hz⟩)
  have hev' {z : ℂ} (hz : ‖z‖ < ε) :
      η (e.symm (t, z)).point = t ∧ (e.symm (t, z)).root = z :=
    Prod.ext_iff.1 ((hev _).symm.trans (e.right_inv (hbt hz).1))
  have h0 : ‖(0 : ℂ)‖ < ε := by rwa [norm_zero]
  have ht0 : (t, 0, 0) ∈ Ψ.target ∧ (e.symm (t, 0)).point = Ψ.symm (t, 0, 0) := by
    simpa using het _ (hbt h0).1
  have hne (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Ψ.symm (t, 0, 0) ≠ toQuaternion (Γ.arcCoe s) := by
    intro h
    rw [← ht0.2] at h
    have h1 := (hev' h0).1
    rw [h] at h1
    rcases eq_or_ne s 0 with rfl | hs0
    · exact htne (Or.inl h1.symm)
    rcases eq_or_ne s 1 with rfl | hs1
    · exact htne (Or.inr h1.symm)
    obtain ⟨i, u, h2⟩ := (hζ.2.1 _ (e.symm (t, 0)).norm_point).1 (by
      refine (e.symm (t, 0)).root_sq.symm.trans ?_
      rw [(hev' h0).2, zero_pow two_ne_zero])
    exact Γ.arcCoe_ne_link ⟨hs.1.lt_of_ne' hs0, hs.2.lt_of_ne hs1⟩ i u
      (Quaternion.linearIsometryEquivTuple.symm.injective (h.symm.trans h2))
  obtain ⟨ε', hε', hh⟩ := exists_holonomyAround_mul_self hA hζ hΨ hs ht0.1 hne
  obtain ⟨ρ, hρ0, hρ, hρ'⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ ρ ^ 2 < ε' := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ε ∧ ρ ^ 2 < ε' :=
      nhdsWithin_le_nhds ((gt_mem_nhds hε).and
        ((continuous_pow 2).continuousAt.eventually (gt_mem_nhds (by simpa))))
    exact (h.and self_mem_nhdsWithin).exists.imp fun ρ h => ⟨h.2, h.1⟩
  obtain ⟨h1, h2, h3⟩ := hh (ρ ^ 2) (by positivity) hρ'
  -- the two lifts of a small circle
  let w (τ : ℝ) : ℂ := ρ * Complex.exp ((τ / 2 : ℝ) * Complex.I)
  have hw (τ : ℝ) : ‖w τ‖ < ε := by
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hρ0.le]
  have hwc (τ : ℝ) : (e.symm (t, w τ)).point =
      Ψ.symm (t, 0, (ρ ^ 2 : ℝ) * Complex.exp (τ * Complex.I)) := by
    rw [(het _ (hbt (hw τ)).1).2, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hexp (τ : ℝ) : ‖((ρ ^ 2 : ℝ) * Complex.exp (τ * Complex.I) : ℂ)‖ = ρ ^ 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by positivity)]
  have hD (τ : ℝ) : (e.symm (t, w τ)).point ∈ Γ.complement := by
    rw [hwc]
    exact (h1 _ (hexp τ)).2
  have hR (τ : ℝ) : IsAdjointFrame (radialForm A)
      (fun τ : ℝ => Ψ.symm (t, 0, (ρ ^ 2 : ℝ) * Complex.exp (τ * Complex.I)))
      (fun τ => r (e.symm (t, w τ))) τ := by
    have hf : ContinuousAt (fun τ => e.symm (t, w τ)) τ := ContinuousAt.comp (g := e.symm)
      (f := fun τ : ℝ => (t, w τ)) (e.continuousAt_symm (hbt (hw τ)).1) (by fun_prop)
    have h5 := IsAdjointFrame.comp (f := fun τ => e.symm (t, w τ)) ((hbt (hw τ)).2.1 (hD τ)) hf
    simp only [hwc] at h5
    exact h5
  have hw2 : w (2 * π) = -w 0 := by
    simp only [w]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_pi_mul_I]
    simp
  have h4 : e.symm (t, w (2 * π)) = (-1 : ℤˣ) • e.symm (t, w 0) := by
    have h5 : (-1 : ℤˣ) • e.symm (t, w 0) ∈ e.source := by
      have h6 := e.map_target (hbt (hw 0)).1
      rw [hes] at h6 ⊢
      exact h6
    have h6 : e ((-1 : ℤˣ) • e.symm (t, w 0)) = (t, w (2 * π)) := by
      rw [hev, point_smul, root_smul, (hev' (hw 0)).1, (hev' (hw 0)).2, hw2]
      simp
    rw [← h6, e.left_inv h5]
  obtain ⟨q, hq⟩ := exists_mul_mul_star_ne h3
  obtain ⟨q, rfl⟩ := (r (e.symm (t, w 0))).1.surjective q
  refine hq ?_
  have h5 := IsAdjointFrame.apply_mul_two_pi_radialForm h2 (fun τ => (h1 _ (hexp τ)).2.1)
    (fun τ => ?_) hR 1 q
  · rw [pow_one, Nat.cast_one, one_mul, h4,
      not_not.1 (not_and.1 (hbt (hw 0)).2.2 (hD 0))] at h5
    exact h5.symm
  · rw [Complex.ofReal_add, add_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_periodic]

/-- Near the link the parallel frames over the two sheets differ by a constant. -/
private theorem DoubleCover.exists_eventually_smul_eq {ζ : ℍ[ℝ] → ℂ} (hA : IsSingularModel Γ A)
    (hζ : IsDefiningFunction Γ ζ)
    (T : InstantonKnot.MetricFrame (𝓡 3) (DoubleCover hζ.simpleFunction) 3)
    {y : DoubleCover hζ.simpleFunction} (hy : y.root = 0) :
    ∃ (r : DoubleCover hζ.simpleFunction → automorphisms) (C : automorphisms),
      IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement} r y ∧ C ≠ 1 ∧
        ∀ᶠ z in 𝓝 y, z.point ∈ Γ.complement → r ((-1 : ℤˣ) • z) = r z * C := by
  have hyc : y.point ∉ Γ.complement := fun h =>
    h.2 (Or.inl ((hζ.2.1 _ y.norm_point).1 (by
      refine y.root_sq.symm.trans ?_
      rw [hy, zero_pow two_ne_zero])))
  obtain ⟨r, hr⟩ := exists_isAdjointFrameNear hA T hyc
  have hneg : Continuous fun z : DoubleCover hζ.simpleFunction => (-1 : ℤˣ) • z :=
    continuous_smul (-1)
  have hr' : IsAdjointFrameNear (radialForm A) point {z | z.point ∈ Γ.complement}
      (fun z => r ((-1 : ℤˣ) • z)) y := by
    have h1 := hneg.tendsto y
    rw [neg_one_smul_eq_iff.2 hy] at h1
    filter_upwards [h1.eventually hr] with z hz hzD
    exact (hz hzD).comp hneg.continuousAt
  obtain ⟨C, hC⟩ := hr.exists_eventually_eq_mul hr' contMDiff_point.continuous
    fun U hU => exists_isPreconnected_inter T y hU
  rw [eventually_nhdsWithin_iff] at hC
  refine ⟨r, C, hr, fun h1 => frequently_smul_ne hA hζ hy hr ?_, hC⟩
  filter_upwards [hC] with z hz h
  exact h.2 (by rw [hz h.1, h1, mul_one])

/-- **The bundle of a model connection is twisted** at the points of the link. -/
theorem IsSphere.isTwistedAt {ζ : SimpleFunction} (hζ : IsDefiningFunction Γ ζ.toFun)
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    (hF : IsSphere Γ.complement G A R F fun x => x.1) (hA : IsSingularModel Γ A) {x : ConeSphere ζ}
    (hx : ζ.toFun x.1 = 0) : F.IsTwistedAt x := by
  set y : Cover (𝓡 3) (ConeSphere ζ) := lift x
  have hyx : (proj y : ConeSphere ζ) = x := proj_lift x
  have hyp : DoubleCover.point y = x.1 := congrArg Subtype.val hyx
  have hy0 : DoubleCover.root y = 0 :=
    sq_eq_zero_iff.1 ((DoubleCover.root_sq y).trans (by rw [hyp, hx]))
  obtain ⟨r, C, hr, hC1, hC⟩ := DoubleCover.exists_eventually_smul_eq hA hζ T.cover hy0
  refine MetricBundle.isTwistedAt_of_isParallelAt hF.isThin (P := fun z => (r z).1) ?_
    (σ := fun z : DoubleCover ζ => (-1 : ℤˣ) • z) ?_ (C := C.1) (fun h => hC1 (Subtype.ext h)) ?_
  · filter_upwards [hr] with z hz hzV q
    exact hF.isReading.isParallelAt (not_not.1 hzV) (fun a => hF.re_eq_zero a (not_not.1 hzV))
      (hz (not_not.1 hzV)) q
  · have h4 := (DoubleCover.continuous_smul (ζ := ζ) (-1)).tendsto y
    rwa [DoubleCover.neg_one_smul_eq_iff.2 hy0] at h4
  · filter_upwards [hC] with z hz hzV
    exact ⟨hzV, rfl, congrArg Subtype.val (hz (not_not.1 hzV))⟩

end Orbifold

end FurtherProofs
