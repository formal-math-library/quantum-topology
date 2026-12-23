/-
The frame of a connection which is parallel along the first angle.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyShifted
import Canon.Lemmas.FurtherProofs.SplitCircles.Planar
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.ExtendFrom

/-!
# Frames which are parallel along the first angle

Along the first angle a connection for the split circles is integrable, so it has a frame which is
parallel in this direction, is `1` where the angle is `π`, and extends continuously to both ends of
the turn.

## Main results

* `FurtherProofs.SplitCircles.star_mul_eq_of_hasDerivAt`: parallel frames along a line differ by
  a constant.
* `FurtherProofs.SplitCircles.IsConnection.exists_contDiffOn_frame`: the frame exists.
-/

open scoped ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.SplitCircles

local instance : StarModule ℝ ℍ[ℝ] :=
  ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩

/-! ### The equation along the first angle -/

/-- Two solutions of `u' = -a u` with imaginary `a` differ by a constant factor. -/
theorem star_mul_eq_of_hasDerivAt {a u v : ℝ → ℍ[ℝ]} {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) (ha : ∀ t ∈ I, (a t).re = 0)
    (hu : ∀ t ∈ I, HasDerivAt u (-(a t * u t)) t) (hv : ∀ t ∈ I, HasDerivAt v (-(a t * v t)) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) : star (u s) * v s = star (u t) * v t := by
  have h : ∀ r ∈ I, HasDerivAt (fun r => star (u r) * v r) 0 r := fun r hr => by
    refine ((hu r hr).star.mul (hv r hr)).congr_deriv ?_
    rw [star_neg, star_mul, Quaternion.star_eq_neg.2 (ha r hr)]
    noncomm_ring
  exact hI.is_const_of_deriv_eq_zero hI'
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (h r hr).deriv) hs ht

/-- The equation `w' = -a w` over one turn, with parameters. -/
theorem exists_solution {a : ℝ × ℝ × ℝ → ℍ[ℝ]} (ha : ContDiffOn ℝ ∞ a slab)
    (hre : ∀ p ∈ slab, (a p).re = 0) :
    ∃ w : ℝ × ℝ × ℝ → ℍ[ℝ], ContDiffOn ℝ ∞ w slab ∧ (∀ p ∈ slab, ‖w p‖ = 1) ∧
      (∀ x, w (Real.pi, x) = 1) ∧ ∀ t x, t ∈ Ioo 0 (2 * Real.pi) →
        HasDerivAt (fun s => w (s, x)) (-(a (t, x) * w (t, x))) t := by
  let φ : ℝ → ℝ := fun s => Real.pi + 2 * Real.arctan s
  have hφ (p : ℝ × ℝ × ℝ) : (φ p.1, p.2) ∈ slab := by
    have h1 := Real.neg_pi_div_two_lt_arctan p.1
    have h2 := Real.arctan_lt_pi_div_two p.1
    exact ⟨⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩, mem_univ _⟩
  have hcos : ∀ t ∈ Ioo 0 (2 * Real.pi), 0 < Real.cos ((t - Real.pi) / 2) := fun t ht =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let b : ℝ × ℝ × ℝ → ℍ[ℝ] := fun p => (2 / (1 + p.1 ^ 2)) • a (φ p.1, p.2)
  have hb : ContDiff ℝ ∞ b := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (2 : ℝ) / (1 + p.1 ^ 2) :=
      contDiff_const.div (by fun_prop) fun p => by positivity
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (φ p.1, p.2) :=
      (contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_fst))).prodMk
        contDiff_snd
    exact h1.smul (ha.comp_contDiff h2 hφ)
  have hbre : ∀ p, (b p).re = 0 := fun p => by simp [b, hre _ (hφ p)]
  refine ⟨fun p => LinearTransport.fromBase 0 b (Real.tan ((p.1 - Real.pi) / 2), p.2), ?_,
    fun p _ => LinearTransport.norm_fromBase 0 hb hbre _,
    fun x => by simpa using LinearTransport.fromBase_base 0 hb x, fun t x ht => ?_⟩
  · refine (LinearTransport.contDiff_fromBase 0 hb).comp_contDiffOn
      (ContDiffOn.prodMk (fun p hp => ?_) contDiff_snd.contDiffOn)
    exact (ContDiffAt.comp (g := Real.tan) (f := fun p : ℝ × ℝ × ℝ => (p.1 - Real.pi) / 2) p
      (Real.contDiffAt_tan.2 (hcos p.1 hp.1).ne') (by fun_prop)).contDiffWithinAt
  · have h1 : HasDerivAt (fun s : ℝ => Real.tan ((s - Real.pi) / 2))
        (1 / Real.cos ((t - Real.pi) / 2) ^ 2 * (1 / 2)) t :=
      HasDerivAt.comp (h₂ := Real.tan) (h := fun s : ℝ => (s - Real.pi) / 2) t
        (Real.hasDerivAt_tan (hcos t ht).ne') (((hasDerivAt_id t).sub_const _).div_const 2)
    have h2 : φ (Real.tan ((t - Real.pi) / 2)) = t := by
      simp only [φ]
      rw [Real.arctan_tan (by linarith [ht.1]) (by linarith [ht.2])]
      ring
    refine ((LinearTransport.hasDerivAt_fromBase 0 hb _ x).scomp t h1).congr_deriv ?_
    have h3 : 1 / Real.cos ((t - Real.pi) / 2) ^ 2 * (1 / 2) *
        (2 / (1 + Real.tan ((t - Real.pi) / 2) ^ 2)) = 1 := by
      have h4 := hcos t ht
      rw [← Real.inv_one_add_tan_sq h4.ne']
      field_simp
    simp only [b, h2]
    rw [← neg_mul, ← smul_neg, smul_mul_assoc, smul_smul, h3, one_smul]

/-! ### The ends of the turn -/

/-- A primitive of the weight `1 / √t + 1 / √(2 π - t)`. -/
def weight (t : ℝ) : ℝ := 2 * √t - 2 * √(2 * Real.pi - t)

/-- The primitive is continuous. -/
theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

/-- The derivative of the primitive. -/
theorem hasDerivAt_weight {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    HasDerivAt weight ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹) t := by
  have h1 := (Real.hasDerivAt_sqrt ht.1.ne').const_mul 2
  have h2 := (Real.hasDerivAt_sqrt (sub_pos.2 ht.2).ne').comp_const_sub (2 * Real.pi) t
  refine (h1.sub (h2.const_mul 2)).congr_deriv ?_
  ring

/-- Functions whose derivative is bounded by the weight. -/
theorem norm_sub_le_of_hasDerivAt {u u' : ℝ → ℍ[ℝ]} {M : ℝ}
    (hu : ∀ t ∈ Ioo 0 (2 * Real.pi), HasDerivAt u (u' t) t)
    (hM : ∀ t ∈ Ioo 0 (2 * Real.pi), ‖u' t‖ ≤ M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹))
    {s t : ℝ} (hs : s ∈ Ioo 0 (2 * Real.pi)) (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    ‖u t - u s‖ ≤ |M * weight t - M * weight s| := by
  wlog h : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this ht hs (le_of_not_ge h)
  have hI : Icc s t ⊆ Ioo 0 (2 * Real.pi) := fun r hr => ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
  refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun r => u r - u s) (f' := u')
    (B := fun r => M * weight r - M * weight s)
    (fun r hr => ((hu r (hI hr)).sub_const _).continuousAt.continuousWithinAt)
    (fun r hr => ((hu r (hI ⟨hr.1, hr.2.le⟩)).sub_const _).hasDerivWithinAt) (by simp)
    ((continuous_const.mul continuous_weight).sub continuous_const).continuousOn
    (fun r hr => (((hasDerivAt_weight (hI ⟨hr.1, hr.2.le⟩)).const_mul M).sub_const _
      ).hasDerivWithinAt) (fun r hr => hM r (hI ⟨hr.1, hr.2.le⟩)) ⟨h, le_rfl⟩).trans (le_abs_self _)

/-- A continuous function on the slab which varies along the first angle as the primitive of the
weight does, uniformly over compact sets, has limits at both ends of the turn. -/
theorem exists_tendsto {w : ℝ × ℝ × ℝ → ℍ[ℝ]} (hw : ContinuousOn w slab)
    (hM : ∀ C, IsCompact C → ∃ M : ℝ, ∀ s ∈ Ioo 0 (2 * Real.pi), ∀ t ∈ Ioo 0 (2 * Real.pi),
      ∀ x ∈ C, ‖w (t, x) - w (s, x)‖ ≤ |M * weight t - M * weight s|) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ closure slab) : ∃ q, Tendsto w (𝓝[slab] p) (𝓝 q) := by
  obtain ⟨t₀, x₀⟩ := p
  have hp' := mem_closure_iff_nhdsWithin_neBot.1 hp
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨hp'.map w, fun ε hε => ?_⟩)
  obtain ⟨M, hM⟩ := hM _ (isCompact_closedBall x₀ 1)
  have h1 : ∀ᶠ t in 𝓝 t₀, |M * weight t - M * weight t₀| < ε / 8 :=
    ((continuous_const.mul continuous_weight).tendsto t₀).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  have ht₀ : t₀ ∈ closure (Ioo 0 (2 * Real.pi)) := by
    rw [closure_slab] at hp
    exact (closure_Ioo Real.two_pi_pos.ne).symm ▸ hp.1
  obtain ⟨δ, hδ, hδI⟩ := mem_closure_iff_nhds.1 ht₀ _ h1
  have h2 : ∀ᶠ x in 𝓝 x₀, dist (w (δ, x)) (w (δ, x₀)) < ε / 8 :=
    (ContinuousAt.comp (f := fun x => (δ, x))
      (hw.continuousAt (isOpen_slab.mem_nhds ⟨hδI, mem_univ x₀⟩)) (by fun_prop)).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  have h3 : ∀ᶠ p in 𝓝[slab] (t₀, x₀), dist (w p) (w (δ, x₀)) < ε / 2 := by
    filter_upwards [nhdsWithin_le_nhds
      (h1.prod_nhds (h2.and (Metric.closedBall_mem_nhds x₀ one_pos))), self_mem_nhdsWithin]
      with p hp hps
    have h4 := hM δ hδI p.1 hps.1 p.2 hp.2.2
    have h5 : |M * weight p.1 - M * weight δ| < ε / 4 := by
      have h6 := abs_lt.1 hp.1
      have h7 := abs_lt.1 hδ.out
      exact abs_lt.2 ⟨by linarith [h6.1, h7.2], by linarith [h6.2, h7.1]⟩
    refine (dist_triangle _ (w (δ, p.2)) _).trans_lt ?_
    rw [dist_eq_norm (w p)]
    linarith [hp.2.1]
  refine ⟨_, image_mem_map h3, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact (dist_triangle_right _ _ (w (δ, x₀))).trans_lt ((add_lt_add hp hq).trans_eq (add_halves ε))

variable {D : Set (ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {w : ℝ × ℝ × ℝ → ℍ[ℝ]}

/-- The frame which is parallel along the first angle and is `1` in the middle. -/
theorem IsConnection.exists_contDiffOn_frame (hA : IsConnection D A) :
    ∃ w, IsFrame A w ∧ ContDiffOn ℝ ∞ w slab ∧ ∀ x, w (Real.pi, x) = 1 := by
  obtain ⟨w, hw, hw1, hwπ, hwd⟩ := exists_solution (a := fun p => A p (1, 0))
    (hA.contDiffOn.clm_apply contDiffOn_const) fun p hp => hA.re (.inl hp) _
  have hcl : ∀ p ∈ closure slab, ∃ q, Tendsto w (𝓝[slab] p) (𝓝 q) := fun p hp => by
    refine exists_tendsto hw.continuousOn (fun C hC => ?_) hp
    obtain ⟨M, hM⟩ := hA.norm_le hC
    refine ⟨M, fun s hs t ht x hx => norm_sub_le_of_hasDerivAt (hwd · x) (fun r hr => ?_) hs ht⟩
    rw [norm_neg, norm_mul, hw1 _ ⟨hr, mem_univ x⟩, mul_one]
    exact (((A (r, x)).le_opNorm _).trans_eq (by simp [Prod.norm_def])).trans (hM r hr x hx)
  have he : ∀ p ∈ slab, extendFrom slab w p = w p := extendFrom_extends hw.continuousOn
  refine ⟨extendFrom slab w, ⟨closure_slab ▸ continuousOn_extendFrom subset_rfl hcl,
    fun {t} x ht => ?_, fun {t} x ht => ?_⟩, hw.congr he,
    fun x => (he _ (mem_slab x)).trans (hwπ x)⟩
  · have hp : (t, x) ∈ closure slab := closure_slab ▸ ⟨ht, mem_univ x⟩
    have := mem_closure_iff_nhdsWithin_neBot.1 hp
    refine tendsto_nhds_unique (tendsto_extendFrom (hcl _ hp)).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with p hp using (hw1 p hp).symm
  · rw [he _ ⟨ht, mem_univ x⟩]
    refine (hwd t x ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using he _ ⟨hs, mem_univ x⟩

end FurtherProofs.SplitCircles
