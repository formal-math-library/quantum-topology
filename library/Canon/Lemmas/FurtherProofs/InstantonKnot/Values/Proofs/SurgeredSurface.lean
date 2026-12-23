/-
A surface is surgered along with its 3-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.BandSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurgeryMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Surgery on a 3-manifold and a surface

A surface is a fibre of a map to the circle.  A knot in the surface has a band in it, and the
surgery along the framing of the surface compresses the surface: the map goes on to the new solid
torus, where the surface consists of two discs.

## Main results

* `InstantonKnot.exists_surgeredSurface`: the new surface.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function Topology Clasper FurtherTheory.NullMove Surface

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (IsCircleMap)

/-- A smooth positive function which is the radius away from the origin. -/
theorem exists_smooth_radius : ∃ R : ℂ → ℝ, ContDiff ℝ ∞ R ∧ (∀ v, 0 < R v) ∧
    ∀ v, 1 / 2 ≤ ‖v‖ → R v = ‖v‖ := by
  let b : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun v => b v + (1 - b v) * ‖v‖, contDiff_iff_contDiffAt.2 fun v => ?_, fun v => ?_,
    fun v hv => ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [b.eventuallyEq_one] with w hw
      simp only [hw, Pi.one_apply, sub_self, zero_mul, add_zero]
    · exact b.contDiffAt.add ((contDiffAt_const.sub b.contDiffAt).mul (contDiffAt_norm ℝ hv))
  · rcases eq_or_ne v 0 with rfl | hv
    · simp [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b] : (0 : ℝ) ≤ b.rIn))]
    · have h1 := norm_pos_iff.2 hv
      rcases (b.nonneg (x := v)).eq_or_lt with h0 | h0
      · simpa [← h0] using h1
      · nlinarith [b.le_one (x := v), mul_nonneg (sub_nonneg.2 (b.le_one (x := v))) h1.le]
  · simp [b.zero_of_le_dist (by simpa [b] using hv)]

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {κ : ℝ × ℂ → M} {f : M → N} {ν : ℝ × ℂ → N} {E : M → ℂ} {g : ℕ} {u : ℝ → ℝ}

/-- **A surface is surgered along with its manifold.** -/
theorem exists_surgeredSurface (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν)
    (hE : IsCircleMap E) (hr : ∀ y, E y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0)
    (ht : IsOfType {y | E y = 1} g 0 0) (hu : ContDiff ℝ ∞ u)
    (hu0 : ∀ x, Complex.exp (u x * Complex.I) = 1 ↔ x = 0) (hu' : deriv u 0 ≠ 0)
    (hEκ : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → E (κ p) = Complex.exp (u p.2.im * Complex.I))
    {β : Circle × ℝ → {y | E y = 1}} (hβ : IsOpenEmbedding β)
    (hβκ : ∀ t x : ℝ, |x| ≤ 1 → (β (Circle.exp t, x) : M) = κ (t, x))
    (hconn : IsConnected (range fun z : Circle => β (z, 0))ᶜ) :
    ∃ η : N → ℂ, IsCircleMap η ∧ (∀ p ∉ κ '' (univ ×ˢ closedBall 0 (1 / 2)), η (f p) = E p) ∧
      (∃ c : ℝ, ∀ s : ℝ, η (ν (s, 0)) = Complex.exp (u (c * Real.sin s) * Complex.I)) ∧
        (∀ y, η y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η y ≠ 0) ∧ IsOfType {y | η y = 1} (g - 1) 0 0 := by
  have := h.t2Space
  obtain ⟨R, hR, hR0, hR1⟩ := exists_smooth_radius
  let X : ℝ × ℂ → ℂ := fun q => Complex.exp (u (-R q.2 * Real.sin q.1) * Complex.I)
  have hX : ContDiff ℝ ∞ X := (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (hu.comp ((hR.comp contDiff_snd).neg.mul (Real.contDiff_sin.comp contDiff_fst)))).mul
      contDiff_const))
  have hper : ∀ s t : ℝ, Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) →
      ∀ w, X (s, w) = X (t, w) := fun s t hst w => by
    have h1 : Real.sin s = Real.sin t := by
      simpa [Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hst
    simp only [X, h1]
  have hEX : ∀ t φ r : ℝ, r ∈ Ioo (1 / 2 : ℝ) 1 → E (κ (t, (r : ℂ) * Complex.exp (φ * Complex.I))) =
      X (-φ, (r : ℂ) * Complex.exp (t * Complex.I)) := fun t φ r hr => by
    have h1 : ∀ a : ℝ, ‖(r : ℂ) * Complex.exp (a * Complex.I)‖ = r := fun a => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (by linarith [hr.1])]
    have h2 := (hR1 _ ((h1 t).symm ▸ hr.1.le)).trans (h1 t)
    rw [hEκ _ (by rw [h1]; exact hr.2.le)]
    simp [X, h2, Complex.exp_ofReal_mul_I_im]
  obtain ⟨η, hη, hηf, hην⟩ := exists_glued_of_isFramedSurgery h hE.contMDiff hX hper
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hEX
  have hcases : ∀ a ∈ Ico (0 : ℝ) 1, ∀ y, (∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ ν q = y) ∨
      ∃ p ∉ κ '' (univ ×ˢ closedBall 0 a), f p = y := fun a ha y =>
    (newTube_or_of_isFramedSurgery h ha.1 ha.2 y).imp_left fun ⟨q, hq, e⟩ =>
      ⟨q, hq.trans_lt ha.2, e⟩
  have hD := tubeCores_subset κ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨η, ⟨hη, fun y => ?_⟩, hηf, ⟨-R 0, fun s => hην _ (by simp)⟩, fun y hy h0 => ?_, ?_⟩
  · rcases hcases (1 / 2) (by norm_num) y with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [hην q hq, Complex.norm_exp_ofReal_mul_I]
    · rw [hηf p hp, hE.norm_eq_one]
  · rcases hcases (1 / 2) (by norm_num) y with ⟨⟨s, v⟩, hq, rfl⟩ | ⟨p, hp, rfl⟩
    · have h1 : -R v * Real.sin s = 0 := (hu0 _).1 ((hην _ hq).symm.trans hy)
      have h2 : Real.sin s = 0 := (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (hR0 v).ne')
      have h3 : HasDerivAt (fun s => X (s, v))
          (Complex.exp (u (-R v * Real.sin s) * Complex.I) *
            ((deriv u (-R v * Real.sin s) * (-R v * Real.cos s) : ℝ) * Complex.I)) s :=
        (((hu.differentiable (by simp) _).hasDerivAt.comp s
          ((Real.hasDerivAt_sin s).const_mul (-R v))).ofReal_comp.mul_const Complex.I).cexp
      have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => ν (s, v)) s :=
        (((h.2.2.2.2.1 ()).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩)).comp s
            (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
      have h5 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) η (ν (s, v)) 0 :=
        h0 ▸ (hη.mdifferentiableAt (by simp)).hasMFDerivAt
      have h6 := (h5.comp s h4.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := fun s => X (s, v)) (.of_forall fun t => (hην (t, v) hq).symm)
      have h7 : (0 : ℂ) = (1 : ℝ) • _ :=
        DFunLike.congr_fun (hasMFDerivAt_unique h6 h3.hasFDerivAt.hasMFDerivAt) (1 : ℝ)
      have h8 : Real.cos s ≠ 0 := fun h8 => by simpa [h2, h8] using Real.sin_sq_add_cos_sq s
      rw [h1, one_smul] at h7
      have h9 : ((deriv u 0 * (-R v * Real.cos s) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero hu' (mul_ne_zero (neg_ne_zero.2 (hR0 v).ne') h8)
      exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero h9 Complex.I_ne_zero) h7.symm
    · have hp' : p ∉ GraphClasper.tubeCores fun _ : Unit => κ := fun h1 => hp (hD h1)
      have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) f p := (h.2.1.contMDiffAt
        (h.1.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds hp')).mdifferentiableAt (by simp)
      have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) η (f p) 0 :=
        h0 ▸ (hη.mdifferentiableAt (by simp)).hasMFDerivAt
      refine hr p ((hηf p hp).symm.trans hy) (((h2.comp p h1.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := E) ?_).mfderiv.trans (ContinuousLinearMap.zero_comp _))
      filter_upwards [(isClosed_image_of_isFramedTubes h.1
        (by norm_num : (1 / 2 : ℝ) ≤ 1)).isOpen_compl.mem_nhds hp] with q hq
      exact (hηf q hq).symm
  · let an : Fin 2 → ℝ := ![0, Real.pi]
    let sg : Fin 2 → ℝ := ![1, -1]
    have hsg : ∀ i, |sg i| = 1 := fun i => by fin_cases i <;> simp [sg]
    have han : ∀ i, Complex.exp ((-an i : ℝ) * Complex.I) = sg i := fun i => by
      fin_cases i <;> simp [an, sg, Complex.exp_neg]
    have hsin : ∀ i, Real.sin (an i) = 0 := fun i => by fin_cases i <;> simp [an]
    -- the new solid torus near the discs
    have hνβ : ∀ i (v : ℂ), v ≠ 0 → ‖v‖ < 1 →
        ν (an i, v) = f (β (Circle.exp v.arg, sg i * ‖v‖)) ∧
          (β (Circle.exp v.arg, sg i * ‖v‖) : M) ∉ GraphClasper.tubeCores fun _ : Unit => κ :=
      fun i v hv hv1 => by
        obtain ⟨-, h2, h3⟩ := apply_tube_of_isFramedSurgery h () (an i) hv hv1
        have h4 : (β (Circle.exp v.arg, sg i * ‖v‖) : M) =
            κ (v.arg, ‖v‖ * Complex.exp ((-an i : ℝ) * Complex.I)) := by
          rw [hβκ _ _ (by rw [abs_mul, hsg, one_mul, abs_norm]; exact hv1.le), han]
          push_cast
          rw [mul_comm]
        rw [h4]
        exact ⟨h3.symm, h2⟩
    let βb : Circle × ℝ → {y | E y = 1} := fun p => β (p.1, 3 / 4 * p.2)
    have hβb : IsOpenEmbedding βb := hβ.comp (IsOpenEmbedding.id.prodMap
      (Homeomorph.mulLeft₀ (3 / 4 : ℝ) (by norm_num)).isOpenEmbedding)
    have hband : ∀ z x, β (z, x) ∈ βb '' (univ ×ˢ Ioo (-1 : ℝ) 1) ↔ |x| < 3 / 4 := fun z x => by
      constructor
      · rintro ⟨p, ⟨-, hp⟩, hpx⟩
        obtain rfl : 3 / 4 * p.2 = x := congrArg Prod.snd (hβ.injective hpx)
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [abs_lt.2 hp]
      · refine fun hx => ⟨(z, 4 / 3 * x), ⟨mem_univ _, abs_lt.1 ?_⟩, congrArg β (Prod.ext rfl ?_)⟩
        · rw [abs_mul, abs_of_pos (by norm_num)]
          linarith
        · ring
    have hκβ : ∀ (x : {y | E y = 1}) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → κ (t, w) = x →
        x = β (Circle.exp t, w.re) ∧ |w.re| = ‖w‖ := fun x t w hw hx => by
      have h1 : w.im = 0 := (hu0 _).1 (by rw [← hEκ (t, w) hw, hx]; exact x.2)
      have h2 := Complex.abs_re_eq_norm.2 h1
      refine ⟨Subtype.ext ?_, h2⟩
      rw [hβκ _ _ (h2.trans_le hw), ← hx]
      exact congrArg (fun z => κ (t, z)) (Complex.ext rfl h1)
    have hQD : ∀ x ∈ (βb '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ,
        (x : M) ∉ κ '' (univ ×ˢ closedBall 0 (1 / 2)) := by
      rintro x hx ⟨⟨t, w⟩, ⟨-, hw⟩, hwx⟩
      have hw' := mem_closedBall_zero_iff.1 hw
      obtain ⟨rfl, h1⟩ := hκβ x t w (hw'.trans (by norm_num)) hwx
      exact hx ((hband _ _).2 (h1.trans_lt (hw'.trans_lt (by norm_num))))
    have hz : ∀ z : closedBall (0 : ℂ) 1, ‖(3 / 4 : ℝ) • (z : ℂ)‖ = 3 / 4 * ‖(z : ℂ)‖ := fun z => by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
    have hz2 : ∀ z : closedBall (0 : ℂ) 1, ‖(3 / 4 : ℝ) • (z : ℂ)‖ < 1 := fun z => by
      rw [hz]
      linarith [hz1 z]
    let d : Fin 2 → C(closedBall (0 : ℂ) 1, N) := fun i =>
      ⟨fun z => ν (an i, (3 / 4 : ℝ) • (z : ℂ)), (h.2.2.2.2.1 ()).continuousOn.comp_continuous
        (by fun_prop) fun z => ⟨mem_univ _, mem_ball_zero_iff.2 (hz2 z)⟩⟩
    have hQ : ∀ x ∈ (βb '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ,
        (x : M) ∉ GraphClasper.tubeCores fun _ : Unit => κ := fun x hx h1 => hQD x hx (hD h1)
    have han' : ∀ i s, Complex.exp ((an i : ℝ) * Complex.I) = Complex.exp ((s : ℝ) * Complex.I) →
        ∀ v : ℂ, ‖v‖ < 1 → ν (an i, v) = ν (s, v) := fun i s hs v hv =>
      (h.2.2.2.2.2.2.1 () () (an i, v) ⟨mem_univ _, mem_ball_zero_iff.2 hv⟩ (s, v)
        ⟨mem_univ _, mem_ball_zero_iff.2 hv⟩).2 ⟨rfl, rfl, hs⟩
    refine (isOfType_surgered ht hβb (φ := fun x => f x) (by simpa [βb] using hconn)
      (h.2.1.continuousOn.comp continuous_subtype_val.continuousOn hQ)
      (fun x hx y hy hxy => Subtype.ext (h.2.2.1 (hQ x hx) (hQ y hy) hxy)) d (fun i z w hzw => ?_)
      (disjoint_left.2 ?_) (fun i z hz' => ?_) fun i z hz' => ?_).of_homeomorph
        (Homeomorph.setCongr (Subset.antisymm ?_ fun y hy => ?_))
    · -- the discs are embedded
      have h1 := ((h.2.2.2.2.2.2.1 () () _ ⟨mem_univ _, mem_ball_zero_iff.2 (hz2 z)⟩ _
        ⟨mem_univ _, mem_ball_zero_iff.2 (hz2 w)⟩).1 hzw).2.1
      exact Subtype.ext (smul_right_injective ℂ (by norm_num : (3 / 4 : ℝ) ≠ 0) h1)
    · -- they are disjoint
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      have h1 : Complex.exp ((Real.pi : ℝ) * Complex.I) = Complex.exp ((0 : ℝ) * Complex.I) :=
        ((h.2.2.2.2.2.2.1 () () _ ⟨mem_univ _, mem_ball_zero_iff.2 (hz2 w)⟩ _
          ⟨mem_univ _, mem_ball_zero_iff.2 (hz2 z)⟩).1 hw).2.2
      rw [Complex.exp_pi_mul_I, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
      norm_num at h1
    · -- their boundary
      have h1 : ‖(3 / 4 : ℝ) • (z : ℂ)‖ = 3 / 4 := by rw [hz, hz', mul_one]
      have h2 := (hνβ i _ (norm_ne_zero_iff.1 (by rw [h1]; norm_num)) (hz2 z)).1
      rw [h1, mul_comm] at h2
      exact ⟨Circle.exp ((3 / 4 : ℝ) • (z : ℂ)).arg, sg i, hsg i, h2.symm⟩
    · obtain ⟨x, hx, hxz⟩ := hz'
      have h1 : (3 / 4 : ℝ) • (z : ℂ) ≠ 0 := fun h1 =>
        h.2.2.2.2.2.2.2.1 () (an i) ⟨x, hQ x hx, hxz.trans (congrArg (fun v => ν (an i, v)) h1)⟩
      obtain ⟨h2, h3⟩ := hνβ i _ h1 (hz2 z)
      rw [Subtype.ext (h.2.2.1 (hQ x hx) h3 (hxz.trans h2)), mem_compl_iff, hband, abs_mul, hsg,
        one_mul, abs_norm, hz] at hx
      linarith [hz1 z]
    · refine union_subset ?_ (iUnion_subset fun i => range_subset_iff.2 fun z => ?_)
      · rintro _ ⟨x, hx, rfl⟩
        exact (hηf x (hQD x hx)).trans x.2
      · exact (hην _ (hz2 z)).trans ((hu0 _).2 (by rw [hsin, mul_zero]))
    · rcases hcases (3 / 4) (by norm_num) y with
        ⟨⟨s, v⟩, hv, rfl⟩ | ⟨p, hp, rfl⟩
      · have h1 : -R v * Real.sin s = 0 := (hu0 _).1 ((hην _ hv).symm.trans hy)
        have h2 : Real.sin s = 0 := (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (hR0 v).ne')
        obtain ⟨i, hi⟩ :
            ∃ i, Complex.exp ((an i : ℝ) * Complex.I) = Complex.exp (s * Complex.I) := by
          have h3 : Complex.exp (s * Complex.I) = Real.cos s := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_sin, h2]
            simp
          rw [h3]
          rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with h4 | h4
          · exact ⟨0, by simp [an, h4]⟩
          · exact ⟨1, by simp [an, h4]⟩
        rw [← han' i s hi v hv]
        rcases le_or_gt ‖v‖ (3 / 4) with h3 | h3
        · refine .inr (mem_iUnion.2 ⟨i, ⟨(4 / 3 : ℝ) • v, ?_⟩, ?_⟩)
          · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith
          · exact congrArg (fun v => ν (an i, v)) (by rw [smul_smul]; norm_num)
        · have h4 : v ≠ 0 := norm_ne_zero_iff.1 (by linarith)
          refine .inl ⟨_, ?_, (hνβ i v h4 hv).1.symm⟩
          rw [mem_compl_iff, hband, abs_mul, hsg, one_mul, abs_norm]
          exact h3.not_gt
      · have h1 : p ∉ κ '' (univ ×ˢ closedBall 0 (1 / 2)) := fun h1 => hp (image_mono
          (prod_mono_right (closedBall_subset_closedBall (by norm_num))) h1)
        refine .inl ⟨⟨p, (hηf p h1).symm.trans hy⟩, ?_, rfl⟩
        rintro ⟨⟨z, x⟩, ⟨-, hx⟩, hxp⟩
        have h2 : |3 / 4 * x| < 3 / 4 := (hband _ _).1 ⟨_, ⟨mem_univ z, hx⟩, rfl⟩
        refine hp ⟨((z : ℂ).arg, (3 / 4 * x : ℝ)), ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, Complex.norm_real]
          exact h2.le
        · rw [← hβκ _ _ (h2.le.trans (by norm_num)), Circle.exp_arg]
          exact congrArg Subtype.val hxp

end FurtherProofs.InstantonKnot
