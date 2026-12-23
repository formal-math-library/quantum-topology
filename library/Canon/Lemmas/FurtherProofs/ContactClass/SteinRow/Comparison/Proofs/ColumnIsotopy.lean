/-
The body of an open book with columns is carried to a half of the book with a column.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Levels.TwoLevels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnLevels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ControlFields

/-!
# The isotopy of a body with a column

An isotopy carries the complement of a body about the binding and a page of an open book to a half
of the book with a column.  It moves the edge of the body along the turn of the pages, where the
pages lie between the page of the body and the opposite one; in the tube of the binding it also
changes the radius, by as little as we like.

## Main results

* `FurtherProofs.ContactClass.IsPageColumn.exists_isotopy`: the isotopy.
-/

open Set Function Filter Metric ContactClass FarFloer.Contact
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- On a compact set a small multiple of a function makes another one positive, if this one is not
negative and the first one is positive at its zeros. -/
theorem eventually_forall_add_mul_pos {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsCompact C) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ C, 0 ≤ f x ∧ (f x = 0 → 0 < g x)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ C, 0 < f x + e * g x := by
  have h0 := hC.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun e x => x ∈ C → 0 < e → 0 < f x + e * g x) fun x hx => ?_
  · filter_upwards [h0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he he0 x hx
      using he x hx hx he0
  · rcases (h x hx).1.eq_or_lt with h1 | h1
    · have h2 := hg.continuousAt.eventually_const_lt ((h x hx).2 h1.symm)
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ), x)).eventually h2] with z hz hzC hz0
      exact add_pos_of_nonneg_of_pos (h z.2 hzC).1 (mul_pos hz0 hz)
    · have h2 : Continuous fun z : ℝ × X => f z.2 + z.1 * g z.2 := by fun_prop
      filter_upwards [(h2.tendsto ((0 : ℝ), x)).eventually_const_lt (by simpa)] with z hz _ _
      exact hz

/-- From an angle in the upper half plane to the right angle the sine grows. -/
theorem sin_le_sin_sub {s u : ℝ} (hs : s ∈ Ioo 0 Real.pi) (hu : u ∈ uIcc 0 (s - Real.pi / 2)) :
    Real.sin s ≤ Real.sin (s - u) := by
  have h1 : |s - Real.pi / 2 - u| ≤ |s - Real.pi / 2| := by
    simpa using abs_sub_right_of_mem_uIcc hu
  rw [← Real.cos_sub_pi_div_two s, ← Real.cos_sub_pi_div_two (s - u), ← Real.cos_abs,
    ← Real.cos_abs (s - u - _), sub_right_comm]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (abs_le.2 ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩) h1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The norm of the book function in the tube. -/
theorem norm_bookFunction_tube (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ‖bookFunction π T (T 0 (t, w))‖ = radialWeight ‖w‖ := by
  have h1 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [bookFunction_apply, radialMap, norm_smul, norm_div, norm_norm,
    Real.norm_of_nonneg (radialWeight_pos h1).le, div_mul_cancel₀ _ h1.ne']

/-- Off the open tube the book function has norm one. -/
theorem IsSmoothTurn.norm_bookFunction_of_notMem (h : IsSmoothTurn π T H) {x : M}
    (hx : x ∉ T.openTube) : ‖bookFunction π T x‖ = 1 := by
  by_cases hc : x ∈ T.closedTube
  · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hc
    obtain rfl := Subsingleton.elim i 0
    have h1 : 1 ≤ ‖p.2‖ := not_lt.1 fun h1 =>
      hx (mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 h1⟩, rfl⟩)
    exact (norm_bookFunction_tube p.1 (norm_pos_iff.1 (one_pos.trans_le h1))).trans
      (radialWeight_of_one_le h1)
  · rw [bookFunction_of_notMem h.angle_tube hc]
    refine (h.angle x fun h1 => hc ?_).2.1
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, T.core i t⟩

variable [IsManifold (𝓡 3) ∞ M] {g : ℂ → M} {r ε ν l : ℝ} {k c m : M → ℝ}

/-- **The isotopy.** -/
theorem IsPageColumn.exists_isotopy [T2Space M] [CompactSpace M]
    (hp : IsPageColumn π T H g ε ν l c m) (h : IsSmoothTurn π T H) (hg : IsPageChart L π g)
    (hk : IsColumnBody π T H g r k) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      ψ 1 '' {x | k x < 0} = {x | -(bookFunction π T x).re < c x} ∧
      ∀ x, k x = 0 → (π x).im ≤ -δ → ψ 1 x ∉ tsupport c ∧
        ∃ s ∈ Ioo 0 Real.pi, H (-s) x ∈ openPage L π ∧
          (x ∉ T.openTube → ψ 1 x = H (Real.pi / 2 - s) x) ∧
          ∀ t w, ‖w‖ < 1 → T 0 (t, w) = x → ∃ l : ℝ, 0 < l ∧ |Real.log l| ≤ η ∧ l * ‖w‖ < 1 ∧
            ψ 1 x = H (Real.pi / 2 - s) (T 0 (t, l * w)) := by
  obtain ⟨Y, E, hY, hE, hYH, hEr, horb⟩ := h.exists_controlFields hk.radius_pos hk.radius_lt_one
  set k' := columnLevel π T c m l ν with hk'
  have hks := hp.contMDiff_columnLevel h
  have hF := h.contMDiff_bookFunction.continuous
  have hr := hk.radius_pos
  have hμ : 0 < radialWeight (Real.exp (-1) * r) := radialWeight_pos (by positivity)
  set A : Set M := {x | (bookFunction π T x).im ≤ -(radialWeight (Real.exp (-1) * r) * δ)} with hA
  have hAc : IsClosed A := isClosed_le (Complex.continuous_im.comp hF) continuous_const
  have hAoff : ∀ x ∈ A, x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0 := fun x hx => by
    have h1 : (bookFunction π T x).im < 0 := lt_of_le_of_lt hx (neg_neg_of_pos (by positivity))
    have h2 : x ∉ ⋃ i, range (L i) := fun h2 => by
      rw [h.bookFunction_eq_zero_iff.2 h2] at h1
      exact lt_irrefl _ h1
    refine ⟨h2, ?_⟩
    rw [(h.bookFunction_eq h2).1, Complex.im_ofReal_mul] at h1
    exact neg_of_mul_neg_right h1 (norm_nonneg _)
  -- the derivatives along the turn
  let D (f : M → ℝ) (V : (x : M) → TangentSpace (𝓡 3) x) (x : M) : ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (V x)
  have hvel : ∀ x, ∀ f : M → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x →
      HasDerivAt (fun s : ℝ => f (H (-s) x)) (-D f Y x) 0 := fun x f hf => by
    have h1 := Manifold.hasDerivAt_comp_of_hasMFDerivAt (f := f) (γ := fun s => H s x) (t := 0)
      (by rwa [h.turn_zero]) (hYH x 0)
    have h2 : HasDerivAt (fun s : ℝ => f (H s x)) (D f Y x) (-(0 : ℝ)) := by
      rw [neg_zero]
      exact h1.congr_deriv (congrArg (D f Y) (h.turn_zero x))
    exact (h2.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (mul_neg_one _)
  have hsign : ∀ x ∈ A, ∀ f : M → ℝ, (fun s : ℝ => f (H (SignType.sign (π x).im * s) x)) =
      fun s => f (H (-s) x) := fun x hx f => funext fun s => by
    rw [sign_neg (hAoff x hx).2, SignType.coe_neg, SignType.coe_one, neg_one_mul]
  have hlev : ∀ x ∈ A, k x * k' x ≤ 0 → 0 < -D k' Y x := fun x hx hkk => by
    obtain ⟨a, ha, h1⟩ := hp.exists_hasDerivAt_turn h hg hk (hAoff x hx).1 (hAoff x hx).2.ne hkk
    rw [hsign x hx] at h1
    exact (hvel x k' (hks.mdifferentiableAt (by simp))).unique h1 ▸ ha
  have hbody : ∀ x ∈ A, k x = 0 → 0 ≤ -D k Y x ∧ (-D k Y x = 0 → 0 < D k E x) :=
    fun x hx h0 => by
    have hkd := hk.contMDiff.mdifferentiableAt (x := x) (by simp)
    have h1 := hvel x k hkd
    refine ⟨?_, fun h2 => ?_⟩
    · obtain ⟨a, ha, h2⟩ := hk.exists_turn_nonneg h (hAoff x hx).1 h0 (hAoff x hx).2.ne
      rw [hsign x hx] at h2
      exact h1.unique h2 ▸ ha
    · obtain ⟨s, w, hw, rfl⟩ : ∃ s w, ‖w‖ ≤ r ∧ T 0 (s, w) = x := by
        by_contra! h3
        obtain ⟨a, ha, h4⟩ := hk.turn_pos x (hAoff x hx).1 h0 (hAoff x hx).2.ne h3
        rw [hsign x hx] at h4
        exact ha.ne' ((h1.unique h4).symm.trans h2)
      have hwr : ‖w‖ = r := hw.antisymm (not_lt.1 fun h3 => (hk.tube_pos s w h3).ne' h0)
      obtain ⟨a, ha, h3⟩ := hk.tube_growth hw (norm_pos_iff.1 (hwr ▸ hr)) h0
      obtain ⟨b, hb, h4⟩ := hEr s w hwr
      have h5 : HasDerivAt (fun t : ℝ => (s, ((1 - t : ℝ) : ℂ) * w)) (0, -w) 0 := by
        have := ((((hasDerivAt_id (0 : ℝ)).const_sub 1).ofReal_comp).mul_const w)
        exact (hasDerivAt_const (0 : ℝ) s).prodMk (by simpa using this)
      have h6 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (s, ((1 - t : ℝ) : ℂ) * w)) (0 : ℝ)
        (l := k ∘ T 0) (l' := fderiv ℝ (k ∘ T 0) (s, w)) (by
          simpa using ((hk.contMDiff.comp (T.contMDiff_self 0)).contDiff.differentiable (by simp)
            (s, w)).hasFDerivAt) h5
      have h7 := mfderiv_comp_apply (s, w) hkd
        ((T.contMDiff_self 0).mdifferentiableAt (x := (s, w)) (by simp)) (0, -w)
      rw [mfderiv_eq_fderiv] at h7
      show (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k (T 0 (s, w)) (E (T 0 (s, w)))
      rw [h4, map_smul]
      exact mul_pos hb ((h3.unique h6).trans h7 ▸ ha)
  -- the field
  have hcl : IsClosed {x | k x * k' x ≤ 0} := isClosed_le
    (hk.contMDiff.continuous.mul hks.continuous) continuous_const
  have hcl0 : IsClosed {x | k x = 0} := isClosed_eq hk.contMDiff.continuous continuous_const
  have hD : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ V : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) →
      Continuous (D f V) := fun f hf V hV =>
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hf hV.contMDiffOn)).continuous
  obtain ⟨e, ⟨⟨he, he'⟩, he0, he1⟩⟩ := (((eventually_forall_add_mul_pos
    (hAc.inter hcl).isCompact (hD k' hks Y hY).neg (hD k' hks E hE) fun x hx =>
      ⟨(hlev x hx.1 hx.2).le, fun h0 => absurd h0 (hlev x hx.1 hx.2).ne'⟩).and
    (eventually_forall_add_mul_pos (hAc.inter hcl0).isCompact (hD k hk.contMDiff Y hY).neg
      (hD k hk.contMDiff E hE) fun x hx => hbody x hx.1 hx.2)).and
        (Ioo_mem_nhdsGT (show 0 < min η 1 / 2 by positivity))).exists
  have hN : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, -Y x + e • E x⟩ : TangentBundle (𝓡 3) M) :=
    hY.neg_section.add_section hE.const_smul_section
  obtain ⟨ψ, hψ, hψk, hψo⟩ := exists_isotopy_levels hk.contMDiff hks hN hAc
    (fun x => hp.exists_vector h hg hk) fun x hx hkk => by
      have h1 : ∀ f : M → ℝ, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (-Y x + e • E x) : ℝ) =
          -D f Y x + e * D f E x := fun f => by
        rw [map_add, map_neg, map_smul]
        rfl
      exact ⟨(he x ⟨hx, hkk⟩).trans_eq (h1 k').symm, fun h0 =>
        (he' x ⟨hx, h0⟩).trans_eq (h1 k).symm⟩
  refine ⟨ψ, hψ, ?_, fun x h0 hxδ => ?_⟩
  · rw [hψk]
    ext x
    obtain ⟨a, ha, h1⟩ := exists_columnLevel_eq π T c m l ν x
    rw [mem_ofPred_eq, mem_ofPred_eq, h1]
    exact ⟨fun h2 => sub_neg.1 (neg_of_mul_neg_right h2 ha.le),
      fun h2 => mul_neg_of_pos_of_neg ha (sub_neg.2 h2)⟩
  -- the point and its orbit
  have hbd : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = x → r ≤ ‖w‖ := fun t w hw =>
    not_lt.1 fun h1 => (hk.tube_pos t w h1).ne' (hw ▸ h0)
  have hx : x ∉ ⋃ i, range (L i) := fun hx => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact (hbd t 0 ((T.core 0 t).trans ht)).not_gt (by simpa using hr)
  obtain ⟨γ, hγ0, hγ, hγoff, hγt⟩ := horb e x hx
  set s := (-π x).arg with hs
  have hπx : -π x = Circle.exp s := by
    rw [Circle.coe_exp, hs]
    exact ((Complex.norm_mul_exp_arg_mul_I (-π x)).symm.trans (by
      rw [norm_neg, (h.angle x hx).2.1, Complex.ofReal_one, one_mul]))
  have him : (-π x).im = Real.sin s := by
    rw [hπx, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hsin : δ ≤ Real.sin s := by
    rw [← him, Complex.neg_im]
    linarith
  have hs0 : s ∈ Ioo 0 Real.pi := by
    refine ⟨(Complex.arg_nonneg_iff.2 (him ▸ hδ.le.trans hsin)).lt_of_ne' fun h1 => ?_,
      (Complex.arg_le_pi _).lt_of_ne fun h1 => ?_⟩ <;>
    · rw [show s = _ from h1] at hsin
      simp at hsin
      linarith
  set a := s - Real.pi / 2 with ha
  have ha' : ∀ u ∈ uIcc 0 a, |e * u| ≤ min η 1 := fun u hu => by
    have h1 : |u| ≤ Real.pi / 2 := by
      have h2 := abs_sub_left_of_mem_uIcc hu
      rw [sub_zero, sub_zero] at h2
      exact h2.trans (abs_le.2 ⟨by linarith [hs0.1], by linarith [hs0.2]⟩)
    rw [abs_mul, abs_of_pos he0]
    nlinarith [Real.pi_lt_four, abs_nonneg u]
  have hpt : ∀ u ∈ uIcc 0 a, ∃ y, γ u = H (-u) y ∧ π y = π x ∧
      radialWeight (Real.exp (-1) * r) ≤ ‖bookFunction π T y‖ := fun u hu => by
    by_cases hxT : x ∈ T.openTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨l', hl, -, hll, h1⟩ := hγt t w (mem_ball_zero_iff.1 hw) rfl u
      have hw0 : 0 < ‖w‖ := hr.trans_le (hbd t w rfl)
      have hlw : (l' : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne')
        (norm_pos_iff.1 hw0)
      have h2 : ‖(l' : ℂ) * w‖ = l' * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
      refine ⟨_, h1, ?_, ?_⟩
      · rw [h.angle_tube 0 t _ hlw, h.angle_tube 0 t w (norm_pos_iff.1 hw0), h2]
        push_cast
        exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hl.ne')
      · rw [norm_bookFunction_tube t hlw, h2]
        refine radialWeight_mono (mul_le_mul ?_ (hbd t w rfl) hr.le hl.le)
        rw [← Real.le_log_iff_exp_le hl]
        linarith [neg_le_of_abs_le (hll.trans (ha' u hu)), min_le_right η 1]
    · exact ⟨x, hγoff hxT u, rfl, by
        rw [h.norm_bookFunction_of_notMem hxT]
        exact (radialWeight_mono (le_max_left _ 1)).trans_eq
          (radialWeight_of_one_le (le_max_right _ _))⟩
  have hF' : ∀ u ∈ uIcc 0 a, ∃ b, radialWeight (Real.exp (-1) * r) ≤ b ∧
      bookFunction π T (γ u) = -(b * Circle.exp (s - u)) := fun u hu => by
    obtain ⟨y, h1, h2, h3⟩ := hpt u hu
    have hy : y ∉ ⋃ i, range (L i) := fun hy => by
      rw [h.bookFunction_eq_zero_iff.2 hy, norm_zero] at h3
      exact h3.not_gt hμ
    refine ⟨_, h3, ?_⟩
    have h4 := (h.bookFunction_eq hy).1
    rw [h2, ← neg_neg (π x), hπx] at h4
    rw [h1, h.bookFunction_turn, sub_eq_neg_add, Circle.exp_add, Circle.coe_mul]
    exact (congrArg _ h4).trans (by ring)
  have hγA : ∀ u ∈ uIcc 0 a, γ u ∈ A := fun u hu => by
    obtain ⟨b, hb, h1⟩ := hF' u hu
    show (bookFunction π T (γ u)).im ≤ _
    rw [h1, Complex.neg_im, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact neg_le_neg (mul_le_mul hb (hsin.trans (sin_le_sin_sub hs0 hu)) hδ.le (hμ.le.trans hb))
  obtain ⟨b, hb, hFa⟩ := hF' a right_mem_uIcc
  rw [ha, sub_sub_cancel, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at hFa
  have hca : γ a ∉ tsupport c := fun hc => by
    obtain ⟨s', hs', z, hz, h1⟩ := hp.exists_of_mem _ hc
    by_cases hxT : x ∈ T.openTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxT
      obtain rfl := Subsingleton.elim i 0
      obtain ⟨l', hl, hl1, -, h2⟩ := hγt t w (mem_ball_zero_iff.1 hw) rfl a
      refine hp.notMem z hz ?_
      have h3 : g z = H (-s' + -a) (T 0 (t, l' * w)) := by
        rw [h.add, ← h2, ← h1, ← h.add, neg_add_cancel, h.turn_zero]
      rw [h3]
      refine h.turn_mem_closedTube (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, ?_⟩, rfl⟩) _
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
      exact hl1.le
    · have h2 : π (γ a) = -Complex.I := by
        rw [hγoff hxT, h.angle_turn _ hx, ← neg_neg (π x), hπx, mul_neg, ← Circle.coe_mul,
          ← Circle.exp_add, ha, neg_sub, sub_add_cancel, Circle.coe_exp, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
      have h3 : Real.pi / 2 = s' := by
        rw [← h.arg_neg_angle_turn (hg.mem_page z) (Ioo_subset_Ioc_self hs'), h1, h2, neg_neg,
          Complex.arg_I]
      have h4 : x = H s (g z) := by
        rw [show s = a + s' by rw [ha, ← h3, sub_add_cancel], h.add, h1, hγoff hxT, ← h.add,
          add_neg_cancel, h.turn_zero]
      exact (hk.disc_neg h hg (hz.trans_lt hp.lt_one) ⟨by linarith [hs0.1, Real.pi_pos], hs0.2⟩).ne
        (h4 ▸ h0)
  have hka : columnLevel π T c m l ν (γ a) = 0 := by
    obtain ⟨d, -, h1⟩ := exists_columnLevel_eq π T c m l ν (γ a)
    rw [h1, hFa, image_eq_zero_of_notMem_tsupport hca]
    simp
  have hψx : ψ 1 x = γ a := by
    have := hψo γ a hγ hγA (hγ0.symm ▸ h0) hka
    rwa [hγ0] at this
  have hneg : Real.pi / 2 - s = -a := by rw [ha, neg_sub]
  refine ⟨hψx ▸ hca, s, hs0, h.turn_back hx, fun hxT => by rw [hψx, hγoff hxT, hneg],
    fun t w hw hxt => ?_⟩
  obtain ⟨l', hl, hl1, hll, h1⟩ := hγt t w hw hxt a
  exact ⟨l', hl, hll.trans ((ha' a right_mem_uIcc).trans (min_le_left _ _)), hl1, by
    rw [hψx, h1, hneg]⟩

end FurtherProofs.ContactClass
