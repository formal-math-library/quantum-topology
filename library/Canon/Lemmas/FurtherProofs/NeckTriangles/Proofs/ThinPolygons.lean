/-
The holomorphic triangle and the holomorphic discs of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.OneHandle.SummandTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LensRegion
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.UprightTriangle
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinLifts

/-!
# The polygons of a thin triple

On the torus let the thin circle have height `0 < h ≤ 1`.  There is exactly one holomorphic triangle
on the lower, the thin and the upper circle; it is the projection of the conformal map onto the
part of the plane over `[-π / 2, 0]` under the graph.  Up to translation there are exactly two
holomorphic discs on the lower and the thin circle that are not constant, one for each lens between
them, and both run from the crossing over `-π / 2` to that over `π / 2`.

## Main definitions and results

* `FurtherProofs.NeckTriangles.IsThinTriangle`, `FurtherProofs.NeckTriangles.IsThinDisc`: the
  triangles and the discs.
* `FurtherProofs.NeckTriangles.exists_thinTriangle`: the triangle.
* `FurtherProofs.NeckTriangles.exists_thinDiscs`: the discs.
-/

open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis FloerAnalysis.Stab
  FloerAnalysis.OneHandle AngleTorus

open scoped Real Manifold

noncomputable section

namespace FurtherProofs.NeckTriangles

/-- A holomorphic triangle of the torus on the three circles of the thin triple of height `h`, from
the crossing at the angle `-π / 2`. -/
def IsThinTriangle (h : ℝ) (e : C(closedBall (0 : ℂ) 1, AngleTorus)) : Prop :=
  IsWhitneyTriangle (range (thinTriple h 0)) (range (thinTriple h 1)) (range (thinTriple h 2))
      (AngleTorus.proj (-(π / 2 : ℝ))) (AngleTorus.proj (h * Complex.I)) (AngleTorus.proj 0) e ∧
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z

/-- A holomorphic disc of the torus on the lower circle and the thin circle of height `h`. -/
def IsThinDisc (h : ℝ) (e : C(closedBall (0 : ℂ) 1, AngleTorus)) : Prop :=
  (∃ x y, IsWhitneyDisk (range (thinTriple h 0)) (range (thinTriple h 1)) x y e) ∧
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z

variable {h : ℝ}

/-- The graph of the thin circle is smooth. -/
theorem differentiable_thin (h : ℝ) : Differentiable ℝ fun x => h * thinHeight x :=
  (contDiff_thinHeight.differentiable (by simp)).const_mul h

/-- Points over the lower, the thin and the upper circle. -/
theorem proj_mem_thin (w : ℂ) : (w.im = 0 → proj w ∈ range (thinTriple h 0)) ∧
    (w.im = h * thinHeight w.re → proj w ∈ range (thinTriple h 1)) ∧
    (w.re = 0 → proj w ∈ range (thinTriple h 2)) := by
  refine ⟨fun hw => ⟨Circle.exp w.re, (proj_eq_circle' w).1 hw⟩, fun hw => ⟨Circle.exp w.re, ?_⟩,
    fun hw => ⟨Circle.exp w.im, Prod.ext ?_ rfl⟩⟩
  · show thinLower h (Circle.exp w.re) = proj w
    rw [thinLower_exp, ← hw, Complex.re_add_im]
  · show (1 : Circle) = Circle.exp w.re
    rw [hw, Circle.exp_zero]

/-- A holomorphic map of the plane projects to one of the torus. -/
theorem mdifferentiableAt_proj_comp {Ψ : ℂ → ℂ} {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (he : ∀ z, e z = proj (Ψ z)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hΨ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ z) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z := by
  refine ((mdifferentiableAt_proj' _).comp z hΨ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [diskExtension, dif_pos (ball_subset_closedBall hw)]
  exact he _

/-- The projection is injective on the part between the axis and the graph over less than a
turn. -/
theorem injOn_proj_graphRegion (h0 : 0 ≤ h) (h1 : h ≤ 1) {a b : ℝ} (hab : |b - a| < 2 * π) :
    InjOn proj (graphRegion (fun x => h * thinHeight x) a b) := by
  have him : ∀ w ∈ graphRegion (fun x => h * thinHeight x) a b, |w.im| ≤ 1 := fun w hw => by
    have h2 : |h * thinHeight w.re| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_one₀ h1 (abs_nonneg _) (abs_thinHeight_le_one _)
    have h3 := hw.2
    rw [mem_uIcc] at h3
    rw [abs_le] at h2 ⊢
    rcases h3 with h3 | h3 <;> constructor <;> linarith [h3.1, h3.2]
  intro w hw u hu e
  have hcirc : ∀ {x y : ℝ}, Circle.exp x = Circle.exp y → |x - y| < 2 * π → x = y := fun e' h' =>
    sub_eq_zero.1 (eq_zero_of_exp_eq_one (by rw [Circle.exp_sub, e', div_self']) h')
  refine Complex.ext (hcirc (congrArg Prod.fst e) ?_) (hcirc (congrArg Prod.snd e) ?_)
  · exact (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hu.1 hw.1)).trans_lt hab
  · have h2 := abs_le.1 (him w hw)
    have h3 := abs_le.1 (him u hu)
    rw [abs_lt]
    constructor <;> linarith [Real.two_le_pi]

/-! ### The triangle -/

/-- The last corner of a holomorphic triangle on the three circles: over the crossing at `-π / 2` it
is the nearest one, over the other crossing there is none. -/
theorem thin_corner (h0 : 0 < h) {F : ℂ → ℂ} (hF : IsGraphPolygon (fun x => h * thinHeight x) F)
    (hI : Circle.exp (F I).re = 1) : ((F (-I)).re = -(π / 2) → (F I).re = 0) ∧
      (F (-I)).re ≠ π / 2 := by
  have hπ := Real.pi_gt_three
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hI
  have hneg : ¬ 0 ≤ h * thinHeight π := fun h' =>
    absurd (mul_neg_of_pos_of_neg h0 ((thinHeight_facts π).2.1 (by simp))) (not_lt.2 h')
  have hpos : ∀ {x : ℝ}, 0 < Real.cos x → ¬ h * thinHeight x ≤ 0 := fun hx h' =>
    absurd (mul_pos h0 ((thinHeight_facts _).1 hx)) (not_lt.2 h')
  have hhalf : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, div_lt_div_of_pos_right
      (lt_of_le_of_lt (by norm_num) hπ) zero_lt_two⟩
  have hge : 1 ≤ n → π < (F I).re := fun h' => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast h'
    rw [hn]
    nlinarith
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases lt_trichotomy n 0 with h' | rfl | h'
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
      exact absurd ((hF.nonneg (x := 1 / 2 - 2 * π)).2 (by rw [hn]; nlinarith) (by linarith))
        (hpos (by rwa [Real.cos_sub_two_pi]))
    · simpa using hn
    · exact absurd (hF.nonneg.1 (by linarith) (hge h')) hneg
  · rcases lt_or_ge 0 n with h' | h'
    · exact hneg (hF.nonneg.1 (hm.trans_lt (half_lt_self (lt_of_le_of_lt (by norm_num) hπ)))
        (hge h'))
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast h'
      exact hpos hhalf (hF.nonneg.2 (by rw [hn]; nlinarith) (by linarith))

/-- **The triangle of a thin triple**: there is exactly one. -/
theorem exists_thinTriangle (h0 : 0 < h) (h1 : h ≤ 1) : ∃ e₀ : C(closedBall (0 : ℂ) 1, AngleTorus),
    IsThinTriangle h e₀ ∧ Function.Injective e₀ ∧
      range e₀ = proj '' graphRegion (fun x => h * thinHeight x) (-(π / 2)) 0 ∧
      ∀ e, IsThinTriangle h e → e = e₀ := by
  have hπ := Real.pi_pos
  have hcos : Real.cos (-(π / 2)) = 0 := by simp
  have hzero : h * thinHeight (-(π / 2)) = 0 := by
    rw [(thinHeight_facts _).2.2.2 hcos, mul_zero]
  have hda : 0 < deriv (fun x => h * thinHeight x) (-(π / 2)) := by
    rw [deriv_const_mul _ ((contDiff_thinHeight.differentiable (by simp)) _)]
    refine mul_pos h0 ?_
    have e : deriv thinHeight (-(π / 2)) = deriv lensHeight (-(π / 2) + π / 2) :=
      deriv_comp_add_const (f := lensHeight) (π / 2) _
    have e0 := deriv_lensHeight_int_mul_pi 0
    rw [Int.cast_zero, zero_mul, zpow_zero] at e0
    rw [e, neg_add_cancel, e0]
    exact one_pos
  obtain ⟨Φ, Ψ, hR, vm, v1, vp, s0, s1, s2⟩ := exists_uprightRegion (differentiable_thin h)
    (a := -(π / 2)) (b := 0) (by linarith) hzero hda fun x hx =>
      mul_pos h0 ((thinHeight_facts x).1 (Real.cos_pos_of_mem_Ioo ⟨hx.1, by linarith [hx.2]⟩))
  have hΨc : Continuous fun z : closedBall (0 : ℂ) 1 => Ψ z :=
    continuousOn_iff_continuous_domRestrict.1 hR.inv_continuousOn
  set e₀ : C(closedBall (0 : ℂ) 1, AngleTorus) :=
    ⟨fun z => proj (Ψ z), AngleTorus.continuous_proj.comp hΨc⟩ with he₀
  refine ⟨e₀, ⟨⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_,
    fun z hz hre him => ?_, fun z hz hre him => ?_⟩, fun z hz => ?_⟩, fun z w hzw => ?_, ?_,
    fun e he => ?_⟩
  · show proj (Ψ z) = _
    rw [hz, vm]
    push_cast
    rfl
  · show proj (Ψ z) = _
    rw [hz, v1, thinHeight_zero]
    simp
  · show proj (Ψ z) = _
    rw [hz, vp, ofReal_zero]
  · exact (proj_mem_thin _).1 (s0 z hz hre)
  · exact (proj_mem_thin _).2.1 (s2 z hz hre him)
  · exact (proj_mem_thin _).2.2 (s1 z hz hre him)
  · exact mdifferentiableAt_proj_comp (fun _ => rfl) hz (hR.inv_mdifferentiable z hz)
  · have h2 := injOn_proj_graphRegion h0.le h1 (by rw [abs_lt]; constructor <;> linarith)
      (hR.inv_mapsTo z.2) (hR.inv_mapsTo w.2) hzw
    have h3 := congrArg Φ h2
    rw [hR.right_inv _ z.2, hR.right_inv _ w.2] at h3
    exact Subtype.ext h3
  · rw [← hR.image_eq]
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, z.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  · obtain ⟨⟨w0, w1, w2, t0, t1, t2⟩, hol⟩ := he
    obtain ⟨v, hv, hvm, hF⟩ := exists_lift_thin hcos (fun z hz => by rw [w0 z hz]; push_cast; rfl)
      t0 t1 (Or.inr t2) hol
    set F := diskExtension v with hFdef
    have hFv : ∀ z : closedBall (0 : ℂ) 1, F z = v z := fun z =>
      PlaneModel.diskExtension_of_mem v z.2
    have hFI : F I = 0 := by
      have h2 : proj (F I) = proj 0 := by
        rw [← w2 ⟨I, by simp⟩ rfl, ← hv, ← hFv]
      refine Complex.ext ((thin_corner h0 hF ?_).1 (by rw [hvm, ofReal_re]))
        (hF.im_eq_zero I (by simp) (by simp))
      exact (congrArg Prod.fst h2).trans Circle.exp_zero
    have hregion : ∀ z ∈ closedBall (0 : ℂ) 1,
        F z ∈ graphRegion (fun x => h * thinHeight x) (-(π / 2)) 0 := fun z hz => by
      have := hF.mem_graphRegion (differentiable_thin h).continuous hz
      rwa [hvm, ofReal_re, hFI, Complex.zero_re] at this
    have hF1 : F (-1) = h * I := by
      have h2 : proj (F (-1)) = proj (h * I) := by
        rw [← w1 ⟨-1, by simp⟩ rfl, ← hv, ← hFv]
      have hre : (F (-1)).re = 0 := by
        refine eq_zero_of_exp_eq_one ((congrArg Prod.fst h2).trans ?_) ?_
        · show Circle.exp (h * I).re = 1
          simp
        · have h3 := (hregion (-1) (by simp)).1
          rw [uIcc_of_le (by linarith)] at h3
          rw [abs_lt]
          constructor <;> linarith [h3.1, h3.2]
      refine Complex.ext (by rw [hre]; simp) ?_
      rw [hF.im_eq (-1) (by simp) (by simp) (by simp), hre, thinHeight_zero]
      simp
    have key := hR.eqOn_inverse hF.continuousOn hregion (fun z hz =>
      (hF.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt)
      hF.im_eq_zero (fun z hz hre => ?_) ?_
    · ext1 z
      rw [← hv, ← hFv, key z.2]
      rfl
    · rcases le_total z.im 0 with him | him
      · exact Or.inr (hF.im_eq z hz hre him)
      · exact hF.upper.elim (fun h' => Or.inr (h' z hz hre him)) fun h' => Or.inl (by
          rw [h' z hz hre him, hFI, Complex.zero_re])
    · rintro z (rfl | rfl | rfl)
      · rw [hvm, vm]
      · rw [hF1, v1, thinHeight_zero]
        simp
      · rw [hFI, vp, ofReal_zero]

/-- No holomorphic triangle starts at the other crossing. -/
theorem not_holomorphic_of_pi_div_two (h0 : 0 < h) {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {y : AngleTorus} (he : IsWhitneyTriangle (range (thinTriple h 0)) (range (thinTriple h 1))
      (range (thinTriple h 2)) (proj (π / 2 : ℝ)) y (proj 0) e) :
    ¬ ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z := by
  intro hol
  obtain ⟨w0, -, w2, t0, t1, t2⟩ := he
  obtain ⟨v, hv, hvm, hF⟩ := exists_lift_thin (by simp) w0 t0 t1 (Or.inr t2) hol
  refine (thin_corner h0 hF ?_).2 (by rw [hvm, ofReal_re])
  have h2 : proj (diskExtension v I) = proj 0 := by
    rw [← w2 ⟨I, by simp⟩ rfl, ← hv, ← PlaneModel.diskExtension_of_mem v]
  exact (congrArg Prod.fst h2).trans Circle.exp_zero

/-! ### The discs -/

/-- The disc over one of the two lenses at the crossing at `-π / 2`, and its uniqueness. -/
theorem exists_thinDisc (h0 : 0 < h) (h1 : h ≤ 1) {b : ℝ}
    (hb : b = π / 2 ∨ b = -(3 * π / 2)) : ∃ e₀ : C(closedBall (0 : ℂ) 1, AngleTorus),
      IsWhitneyDisk (range (thinTriple h 0)) (range (thinTriple h 1)) (proj (-(π / 2 : ℝ)))
        (proj (π / 2 : ℝ)) e₀ ∧
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₀) z) ∧
      Function.Injective e₀ ∧
      range e₀ = proj '' graphRegion (fun x => h * thinHeight x) (-(π / 2)) b ∧
      ∀ (e : C(closedBall (0 : ℂ) 1, AngleTorus)) (F : ℂ → ℂ),
        (∀ z : closedBall (0 : ℂ) 1, proj (F z) = e z) →
        IsGraphPolygon (fun x => h * thinHeight x) F → F (-I) = (-(π / 2) : ℝ) → F I = b →
        IsTranslate e₀ e := by
  have hπ := Real.pi_pos
  have hcosa : Real.cos (-(π / 2)) = 0 := by simp
  have hcosb : Real.cos b = 0 := by
    rcases hb with rfl | rfl
    · simp
    · rw [Real.cos_neg, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi]
      simp
  have hzero : ∀ {x : ℝ}, Real.cos x = 0 → h * thinHeight x = 0 := fun hx => by
    rw [(thinHeight_facts _).2.2.2 hx, mul_zero]
  obtain ⟨Φ, Ψ, hR, vm, vp, s0, s1⟩ := exists_lensRegion (differentiable_thin h)
    (a := -(π / 2)) (b := b) (by rcases hb with rfl | rfl <;> intro h' <;> linarith) (hzero hcosa)
    (hzero hcosb) fun x hx hxa hxb => by
      rcases hb with rfl | rfl
      · rw [uIcc_of_le (neg_le_self (div_nonneg hπ.le zero_le_two))] at hx
        exact mul_pos (sub_pos.2 (neg_lt_self (div_pos hπ zero_lt_two)))
            (mul_pos h0 ((thinHeight_facts x).1 (Real.cos_pos_of_mem_Ioo
          ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩)))
      · rw [uIcc_of_ge (by linarith)] at hx
        refine mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg h0
          ((thinHeight_facts x).2.1 ?_))
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (lt_neg.2 (lt_of_le_of_ne hx.2 hxa))
          (by linarith [lt_of_le_of_ne hx.1 (Ne.symm hxb)])
  have hΨc : Continuous fun z : closedBall (0 : ℂ) 1 => Ψ z :=
    continuousOn_iff_continuous_domRestrict.1 hR.inv_continuousOn
  have hpb : proj (b : ℂ) = proj (π / 2 : ℝ) := by
    rcases hb with rfl | rfl
    · rfl
    · refine Prod.ext ?_ (congrArg Circle.exp (by rw [ofReal_im, ofReal_im]))
      show Circle.exp ((-(3 * π / 2) : ℝ) : ℂ).re = Circle.exp ((π / 2 : ℝ) : ℂ).re
      rw [ofReal_re, ofReal_re, ← Circle.exp_add_two_pi]
      congr 1
      ring
  refine ⟨⟨fun z => proj (Ψ z), AngleTorus.continuous_proj.comp hΨc⟩, ⟨fun z hz => ?_,
    fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩, fun z hz => ?_, fun z w hzw => ?_, ?_,
    fun e F he hF hm hp => ?_⟩
  · show proj (Ψ z) = _
    rw [hz, vm]
    push_cast
    rfl
  · show proj (Ψ z) = _
    rw [hz, vp, hpb]
  · exact (proj_mem_thin _).1 (s0 z hz hre)
  · exact (proj_mem_thin _).2.1 (s1 z hz hre)
  · exact mdifferentiableAt_proj_comp (fun _ => rfl) hz (hR.inv_mdifferentiable z hz)
  · have h2 := injOn_proj_graphRegion h0.le h1 (by
      rw [abs_lt]
      rcases hb with rfl | rfl <;> constructor <;> linarith)
      (hR.inv_mapsTo z.2) (hR.inv_mapsTo w.2) hzw
    have h3 := congrArg Φ h2
    rw [hR.right_inv _ z.2, hR.right_inv _ w.2] at h3
    exact Subtype.ext h3
  · rw [← hR.image_eq]
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨z, z.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  · have hregion : ∀ z ∈ closedBall (0 : ℂ) 1,
        F z ∈ graphRegion (fun x => h * thinHeight x) (-(π / 2)) b := fun z hz => by
      have := hF.mem_graphRegion (differentiable_thin h).continuous hz
      rwa [hm, ofReal_re, hp, ofReal_re] at this
    have hleft : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (F z).im = h * thinHeight (F z).re :=
      fun z hz hre => by
        rcases le_total z.im 0 with him | him
        · exact hF.im_eq z hz hre him
        · refine hF.upper.elim (fun h' => h' z hz hre him) fun h' => ?_
          have h2 := (hregion z (mem_closedBall_zero_iff.2 hz.le)).2
          have h3 := h' z hz hre him
          rw [hp, ofReal_re] at h3
          simp only [h3, hzero hcosb, uIcc_self, mem_singleton_iff] at h2 ⊢
          exact h2
    obtain ⟨c, hc, key⟩ := exists_eq_comp_translation hR hF.continuousOn hregion (fun z hz =>
      (hF.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt)
      hF.im_eq_zero hleft (hm.trans vm.symm) (hp.trans vp.symm)
    refine ⟨c, hc, fun z z' hz' => ?_⟩
    rw [(eq_diskTranslation_iff hc z z').2 hz', ← he, key z z.2]
    rfl

/-- The end of a holomorphic disc on the two circles. -/
theorem thin_end (h0 : 0 < h) {F : ℂ → ℂ} (hF : IsGraphPolygon (fun x => h * thinHeight x) F)
    (hb : Real.cos (F I).re = 0) : ((F (-I)).re = -(π / 2) → (F I).re = -(π / 2) ∨
      (F I).re = π / 2 ∨ (F I).re = -(3 * π / 2)) ∧
      ((F (-I)).re = π / 2 → (F I).re = π / 2) := by
  have hπ := Real.pi_gt_three
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hb
  have hneg : ¬ 0 ≤ h * thinHeight π := fun h' =>
    absurd (mul_neg_of_pos_of_neg h0 ((thinHeight_facts π).2.1 (by simp))) (not_lt.2 h')
  have hpos : ∀ {x : ℝ}, 0 < Real.cos x → ¬ h * thinHeight x ≤ 0 := fun hx h' =>
    absurd (mul_pos h0 ((thinHeight_facts _).1 hx)) (not_lt.2 h')
  have hge : 1 ≤ k → π < (F I).re := fun h' => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast h'
    rw [hk]
    nlinarith
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have h1 : k ≤ 0 := by
      by_contra! h'
      exact hneg (hF.nonneg.1 (by linarith) (hge h'))
    have h2 : -2 ≤ k := by
      by_contra! h'
      have : (k : ℝ) ≤ -3 := by exact_mod_cast Int.le_sub_one_of_lt h'
      exact hpos (x := -(2 * π)) (by simp) (hF.nonneg.2 (by rw [hk]; nlinarith) (by linarith))
    obtain rfl | rfl | rfl : k = 0 ∨ k = -1 ∨ k = -2 := by omega
    · right; left; rw [hk]; push_cast; ring
    · left; rw [hk]; push_cast; ring
    · right; right; rw [hk]; push_cast; ring
  · have h1 : k ≤ 0 := by
      by_contra! h'
      exact hneg (hF.nonneg.1 (by linarith) (hge h'))
    have h2 : 0 ≤ k := by
      by_contra! h'
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
      exact hpos (x := 0) (by simp) (hF.nonneg.2 (by rw [hk]; nlinarith)
          ((div_pos (lt_of_le_of_lt (by norm_num) hπ) zero_lt_two).trans_eq hm.symm))
    obtain rfl : k = 0 := le_antisymm h1 h2
    rw [hk]; push_cast; ring

/-- **The discs of a thin triple**: up to translation there are two that are not constant, both from
the crossing at `-π / 2` to that at `π / 2`. -/
theorem exists_thinDiscs (h0 : 0 < h) (h1 : h ≤ 1) :
    ∃ e₀ : Fin 2 → C(closedBall (0 : ℂ) 1, AngleTorus),
      (∀ i, IsWhitneyDisk (range (thinTriple h 0)) (range (thinTriple h 1)) (proj (-(π / 2 : ℝ)))
          (proj (π / 2 : ℝ)) (e₀ i) ∧
        (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension (e₀ i)) z) ∧
        Function.Injective (e₀ i) ∧ range (e₀ i) =
          proj '' graphRegion (fun x => h * thinHeight x) (-(π / 2)) (![π / 2, -(3 * π / 2)] i)) ∧
      ∀ e, IsThinDisc h e → (∀ z w, e z = e w) ∨ ∃ i, IsTranslate (e₀ i) e := by
  have hh : |h| ≤ 1 := by rwa [abs_of_pos h0]
  choose e₀ he₀ using fun i : Fin 2 => exists_thinDisc h0 h1 (b := ![π / 2, -(3 * π / 2)] i)
    (by fin_cases i <;> simp)
  refine ⟨e₀, fun i => ⟨(he₀ i).1, (he₀ i).2.1, (he₀ i).2.2.1, (he₀ i).2.2.2.1⟩, fun e he => ?_⟩
  obtain ⟨⟨x, y, w0, w1, t0, t1⟩, hol⟩ := he
  -- a crossing of the two circles
  have hcross : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      ∃ t : Circle, Real.cos (t : ℂ).arg = 0 ∧ e z = proj ((t : ℂ).arg : ℝ) := fun z hz hre => by
    obtain ⟨s, hs⟩ := t0 z hz hre.ge
    obtain ⟨t, ht⟩ := t1 z hz hre.le
    obtain ⟨rfl, hc⟩ := cos_arg_eq_zero_of_mem h0.ne' hh (hs.trans ht.symm)
    refine ⟨s, hc, hs.symm.trans ?_⟩
    have h2 := (proj_eq_circle' _).1 (ofReal_im (s : ℂ).arg)
    rwa [ofReal_re, Circle.exp_arg] at h2
  obtain ⟨t, hct, het⟩ := hcross ⟨-I, by simp⟩ (by simp) (by simp)
  obtain ⟨s, hcs, hes⟩ := hcross ⟨I, by simp⟩ (by simp) (by simp)
  obtain ⟨v, hv, hvm, hF⟩ := exists_lift_thin (h := h) hct (fun z hz => by
    rw [← het, show z = ⟨-I, by simp⟩ from Subtype.ext hz]) t0 (fun z hz hre _ => t1 z hz hre)
    (Or.inl fun z hz hre _ => t1 z hz hre) hol
  set a := (t : ℂ).arg
  have hFv : ∀ z : closedBall (0 : ℂ) 1, diskExtension v z = v z := fun z =>
    PlaneModel.diskExtension_of_mem v z.2
  have hb : Real.cos (diskExtension v I).re = 0 := by
    have h2 : proj (diskExtension v I) = proj ((s : ℂ).arg : ℝ) := by rw [← hes, ← hv, ← hFv]
    have h3 : Circle.exp (diskExtension v I).re = Circle.exp ((s : ℂ).arg : ℂ).re :=
      congrArg Prod.fst h2
    have h4 := congrArg (fun q : Circle => (q : ℂ).re) h3
    rwa [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, ofReal_re, hcs] at h4
  have hp : diskExtension v I = ((diskExtension v I).re : ℝ) :=
    Complex.ext (by simp) (by simpa using hF.im_eq_zero I (by simp) (by simp))
  have hconst : (diskExtension v I).re = a → ∀ z w, e z = e w := fun h2 => by
    have h3 : ∀ z, e z = proj (a : ℝ) := fun z => by
      have h4 := hF.mem_graphRegion (differentiable_thin h).continuous z.2
      rw [hvm, ofReal_re, h2] at h4
      obtain ⟨h5, h6⟩ := h4
      rw [uIcc_self, mem_singleton_iff] at h5
      simp only [h5, (thinHeight_facts a).2.2.2 hct, mul_zero, uIcc_self, mem_singleton_iff] at h6
      rw [← hv, ← hFv]
      exact congrArg proj (Complex.ext (by rw [h5, ofReal_re]) (by rw [h6, ofReal_im]))
    exact fun z w => (h3 z).trans (h3 w).symm
  have ha : a = -(π / 2) ∨ a = π / 2 := by
    have h2 : |a| = π / 2 := by
      refine Real.injOn_cos ⟨abs_nonneg a, Complex.abs_arg_le_pi _⟩
        ⟨by linarith [Real.pi_pos], half_le_self Real.pi_pos.le⟩ ?_
      rw [Real.cos_abs, hct, Real.cos_pi_div_two]
    rcases abs_eq (div_nonneg Real.pi_pos.le zero_le_two : (0 : ℝ) ≤ π / 2) |>.1 h2 with h3 | h3
    exacts [Or.inr h3, Or.inl h3]
  obtain ⟨E1, E2⟩ := thin_end h0 hF hb
  rw [hvm, ofReal_re] at E1 E2
  rcases ha with ha | ha
  · rcases E1 ha with h2 | h2 | h2
    · exact Or.inl (hconst (h2.trans ha.symm))
    · exact Or.inr ⟨0, (he₀ 0).2.2.2.2 e _ (fun z => by rw [hFv, hv]) hF (by rw [hvm, ha])
        (by rw [hp, h2]; rfl)⟩
    · exact Or.inr ⟨1, (he₀ 1).2.2.2.2 e _ (fun z => by rw [hFv, hv]) hF (by rw [hvm, ha])
        (by rw [hp, h2]; rfl)⟩
  · exact Or.inl (hconst ((E2 ha).trans ha.symm))

end FurtherProofs.NeckTriangles

end
