/-
The fibres of an angle between a lower circle and a shifted longitude.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.SURG.BandLift
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# The fibre function of a shifted longitude

Let a map of a surface to the circle have a lower circle of a frame as the fibre over `1` and the
longitude as another fibre.  The longitude is shifted along the band of the meridian.  An argument
of the map cut along the lower circle and one cut along the shifted longitude differ by an integral
function, which is a periodic domain for every basepoint.  It is known off the band, and in the
band it counts the turns of the shift.

## Main definitions

* `FurtherProofs.ContactClass.IsBandAngle`: the map in the band of the meridian.
* `FurtherProofs.ContactClass.IsFibreFunction`: the difference of the arguments.

## Main results

* `FurtherProofs.ContactClass.isSplit_of_arguments`: differences of arguments split locally.
* `FurtherProofs.ContactClass.IsBandAngle.exists_isFibreFunction`: the fibre function.
* `FurtherProofs.ContactClass.IsFibreFunction.isPeriodicDomain`: it is a periodic domain.
-/

open scoped Manifold ContDiff Real
open Set Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

/-- The angle in the period below `c` is continuous off the point of angle `c`. -/
theorem continuousOn_coreLevel_compl (c : ℝ) :
    ContinuousOn (coreLevel c) ({Circle.exp c}ᶜ : Set Circle) := by
  have h : ∀ u, coreLevel c u = coreLevel (2 * π) (u * Circle.exp (-c)) + c - 2 * π := fun u => by
    obtain ⟨h1, h2⟩ := coreLevel_mem (2 * π) (u * Circle.exp (-c))
    conv_lhs => rw [show u = Circle.exp (coreLevel (2 * π) (u * Circle.exp (-c)) + c - 2 * π) by
      rw [Circle.exp_sub_two_pi, Circle.exp_add, exp_coreLevel, mul_assoc, ← Circle.exp_add]
      simp]
    exact coreLevel_exp ⟨by linarith, sub_lt_iff_lt_add'.2 (add_lt_add_of_lt_of_le h2 le_rfl)⟩
  have hm : MapsTo (fun u : Circle => u * Circle.exp (-c)) {Circle.exp c}ᶜ {1}ᶜ := fun u hu e => by
    rw [mem_singleton_iff, Circle.exp_neg, mul_inv_eq_one] at e
    exact hu e
  exact (((continuousOn_coreLevel.comp (by fun_prop) hm).add continuousOn_const).sub
    continuousOn_const).congr fun u _ => h u

/-- An integral function with a continuous multiple is continuous. -/
theorem continuousOn_int_of_mul {X : Type*} [TopologicalSpace X] {f : X → ℤ} {g : X → ℝ} {s : Set X}
    (hg : ContinuousOn g s) (h : ∀ x ∈ s, (f x : ℝ) * (2 * π) = g x) : ContinuousOn f s :=
  Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2
    ((hg.div_const (2 * π)).congr fun x hx =>
      eq_div_of_mul_eq Real.two_pi_pos.ne' (h x hx))

/-- **The difference of two arguments** of one map to the circle, continuous off two sets, splits
locally along them. -/
theorem isSplit_of_arguments {X : Type*} [TopologicalSpace X] {A : C(X, Circle)} {C D : Set X}
    {a b : X → ℝ} (ha : ContinuousOn a Cᶜ) (hb : ContinuousOn b Dᶜ)
    (hea : ∀ p, Circle.exp (a p) = A p) {f : X → ℤ} {m : ℤ}
    (hf : ∀ p, (f p : ℝ) * (2 * π) = b p - a p + m * (2 * π)) : IsSplit C D f := by
  intro p
  -- an argument near the point
  let g : X → ℝ := fun x => Complex.arg (A x * (A p)⁻¹ : Circle) + a p
  have hge : ∀ x, Circle.exp (g x) = A x := fun x => by
    rw [Circle.exp_add, Circle.exp_arg, hea, inv_mul_cancel_right]
  set U : Set X := {x | A x * (A p)⁻¹ ≠ -1} with hU
  have hgU : ContinuousOn g U := fun x hx =>
    (((Complex.continuousAt_arg (mem_slitPlane_of_ne hx)).comp
      (f := fun x => ((A x * (A p)⁻¹ : Circle) : ℂ)) (by fun_prop)).add
        continuousAt_const).continuousWithinAt
  have h1 : ∀ x, ∃ k : ℤ, (k : ℝ) * (2 * π) = g x - a x := fun x => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hge x).trans (hea x).symm)
    exact ⟨k, eq_sub_iff_add_eq'.2 hk.symm⟩
  choose u hu using h1
  refine ⟨U, isOpen_ne_fun (by fun_prop) continuous_const, ?_, u, fun x => f x - u x,
    continuousOn_int_of_mul ((hgU.mono sdiff_subset).sub (ha.mono fun x hx => hx.2))
      fun x _ => hu x,
    continuousOn_int_of_mul (g := fun x => b x - g x + m * (2 * π))
      (((hb.mono fun x hx => hx.2).sub (hgU.mono sdiff_subset)).add continuousOn_const)
      fun x _ => ?_, fun x _ => le_antisymm (sub_le_iff_le_add'.1 le_rfl)
          (le_sub_iff_add_le'.1 le_rfl)⟩
  · show A p * (A p)⁻¹ ≠ -1
    rw [mul_inv_cancel]
    intro e
    have := congrArg (fun z : Circle => (z : ℂ).re) e
    norm_num at this
  · push_cast
    linarith [hf x, hu x]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A band is open on its strip. -/
theorem isOpen_image_band {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h : ∀ p ∈ U, |p.2| < 1) : IsOpen (G '' U) := by
  have h1 := hG.isLocalHomeomorph_strip.isOpenMap _ (hU.preimage continuous_subtype_val)
  rwa [show (fun p : bandStrip => G p) = G ∘ Subtype.val from rfl, image_comp,
    Subtype.image_preimage_coe, inter_eq_right.2 fun p hp => Isotopy.mem_bandStrip.2 (h p hp)] at h1

/-- The shift by zero is the identity. -/
theorem bandShift_zero {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) (x : S) : bandShift G 0 x = x := by
  by_cases hx : ∀ q : ℝ × ℝ, |q.2| < 1 → G q ≠ x
  · exact bandShift_of_notMem _ hx
  · push Not at hx
    obtain ⟨p, hp, rfl⟩ := hx
    simp [hG.bandShift_apply 0 hp]

/-- The map `A` to the circle reads the band of the meridian of the frame `F` by the function `σ`,
and the longitude is one of its fibres. -/
structure IsBandAngle (F : WindingFrame S d) (A : C(S, Circle)) (σ : ℝ × ℝ → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous σ
  /-- It rises by the length of the circle in each turn. -/
  add_two_pi : ∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π
  /-- On the core it is the angle. -/
  apply_zero : ∀ s, σ (s, 0) = s
  /-- It reads the map. -/
  apply_band : ∀ p : ℝ × ℝ, |p.2| < 1 → A (F.band F.μ p) = Circle.exp (σ p)
  /-- The longitude is the fibre over its angle. -/
  eq_long_iff : ∀ p, A p = Circle.exp F.s₀ ↔ p ∈ range F.long

variable {F : WindingFrame S d} {A : C(S, Circle)} {σ : ℝ × ℝ → ℝ}

/-- The function at angles that differ by turns. -/
theorem IsBandAngle.add_int_mul (h : IsBandAngle F A σ) (s t : ℝ) (k : ℤ) :
    σ (s + k * (2 * π), t) = σ (s, t) + k * (2 * π) := by
  simpa using IsCircleLift.add_int_mul (H := fun s => σ (s, t)) (n := 1)
    (fun s => by rw [h.add_two_pi]; simp) s k

/-- Where a fibre is a radius of the band, the angle in the period below it is read by the
function. -/
theorem IsBandAngle.coreLevel_band (h : IsBandAngle F A σ) {c : ℝ}
    (hc : ∀ s t : ℝ, |t| < 1 →
      (A (F.band F.μ (s, t)) = Circle.exp c ↔ Circle.exp s = Circle.exp c)) {s t : ℝ}
    (ht : |t| < 1) {k : ℤ} (hs : s - k * (2 * π) ∈ Ico (c - 2 * π) c) :
    coreLevel c (A (F.band F.μ (s, t))) = σ (s, t) - k * (2 * π) := by
  set r := s - k * (2 * π) with hr
  have e1 : σ (s, t) - k * (2 * π) = σ (r, t) := by
    have := h.add_int_mul r t k
    rw [hr, sub_add_cancel] at this
    linarith
  rw [h.apply_band _ ht, e1, show Circle.exp (σ (s, t)) = Circle.exp (σ (r, t)) from
    Circle.exp_eq_exp.2 ⟨k, le_antisymm (sub_le_iff_le_add.1 e1.le) (le_sub_iff_add_le.1 e1.ge)⟩]
  refine coreLevel_exp ?_
  have hcont : ContinuousOn (fun u => σ (r, u)) (Ioo (-1 : ℝ) 1) :=
    (h.continuous.comp (by fun_prop)).continuousOn
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  rcases hs.1.eq_or_lt with e | hlt
  · have hexp : Circle.exp r = Circle.exp c := by rw [← e, Circle.exp_sub_two_pi]
    have h1 := sub_eq_sub_of_exp_eq isPreconnected_Ioo hcont (Q := fun _ => r) continuousOn_const
      (fun u hu => by
        rw [← h.apply_band (r, u) (abs_lt.2 hu), hexp]
        exact (hc r u (abs_lt.2 hu)).2 hexp) h0 (abs_lt.1 ht)
    simp only [h.apply_zero, sub_self] at h1
    rw [show σ (r, t) = r from sub_eq_zero.1 h1]
    exact hs
  · have hne : ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ m : ℤ, σ (r, u) ≠ c + m * (2 * π) := fun u hu m e => by
      have h1 : A (F.band F.μ (r, u)) = Circle.exp c := by
        rw [h.apply_band (r, u) (abs_lt.2 hu), e, Circle.exp_add, Circle.exp_int_mul_two_pi,
          mul_one]
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 ((hc r u (abs_lt.2 hu)).1 h1)
      have hπ := Real.two_pi_pos
      have h2 : (l : ℝ) < 0 := by nlinarith [hs.2]
      have h3 : (-1 : ℝ) < l := by nlinarith
      have h2' : l < 0 := by exact_mod_cast h2
      have h3' : -1 < l := by exact_mod_cast h3
      omega
    constructor
    · by_contra! hlt'
      obtain ⟨u, hu, e⟩ := isPreconnected_Ioo.intermediate_value (abs_lt.1 ht) h0 hcont
        (show c - 2 * π ∈ Icc (σ (r, t)) (σ (r, 0)) from
          ⟨hlt'.le, by rw [h.apply_zero]; exact hs.1⟩)
      exact hne u hu (-1) (by simp only at e; rw [e]; push_cast; ring)
    · by_contra! hle
      obtain ⟨u, hu, e⟩ := isPreconnected_Ioo.intermediate_value h0 (abs_lt.1 ht) hcont
        (show c ∈ Icc (σ (r, 0)) (σ (r, t)) from ⟨by rw [h.apply_zero]; exact hs.2.le, hle⟩)
      exact hne u hu 0 (by simp only at e; rw [e]; simp)

/-- The longitude is a radius of the band. -/
theorem IsBandAngle.eq_long_iff_band (h : IsBandAngle F A σ) (s t : ℝ) (ht : |t| < 1) :
    A (F.band F.μ (s, t)) = Circle.exp F.s₀ ↔ Circle.exp s = Circle.exp F.s₀ := by
  rw [h.eq_long_iff, Circle.exp_eq_exp]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨-, k, hk⟩ := F.eq_of_long_eq (p := (s, t)) ht hu
    exact ⟨k, by simp only at hk; linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Circle.exp t, by rw [F.isRadius.apply_exp t ht, (F.isBand F.μ).periodic_int]⟩

/-- So is the lower circle of angle `1`. -/
theorem IsFrameAngle.eq_one_iff_band {i₀ : Fin d} (hA : IsFrameAngle F i₀ A) (s t : ℝ)
    (ht : |t| < 1) :
    A (F.band F.μ (s, t)) = Circle.exp (2 * π) ↔ Circle.exp s = Circle.exp (2 * π) := by
  have h1 := hA.core_self (Circle.exp s)
  rw [F.core_exp] at h1
  rw [Circle.exp_two_pi, hA.eq_one_iff, (F.isRadial F.μ).mem_iff i₀ (s, t) ht,
    ← (F.isRadial F.μ).mem_iff i₀ (s, 0) (by simp), ← hA.eq_one_iff, h1]

/-- **The argument cut along the shifted longitude.** -/
theorem IsBandAngle.exists_argument [T2Space S] (h : IsBandAngle F A σ) {δ : ℝ} {f : ℝ → ℝ}
    (hf : IsShift δ f) (hf0 : ∀ t, δ ≤ |t| → f t = 0) :
    ∃ b : S → ℝ, ContinuousOn b (range (F.wound f F.μ))ᶜ ∧ (∀ p, Circle.exp (b p) = A p) ∧
      (∀ p, (∀ q : ℝ × ℝ, |q.2| < 1 → F.band F.μ q ≠ p) → b p = coreLevel F.s₀ (A p)) ∧
      ∀ (s t : ℝ) (k : ℤ), |t| < 1 → s - f t - k * (2 * π) ∈ Ico (F.s₀ - 2 * π) F.s₀ →
        b (F.band F.μ (s, t)) = σ (s, t) - k * (2 * π) := by
  have hG := F.isBand F.μ
  set G := F.band F.μ
  -- the shifts back, by parts of the whole
  let sh : ℝ → ℝ → ℝ := fun r t => -(r * f t)
  have hsh : ∀ r, IsShift δ (sh r) := fun r =>
    ⟨hf.lt_one, (contDiff_const.mul hf.contDiff).neg, fun t ht => ⟨0, by simp [sh, hf0 t ht]⟩⟩
  have hE : Continuous fun p : ℝ × S => bandShift G (sh p.1) p.2 :=
    (hG.contMDiff_bandShift_prod (σ := sh)
      ((contDiff_fst.mul (hf.contDiff.comp contDiff_snd)).neg) hsh).continuous
  have hEin : ∀ (r s t : ℝ), |t| < 1 → bandShift G (sh r) (G (s, t)) = G (s - r * f t, t) :=
    fun r s t ht => by rw [hG.bandShift_apply (sh r) (p := (s, t)) ht, sub_eq_add_neg]
  have hE0 : ∀ p, bandShift G (sh 0) p = p := fun p => by
    rw [show sh 0 = 0 from funext fun t => by simp [sh], bandShift_zero hG]
  -- the change of the argument on the way
  let H : C(unitInterval × S, Circle) :=
    ⟨fun q => A (bandShift G (sh q.1) q.2) * (A q.2)⁻¹,
      (A.continuous.comp (hE.comp (f := fun q : unitInterval × S => ((q.1 : ℝ), q.2))
        (by fun_prop))).mul (A.continuous.comp continuous_snd).inv⟩
  have H0 : ∀ p, H (0, p) = Circle.exp ((0 : C(S, ℝ)) p) := fun p => by
    show A (bandShift G (sh 0) p) * (A p)⁻¹ = _
    rw [hE0, mul_inv_cancel, ContinuousMap.zero_apply, Circle.exp_zero]
  set K := Circle.isCoveringMap_exp.liftHomotopy H 0 H0
  have hK : ∀ q, Circle.exp (K q) = H q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 H0) q
  have hK0 : ∀ p, K (0, p) = 0 := fun p => Circle.isCoveringMap_exp.liftHomotopy_zero H 0 H0 p
  have key : ∀ (p : S) (L : ℝ → ℝ), Continuous L → L 0 = 0 →
      (∀ r, Circle.exp (L r) = A (bandShift G (sh r) p) * (A p)⁻¹) → K (1, p) = L 1 :=
    fun p L hL hL0 hLe => by
      have := sub_eq_sub_of_exp_eq isPreconnected_Icc
        (P := fun r => K (projIcc 0 1 zero_le_one r, p)) (Q := L)
        (K.continuous.comp (continuous_projIcc.prodMk continuous_const)).continuousOn
        hL.continuousOn (fun r hr => by
          rw [hK, hLe, projIcc_of_mem _ hr]
          rfl) (a := 0) (b := 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      rw [projIcc_left, projIcc_right, hL0, sub_zero] at this
      have e := hK0 p
      have : K (1, p) - L 1 = K (0, p) := this
      exact sub_eq_zero.1 (le_antisymm (this.le.trans_eq e) (e.symm.trans_le this.ge))
  refine ⟨fun p => coreLevel F.s₀ (A (bandShift G (sh 1) p)) - K (1, p), ?_, fun p => ?_,
    fun p hp => ?_, fun s t k ht hs => ?_⟩
  · have hm : MapsTo (fun p => A (bandShift G (sh 1) p)) (range (F.wound f F.μ))ᶜ
        {Circle.exp F.s₀}ᶜ := fun p hp e => hp ?_
    · exact ((continuousOn_coreLevel_compl F.s₀).comp (A.continuous.comp
        (hE.comp (Continuous.prodMk_right 1))).continuousOn hm).sub
          (K.continuous.comp (Continuous.prodMk_right 1)).continuousOn
    obtain ⟨u, hu⟩ := (h.eq_long_iff _).1 e
    refine ⟨u, ?_⟩
    have h1 := hG.bandShift_neg (sh 1) p
    rw [← hu, show -sh 1 = f from funext fun t => by simp [sh]] at h1
    rw [F.wound_self]
    exact h1
  · rw [Circle.exp_sub, exp_coreLevel, hK]
    show A (bandShift G (sh 1) p) / (A (bandShift G (sh 1) p) * (A p)⁻¹) = A p
    rw [div_mul_eq_div_div, div_self', one_div, inv_inv]
  · have hfix : ∀ r, bandShift G (sh r) p = p := fun r => bandShift_of_notMem _ hp
    beta_reduce
    rw [hfix, key p (fun _ => 0) continuous_const rfl fun r => by
      rw [hfix, mul_inv_cancel, Circle.exp_zero], sub_zero]
  · beta_reduce
    rw [key (G (s, t)) (fun r => σ (s - r * f t, t) - σ (s, t))
      ((h.continuous.comp (by fun_prop)).sub continuous_const) (by simp) fun r => by
        rw [hEin r s t ht, h.apply_band (s - r * f t, t) ht, h.apply_band (s, t) ht,
          Circle.exp_sub, div_eq_mul_inv], hEin 1 s t ht, one_mul,
      h.coreLevel_band h.eq_long_iff_band ht hs]
    exact sub_sub_sub_cancel_left _ _ _

/-- The function `f` counts the *fibres* of the map `A` between the lower circle `i₀` and the
longitude shifted by `g`: up to two turns it is the difference of the argument cut along the
circle and of an argument `b` cut along the shifted longitude. -/
structure IsFibreFunction (F : WindingFrame S d) (i₀ : Fin d) (A : C(S, Circle)) (g : ℝ → ℝ)
    (b : S → ℝ) (f : S → ℤ) : Prop where
  /-- The argument is cut along the shifted longitude. -/
  continuousOn : ContinuousOn b (range (F.wound g F.μ))ᶜ
  /-- It is an argument. -/
  exp_eq : ∀ p, Circle.exp (b p) = A p
  /-- The difference. -/
  mul_eq : ∀ p, (f p : ℝ) * (2 * π) = b p - coreLevel (2 * π) (A p) + (2 : ℤ) * (2 * π)
  /-- Off the band of the meridian there are two values. -/
  of_notMem : ∀ p, (∀ q : ℝ × ℝ, |q.2| < 1 → F.band F.μ q ≠ p) →
    f p = if coreLevel (2 * π) (A p) < F.s₀ then 2 else 1
  /-- In the band the turns of the longitude are taken off. -/
  apply_band : ∀ (s t : ℝ) (k m : ℤ), |t| < 1 → s - g t - k * (2 * π) ∈ Ico (F.s₀ - 2 * π) F.s₀ →
    s - m * (2 * π) ∈ Ico 0 (2 * π) → f (F.band F.μ (s, t)) = 2 + m - k

/-- **The fibre function exists.** -/
theorem IsBandAngle.exists_isFibreFunction [T2Space S] (h : IsBandAngle F A σ) {i₀ : Fin d}
    (hA : IsFrameAngle F i₀ A) {δ : ℝ} {g : ℝ → ℝ} (hg : IsShift δ g)
    (hg0 : ∀ t, δ ≤ |t| → g t = 0) : ∃ b f, IsFibreFunction F i₀ A g b f := by
  obtain ⟨b, hb, hbe, hoff, hband⟩ := h.exists_argument hg hg0
  have hπ := Real.two_pi_pos
  have h1 : ∀ p, ∃ k : ℤ, (k : ℝ) * (2 * π) = b p - coreLevel (2 * π) (A p) + (2 : ℤ) * (2 * π) :=
    fun p => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hbe p).trans (exp_coreLevel (2 * π) (A p)).symm)
      exact ⟨k + 2, by push_cast; linarith⟩
  choose f hf using h1
  have key : ∀ {p} {v : ℤ}, b p - coreLevel (2 * π) (A p) + (2 : ℤ) * (2 * π) = v * (2 * π) →
      f p = v := fun e => by exact_mod_cast mul_right_cancel₀ hπ.ne' ((hf _).trans e)
  refine ⟨b, f, hb, hbe, hf, fun p hp => ?_, fun s t k m ht hs hs' => key ?_⟩
  · obtain ⟨h2, h3⟩ := coreLevel_mem (2 * π) (A p)
    obtain ⟨h4, h5⟩ := hA.s₀_mem
    split_ifs with hlt
    · refine key ?_
      rw [hoff p hp]
      conv_lhs => rw [← exp_coreLevel (2 * π) (A p)]
      rw [coreLevel_exp (s₀ := F.s₀) ⟨(sub_le_sub h5.le le_rfl).trans h2, hlt⟩, coreLevel_exp
          ⟨h2, h3⟩]
      ring
    · refine key ?_
      rw [hoff p hp]
      conv_lhs => rw [← exp_coreLevel (2 * π) (A p)]
      rw [coreLevel_exp (s₀ := 2 * π) ⟨h2, h3⟩, ← Circle.exp_sub_two_pi,
        coreLevel_exp (s₀ := F.s₀) ⟨sub_le_sub (not_lt.1 hlt) le_rfl, sub_lt_iff_lt_add.2
            (lt_add_of_nonneg_of_lt h4.le h3)⟩]
      push_cast
      ring
  · rw [hband s t k ht hs, h.coreLevel_band hA.eq_one_iff_band ht (k := m) (by simpa using hs')]
    push_cast
    ring

/-- Without a shift the fibre function has two values. -/
theorem IsBandAngle.isFibreFunction_zero (h : IsBandAngle F A σ) {i₀ : Fin d}
    (hA : IsFrameAngle F i₀ A) : IsFibreFunction F i₀ A 0 (fun p => coreLevel F.s₀ (A p))
      (fun p => if coreLevel (2 * π) (A p) < F.s₀ then 2 else 1) := by
  have hw : F.wound 0 F.μ = F.long := by
    rw [F.wound_self]
    exact funext fun u => bandShift_zero (F.isBand F.μ) _
  obtain ⟨h4, h5⟩ := hA.s₀_mem
  have hmul : ∀ p, ((if coreLevel (2 * π) (A p) < F.s₀ then 2 else 1 : ℤ) : ℝ) * (2 * π) =
      coreLevel F.s₀ (A p) - coreLevel (2 * π) (A p) + (2 : ℤ) * (2 * π) := fun p => by
    obtain ⟨h2, h3⟩ := coreLevel_mem (2 * π) (A p)
    have e := exp_coreLevel (2 * π) (A p)
    split_ifs with hlt
    · rw [show coreLevel F.s₀ (A p) = coreLevel (2 * π) (A p) by
        conv_lhs => rw [← e]
        exact coreLevel_exp ⟨(sub_le_sub h5.le le_rfl).trans h2, hlt⟩]
      ring
    · rw [show coreLevel F.s₀ (A p) = coreLevel (2 * π) (A p) - 2 * π by
        conv_lhs => rw [← e, ← Circle.exp_sub_two_pi]
        exact coreLevel_exp ⟨by linarith, sub_lt_iff_lt_add.2 (lt_add_of_nonneg_of_lt h4.le h3)⟩]
      push_cast
      ring
  refine ⟨?_, fun p => exp_coreLevel _ _, hmul, fun _ _ => rfl, fun s t k m ht hs hs' => ?_⟩
  · rw [hw]
    exact (continuousOn_coreLevel_compl F.s₀).comp A.continuous.continuousOn fun p hp e =>
      hp ((h.eq_long_iff p).1 e)
  · exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' ((hmul (F.band F.μ (s, t))).trans
      (show _ = ((2 + m - k : ℤ) : ℝ) * (2 * π) by
        rw [h.coreLevel_band h.eq_long_iff_band ht (by simpa using hs),
          h.coreLevel_band hA.eq_one_iff_band ht (k := m) (by simpa using hs')]
        push_cast
        ring))

variable {i₀ : Fin d} {g : ℝ → ℝ} {b : S → ℝ} {f : S → ℤ}

/-- The fibre function splits along the circle and the shifted longitude, up to a constant. -/
theorem IsFibreFunction.isSplit (h : IsFibreFunction F i₀ A g b f) (hA : IsFrameAngle F i₀ A)
    (n : ℤ) : IsSplit (range (F.lower i₀)) (range (F.wound g F.μ)) (fun p => f p - n) := by
  refine isSplit_of_arguments (A := A) (a := fun p => coreLevel (2 * π) (A p)) (m := 2 - n)
    (continuousOn_coreLevel.comp A.continuous.continuousOn fun p hp e =>
      hp ((hA.eq_one_iff p).1 e)) h.continuousOn (fun p => exp_coreLevel _ _) fun p => ?_
  have := h.mul_eq p
  push_cast at this ⊢
  linarith

/-- **The fibre function is a periodic domain** for every basepoint. -/
theorem IsFibreFunction.isPeriodicDomain (h : IsFibreFunction F i₀ A g b f)
    (hA : IsFrameAngle F i₀ A) (z : S) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower) (Manifold3.circleSet (F.wound g))
      {z} (fun p => f p - f z) := by
  refine isPeriodicDomain_of_isSplit (fun p => ?_) fun y hy => by
    rw [mem_singleton_iff.1 hy, sub_self]
  obtain ⟨U, hU, hp, u, v, hu, hv, he⟩ := h.isSplit hA (f z) p
  have h1 : range (F.lower i₀) ⊆ Manifold3.circleSet F.lower :=
    subset_iUnion_of_subset i₀ subset_rfl
  have h2 : range (F.wound g F.μ) ⊆ Manifold3.circleSet (F.wound g) :=
    subset_iUnion_of_subset F.μ subset_rfl
  exact ⟨U, hU, hp, u, v, hu.mono (sdiff_subset_sdiff_right h1),
    hv.mono (sdiff_subset_sdiff_right h2),
    fun x hx => he x ⟨hx.1, fun h' => hx.2 (h'.imp (fun h => h1 h) fun h => h2 h)⟩⟩

end FurtherProofs.ContactClass
