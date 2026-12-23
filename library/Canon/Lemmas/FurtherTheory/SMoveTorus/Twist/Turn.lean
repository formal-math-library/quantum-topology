/-
Turns of the plane by radial profiles, and cones on maps of the circle.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.CircleMaps
import Canon.Lemmas.Topology.PlanarSignFamily
import Canon.Surface.PlanarModel

/-!
# Turns and cones

A turn multiplies each point by the unit number at an angle depending on its absolute value; the
profiles of twists fall from `2π` to `0`.  The cone on a map of the circle keeps absolute values.
An injective map of the circle is joined to the identity or to the reflection by injective maps.

## Main definitions

* `BordismPresentation.ModularFunctor.turnBy f`, `circleCone g`, `IsTwistProfile f a b`.
* `BordismPresentation.ModularFunctor.radialMap s`, `IsRadialChange s`.
* `BordismPresentation.ModularFunctor.closedRing`, `openRing`.

## Main results

* `BordismPresentation.ModularFunctor.exists_circle_family`.
-/

open Set Metric Function Filter Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The closed ring between two radii about the origin. -/
def closedRing (a b : ℝ) : Set ℂ :=
  closedBall 0 b \ ball 0 a

/-- The open ring between two radii about the origin. -/
def openRing (a b : ℝ) : Set ℂ :=
  ball 0 b \ closedBall 0 a

variable {a b : ℝ}

theorem mem_closedRing {z : ℂ} : z ∈ closedRing a b ↔ a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
  simp [closedRing, and_comm]

theorem mem_openRing {z : ℂ} : z ∈ openRing a b ↔ a < ‖z‖ ∧ ‖z‖ < b := by
  simp [openRing, and_comm]

theorem isCompact_closedRing : IsCompact (closedRing a b) :=
  (isCompact_closedBall 0 b).diff isOpen_ball

theorem isOpen_openRing : IsOpen (openRing a b) :=
  isOpen_ball.sdiff isClosed_closedBall

theorem openRing_subset_closedRing : openRing a b ⊆ closedRing a b := fun _ hz =>
  mem_closedRing.2 ⟨(mem_openRing.1 hz).1.le, (mem_openRing.1 hz).2.le⟩

theorem closedRing_subset {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    closedRing a b ⊆ closedRing a' b' := fun _ hz =>
  mem_closedRing.2 ⟨ha.trans (mem_closedRing.1 hz).1, (mem_closedRing.1 hz).2.trans hb⟩

theorem isPreconnected_openRing (ha : 0 ≤ a) : IsPreconnected (openRing a b) := by
  have e : openRing a b = (fun q : ℝ × Circle => (q.1 : ℂ) * q.2) '' (Ioo a b ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := mem_openRing.1 hz
      exact ⟨(‖z‖, Jordan.dir z), ⟨⟨h1, h2⟩, trivial⟩,
        Jordan.norm_mul_dir (norm_pos_iff.1 (ha.trans_lt h1))⟩
    · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
      rw [mem_openRing, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (ha.trans hr.1.le)]
      exact hr
  have hc : IsPreconnected (univ : Set Circle) :=
    (range_eq_univ.2 Circle.exp_surjective) ▸ isPreconnected_range Circle.exp.continuous
  rw [e]
  exact (isPreconnected_Ioo.prod hc).image _ (by fun_prop)

/-! ### Turns -/

/-- The turn by the profile `f`. -/
def turnBy (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  z * Circle.exp (f ‖z‖)

theorem norm_turnBy (f : ℝ → ℝ) (z : ℂ) : ‖turnBy f z‖ = ‖z‖ := by
  simp [turnBy]

theorem turnBy_turnBy (f g : ℝ → ℝ) (z : ℂ) : turnBy f (turnBy g z) = turnBy (f + g) z := by
  simp [turnBy, Circle.exp_add, mul_comm, mul_left_comm]

theorem turnBy_of_eq_zero {f : ℝ → ℝ} {z : ℂ} (h : f ‖z‖ = 0) : turnBy f z = z := by
  simp [turnBy, h]

theorem turnBy_of_eq_two_pi {f : ℝ → ℝ} {z : ℂ} (h : f ‖z‖ = 2 * Real.pi) : turnBy f z = z := by
  simp [turnBy, h]

theorem bijective_turnBy (f : ℝ → ℝ) : Bijective (turnBy f) :=
  bijective_iff_has_inverse.2 ⟨turnBy (-f),
    fun z => by rw [turnBy_turnBy, neg_add_cancel, turnBy_of_eq_zero (Pi.zero_apply _)],
    fun z => by rw [turnBy_turnBy, add_neg_cancel, turnBy_of_eq_zero (Pi.zero_apply _)]⟩

theorem bijOn_turnBy (f : ℝ → ℝ) (a b : ℝ) :
    BijOn (turnBy f) (closedRing a b) (closedRing a b) := by
  refine ⟨fun z hz => ?_, (bijective_turnBy f).injective.injOn, fun y hy => ?_⟩
  · rwa [mem_closedRing, norm_turnBy, ← mem_closedRing]
  · obtain ⟨z, rfl⟩ := (bijective_turnBy f).surjective y
    exact ⟨z, by rwa [mem_closedRing, norm_turnBy, ← mem_closedRing] at hy, rfl⟩

theorem continuous_turnBy {P : Type*} [TopologicalSpace P] {F : P → ℝ → ℝ}
    (hF : Continuous (uncurry F)) : Continuous fun q : P × ℂ => turnBy (F q.1) q.2 :=
  continuous_snd.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp
    (hF.comp (continuous_fst.prodMk (continuous_norm.comp continuous_snd)))))

/-- A profile of a twist between the radii `a` and `b`. -/
def IsTwistProfile (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  Continuous f ∧ (∀ r, r ≤ a → f r = 2 * Real.pi) ∧ ∀ r, b ≤ r → f r = 0

theorem isTwistProfile_profile (hab : a < b) :
    IsTwistProfile (fun r => 2 * Real.pi * Surface.Planar.profile a b r) a b := by
  refine ⟨by unfold Surface.Planar.profile; fun_prop, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 : 1 ≤ (b - r) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
    simp [Surface.Planar.profile, min_eq_left h1]
  · have h1 : (b - r) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [Surface.Planar.profile, min_eq_right (h1.trans zero_le_one), max_eq_left h1]

theorem IsTwistProfile.mono {f : ℝ → ℝ} {a' b' : ℝ} (hf : IsTwistProfile f a b) (ha : a' ≤ a)
    (hb : b ≤ b') : IsTwistProfile f a' b' :=
  ⟨hf.1, fun r hr => hf.2.1 r (hr.trans ha), fun r hr => hf.2.2 r (hb.trans hr)⟩

theorem IsTwistProfile.turnBy_eq {f : ℝ → ℝ} (hf : IsTwistProfile f a b) {z : ℂ}
    (hz : z ∉ openRing a b) : turnBy f z = z := by
  rcases le_or_gt ‖z‖ a with h | h
  · exact turnBy_of_eq_two_pi (hf.2.1 _ h)
  · exact turnBy_of_eq_zero (hf.2.2 _ (not_lt.1 fun h' => hz (mem_openRing.2 ⟨h, h'⟩)))

/-! ### Cones -/

/-- The cone on a map of the circle. -/
def circleCone (g : Circle → Circle) (z : ℂ) : ℂ :=
  (‖z‖ : ℂ) * g (Jordan.dir z)

theorem norm_circleCone (g : Circle → Circle) (z : ℂ) : ‖circleCone g z‖ = ‖z‖ := by
  rw [circleCone, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

theorem circleCone_id (z : ℂ) : circleCone id z = z := by
  by_cases hz : z = 0
  · simp [circleCone, hz]
  · exact Jordan.norm_mul_dir hz

theorem circleCone_circleCone (g k : Circle → Circle) (z : ℂ) :
    circleCone g (circleCone k z) = circleCone (g ∘ k) z := by
  by_cases hz : z = 0
  · simp [circleCone, hz]
  · simp only [circleCone, Function.comp_apply]
    rw [Jordan.dir_ofReal_mul (norm_pos_iff.2 hz), norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, norm_norm]

theorem circleCone_ofReal_mul (g : Circle → Circle) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    circleCone g (r * z) = r * circleCone g z := by
  by_cases hz : z = 0
  · simp [circleCone, hz]
  · have hd : Jordan.dir ((r : ℂ) * z) = Jordan.dir z := by
      conv_lhs => rw [← Jordan.norm_mul_dir hz, ← mul_assoc, ← Complex.ofReal_mul]
      exact Jordan.dir_ofReal_mul (mul_pos hr (norm_pos_iff.2 hz)) _
    simp only [circleCone, hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    push_cast
    ring

theorem continuous_circleCone {P : Type*} [TopologicalSpace P] {G : P → Circle → Circle}
    (hG : Continuous (uncurry G)) : Continuous fun q : P × ℂ => circleCone (G q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.2 = 0
  · have h0 : Tendsto (fun q' : P × ℂ => ‖q'.2‖) (𝓝 q) (𝓝 0) := by
      simpa [hq, Function.comp_def] using
        (continuous_norm.comp (continuous_snd (X := P) (Y := ℂ))).tendsto q
    have h : Tendsto (fun q' : P × ℂ => circleCone (G q'.1) q'.2) (𝓝 q) (𝓝 0) :=
      squeeze_zero_norm (fun q' => (norm_circleCone _ _).le) h0
    simpa [ContinuousAt, circleCone, hq] using h
  · have hd : ContinuousAt (fun q' : P × ℂ => Jordan.dir q'.2) q :=
      (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hq)).comp
        (x := q) continuousAt_snd
    exact (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).continuousAt.mul
      (continuous_subtype_val.continuousAt.comp
        (hG.continuousAt.comp (continuousAt_fst.prodMk hd)))

/-! ### Changes of the radii -/

/-- The map keeping directions and changing radii by `s`. -/
def radialMap (s : ℝ → ℝ) (z : ℂ) : ℂ :=
  (s ‖z‖ : ℂ) * Jordan.dir z

/-- A continuous strictly increasing positive change of the radii. -/
def IsRadialChange (s : ℝ → ℝ) : Prop :=
  Continuous s ∧ StrictMonoOn s (Ioi 0) ∧ ∀ r, 0 ≤ r → 0 < s r

theorem IsRadialChange.norm_map {s : ℝ → ℝ} (hs : IsRadialChange s) (z : ℂ) :
    ‖radialMap s z‖ = s ‖z‖ := by
  rw [radialMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hs.2.2 _ (norm_nonneg z)).le]

theorem IsRadialChange.continuousOn {s : ℝ → ℝ} (hs : IsRadialChange s) :
    ContinuousOn (radialMap s) {0}ᶜ :=
  (Complex.continuous_ofReal.comp (hs.1.comp continuous_norm)).continuousOn.mul
    (continuous_subtype_val.comp_continuousOn Jordan.continuousOn_dir)

theorem IsRadialChange.injOn {s : ℝ → ℝ} (hs : IsRadialChange s) :
    InjOn (radialMap s) {0}ᶜ := fun a ha b hb hab => by
  have hn := congrArg norm hab
  rw [hs.norm_map, hs.norm_map] at hn
  have hn' := hs.2.1.injOn (norm_pos_iff.2 ha) (norm_pos_iff.2 hb) hn
  simp only [radialMap, hn'] at hab
  rw [mul_eq_mul_left_iff] at hab
  rcases hab with hd | hd
  · rw [← Jordan.norm_mul_dir ha, ← Jordan.norm_mul_dir hb, hn', Subtype.ext hd]
  · exact absurd hd (Complex.ofReal_ne_zero.2 (hs.2.2 _ (norm_nonneg b)).ne')

theorem IsRadialChange.isOrientationPreservingAt {s : ℝ → ℝ} (hs : IsRadialChange s) {z : ℂ}
    (hz : z ≠ 0) : IsOrientationPreservingAt (radialMap s) z := by
  let π₀ : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let s' : ℝ → ℝ → ℝ := fun t r => (1 - π₀ t) * |r| + π₀ t * s r
  have hπ : Continuous fun t => ((π₀ t : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hs' : Continuous (uncurry s') :=
    (((continuous_const.sub (hπ.comp continuous_fst))).mul
      (continuous_abs.comp continuous_snd)).add
        ((hπ.comp continuous_fst).mul (hs.1.comp continuous_snd))
  have hR : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h0 : ∀ w ∈ ball z ‖z‖, w ≠ 0 := fun w hw e => by
    rw [e, mem_ball, dist_zero_left] at hw
    exact lt_irrefl _ hw
  have hcomb : ∀ (t : unitInterval) (a b a' b' : ℝ), a < b → a' < b' →
      (1 - (t : ℝ)) * a + t * a' < (1 - t) * b + t * b' := fun t a b a' b' h h' => by
    rcases t.2.1.eq_or_lt with e | e
    · rw [← e]
      linarith
    · nlinarith [t.2.2]
  have hpos : ∀ t w, w ∈ ball z ‖z‖ → 0 < s' t ‖w‖ := fun t w hw => by
    have h := hcomb (π₀ t) 0 |‖w‖| 0 (s ‖w‖) (abs_pos.2 (norm_ne_zero_iff.2 (h0 w hw)))
      (hs.2.2 _ (norm_nonneg w))
    simpa [s'] using h
  have h := Complex.isOrientationPreservingAt_of_family
    (H := fun q : ℝ × ℂ => radialMap (s' q.1) q.2) hR
    ((Complex.continuous_ofReal.comp (hs'.comp (continuous_fst.prodMk
      (continuous_norm.comp continuous_snd)))).continuousOn.mul
      (continuous_subtype_val.comp_continuousOn
        (Jordan.continuousOn_dir.comp continuousOn_snd fun q hq => h0 _ hq.2)))
    (fun t _ a ha b hb hab => ?_)
    ((isOrientationPreservingAt_id z).congr ?_)
  · refine h.congr (Eventually.of_forall fun w => ?_)
    simp [s', π₀, radialMap]
  · have hn := congrArg norm hab
    simp only [radialMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hpos t a ha).le, Real.norm_of_nonneg (hpos t b hb).le] at hn
    have hlt : ∀ x y : ℂ, x ∈ ball z ‖z‖ → y ∈ ball z ‖z‖ → ‖x‖ < ‖y‖ → s' t ‖x‖ < s' t ‖y‖ :=
      fun x y hx hy hxy => hcomb _ _ _ _ _ (by rwa [abs_norm, abs_norm])
        (hs.2.1 (norm_pos_iff.2 (h0 x hx)) (norm_pos_iff.2 (h0 y hy)) hxy)
    have hab' : ‖a‖ = ‖b‖ := by
      rcases lt_trichotomy ‖a‖ ‖b‖ with h1 | h1 | h1
      · exact absurd hn (hlt a b ha hb h1).ne
      · exact h1
      · exact absurd hn (hlt b a hb ha h1).ne'
    simp only [radialMap, hab', mul_eq_mul_left_iff, Complex.ofReal_eq_zero,
      (hpos t b hb).ne', or_false] at hab
    rw [← Jordan.norm_mul_dir (h0 a ha), ← Jordan.norm_mul_dir (h0 b hb), hab', Subtype.ext hab]
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw
    simp [s', π₀, radialMap, Jordan.norm_mul_dir (h0 w hw)]

/-- **Maps of the circle.** An injective map of the circle is joined, by bijections with a
continuous family of inverses, to the identity or to the reflection. -/
theorem exists_circle_family {g : Circle → Circle} (hg : Continuous g) (hi : Injective g) :
    ∃ (d : ℤ) (σ τ : unitInterval → Circle → Circle), (d = 1 ∨ d = -1) ∧
      Continuous (uncurry σ) ∧ Continuous (uncurry τ) ∧ (∀ t u, σ t (τ t u) = u) ∧
      (∀ t u, τ t (σ t u) = u) ∧ (∀ u, σ 1 u = g u) ∧ ∀ u, σ 0 u = u ^ d := by
  let s : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := _root_.Equiv.ofBijective g ⟨hi, Circle.surjective_of_continuous_of_injective hg hi⟩) hg
  set d := Circle.degree (s : C(Circle, Circle)) with hd_def
  have hd : d = 1 ∨ d = -1 := Circle.degree_homeomorph s
  have hdd : d * d = 1 := by rcases hd with h | h <;> rw [h] <;> norm_num
  have hdd' : (d : ℝ) * d = 1 := by exact_mod_cast hdd
  obtain ⟨δ, hδ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (f := ⟨fun z => s z ^ (1 : ℤ) *
    (ContinuousMap.id Circle) z ^ (-d), ((continuous_zpow 1).comp s.continuous).mul
      ((continuous_zpow (-d)).comp continuous_id)⟩) (by
    have h : Circle.degree ⟨fun z => (s : C(Circle, Circle)) z ^ (1 : ℤ) *
        (ContinuousMap.id Circle) z ^ (-d), ((continuous_zpow 1).comp s.continuous).mul
          ((continuous_zpow (-d)).comp continuous_id)⟩ = 0 := by
      rw [Circle.degree_zpow_mul_zpow, Circle.degree_id]
      ring
    exact h)
  have hs : ∀ u, g u = u ^ d * Circle.exp (δ u) := fun u => by
    have h := hδ u
    simp only [ContinuousMap.coe_mk, zpow_one, ContinuousMap.id_apply, zpow_neg] at h
    rw [← h, mul_comm (s u), ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  -- the lifts
  let L : ℝ → ℝ → ℝ := fun t a => d * a + t * δ (Circle.exp a)
  have hexp : ∀ (t : ℝ) a,
      Circle.exp (L t a) = Circle.exp a ^ d * Circle.exp (t * δ (Circle.exp a)) := fun t a => by
    rw [Circle.exp_add, Circle.exp_intCast_mul]
  have hL1 : Injective (L 1) := fun a b hab => by
    have h1 : g (Circle.exp a) = g (Circle.exp b) := by
      have := congrArg Circle.exp hab
      rwa [hexp, hexp, one_mul, one_mul, ← hs, ← hs] at this
    simp only [L, hi h1, one_mul, add_left_inj] at hab
    exact mul_left_cancel₀ (by rcases hd with h | h <;> rw [h] <;> norm_num) hab
  have hmono : StrictMono fun a => (d : ℝ) * L 1 a := by
    have hc : Continuous fun a => (d : ℝ) * L 1 a := by fun_prop
    refine (hc.strictMono_of_inj fun a b hab => hL1 (mul_left_cancel₀ ?_ hab)).resolve_right
      fun h => ?_
    · rcases hd with h | h <;> rw [h] <;> norm_num
    · have h2 := h (by linarith [Real.pi_pos] : (0 : ℝ) < 0 + 2 * Real.pi)
      simp only [L, Circle.exp_add, Circle.exp_two_pi, mul_one, one_mul] at h2
      nlinarith [Real.pi_pos]
  have hLt : ∀ t ∈ Icc (0 : ℝ) 1, Injective (L t) := fun t ht => by
    have hm : StrictMono fun a => (d : ℝ) * L t a := fun a b hab => by
      have h1 := hmono hab
      simp only [L] at h1 ⊢
      rcases ht.2.lt_or_eq with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h1.le ht.1, mul_lt_mul_of_pos_left hab
          (sub_pos.2 h)]
      · subst h
        exact h1
    exact fun a b hab => hm.injective (congrArg (fun v => (d : ℝ) * v) hab)
  let σ : unitInterval → Circle → Circle := fun t u => u ^ d * Circle.exp (t * δ u)
  have hσc : Continuous (uncurry σ) :=
    ((continuous_zpow d).comp continuous_snd).mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (δ.continuous.comp continuous_snd)))
  have hσi : ∀ t, Injective (σ t) := fun t u v huv => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    obtain ⟨y, rfl⟩ := Circle.exp_surjective v
    simp only [σ, ← hexp] at huv
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 huv
    have e1 : Circle.exp (y + (d * m : ℤ) * (2 * Real.pi)) = Circle.exp y := by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have h2 : L t x = L t (y + (d * m : ℤ) * (2 * Real.pi)) := by
      rw [hm]
      simp only [L, e1]
      push_cast
      linear_combination (-(m : ℝ) * (2 * Real.pi)) * hdd'
    rw [hLt t t.2 h2, e1]
  have hσb : ∀ t, Bijective (σ t) := fun t => ⟨hσi t,
    Circle.surjective_of_continuous_of_injective (hσc.comp (continuous_const.prodMk continuous_id))
      (hσi t)⟩
  have hpb : Bijective fun q : unitInterval × Circle => (q.1, σ q.1 q.2) := by
    refine ⟨fun q q' h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h2
      rw [← h1] at h2
      exact Prod.ext h1 (hσi _ h2)
    · obtain ⟨u, hu⟩ := (hσb q.1).surjective q.2
      exact ⟨(q.1, u), Prod.ext rfl hu⟩
  let e : unitInterval × Circle ≃ₜ unitInterval × Circle := Continuous.homeoOfEquivCompactToT2
    (f := _root_.Equiv.ofBijective _ hpb) (continuous_fst.prodMk hσc)
  have he : ∀ t u, (e.symm (t, u)).1 = t ∧ σ t (e.symm (t, u)).2 = u := fun t u => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (e.apply_symm_apply (t, u))
    exact ⟨h1, (congrArg (fun t' => σ t' (e.symm (t, u)).2) h1).symm.trans h2⟩
  refine ⟨d, σ, fun t u => (e.symm (t, u)).2, hd, hσc, continuous_snd.comp e.symm.continuous,
    fun t u => (he t u).2, fun t u => hσi t (he t (σ t u)).2, fun u => ?_, fun u => ?_⟩
  · simp [σ, hs]
  · simp [σ]

end BordismPresentation.ModularFunctor

end
