/-
The models of a neck as zero sets in three-space.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Models
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Profiles

/-!
# The models of a neck as level sets

In the coordinates of the hyperplane `x₃ = 0` the model tube is the zero set of
`y₁² + y₂² - 9/25` in the closed unit ball and the two discs are that of the same function with
the profile of the cut.  Their positive bases are those on which increasing vectors make positive
triples.

## Main definitions and results

* `FoamCat.KirbyColour.tubeModelFn`, `discsModelFn`: the equations.
* `FoamCat.KirbyColour.tubeSet_eq`, `discsSet_eq`: the points.
* `FoamCat.KirbyColour.tubeFrames_eq`, `discsFrames_eq`: the positive bases.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Filter Bundle

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.TubeNeck (Space flat flat_apply norm_flat profile barrel axis sideSign)

/-- The space of the coordinates of a model. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The equation of the model tube. -/
def tubeModelFn (y : R3) : ℝ := y 1 ^ 2 + y 2 ^ 2 - 9 / 25

/-- The equation of the two model discs. -/
def discsModelFn (y : R3) : ℝ := y 1 ^ 2 + y 2 ^ 2 - 9 / 25 * (1 - discDrop (y 0))

/-- The positive bases of a model along `x₃ = 0`. -/
def modelBases (F : R3 → ℝ) : Set (TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) :=
  {q | ∃ y u v : R3, ‖y‖ ≤ 1 ∧ F y = 0 ∧ fderiv ℝ F y u = 0 ∧ fderiv ℝ F y v = 0 ∧
    (∀ n, 0 < fderiv ℝ F y n → 0 < Lasagna.TubeNeck.triple (flat n) (flat u) (flat v)) ∧
    q = (⟨flat y, flat u⟩, ⟨flat y, flat v⟩)}

/-- The first three coordinates. -/
def frontCoords : Space →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

theorem frontCoords_apply (x : Space) :
    frontCoords x 0 = x 0 ∧ frontCoords x 1 = x 1 ∧ frontCoords x 2 = x 2 := by
  simp [frontCoords]

theorem frontCoords_flat (y : R3) : frontCoords (flat y) = y := by
  ext i; fin_cases i <;> simp [frontCoords, flat]

theorem flat_frontCoords {x : Space} (h : x 3 = 0) : flat (frontCoords x) = x := by
  ext i; fin_cases i <;> simp [frontCoords, flat, h]

theorem norm_frontCoords_le (x : Space) : ‖frontCoords x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, frontCoords_apply]
  nlinarith [sq_nonneg (x 3)]

theorem norm_sq_R3 (y : R3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- Vectors with equal products with the two and a positive product with an increasing vector
make positive triples. -/
theorem triple_pos_of_gradient {g u v n : Space}
    (hu : g 0 * u 0 + g 1 * u 1 + g 2 * u 2 = 0) (hv : g 0 * v 0 + g 1 * v 1 + g 2 * v 2 = 0)
    (h : 0 < Lasagna.TubeNeck.triple g u v)
    (hn : 0 < g 0 * n 0 + g 1 * n 1 + g 2 * n 2) :
    0 < Lasagna.TubeNeck.triple n u v := by
  set t := Lasagna.TubeNeck.triple g u v with ht
  set s := Lasagna.TubeNeck.triple n u v with hs
  have e : (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2) * s = (g 0 * n 0 + g 1 * n 1 + g 2 * n 2) * t := by
    rw [ht, hs, Lasagna.TubeNeck.triple, Lasagna.TubeNeck.triple]
    linear_combination
      -(n 0 * (g 2 * v 1 - g 1 * v 2) + n 1 * (g 0 * v 2 - g 2 * v 0) +
        n 2 * (g 1 * v 0 - g 0 * v 1)) * hu +
      (n 0 * (g 2 * u 1 - g 1 * u 2) + n 1 * (g 0 * u 2 - g 2 * u 0) +
        n 2 * (g 1 * u 0 - g 0 * u 1)) * hv
  refine pos_of_mul_pos_right (e ▸ mul_pos hn h) ?_
  positivity

theorem contDiff_tubeModelFn : ContDiff ℝ ∞ tubeModelFn :=
  (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.pow 2)).sub contDiff_const

theorem contDiff_discsModelFn : ContDiff ℝ ∞ discsModelFn :=
  (((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.pow 2)).sub
    (contDiff_const.mul (contDiff_const.sub
      (contDiff_discDrop.comp (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)))

theorem fderiv_tubeModelFn (y h : R3) :
    fderiv ℝ tubeModelFn y h = 2 * y 1 * h 1 + 2 * y 2 * h 2 := by
  have e := fun i : Fin 3 => (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  have key := (((e 1).pow 2).add ((e 2).pow 2)).sub_const (9 / 25 : ℝ)
  rw [show fderiv ℝ tubeModelFn y = _ from HasFDerivAt.fderiv key]
  simp

theorem fderiv_discsModelFn (y h : R3) :
    fderiv ℝ discsModelFn y h =
      9 / 25 * deriv discDrop (y 0) * h 0 + 2 * y 1 * h 1 + 2 * y 2 * h 2 := by
  have e := fun i : Fin 3 => (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt (x := y)
  have hd := ((contDiff_discDrop.differentiable (by simp)) (y 0)).hasDerivAt.comp_hasFDerivAt y
    (e 0)
  have key := (((e 1).pow 2).add ((e 2).pow 2)).sub (((hd.const_sub 1)).const_mul (9 / 25 : ℝ))
  rw [show fderiv ℝ discsModelFn y = _ from HasFDerivAt.fderiv key]
  simp
  ring

/-! ### The discs -/

theorem profile_zero_eq_discDrop {v : ℝ} (h : 1 / 5 ≤ |v|) (h' : |v| ≤ 4 / 5) :
    profile 0 (|v| - 4 / 5) = 9 / 25 * (1 - discDrop v) := by
  rw [Lasagna.TubeNeck.profile_eq_abs le_rfl, sub_zero, abs_of_nonpos (by linarith), discDrop,
    smoothAbs_eq (by nlinarith [sq_abs v, abs_nonneg v]), neg_sub]
  ring

/-- The zeros of the discs lie over the heights from `3/10` on. -/
theorem three_tenths_le {y : R3} (h : discsModelFn y = 0) : 3 / 10 ≤ |y 0| := by
  have h0 : 0 ≤ 9 / 25 * (1 - discDrop (y 0)) := by
    rw [← sub_eq_zero.1 h]; positivity
  by_contra hc
  linarith [one_lt_discDrop (not_le.1 hc)]

/-- Zeros of either model are in the closed ball exactly up to the height `4/5`. -/
theorem norm_le_one_iff {y : R3} (h : tubeModelFn y = 0 ∨ discsModelFn y = 0) :
    ‖y‖ ≤ 1 ↔ |y 0| ≤ 4 / 5 := by
  rw [← sq_le_one_iff₀ (norm_nonneg y), norm_sq_R3]
  have hρ : y 1 ^ 2 + y 2 ^ 2 ≤ 9 / 25 ∧ (4 / 5 < |y 0| → y 1 ^ 2 + y 2 ^ 2 = 9 / 25) := by
    rcases h with h | h
    · exact ⟨by unfold tubeModelFn at h; linarith, fun _ => by unfold tubeModelFn at h; linarith⟩
    · unfold discsModelFn at h
      refine ⟨by nlinarith [discDrop_nonneg (y 0)], fun hy => ?_⟩
      rw [discDrop_eq_zero hy.le] at h
      linarith
  constructor
  · intro hn
    by_contra hc
    nlinarith [hρ.2 (not_le.1 hc), sq_abs (y 0), not_le.1 hc]
  · intro hy
    nlinarith [hρ.1, sq_abs (y 0), abs_nonneg (y 0)]

/-- **The model tube.** -/
theorem tubeSet_eq :
    Lasagna.TubeNeck.tubeSet = flat '' {y | ‖y‖ ≤ 1 ∧ tubeModelFn y = 0} := by
  ext x
  constructor
  · rintro ⟨⟨h3, hp⟩, h0⟩
    rw [Lasagna.TubeNeck.profile_of_abs_le (by norm_num) h0] at hp
    have hz : tubeModelFn (frontCoords x) = 0 := by
      simp only [tubeModelFn, frontCoords_apply]; linarith
    exact ⟨_, ⟨(norm_le_one_iff (.inl hz)).2 (by simpa [frontCoords_apply] using h0), hz⟩,
      flat_frontCoords h3⟩
  · rintro ⟨y, ⟨hn, hz⟩, rfl⟩
    have h0 : |flat y 0| ≤ 4 / 5 := by
      rw [(flat_apply y).1]; exact (norm_le_one_iff (.inl hz)).1 hn
    refine ⟨⟨(flat_apply y).2.2.2, ?_⟩, h0⟩
    rw [Lasagna.TubeNeck.profile_of_abs_le (by norm_num) h0, (flat_apply y).2.1,
      (flat_apply y).2.2.1]
    unfold tubeModelFn at hz
    linarith

/-- On the side of a point the short barrel is the profile of the cut. -/
theorem sideSign_mul_eq {v : ℝ} {b : Bool} (h : 0 < sideSign b * v) :
    profile 0 (v - sideSign b * (4 / 5)) = profile 0 (|v| - 4 / 5) := by
  rcases Lasagna.TubeNeck.sideSign_cases b with e | e <;> rw [e] at h ⊢
  · rw [one_mul] at h
    rw [abs_of_pos h, one_mul]
  · rw [neg_one_mul, neg_pos] at h
    rw [abs_of_neg h, ← Lasagna.TubeNeck.profile_neg]
    ring_nf

theorem exists_side {v : ℝ} (h : v ≠ 0) : ∃ b, 0 < sideSign b * v := by
  rcases h.lt_or_gt with h | h
  · exact ⟨false, by simpa [sideSign] using h⟩
  · exact ⟨true, by simpa [sideSign] using h⟩

/-- A point of a short barrel up to the height `4/5` is a zero of the discs on its side. -/
theorem discsModelFn_eq_zero {y : R3} {b : Bool} (h0 : |y 0| ≤ 4 / 5)
    (h : y 1 ^ 2 + y 2 ^ 2 = profile 0 (y 0 - sideSign b * (4 / 5))) :
    discsModelFn y = 0 ∧ 0 < sideSign b * y 0 := by
  have hab := Lasagna.TubeNeck.abs_le_of_profile_nonneg le_rfl
    (show 0 ≤ profile 0 (y 0 - sideSign b * (4 / 5)) by rw [← h]; positivity)
  obtain ⟨hl, hu⟩ := abs_le.1 hab
  have hpos : 0 < sideSign b * y 0 ∧ 1 / 5 ≤ |y 0| := by
    rcases Lasagna.TubeNeck.sideSign_cases b with e | e <;> rw [e] at hl hu ⊢
    · exact ⟨by linarith, le_trans (by linarith) (le_abs_self _)⟩
    · exact ⟨by linarith, le_trans (by linarith) (neg_le_abs _)⟩
  refine ⟨?_, hpos.1⟩
  rw [discsModelFn, h, sideSign_mul_eq hpos.1, profile_zero_eq_discDrop hpos.2 h0, sub_self]

/-- A zero of the discs up to the height `4/5` is on the short barrel of its side. -/
theorem eq_profile_of_discsModelFn {y : R3} {b : Bool} (h0 : |y 0| ≤ 4 / 5)
    (h : discsModelFn y = 0) (hb : 0 < sideSign b * y 0) :
    y 1 ^ 2 + y 2 ^ 2 = profile 0 (y 0 - sideSign b * (4 / 5)) := by
  rw [sideSign_mul_eq hb, profile_zero_eq_discDrop
    (le_trans (by norm_num) (three_tenths_le h)) h0]
  unfold discsModelFn at h
  linarith

/-- **The model discs.** -/
theorem discsSet_eq :
    Lasagna.TubeNeck.discsSet = flat '' {y | ‖y‖ ≤ 1 ∧ discsModelFn y = 0} := by
  ext x
  constructor
  · rintro ⟨⟨b, hb⟩, h0⟩
    obtain ⟨h3, hp⟩ := Lasagna.TubeNeck.mem_sideBarrel_iff.1 hb
    simp only [PiLp.sub_apply, PiLp.smul_apply, Lasagna.TubeNeck.axis_apply, smul_eq_mul,
      mul_one, mul_zero, sub_zero] at h3 hp
    have hz := (discsModelFn_eq_zero (y := frontCoords x) (b := b)
      (by simpa [frontCoords_apply] using h0) (by simpa [frontCoords_apply] using hp)).1
    exact ⟨_, ⟨(norm_le_one_iff (.inr hz)).2 (by simpa [frontCoords_apply] using h0), hz⟩,
      flat_frontCoords h3⟩
  · rintro ⟨y, ⟨hn, hz⟩, rfl⟩
    have h0 := (norm_le_one_iff (.inr hz)).1 hn
    obtain ⟨b, hb⟩ := exists_side (v := y 0) (fun e => by
      have := three_tenths_le hz
      rw [e, abs_zero] at this
      linarith)
    refine ⟨⟨b, Lasagna.TubeNeck.mem_sideBarrel_iff.2 ⟨?_, ?_⟩⟩, by rwa [(flat_apply y).1]⟩
    · simp [Lasagna.TubeNeck.axis_apply, flat_apply]
    · simpa [Lasagna.TubeNeck.axis_apply, flat_apply] using eq_profile_of_discsModelFn h0 hz hb

/-! ### The positive bases -/

/-- A flat gradient of a model function gives the bases of the barrel. -/
theorem isBarrelBasis_iff {l : ℝ} {x : Space} {F : R3 → ℝ} {y u v : R3}
    (hF : ∀ h, fderiv ℝ F y h = ⟪Lasagna.TubeNeck.outward l x, flat h⟫)
    (hne : Lasagna.TubeNeck.outward l x ≠ 0) :
    Lasagna.TubeNeck.IsBarrelBasis l x (flat u) (flat v) ↔
      fderiv ℝ F y u = 0 ∧ fderiv ℝ F y v = 0 ∧
        ∀ n, 0 < fderiv ℝ F y n → 0 < Lasagna.TubeNeck.triple (flat n) (flat u) (flat v) := by
  set g := Lasagna.TubeNeck.outward l x with hg
  have g3 : g 3 = 0 := by simp [hg, Lasagna.TubeNeck.outward]
  have hi : ∀ w : Space, w 3 = 0 → ⟪g, w⟫ = g 0 * w 0 + g 1 * w 1 + g 2 * w 2 := fun w hw => by
    simp [PiLp.inner_apply, Fin.sum_univ_four, hw]
    ring
  have f3 := fun z : R3 => (flat_apply z).2.2.2
  constructor
  · rintro ⟨-, -, hu, hv, hp⟩
    refine ⟨(hF u).trans hu, (hF v).trans hv, fun n hn => ?_⟩
    rw [hi _ (f3 u)] at hu
    rw [hi _ (f3 v)] at hv
    rw [hF, hi _ (f3 n)] at hn
    exact triple_pos_of_gradient hu hv hp hn
  · rintro ⟨hu, hv, hp⟩
    refine ⟨f3 u, f3 v, (hF u).symm.trans hu, (hF v).symm.trans hv, ?_⟩
    have h := hp (frontCoords g) (by
      rw [hF, flat_frontCoords g3]
      exact real_inner_self_pos.2 hne)
    rwa [flat_frontCoords g3] at h

theorem outward_ne_zero_of_tube {y : R3} (hz : tubeModelFn y = 0) {l : ℝ} {x : Space}
    (h1 : x 1 = y 1) (h2 : x 2 = y 2) : Lasagna.TubeNeck.outward l x ≠ 0 := fun e => by
  have e1 := congrArg (fun z : Space => z 1) e
  have e2 := congrArg (fun z : Space => z 2) e
  simp [Lasagna.TubeNeck.outward, h1, h2] at e1 e2
  simp [tubeModelFn, e1, e2] at hz

theorem fderiv_tube_eq {y : R3} (h0 : |y 0| ≤ 4 / 5) (h : R3) :
    fderiv ℝ tubeModelFn y h = ⟪Lasagna.TubeNeck.outward (4 / 5) (flat y), flat h⟫ := by
  rw [fderiv_tubeModelFn, Lasagna.TubeNeck.inner_outward _ _ (flat_apply h).2.2.2,
    Lasagna.TubeNeck.fderiv_level, Lasagna.TubeNeck.deriv_profile_eq_zero (by norm_num)
      (by rw [(flat_apply y).1]; exact h0)]
  simp [flat_apply]

/-- Where the discs are, the derivative of the cut is that of the short barrel. -/
theorem deriv_discDrop_eq {v : ℝ} {b : Bool} (h1 : 1 / 5 < |v|) (h2 : |v| ≤ 4 / 5)
    (hb : 0 < sideSign b * v) :
    9 / 25 * deriv discDrop v = -deriv (profile 0) (v - sideSign b * (4 / 5)) := by
  rcases h2.lt_or_eq with h | h
  · have he : (fun t => 9 / 25 * (1 - discDrop t)) =ᶠ[𝓝 v]
        fun t => profile 0 (t - sideSign b * (4 / 5)) := by
      have ho : IsOpen {t : ℝ | 1 / 5 < |t| ∧ |t| < 4 / 5 ∧ 0 < sideSign b * t} :=
        (isOpen_lt continuous_const continuous_abs).inter
          ((isOpen_lt continuous_abs continuous_const).inter
            (isOpen_lt continuous_const (continuous_const.mul continuous_id)))
      filter_upwards [ho.mem_nhds ⟨h1, h, hb⟩] with t ht
      rw [sideSign_mul_eq ht.2.2, profile_zero_eq_discDrop ht.1.le ht.2.1.le]
    have hd := ((contDiff_discDrop.differentiable (by simp)) v).hasDerivAt
    have hl := ((hd.const_sub 1).const_mul (9 / 25 : ℝ)).congr_of_eventuallyEq he.symm
    have hr := (((Lasagna.TubeNeck.contDiff_profile 0).differentiable (by simp))
      (v - sideSign b * (4 / 5))).hasDerivAt.comp v ((hasDerivAt_id v).sub_const _)
    have := hl.unique hr
    linarith
  · have e : v - sideSign b * (4 / 5) = 0 := by
      rcases Lasagna.TubeNeck.sideSign_cases b with e | e <;> rw [e] at hb ⊢
      · rw [one_mul] at hb; rw [abs_of_pos hb] at h; linarith
      · rw [neg_one_mul, neg_pos] at hb; rw [abs_of_neg hb] at h; linarith
    rw [e, Lasagna.TubeNeck.deriv_profile_eq_zero le_rfl (by simp),
      IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun t => by
        rw [discDrop_eq_zero h.ge]; exact discDrop_nonneg t)]
    simp

theorem fderiv_discs_eq {y : R3} {b : Bool} (h0 : |y 0| ≤ 4 / 5) (hz : discsModelFn y = 0)
    (hb : 0 < sideSign b * y 0) (h : R3) :
    fderiv ℝ discsModelFn y h =
      ⟪Lasagna.TubeNeck.outward 0 (flat y - (sideSign b * (4 / 5)) • axis), flat h⟫ := by
  rw [fderiv_discsModelFn, Lasagna.TubeNeck.inner_outward _ _ (flat_apply h).2.2.2,
    Lasagna.TubeNeck.fderiv_level,
    deriv_discDrop_eq (lt_of_lt_of_le (by norm_num) (three_tenths_le hz)) h0 hb]
  simp [flat_apply, Lasagna.TubeNeck.axis_apply]
  ring

theorem outward_ne_zero_of_discs {y : R3} {b : Bool} (h0 : |y 0| ≤ 4 / 5)
    (hz : discsModelFn y = 0) (hb : 0 < sideSign b * y 0) :
    Lasagna.TubeNeck.outward 0 (flat y - (sideSign b * (4 / 5)) • axis) ≠ 0 := fun e => by
  set x := flat y - (sideSign b * (4 / 5)) • axis with hx
  have hp : x ∈ Lasagna.TubeNeck.hyperBarrel 0 := by
    rw [Lasagna.TubeNeck.mem_hyperBarrel_iff]
    have := eq_profile_of_discsModelFn h0 hz hb
    simp [hx, flat_apply, Lasagna.TubeNeck.axis_apply, this]
  have h := Lasagna.TubeNeck.fderiv_level_self_pos le_rfl hp
  rw [← Lasagna.TubeNeck.inner_outward 0 x
    (by simp [hx, flat_apply, Lasagna.TubeNeck.axis_apply]), e, inner_zero_left] at h
  exact lt_irrefl _ h

/-- The bases of a model are pairs of flat vectors. -/
theorem eq_flat_pair {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space} {y : R3}
    (h12 : q.2.proj = q.1.proj) (hp : q.1.proj = flat y) {u v : Space} (eu : q.1.2 = u)
    (ev : q.2.2 = v) (h1 : u 3 = 0) (h2 : v 3 = 0) :
    q = (⟨flat y, flat (frontCoords u)⟩, ⟨flat y, flat (frontCoords v)⟩) := by
  obtain ⟨⟨a, u⟩, ⟨a', v⟩⟩ := q
  simp only at h12 hp eu ev
  subst h12 hp eu ev
  rw [flat_frontCoords h1, flat_frontCoords h2]

/-- **The positive bases of the tube.** -/
theorem tubeFrames_eq : Lasagna.TubeNeck.tubeFrames = modelBases tubeModelFn := by
  ext q
  constructor
  · rintro ⟨⟨h12, x, hx, hp, hB⟩, h0⟩
    rw [zero_add, one_smul] at hp
    rw [hp] at h0
    obtain ⟨y, ⟨hn, hz⟩, rfl⟩ := tubeSet_eq.subset (show x ∈ Lasagna.TubeNeck.tubeSet from ⟨hx, h0⟩)
    have e := eq_flat_pair h12 hp rfl rfl hB.1 hB.2.1
    rw [(flat_apply y).1] at h0
    rw [← flat_frontCoords hB.1, ← flat_frontCoords hB.2.1] at hB
    obtain ⟨hu, hv, ho⟩ := (isBarrelBasis_iff (fderiv_tube_eq h0)
      (outward_ne_zero_of_tube hz (flat_apply y).2.1 (flat_apply y).2.2.1)).1 hB
    exact ⟨y, _, _, hn, hz, hu, hv, ho, e⟩
  · rintro ⟨y, u, v, hn, hz, hu, hv, ho, rfl⟩
    have hx := tubeSet_eq.superset (mem_image_of_mem flat (show y ∈ {y | ‖y‖ ≤ 1 ∧
      tubeModelFn y = 0} from ⟨hn, hz⟩))
    have h0 : |y 0| ≤ 4 / 5 := (norm_le_one_iff (.inl hz)).1 hn
    exact ⟨⟨rfl, flat y, hx.1, by simp, (isBarrelBasis_iff (fderiv_tube_eq h0)
      (outward_ne_zero_of_tube hz (flat_apply y).2.1 (flat_apply y).2.2.1)).2 ⟨hu, hv, ho⟩⟩, hx.2⟩

/-- **The positive bases of the discs.** -/
theorem discsFrames_eq : Lasagna.TubeNeck.discsFrames = modelBases discsModelFn := by
  ext q
  constructor
  · rintro ⟨⟨b, h12, x, hx, hp, hB⟩, h0⟩
    rw [one_smul] at hp
    have hxy : x = q.1.proj - (sideSign b * (4 / 5)) • axis := by rw [hp, add_sub_cancel_left]
    obtain ⟨y, ⟨hn, hz⟩, hy⟩ := discsSet_eq.subset
      (show q.1.proj ∈ Lasagna.TubeNeck.discsSet from
        ⟨⟨b, Lasagna.TubeNeck.mem_sideBarrel_iff.2 (hxy ▸ hx)⟩, h0⟩)
    have e := eq_flat_pair h12 hy.symm rfl rfl hB.1 hB.2.1
    rw [← hy, (flat_apply y).1] at h0
    rw [← hy] at hxy
    have hb : 0 < sideSign b * y 0 := by
      refine (discsModelFn_eq_zero h0 ?_).2
      have := hx.2
      simpa [hxy, flat_apply, Lasagna.TubeNeck.axis_apply] using this
    rw [hxy, ← flat_frontCoords hB.1, ← flat_frontCoords hB.2.1] at hB
    obtain ⟨hu, hv, ho⟩ := (isBarrelBasis_iff (fderiv_discs_eq h0 hz hb)
      (outward_ne_zero_of_discs h0 hz hb)).1 hB
    exact ⟨y, _, _, hn, hz, hu, hv, ho, e⟩
  · rintro ⟨y, u, v, hn, hz, hu, hv, ho, rfl⟩
    have h0 : |y 0| ≤ 4 / 5 := (norm_le_one_iff (.inr hz)).1 hn
    obtain ⟨b, hb⟩ := exists_side (v := y 0) (fun e => by
      have := three_tenths_le hz
      rw [e, abs_zero] at this
      linarith)
    refine ⟨⟨b, rfl, flat y - (sideSign b * (4 / 5)) • axis, ?_, by rw [one_smul, add_sub_cancel],
      (isBarrelBasis_iff (fderiv_discs_eq h0 hz hb) (outward_ne_zero_of_discs h0 hz hb)).2
        ⟨hu, hv, ho⟩⟩, by rw [(flat_apply y).1]; exact h0⟩
    refine ⟨by simp [flat_apply, Lasagna.TubeNeck.axis_apply], ?_⟩
    have := eq_profile_of_discsModelFn h0 hz hb
    simpa [flat_apply, Lasagna.TubeNeck.axis_apply] using this

end FoamCat.KirbyColour

end
