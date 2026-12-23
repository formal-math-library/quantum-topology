/-
Four contractible parts of the marked ball less the Hopf link and the arc, and their walls.
-/
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Lift

/-!
# Rooms of the marked ball

The pair of complex numbers of a point of the marked ball has its two components each in the closed
upper or in the closed lower half plane.  Off the link and the arc this divides the ball into four
contractible rooms.  Two rooms meet where one component is real, and the parts of these walls with a
positive and with a negative component are connected.

## Main definitions

* `GaugeAnalysis.EmptyWebValue.room`: the rooms.
* `GaugeAnalysis.EmptyWebValue.wall`: the parts of the walls.
-/

open scoped Topology
open Set Metric Filter InstantonWeb GaugeAnalysis.EmptyWebFlat

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

/-- The closed upper half plane, or the lower one. -/
def halfPlane (a : Bool) : Set ℂ := {z | if a then z.im ≤ 0 else 0 ≤ z.im}

/-- The part of the marked ball, less the link and the arc, with the components of the pair in the
given half planes. -/
def room (r : ℝ) (v : Bool → Bool) : Set ThreeSphere :=
  {m ∈ offArc r | ∀ k, entry k (linkPair r m) ∈ halfPlane (v k)}

/-- The part of a wall where the component `k` is a negative real, or with `s` a positive one, and
the other component lies in the half plane `t`. -/
def wall (r : ℝ) (k t s : Bool) : Set ThreeSphere :=
  {m ∈ offArc r | (entry k (linkPair r m)).im = 0 ∧
    (if s then 0 < (entry k (linkPair r m)).re else (entry k (linkPair r m)).re < 0) ∧
      entry (!k) (linkPair r m) ∈ halfPlane t}

/-! ### A planar region -/

/-- A half of a disc, or of a disc with a hole, is connected. -/
theorem isPreconnected_half {r ρ c τ b s : ℝ} (hρ : 0 < ρ) (hc : ρ + |c| < r) (hτ : τ ≠ 0)
    (hs : 0 < s * (ρ - b)) :
    IsPreconnected {z : ℂ | 0 < τ * z.im ∧ ‖z + c‖ < r ∧ 0 < s * (‖z‖ - b)} := by
  set P : Set ℂ := {z : ℂ | 0 < τ * z.im ∧ ‖z + c‖ < r ∧ 0 < s * (‖z‖ - b)}
  let H : Set ℂ := {z | 0 < τ * z.im}
  have hH : Convex ℝ H := convex_halfSpace_gt ⟨fun x y => by simp [mul_add], fun a x => by
    simp
    ring⟩ 0
  have hne : ∀ z ∈ H, 0 < ‖z‖ := fun z hz => norm_pos_iff.2 fun h => by simp [H, h] at hz
  -- the radial projection to the half circle of radius `ρ`
  let γ : ℂ → ℂ := fun z => (ρ / ‖z‖) • z
  have hγn : ∀ z ∈ H, ‖γ z‖ = ρ := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ (hne z hz)),
      div_mul_cancel₀ _ (hne z hz).ne']
  have hball : ∀ z ∈ H, ‖γ z + c‖ < r := fun z hz =>
    (norm_add_le _ _).trans_lt (by rwa [hγn z hz, Complex.norm_real, Real.norm_eq_abs])
  have hγH : ∀ z ∈ H, 0 < τ * (γ z).im := fun z hz => by
    rw [Complex.smul_im, smul_eq_mul, mul_left_comm]
    exact mul_pos (div_pos hρ (hne z hz)) hz
  have hγP : γ '' H ⊆ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hγH z hz, hball z hz, by rwa [hγn z hz]⟩
  have hγc : IsPreconnected (γ '' H) := hH.isPreconnected.image _
    ((continuousOn_const.div continuous_norm.continuousOn fun z hz => (hne z hz).ne').smul
      continuousOn_id)
  have h0 : (⟨0, τ⟩ : ℂ) ∈ H := mul_self_pos.2 hτ
  refine isPreconnected_of_forall (γ ⟨0, τ⟩) fun z hz => ⟨segment ℝ z (γ z) ∪ γ '' H,
    union_subset ?_ hγP, Or.inr ⟨_, h0, rfl⟩, Or.inl (left_mem_segment ℝ _ _),
    (convex_segment _ _).isPreconnected.union (γ z) (right_mem_segment ℝ _ _) ⟨z, hz.1, rfl⟩ hγc⟩
  rintro _ ⟨l, m, hl, hm, hlm, rfl⟩
  have e : l • z + m • γ z = (l + m * (ρ / ‖z‖)) • z := by rw [add_smul, mul_smul]
  have hμ : 0 < l + m * (ρ / ‖z‖) := by
    have := div_pos hρ (hne z hz.1)
    rcases hl.eq_or_lt with rfl | hl
    · rw [zero_add] at hlm
      rw [hlm]
      positivity
    · positivity
  have hn : ‖l • z + m • γ z‖ = l * ‖z‖ + m * ρ := by
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, add_mul, mul_assoc,
      div_mul_cancel₀ _ (hne z hz.1).ne']
  refine ⟨hH hz.1 (hγH z hz.1) hl hm hlm, ?_, ?_⟩
  · have hcv := convex_ball (-(c : ℂ)) r
    have hmem : ∀ w : ℂ, w ∈ ball (-(c : ℂ)) r ↔ ‖w + c‖ < r := fun w => by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
    exact (hmem _).1 (hcv ((hmem _).2 hz.2.1) ((hmem _).2 (hball z hz.1)) hl hm hlm)
  · have h1 := hz.2.2
    have e2 : s * (‖l • z + m • γ z‖ - b) = l * (s * (‖z‖ - b)) + m * (s * (ρ - b)) := by
      rw [hn]
      linear_combination s * b * hlm
    rw [e2]
    rcases hl.eq_or_lt with rfl | hl
    · rw [zero_add] at hlm
      rw [hlm]
      linarith
    · have := mul_nonneg hm hs.le
      have := mul_pos hl h1
      linarith

/-- The same with a part of the diameter. -/
theorem isPreconnected_of_half_subset {r ρ c τ b s : ℝ} (hρ : 0 < ρ) (hc : ρ + |c| < r)
    (hτ : τ ≠ 0) (hs : 0 < s * (ρ - b)) {Q : Set ℂ}
    (h1 : {z : ℂ | 0 < τ * z.im ∧ ‖z + c‖ < r ∧ 0 < s * (‖z‖ - b)} ⊆ Q)
    (h2 : Q ⊆ {z : ℂ | 0 ≤ τ * z.im ∧ ‖z + c‖ < r ∧ 0 < s * (‖z‖ - b)}) : IsPreconnected Q := by
  refine (isPreconnected_half hρ hc hτ hs).subset_closure h1 fun z hz => ?_
  obtain ⟨h3, h4, h5⟩ := h2 hz
  let f : ℝ → ℂ := fun t => z + (t : ℂ) * ⟨0, τ⟩
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = z := by simp [f]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    have := hf.tendsto 0
    rw [hf0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually ((isOpen_lt (f := fun w : ℂ => ‖w + c‖)
    (by fun_prop) continuous_const).mem_nhds h4), ht.eventually ((isOpen_lt
      (g := fun w : ℂ => s * (‖w‖ - b)) continuous_const (by fun_prop)).mem_nhds h5)] with t h h6 h7
  refine ⟨?_, h6, h7⟩
  have e : τ * (f t).im = τ * z.im + t * τ ^ 2 := by
    simp [f]
    ring
  rw [e]
  have : 0 < t * τ ^ 2 := mul_pos h (by positivity)
  linarith

/-! ### The coordinates at infinity -/

/-- The sign of the coordinates of a component. -/
def compSign (k : Bool) : ℝ := if k then -1 else 1

/-- The coordinate with the imaginary part of a component. -/
def compAxis (k : Bool) : Fin 3 := if k then 1 else 2

/-- The components in the coordinates at infinity. -/
theorem exists_entry_fromInfinity (r : ℝ) (y : Space) : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ k,
    (entry k (linkPair r (fromInfinity y))).im = compSign k * (d * y (compAxis k)) ∧
      (entry k (linkPair r (fromInfinity y))).re = -compSign k * (c *
        ((y 0 + compSign k * r / 8) ^ 2 + y 1 ^ 2 + y 2 ^ 2 - (r / 4) ^ 2)) := by
  refine ⟨2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)),
    2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) * (1 + 3 * r ^ 2 / 64), by positivity, by positivity,
    fun k => ?_⟩
  rw [linkPair_fromInfinity, entry_smul, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  cases k <;> simp only [entry, compSign, compAxis, if_true, if_false, Bool.false_eq_true] <;>
    generalize 2 / ((1 + 3 * r ^ 2 / 64) * (1 + ‖y‖ ^ 2)) = c <;>
    rw [SphereModel.norm_sq_space] <;> constructor <;> ring

/-- The sign of a half plane. -/
def halfSign (a : Bool) : ℝ := if a then -1 else 1

/-- The half planes of the components in the coordinates at infinity. -/
theorem entry_mem_halfPlane_iff (r : ℝ) (y : Space) (k a : Bool) :
    entry k (linkPair r (fromInfinity y)) ∈ halfPlane a ↔
      0 ≤ halfSign a * compSign k * y (compAxis k) := by
  obtain ⟨c, d, -, hd, h⟩ := exists_entry_fromInfinity r y
  have e : halfSign a * compSign k * y (compAxis k) * d =
      halfSign a * (entry k (linkPair r (fromInfinity y))).im := by
    rw [(h k).1]
    ring
  rw [← mul_nonneg_iff_of_pos_right hd, e]
  cases a <;> simp [halfPlane, halfSign]

/-- A point of the ball with a non-real component is off the link and the arc, if the other
component is not zero. -/
theorem mem_offArc_of_im_ne_zero {r : ℝ} (hr : 0 < r) {y : Space} (hy : ‖y‖ < r) {k : Bool}
    (h0 : entry (!k) (linkPair r (fromInfinity y)) ≠ 0)
    (h1 : (entry k (linkPair r (fromInfinity y))).im ≠ 0) : fromInfinity y ∈ offArc r := by
  have hS : fromInfinity y ∉ sharpSet Web.empty r := fun h => by
    have h2 : entry k (linkPair r (fromInfinity y)) ≠ 0 := fun e => h1 (by simp [e])
    rcases (mem_sharpSet_iff hr _).1 h with h | h <;> cases k <;> simp_all [entry]
  refine ⟨⟨y, mem_ball_zero_iff.2 hy, rfl⟩, fun h => h.elim hS fun h => h1 ?_⟩
  obtain ⟨e1, e2, -⟩ := (mem_hopfArc_iff hr hS).1 h
  obtain ⟨c, d, -, -, he⟩ := exists_entry_fromInfinity r y
  rw [(he k).1]
  cases k <;> simp [compAxis, e1, e2]

/-- **The rooms are contractible.** -/
theorem contractibleSpace_room {r : ℝ} (hr : 0 < r) (v : Bool → Bool) :
    ContractibleSpace (room r v) := by
  let X : Set Space := fromInfinity ⁻¹' room r v
  let y₀ : Space := WithLp.toLp 2 ![0, halfSign (v true) * compSign true * (r / 2),
    halfSign (v false) * compSign false * (r / 2)]
  have hsq : ∀ a k, (halfSign a * compSign k) ^ 2 = 1 := by
    intro a k
    cases a <;> cases k <;> norm_num [halfSign, compSign]
  have hy₀ : ∀ k, halfSign (v k) * compSign k * y₀ (compAxis k) = r / 2 := fun k => by
    have : y₀ (compAxis k) = halfSign (v k) * compSign k * (r / 2) := by
      cases k <;> rfl
    rw [this, ← mul_assoc, ← pow_two, hsq, one_mul]
  have hn : ‖y₀‖ < r := by
    have e1 : y₀ 1 ^ 2 = (r / 2) ^ 2 := by
      rw [show y₀ 1 = halfSign (v true) * compSign true * (r / 2) from rfl, mul_pow, hsq, one_mul]
    have e2 : y₀ 2 ^ 2 = (r / 2) ^ 2 := by
      rw [show y₀ 2 = halfSign (v false) * compSign false * (r / 2) from rfl, mul_pow, hsq, one_mul]
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, SphereModel.norm_sq_space, e1, e2,
      show y₀ 0 = 0 from rfl]
    nlinarith [sq_pos_of_pos hr]
  have hX : ∀ y ∈ X, ‖y‖ < r := fun y hy => by
    obtain ⟨z, hz, e⟩ := hy.1.1
    rw [← fromInfinity_injective e]
    exact mem_ball_zero_iff.1 hz
  have hin : ∀ y : Space, ‖y‖ < r → (∀ k, 0 < halfSign (v k) * compSign k * y (compAxis k)) →
      y ∈ X := fun y hy hk => by
    have him : ∀ k, (entry k (linkPair r (fromInfinity y))).im ≠ 0 := fun k h => by
      obtain ⟨c, d, -, hd, he⟩ := exists_entry_fromInfinity r y
      have h2 := hk k
      rw [(he k).1, ← mul_assoc, mul_comm (compSign k), mul_assoc, mul_eq_zero] at h
      rw [mul_assoc, h.resolve_left hd.ne', mul_zero] at h2
      exact h2.false
    exact ⟨mem_offArc_of_im_ne_zero hr hy (k := true)
      (fun h => him false (by rw [Bool.not_true] at h; rw [h]; rfl)) (him true),
      fun k => (entry_mem_halfPlane_iff r _ k _).2 (hk k).le⟩
  have hstar : StarConvex ℝ y₀ X := by
    intro y hy l m hl hm hlm
    rcases hl.eq_or_lt with rfl | hl
    · rw [zero_add] at hlm
      rwa [hlm, zero_smul, zero_add, one_smul]
    refine hin _ (mem_ball_zero_iff.1 ((convex_ball (0 : Space) r) (mem_ball_zero_iff.2 hn)
      (mem_ball_zero_iff.2 (hX y hy)) hl.le hm hlm)) fun k => ?_
    have h1 := (entry_mem_halfPlane_iff r y k (v k)).1 (hy.2 k)
    have e : halfSign (v k) * compSign k * (l • y₀ + m • y) (compAxis k) =
        l * (r / 2) + m * (halfSign (v k) * compSign k * y (compAxis k)) := by
      rw [← hy₀ k, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    positivity
  have hne : X.Nonempty := ⟨y₀, hin y₀ hn fun k => by rw [hy₀]; positivity⟩
  have := hstar.contractibleSpace hne
  have hsub : room r v ⊆ range fromInfinity := by
    rintro _ ⟨⟨⟨y, -, rfl⟩, -⟩, -⟩
    exact mem_range_self y
  exact (isOpenEmbedding_fromInfinity.isEmbedding.homeomorphOfSubsetRange
    hsub).symm.contractibleSpace

/-- The sign of a component on its wall in the coordinates at infinity. -/
theorem entry_sign_iff (r : ℝ) (y : Space) (k s : Bool) :
    (if s then 0 < (entry k (linkPair r (fromInfinity y))).re else
      (entry k (linkPair r (fromInfinity y))).re < 0) ↔ 0 < halfSign s * compSign k *
        ((y 0 + compSign k * r / 8) ^ 2 + y 1 ^ 2 + y 2 ^ 2 - (r / 4) ^ 2) := by
  obtain ⟨c, d, hc, -, h⟩ := exists_entry_fromInfinity r y
  have e : halfSign s * compSign k * ((y 0 + compSign k * r / 8) ^ 2 + y 1 ^ 2 + y 2 ^ 2 -
      (r / 4) ^ 2) * c = -(halfSign s * (entry k (linkPair r (fromInfinity y))).re) := by
    rw [(h k).2]
    ring
  refine Iff.trans ?_ (mul_pos_iff_of_pos_right hc)
  rw [e]
  cases s <;> simp [halfSign]

/-- **The walls are connected.** -/
theorem isPreconnected_wall {r : ℝ} (hr : 0 < r) (k t s : Bool) :
    IsPreconnected (wall r k t s) := by
  -- the plane of the wall with the centre of its circle as origin
  let c : ℝ := -(compSign k * r / 8)
  let f : ℂ → Space := fun z => if k then WithLp.toLp 2 ![z.re + c, 0, z.im] else
    WithLp.toLp 2 ![z.re + c, z.im, 0]
  have hf : Continuous f := by
    cases k <;> refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_) <;>
      fin_cases j <;> simp <;> fun_prop
  have h0 : ∀ z, f z 0 = z.re + c ∧ f z (compAxis k) = 0 ∧ f z (compAxis !k) = z.im ∧
      f z 1 ^ 2 + f z 2 ^ 2 = z.im ^ 2 := fun z => by
    cases k <;> simp [f, compAxis]
  have hn : ∀ z, ‖f z‖ = ‖z + c‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), SphereModel.norm_sq_space, add_assoc,
      (h0 z).2.2.2, (h0 z).1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  let τ : ℝ := halfSign t * compSign !k
  let σ : ℝ := halfSign s * compSign k
  have hσ : σ ^ 2 = 1 := by
    cases s <;> cases k <;> norm_num [σ, halfSign, compSign]
  have hσ' : σ = 1 ∨ σ = -1 := sq_eq_one_iff.1 hσ
  have hsign : ∀ z, (if s then 0 < (entry k (linkPair r (fromInfinity (f z)))).re else
      (entry k (linkPair r (fromInfinity (f z)))).re < 0) ↔ 0 < σ * (‖z‖ - r / 4) := fun z => by
    rw [entry_sign_iff, add_assoc, (h0 z).2.2.2, (h0 z).1]
    have e : σ * ((z.re + c + compSign k * r / 8) ^ 2 + z.im ^ 2 - (r / 4) ^ 2) =
        σ * (‖z‖ - r / 4) * (‖z‖ + r / 4) := by
      have := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at this
      simp only [c]
      linear_combination σ * this
    exact (congrArg (0 < ·) e).to_iff.trans (mul_pos_iff_of_pos_right (by positivity))
  have hhalf : ∀ z, entry (!k) (linkPair r (fromInfinity (f z))) ∈ halfPlane t ↔
      0 ≤ τ * z.im := fun z => by
    rw [entry_mem_halfPlane_iff, (h0 z).2.2.1]
  have himage : wall r k t s = (fromInfinity ∘ f) '' ((fromInfinity ∘ f) ⁻¹' wall r k t s) := by
    refine (image_preimage_eq_of_subset ?_).symm
    rintro _ ⟨⟨⟨y, -, rfl⟩, -⟩, him, -⟩
    obtain ⟨c', d, -, hd, he⟩ := exists_entry_fromInfinity r y
    have h1 : y (compAxis k) = 0 := by
      rw [(he k).1] at him
      cases k <;> simpa [compSign, hd.ne'] using him
    refine ⟨⟨y 0 - c, y (compAxis !k)⟩, congrArg fromInfinity (PiLp.ext fun j => ?_)⟩
    cases k <;> fin_cases j <;> simp_all [f, compAxis]
  rw [himage]
  refine (isPreconnected_of_half_subset (r := r) (ρ := r / 4 + σ * (r / 8)) (c := c) (τ := τ)
    (b := r / 4) (s := σ) ?_ ?_ ?_ ?_ ?_ ?_).image _
      (continuous_fromInfinity.comp hf).continuousOn
  · rcases hσ' with e | e <;> rw [e] <;> linarith
  · have hc : |c| = r / 8 := (abs_eq (by positivity)).2 (by
      cases k
      · exact Or.inr (by simp [c, compSign])
      · exact Or.inl (by simp [c, compSign, neg_div]))
    rcases hσ' with e | e <;> rw [e, hc] <;> linarith
  · cases t <;> cases k <;> simp [τ, halfSign, compSign]
  · have e : σ * (r / 4 + σ * (r / 8) - r / 4) = σ ^ 2 * (r / 8) := by ring
    rw [e, hσ]
    positivity
  · rintro z ⟨h1, h2, h3⟩
    have h4 := (hsign z).2 h3
    obtain ⟨c', d, -, hd, he⟩ := exists_entry_fromInfinity r (f z)
    refine ⟨mem_offArc_of_im_ne_zero hr (k := !k) (by rwa [hn]) (fun h => ?_) (fun h => ?_), ?_,
      h4, (hhalf z).2 h1.le⟩
    · rw [Bool.not_not] at h
      rw [h] at h4
      cases s <;> simp at h4
    · rw [(he _).1, (h0 z).2.2.1, mul_left_comm, mul_eq_zero] at h
      rw [mul_assoc, h.resolve_left hd.ne', mul_zero] at h1
      exact h1.false
    · show (entry k (linkPair r (fromInfinity (f z)))).im = 0
      rw [(he k).1, (h0 z).2.1, mul_zero, mul_zero]
  · rintro z ⟨h1, h2, h3, h4⟩
    refine ⟨(hhalf z).1 h4, ?_, (hsign z).1 h3⟩
    obtain ⟨w, hw, e⟩ := h1.1
    rw [← hn, ← fromInfinity_injective e]
    exact mem_ball_zero_iff.1 hw

/-- There are points of the ball with two real components of any signs but both positive. -/
theorem exists_mem_wall {r : ℝ} (hr : 0 < r) {s : Bool → Bool}
    (hs : s false = false ∨ s true = false) : ∃ m, ∀ k t, m ∈ wall r k t (s k) := by
  let a : ℝ := if s false then 0 else if s true then r / 2 else r / 4
  let y : Space := WithLp.toLp 2 ![a, 0, 0]
  have hy : ‖y‖ < r := by
    have ha : 0 ≤ a ∧ a < r := by
      simp only [a]
      split_ifs <;> constructor <;> linarith
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, SphereModel.norm_sq_space]
    simp [y]
    nlinarith
  have him : ∀ k, (entry k (linkPair r (fromInfinity y))).im = 0 := fun k => by
    obtain ⟨c, d, -, -, he⟩ := exists_entry_fromInfinity r y
    rw [(he k).1]
    cases k <;> simp [y, compAxis]
  have hsign : ∀ k, if s k then 0 < (entry k (linkPair r (fromInfinity y))).re else
      (entry k (linkPair r (fromInfinity y))).re < 0 := fun k => by
    rw [entry_sign_iff]
    have h2 := sq_pos_of_pos hr
    rcases hs with h | h <;> cases k <;> cases h' : s false <;> cases h'' : s true <;>
      simp_all [y, a, halfSign, compSign] <;> nlinarith
  have hS : fromInfinity y ∉ sharpSet Web.empty r := fun h => by
    have h1 := hsign false
    have h2 := hsign true
    rcases (mem_sharpSet_iff hr _).1 h with h | h
    · rw [show entry false (linkPair r (fromInfinity y)) = 0 from h] at h1
      cases h' : s false <;> simp [h'] at h1
    · rw [show entry true (linkPair r (fromInfinity y)) = 0 from h] at h2
      cases h' : s true <;> simp [h'] at h2
  refine ⟨fromInfinity y, fun k t => ⟨⟨⟨y, mem_ball_zero_iff.2 hy, rfl⟩, fun h => ?_⟩, him k,
    hsign k, by cases t <;> simp [halfPlane, him]⟩⟩
  obtain ⟨-, -, h1, h2⟩ := (mem_hopfArc_iff hr hS).1 (h.resolve_left hS)
  rcases hs with e | e
  · have h3 := hsign false
    rw [if_neg (by simp [e])] at h3
    exact h3.not_gt h1
  · have h3 := hsign true
    rw [if_neg (by simp [e])] at h3
    exact h3.not_gt h2

end GaugeAnalysis.EmptyWebValue

end
