/-
Relative 2-handlebodies whose framed link stands on legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandingFans
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.FollowsLegs

/-!
# Framed links that stand on legs

The framed link of a relative 2-handlebody with standing 1-handles, which runs straight through the
tubes of all 1-handles, is moved into standard position by an isotopy of the front face: near floor
and ceiling it consists of the legs of the standard form, and in between it lies in a box.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.HasFans.exists_followsLegs`: the isotopy.
-/

open Set Function Filter Topology Metric Skein Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Frames under diffeomorphisms of space -/

/-- The frames of the image of a family of bands are the images of its frames. -/
theorem Region.IsEmbedding.exists_isFrame {R R' : Region} {f f' : Space → Space}
    (h : R.IsEmbedding R' f) (hf' : ContDiff ℝ ∞ f') (h1 : LeftInverse f' f)
    (h2 : RightInverse f' f) {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front} {q τ ν : Space}
    (hq : R'.IsFrame id (fun i x => h.map (b i x)) q τ ν) :
    ∃ p τ' ν', R.IsFrame id b p τ' ν' ∧ f p = q ∧ fderiv ℝ f p τ' = τ ∧ fderiv ℝ f p ν' = ν := by
  have h3 : R'.IsFrame (f ∘ f') (fun i x => h.map (b i x)) q τ ν := by rwa [h2.comp_eq_id]
  have h4 := (h.isFrame_comp_iff (a := id) h1.injective).1 (h3.apply hf')
  have h5 : ∀ u, fderiv ℝ f (f' q) (fderiv ℝ f' q u) = u := fun u => by
    have h6 := fderiv_comp q (h.contDiff.differentiable (by simp) (f' q))
      (hf'.differentiable (by simp) q)
    rw [h2.comp_eq_id, fderiv_id] at h6
    exact (DFunLike.congr_fun h6 u).symm
  exact ⟨_, _, _, h4, h2 q, h5 τ, h5 ν⟩

/-! ### Bent fans -/

/-- The differential of a map that scales the second coordinate along a line. -/
theorem fderiv_apply_single {g : Space → Space} {p : Space} (hg : DifferentiableAt ℝ g p)
    {x y z : ℝ} (h : ∀ᶠ q in 𝓝 p, q 0 = p 0 → q 2 = p 2 → g q = !₂[x, y * q 1, z]) (u : ℝ) :
    fderiv ℝ g p (EuclideanSpace.single 1 u) = EuclideanSpace.single 1 (y * u) := by
  have hl : HasDerivAt (fun r : ℝ => p + r • EuclideanSpace.single (1 : Fin 3) u)
      (EuclideanSpace.single 1 u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 3) u)).const_add p
  have hp : p + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) u = p := by simp
  have h1 : HasDerivAt (fun r : ℝ => g (p + r • EuclideanSpace.single (1 : Fin 3) u))
      (fderiv ℝ g p (EuclideanSpace.single 1 u)) 0 := by
    have h2 := hg.hasFDerivAt
    rw [← hp] at h2
    have := h2.comp_hasDerivAt 0 hl
    rwa [hp] at this
  have hc : Tendsto (fun r : ℝ => p + r • EuclideanSpace.single (1 : Fin 3) u) (𝓝 0) (𝓝 p) := by
    simpa using hl.continuousAt.tendsto
  have h3 : HasDerivAt (fun r : ℝ => (!₂[x, y * p 1, z] : Space) +
      r • EuclideanSpace.single (1 : Fin 3) (y * u)) (EuclideanSpace.single 1 (y * u)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (1 : Fin 3) (y * u))).const_add (!₂[x, y * p 1, z] : Space)
  refine h1.unique (h3.congr_of_eventuallyEq ((hc.eventually h).mono fun r hr => ?_))
  refine (hr (by simp) (by simp)).trans ?_
  ext l
  fin_cases l <;> simp
  ring

/-- Up to the height `1 / 4` above the middle of the foot the fan is not bent. -/
theorem bend_eq_self {σ : ℝ → ℝ} {j : ℕ} {c : ℝ} {p : Space} (h : c < p 2)
    (h' : p 2 ≤ c + 1 / 4) : bend σ j c p = p := by
  rw [bend, rise_of_le σ h', breadth_of_le σ h', div_self (sub_pos.2 h).ne']
  ext l
  fin_cases l <;> simp

/-- The fan of the slope of a leg is bent to the leg. -/
theorem bend_fan {σ : ℝ → ℝ} {j : ℕ} {c a : ℝ} {p : Space} (h1 : p 1 = 0) (h2 : c < p 2)
    (h0 : p 0 = j + 1 / 2 + 8 / 3 * a * (p 2 - c)) (h : rise σ c (p 2) ≤ 11 / 10) :
    bend σ j c p = !₂[j + 1 / 2 + a * spread (rise σ c (p 2) - c), 0, rise σ c (p 2)] := by
  have h3 := (sub_pos.2 h2).ne'
  rw [bend, h0, h1, breadth_of_rise_le σ h]
  ext l
  fin_cases l
  · simp
    field_simp
  · simp
  · simp

/-- Every point of a leg comes from a point of the fan. -/
theorem IsLift.exists_bend_eq {σ : ℝ → ℝ} {ε : ℝ} (hσ : IsLift ε σ) (hε : ε ≤ 1 / 5) {j : ℕ}
    {c a : ℝ} (hc : 0 ≤ c) {q : Space} (h1 : q 1 = 0) (h2 : c < q 2) (h2' : q 2 ≤ 1)
    (h0 : q 0 = j + 1 / 2 + a * spread (q 2 - c)) :
    ∃ p : Space, bend σ j c p = q ∧ p 1 = 0 ∧ c < p 2 ∧ p 2 ≤ c + 3 / 10 ∧
      p 0 = j + 1 / 2 + 8 / 3 * a * (p 2 - c) ∧ (p = q ∨ c + 1 / 4 ≤ p 2) := by
  rcases le_total (q 2) (c + 1 / 4) with h3 | h3
  · refine ⟨q, bend_eq_self h2 h3, h1, h2, by linarith, ?_, Or.inl rfl⟩
    rw [h0, spread_of_le (by linarith)]
    ring
  · have h4 := hσ.le_apply (c + 3 / 10) (by linarith)
    obtain ⟨z, ⟨hz, hz'⟩, e⟩ := intermediate_value_Icc (by linarith : c + 1 / 4 ≤ c + 3 / 10)
      (hσ.contDiff_rise c).continuous.continuousOn
      (show q 2 ∈ Icc _ _ by
        rw [rise_of_le σ le_rfl, rise_of_ge σ le_rfl]
        constructor <;> linarith)
    refine ⟨!₂[j + 1 / 2 + 8 / 3 * a * (z - c), 0, z], ?_, rfl, by
      show c < z
      linarith, hz', rfl, Or.inr hz⟩
    rw [bend_fan (a := a) rfl (by show c < z; linarith) rfl (by
      show rise σ c z ≤ 11 / 10
      linarith)]
    ext l
    fin_cases l
    · show _ = q 0
      rw [h0, ← e]
      rfl
    · exact h1.symm
    · exact e

/-! ### The legs of the standard form -/

/-- The cores of the legs on the two feet of a standard handle. -/
theorem mem_legs_zero_iff {i n : ℕ} {p : Space} : p ∈ legs i n 0 ↔ p 1 = 0 ∧ ∃ (e : Bool) (l : ℕ),
    l < n ∧ 0 < p 2 ∧
      p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 + offset n l * spread (p 2) := by
  have h : ∀ l, p 0 = 2 * i + 3 / 2 + offset n l * spread (p 2) ↔
      p 0 = ((2 * i + true.toNat : ℕ) : ℝ) + 1 / 2 + offset n l * spread (p 2) := fun l => by
    rw [Bool.toNat_true]
    push_cast
    ring_nf
  constructor
  · rintro ⟨h1, h2, l, hl, h3 | h3⟩
    · exact ⟨by simpa using h2, false, l, hl, h1, by simpa using h3⟩
    · exact ⟨by simpa using h2, true, l, hl, h1, (h l).1 h3⟩
  · rintro ⟨h1, e, l, hl, h2, h3⟩
    refine ⟨h2, by simp [h1], l, hl, ?_⟩
    cases e
    · exact Or.inl (by simpa using h3)
    · exact Or.inr ((h l).2 h3)

variable {s t m : ℕ} {h : ℝ} {k : AttachingMap → ℕ}

/-- The cores of the legs near the floor, foot by foot. -/
theorem mem_lowerLegs_zero_iff (hk : ∀ i < s, k (standardFoot i 0) = 1) {p : Space} :
    p ∈ lowerLegs s m (fun i => k (standardFoot (s + i) (1 / 2))) 0 ↔
      p 2 ≤ 1 ∧ p 1 = 0 ∧ ∃ (i : ℕ) (z : ℝ) (e : Bool) (l : ℕ), i < s + m ∧
        (z = if i < s then 0 else 1 / 2) ∧ l < k (standardFoot i z) ∧ z < p 2 ∧
        p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
          offset (k (standardFoot i z)) l * spread (p 2 - z) := by
  have h0 : raise (-1 / 2) p 0 = p 0 ∧ raise (-1 / 2) p 1 = p 1 ∧
      raise (-1 / 2) p 2 = p 2 - 1 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [raise]
    ring
  constructor
  · rintro ⟨h1, ⟨i, hi, h2⟩ | ⟨i, hi, h2⟩⟩
    · obtain ⟨h3, e, l, hl, h4, h5⟩ := mem_legs_zero_iff.1 h2
      refine ⟨h1, h3, i, 0, e, l, by omega, (if_pos hi).symm, ?_, h4, ?_⟩
      · rwa [hk i hi]
      · rw [hk i hi, sub_zero, h5]
    · obtain ⟨h3, e, l, hl, h4, h5⟩ := mem_legs_zero_iff.1 h2
      rw [h0.2.2] at h4 h5
      rw [h0.1] at h5
      exact ⟨h1, h0.2.1 ▸ h3, s + i, 1 / 2, e, l, by omega, (if_neg (by omega)).symm, hl,
        sub_pos.1 h4, h5⟩
  · rintro ⟨h1, h2, i, z, e, l, hi, rfl, hl, h3, h4⟩
    refine ⟨h1, ?_⟩
    split_ifs at hl h3 h4 with his
    · rw [hk i his] at hl h4
      rw [sub_zero] at h4
      exact Or.inl ⟨i, his, mem_legs_zero_iff.2 ⟨h2, e, l, hl, h3, h4⟩⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 his)
      refine Or.inr ⟨j, by omega, mem_legs_zero_iff.2 ⟨h0.2.1.trans h2, e, l, hl, ?_, ?_⟩⟩
      · rw [h0.2.2]
        exact sub_pos.2 h3
      · rw [h0.1, h0.2.2]
        exact h4

/-- The cores of the legs near the ceiling, foot by foot. -/
theorem mem_upperLegs_zero_iff (hk : ∀ i < t, k (standardFoot i h) = 1) {p : Space} :
    p ∈ upperLegs t h 0 ↔ h - 1 ≤ p 2 ∧ p 1 = 0 ∧ ∃ (i : ℕ) (e : Bool) (l : ℕ), i < t ∧
      l < k (standardFoot i h) ∧ p 2 < h ∧ p 0 = ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
        offset (k (standardFoot i h)) l * spread (h - p 2) := by
  constructor
  · rintro ⟨h1, i, hi, h2⟩
    obtain ⟨h3, e, l, hl, h4, h5⟩ := mem_legs_zero_iff.1 h2
    refine ⟨h1, h3, i, e, l, hi, ?_, sub_pos.1 h4, ?_⟩
    · rwa [hk i hi]
    · rw [hk i hi]
      exact h5
  · rintro ⟨h1, h2, i, e, l, hi, hl, h3, h4⟩
    rw [hk i hi] at hl h4
    exact ⟨h1, i, hi, mem_legs_zero_iff.2 ⟨h2, e, l, hl, sub_pos.2 h3, h4⟩⟩

section Standing

variable {n : ℕ} {W : Handlebody s t}
  (hW : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)})

/-- An isotopy with compact support in the slab that rests on the feet on the floor and on the
ceiling is an isotopy of the front face. -/
theorem isFaceIsotopy_of_fixing {h : ℝ} {Θ : ℝ → Space → Space}
    (hΘ : IsSupportedFamily {p | 0 < p 2 ∧ p 2 < h} Θ)
    (h1 : ∀ u, ∀ p ∈ balls (standardFeet s 0), Θ u p = p)
    (h2 : ∀ u, ∀ p ∈ balls (standardFeet t h), Θ u p = p) :
    Handlebody.IsFaceIsotopy s t h h Θ := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨hΘ.1, funext hΘ.2.1, fun u => ⟨Θ' u, hΘ'.contDiff u, fun p => (hinv u p).1,
    fun p => (hinv u p).2⟩, fun u p hp => hp.elim (fun hp => hΘ.eq_of_notMem u fun hf =>
      (not_lt.2 hp) hf.1) (h1 u p), fun _ => 0, by simp, fun u p hp => ?_⟩
  rw [raise_zero, id]
  exact hp.elim (fun hp => hΘ.eq_of_notMem u fun hf => (not_lt.2 hp) hf.2) (h2 u p)

include hW in
/-- A map that rests on the balls of the feet, given by their numbers. -/
theorem eq_of_mem_foot {g : Space → Space}
    (h1 : ∀ p ∈ footBalls (2 * (s + m)) (footHeight (2 * s)), g p = p)
    (h2 : ∀ p, turnOver W.height p ∈ footBalls (2 * t) (footHeight (2 * t)) → g p = p)
    {φ : AttachingMap} (hφ : φ ∈ W.region.feet) (e : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) : g (φ e v) = φ e v := by
  obtain ⟨i, z, rfl, -⟩ := KirbyFullness.exists_eq_standardFoot hW hφ
  have h3 : distSq (2 * i + e.toNat) z (standardFoot i z e v) ≤ 1 / 16 := by
    rw [distSq_standardFoot]
    have := pow_le_pow_left₀ (norm_nonneg v) (mem_closedBall_zero_iff.1 hv) 2
    linarith
  have he := e.toNat_le
  obtain ⟨hi, rfl⟩ | ⟨hi, rfl⟩ := (standardFoot_mem_feet_iff hW).1 hφ
  · refine h1 _ ⟨2 * i + e.toNat, by omega, ?_⟩
    rwa [footHeight_two_mul_add]
  · refine h2 _ ⟨2 * i + e.toNat, by omega, ?_⟩
    rwa [footHeight_two_mul_add, if_pos hi, distSq_turnOver]

section Rising

variable {σ σ' : ℝ → ℝ} {r : ℝ} {g : Space → Space} {A : Set W.region.Front}
  (h1 : ∀ p ∈ footBalls (2 * (s + m)) (footHeight (2 * s)), g p = p)
  (h2 : ∀ p, turnOver W.height p ∈ footBalls (2 * t) (footHeight (2 * t)) → g p = p)
  (hg : IsRising (2 * (s + m)) (2 * t) (footHeight (2 * s)) W.height σ σ' r (W.region.drawn A) g)

include hW h1 hg in
/-- The fans at the feet that do not hang from the ceiling are bent. -/
theorem IsRising.eventuallyEq_lower (hh : 2 ≤ W.height) {p : Space} (hp : p ∈ W.region.trace A)
    {i : ℕ} {z : ℝ} {e : Bool} (hi : i < s + m) (hz : z = if i < s then 0 else 1 / 2)
    (hpi : distSq (2 * i + e.toNat) z p < 17 / 100) (hpz : z < p 2) :
    g =ᶠ[𝓝 p] bend σ (2 * i + e.toNat) z := by
  have he := e.toNat_le
  have hz' := footHeight_two_mul_add s i e
  rw [← hz] at hz'
  rcases le_or_gt (1 / 16) (distSq (2 * i + e.toNat) z p) with h | h
  · have hp' := (mem_drawn_iff hW).2 ⟨hp, fun _ _ _ =>
      le_distSq_of_distSq_lt hW hh (hz ▸ standardFoot_mem_feet hW hi) hpi h⟩
    have := hg.lower p hp' (2 * i + e.toNat) (by omega) (by rwa [hz'])
    rwa [hz'] at this
  · have hc : Continuous fun p : Space => p 2 := by fun_prop
    filter_upwards [(isOpen_lt (continuous_distSq (2 * i + e.toNat) z) continuous_const).mem_nhds h,
      (isOpen_lt continuous_const hc).mem_nhds hpz]
      with q (hq : distSq _ _ q < 1 / 16) (hq' : z < q 2)
    rw [h1 q ⟨2 * i + e.toNat, by omega, by rw [hz']; exact hq.le⟩, bend_eq_self hq']
    linarith [(abs_le.1 (abs_le_of_distSq_le hq.le).2.2).2]

include hW h2 hg in
/-- The fans at the feet on the ceiling are bent. -/
theorem IsRising.eventuallyEq_upper (hh : 2 ≤ W.height) {p : Space} (hp : p ∈ W.region.trace A)
    {i : ℕ} {e : Bool} (hi : i < t) (hpi : distSq (2 * i + e.toNat) W.height p < 17 / 100)
    (hpz : p 2 < W.height) :
    g =ᶠ[𝓝 p] fun q => turnOver W.height (bend σ' (2 * i + e.toNat) 0 (turnOver W.height q)) := by
  have he := e.toNat_le
  rcases le_or_gt (1 / 16) (distSq (2 * i + e.toNat) W.height p) with h | h
  · have hp' := (mem_drawn_iff hW).2 ⟨hp, fun _ _ _ =>
      le_distSq_of_distSq_lt hW hh (Or.inr ⟨i, hi, rfl⟩) hpi h⟩
    exact hg.upper p hp' (2 * i + e.toNat) (by omega) (by rwa [distSq_turnOver])
  · have hc : Continuous fun p : Space => p 2 := by fun_prop
    filter_upwards [(isOpen_lt (continuous_distSq (2 * i + e.toNat) W.height)
      continuous_const).mem_nhds h, (isOpen_lt hc continuous_const).mem_nhds hpz]
      with q (hq : distSq _ _ q < 1 / 16) (hq' : q 2 < W.height)
    rw [h2 q ⟨2 * i + e.toNat, by omega, by
      rw [footHeight_two_mul_add, if_pos hi, distSq_turnOver]
      exact hq.le⟩, bend_eq_self (sub_pos.2 hq'), turnOver_turnOver]
    show W.height - q 2 ≤ 0 + 1 / 4
    linarith [(abs_le.1 (abs_le_of_distSq_le hq.le).2.2).1]

end Rising

/-- Near a foot the lift raises the points and keeps their order. -/
theorem IsLift.lt_rise_and_breadth_pos {σ : ℝ → ℝ} {ε : ℝ} (h : IsLift ε σ) {z y : ℝ} (hz : z < y)
    (hy : y ≤ 6 / 5) (hε : z + 1 / 4 < y → ε ≤ y) : z < rise σ z y ∧ 0 < breadth σ z y := by
  rcases le_or_gt y (z + 1 / 4) with h1 | h1
  · rw [rise_of_le σ h1, breadth_of_le σ h1]
    exact ⟨hz, sub_pos.2 hz⟩
  · exact ⟨hz.trans_le (h.le_rise (hε h1) hy), h.breadth_pos (hε h1) hy hz⟩

/-- The map which bends a fan scales the vectors that point to the viewer. -/
theorem fderiv_single_of_eventuallyEq_bend {σ : ℝ → ℝ} {j : ℕ} {c : ℝ} {g : Space → Space}
    {p : Space} (hg : DifferentiableAt ℝ g p) (h : g =ᶠ[𝓝 p] bend σ j c) (u : ℝ) :
    fderiv ℝ g p (EuclideanSpace.single 1 u) =
      EuclideanSpace.single 1 (breadth σ c (p 2) / (p 2 - c) * u) :=
  fderiv_apply_single hg (h.mono fun q hq h0 h2 => by rw [hq, bend, h0, h2]) u

/-- The spread of a leg does not change from the height `1` on. -/
theorem spread_min_sub {y z : ℝ} (hz : z ≤ 1 / 2) : spread (min y 1 - z) = spread (y - z) := by
  rcases le_total y 1 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, spread_of_ge (by linarith), spread_of_ge (by linarith)]

section Frames

variable {σ σ' : ℝ → ℝ} {ε r w : ℝ} {g : Space → Space} {b : Fin n → ℝ × ℝ → W.region.Front}
  (h1 : ∀ p ∈ footBalls (2 * (s + m)) (footHeight (2 * s)), g p = p)
  (h2 : ∀ p, turnOver W.height p ∈ footBalls (2 * t) (footHeight (2 * t)) → g p = p)
  (hg : IsRising (2 * (s + m)) (2 * t) (footHeight (2 * s)) W.height σ σ' r
    (W.region.drawn (coreSet b)) g)
  (hfan : W.HasFans b w k) (hb : IsBandFamily (𝓡 3) b) (hw : 0 < w) (hd : Differentiable ℝ g)

include hW h1 hg hfan hb hw hd in
/-- Near the feet that do not hang from the ceiling the cores become legs. -/
theorem IsRising.isFrame_lower (hh : 2 ≤ W.height) (hk : ∀ i < s, k (standardFoot i 0) = 1)
    (hσ : IsLift ε σ) (hε : ∀ p ∈ W.region.drawn (coreSet b), ε ≤ p 2) {p τ ν : Space}
    (hp : W.region.IsFrame id b p τ ν) {i : ℕ} {e : Bool} (hi : i < s + m)
    (hpi : distSq (2 * i + e.toNat) (if i < s then 0 else 1 / 2) p < 17 / 100)
    (hgp : g p 2 ≤ 11 / 10) :
    !₂[g p 0, g p 1, min (g p 2) 1] ∈
        lowerLegs s m (fun i => k (standardFoot (s + i) (1 / 2))) 0 ∧
      ∃ x y : ℝ, 0 < y ∧ fderiv ℝ g p ν = x • fderiv ℝ g p τ - EuclideanSpace.single 1 y := by
  have hi' := standardFoot_mem_feet hW hi
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = if i < s then 0 else 1 / 2 := ⟨_, rfl⟩
  have hz1 : z ≤ 1 / 2 := by
    rw [hz]
    split_ifs <;> norm_num
  rw [← hz] at hi' hpi
  obtain ⟨e1, e2, ⟨l, hl, e0⟩, x, y, hy, hν⟩ := hfan.isFrame_lower hb hw hi'
    (by linarith) hp (hpi.trans (by norm_num))
  have hpt : p ∈ W.region.trace (coreSet b) := (Region.mem_trace_coreSet_iff hb.1).2 ⟨τ, ν, hp⟩
  have hev := hg.eventuallyEq_lower hW h1 hh hpt hi hz hpi e2
  have hev' := hev.self_of_nhds
  have hr : rise σ z (p 2) ≤ 11 / 10 := by
    rw [hev'] at hgp
    exact hgp
  have hpz : |p 2 - z| < 1 / 2 := abs_lt_of_sq_lt_sq (by
    rw [distSq] at hpi
    nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)]) (by norm_num)
  obtain ⟨h3, h4⟩ := hσ.lt_rise_and_breadth_pos e2 (by linarith [(abs_lt.1 hpz).2]) fun h5 =>
    hε p ((mem_drawn_iff hW).2 ⟨hpt, fun _ _ _ => le_distSq_of_distSq_lt hW hh hi' hpi (by
      rw [distSq]
      nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)])⟩)
  constructor
  · rw [hev', bend_fan e1 e2 e0 hr]
    refine (mem_lowerLegs_zero_iff hk).2 ⟨min_le_right _ _, rfl, i, z, e, l, hi, hz, hl,
      lt_min h3 (by linarith), ?_⟩
    exact congrArg (fun a => _ + _ * a) (spread_min_sub hz1).symm
  · refine ⟨x, _, mul_pos (div_pos h4 (sub_pos.2 e2)) hy, ?_⟩
    rw [hν, map_sub, map_smul, fderiv_single_of_eventuallyEq_bend (hd p) hev]

include hW h2 hg hfan hb hw hd in
/-- Near the feet on the ceiling the cores become legs. -/
theorem IsRising.isFrame_upper (hh : 2 ≤ W.height) (hk : ∀ i < t, k (standardFoot i W.height) = 1)
    (hσ : IsLift ε σ') (hε : ∀ p ∈ W.region.drawn (coreSet b), ε ≤ W.height - p 2) {p τ ν : Space}
    (hp : W.region.IsFrame id b p τ ν) {i : ℕ} {e : Bool} (hi : i < t)
    (hpi : distSq (2 * i + e.toNat) W.height p < 17 / 100) (hgp : W.height - 11 / 10 ≤ g p 2) :
    !₂[g p 0, g p 1, max (g p 2) (W.height - 1)] ∈ upperLegs t W.height 0 ∧
      ∃ x y : ℝ, 0 < y ∧ fderiv ℝ g p ν = x • fderiv ℝ g p τ - EuclideanSpace.single 1 y := by
  have hi' : standardFoot i W.height ∈ W.region.feet := Or.inr ⟨i, hi, rfl⟩
  obtain ⟨e1, e2, ⟨l, hl, e0⟩, x, y, hy, hν⟩ := hfan.isFrame_upper hb hw hi hp
    (hpi.trans (by norm_num))
  have hpt : p ∈ W.region.trace (coreSet b) := (Region.mem_trace_coreSet_iff hb.1).2 ⟨τ, ν, hp⟩
  have hev := hg.eventuallyEq_upper hW h2 hh hpt hi hpi e2
  have hev' : g p = turnOver W.height (bend σ' (2 * i + e.toNat) 0 (turnOver W.height p)) :=
    hev.self_of_nhds
  have e2' : 0 < turnOver W.height p 2 := sub_pos.2 e2
  have hr : rise σ' 0 (W.height - p 2) ≤ 11 / 10 := by
    rw [hev'] at hgp
    have : W.height - 11 / 10 ≤ W.height - rise σ' 0 (W.height - p 2) := hgp
    linarith
  have hpz : |p 2 - W.height| < 1 / 2 := abs_lt_of_sq_lt_sq (by
    rw [distSq] at hpi
    nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)]) (by norm_num)
  obtain ⟨h3, h4⟩ := hσ.lt_rise_and_breadth_pos (y := W.height - p 2) e2'
    (by linarith [(abs_lt.1 hpz).1]) fun h5 =>
    hε p ((mem_drawn_iff hW).2 ⟨hpt, fun _ _ _ => le_distSq_of_distSq_lt hW hh hi' hpi (by
      rw [distSq]
      nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)])⟩)
  constructor
  · rw [hev', bend_fan (p := turnOver W.height p) (a := offset _ l) e1 e2'
      (e0.trans (by rw [sub_zero]; rfl)) hr]
    refine (mem_upperLegs_zero_iff hk).2 ⟨le_max_right _ _, rfl, i, e, l, hi, hl,
      max_lt (sub_lt_self _ h3) (by linarith), ?_⟩
    refine congrArg (fun a => ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
      offset (k (standardFoot i W.height)) l * a) ?_
    refine (spread_min_sub (by norm_num)).symm.trans (congrArg spread ?_)
    show min (rise σ' 0 (W.height - p 2)) 1 - 0 =
      W.height - max (W.height - rise σ' 0 (W.height - p 2)) (W.height - 1)
    rw [max_sub_sub_left, sub_sub_cancel, sub_zero]
  · have hder := fderiv_apply_single (hd p) (z := W.height - rise σ' 0 (W.height - p 2))
      (x := ((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2 +
        breadth σ' 0 (W.height - p 2) / (W.height - p 2 - 0) *
          (p 0 - (((2 * i + e.toNat : ℕ) : ℝ) + 1 / 2)))
      (y := breadth σ' 0 (W.height - p 2) / (W.height - p 2 - 0))
      (hev.mono fun q hq h0 h2 => hq.trans (by
        rw [← h0, ← h2]
        rfl))
    have h5 : 0 < W.height - p 2 - 0 := by linarith
    refine ⟨x, _, mul_pos (div_pos h4 h5) hy, ?_⟩
    rw [hν, map_sub, map_smul, hder]

include hW h1 hg hfan in
/-- All points of the legs at the feet that do not hang from the ceiling are points of the moved
cores. -/
theorem IsRising.mem_image_lower (hh : 2 ≤ W.height) (hk : ∀ i < s, k (standardFoot i 0) = 1)
    (hσ : IsLift ε σ) (hε : ε ≤ 1 / 5) {q : Space} (hq : q ∈ W.region.outside)
    (hqL : q ∈ lowerLegs s m (fun i => k (standardFoot (s + i) (1 / 2))) 0) :
    q ∈ g '' W.region.trace (coreSet b) := by
  obtain ⟨q2, q1, i, z, e, l, hi, hz, hl, hzq, q0⟩ := (mem_lowerLegs_zero_iff hk).1 hqL
  have hi' := standardFoot_mem_feet hW hi
  rw [← hz] at hi'
  have hz1 : 0 ≤ z ∧ z ≤ 1 / 2 := by
    rw [hz]
    split_ifs <;> norm_num
  obtain ⟨p, hpq, p1, hzp, hp', p0, hpe⟩ := hσ.exists_bend_eq hε hz1.1 q1 hzq q2 q0
  have h3 := abs_le.1 (abs_mul_offset_le hl (sub_pos.2 hzp).le)
  have hpi : distSq (2 * i + e.toNat) z p < 17 / 100 := by
    rw [distSq, p1, p0, add_sub_cancel_left]
    nlinarith
  have hpo : p ∈ W.region.outside := hpe.elim (fun h => h ▸ hq) fun h =>
    mem_outside_of_le_distSq hW (by linarith) (by linarith) fun _ _ _ =>
      le_distSq_of_distSq_lt hW hh hi' hpi (by
        rw [distSq]
        nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)])
  have hpt := hfan.mem_trace_lower hi' (by linarith) hpo (hpi.trans (by norm_num)) p1 hzp hl p0
  exact ⟨p, hpt, (hg.eventuallyEq_lower hW h1 hh hpt hi hz hpi hzp).self_of_nhds.trans hpq⟩

include hW h2 hg hfan in
/-- All points of the legs at the feet on the ceiling are points of the moved cores. -/
theorem IsRising.mem_image_upper (hh : 2 ≤ W.height) (hk : ∀ i < t, k (standardFoot i W.height) = 1)
    (hσ : IsLift ε σ') (hε : ε ≤ 1 / 5) {q : Space} (hq : q ∈ W.region.outside)
    (hqL : q ∈ upperLegs t W.height 0) : q ∈ g '' W.region.trace (coreSet b) := by
  obtain ⟨q2, q1, i, e, l, hi, hl, hzq, q0⟩ := (mem_upperLegs_zero_iff hk).1 hqL
  have hi' : standardFoot i W.height ∈ W.region.feet := Or.inr ⟨i, hi, rfl⟩
  obtain ⟨p, hpq, p1, hzp, hp', p0, hpe⟩ := hσ.exists_bend_eq hε le_rfl
    (q := turnOver W.height q) (j := 2 * i + e.toNat) (a := offset (k (standardFoot i W.height)) l)
    q1 (sub_pos.2 hzq) (by
      show W.height - q 2 ≤ 1
      linarith) (q0.trans (by rw [sub_zero]; rfl))
  rw [sub_zero] at p0
  have h3 := abs_le.1 (abs_mul_offset_le hl hzp.le)
  have hpi : distSq (2 * i + e.toNat) W.height (turnOver W.height p) < 17 / 100 := by
    rw [← distSq_turnOver, turnOver_turnOver, distSq, p1, p0, add_sub_cancel_left]
    nlinarith
  have hp2 : turnOver W.height p 2 = W.height - p 2 := rfl
  have hpo : turnOver W.height p ∈ W.region.outside := hpe.elim (fun h => by
    rwa [h, turnOver_turnOver]) fun h =>
    mem_outside_of_le_distSq hW (by linarith) (by linarith) fun _ _ _ =>
      le_distSq_of_distSq_lt hW hh hi' hpi (by
        rw [← distSq_turnOver, turnOver_turnOver, distSq]
        nlinarith [sq_nonneg (p 0 - ((2 * i + e.toNat : ℕ) + 1 / 2)), sq_nonneg (p 1)])
  have hpt := hfan.mem_trace_upper hi hpo (hpi.trans (by norm_num)) p1 (by linarith) hl (by
    rw [hp2, sub_sub_cancel]
    exact p0)
  refine ⟨_, hpt, (hg.eventuallyEq_upper hW h2 hh hpt hi hpi (by linarith)).self_of_nhds.trans ?_⟩
  show turnOver W.height (bend σ' _ 0 (turnOver W.height (turnOver W.height p))) = q
  rw [turnOver_turnOver, hpq, turnOver_turnOver]

end Frames

include hW in
/-- **Framed links that stand on legs.**  An isotopy of the front face, which rests on the feet of
all 1-handles, moves a framed link with fans at the feet to one that follows the legs of the
standard form. -/
theorem Handlebody.HasFans.exists_followsLegs {b : Fin n → ℝ × ℝ → W.region.Front} {w : ℝ}
    (hfan : W.HasFans b w k) (hb : IsBandFamily (𝓡 3) b) (hw : 0 < w) (hh : 4 ≤ W.height)
    (hs : ∀ i < s, k (standardFoot i 0) = 1) (ht : ∀ i < t, k (standardFoot i W.height) = 1) :
    ∃ (F : ℝ → Space → Space) (hF : IsFaceIsotopy s t W.height W.height F)
      (h : W.toOneHandlebody.IsCarriedTo W.toOneHandlebody (F 1)) (r : ℝ),
      (∀ φ ∈ W.region.feet, ∀ e, ∀ v ∈ closedBall (0 : Space) 2, ∀ x,
        φ e v ∈ W.region.trace {(h.isEmbedding hF).map x} ↔ φ e v ∈ W.region.trace {x}) ∧
      W.region.FollowsLegs s m t (fun i => k (standardFoot (s + i) (1 / 2))) W.height r
        fun i q => (h.isEmbedding hF).map (b i q) := by
  obtain ⟨v, hv, hoff⟩ := Region.exists_norm_lt_planar_sub_ne hb.1 (δ := 1 / 100) (by norm_num)
  obtain ⟨Θ, σ, σ', r, hΘ, ⟨ε, hε, hσ, hεK⟩, ⟨ε', hε', hσ', hεK'⟩, hfix, hfix', hg⟩ :=
    (hfan.isRadial hW (by linarith) hb hw).exists_isRising hh (hfan.isRadial_turnOver hW hb hw)
      hv.le fun p hp j _ _ => hoff p hp.1 j
  have hrest : ∀ u, ∀ φ ∈ W.region.feet, ∀ e, ∀ v ∈ closedBall (0 : Space) 2,
      Θ u (φ e v) = φ e v := fun u φ hφ e v hv => eq_of_mem_foot hW (hfix u) (hfix' u) hφ e hv
  have hF : IsFaceIsotopy s t W.height W.height Θ := by
    refine isFaceIsotopy_of_fixing hΘ ?_ ?_
    · rintro u _ ⟨φ, hφ, e, v, hv, rfl⟩
      exact hrest u φ (Or.inl (Or.inl hφ)) e v hv
    · rintro u _ ⟨φ, hφ, e, v, hv, rfl⟩
      exact hrest u φ (Or.inr hφ) e v hv
  have hC : W.toOneHandlebody.IsCarriedTo W.toOneHandlebody (Θ 1) :=
    ⟨fun φ hφ => ⟨φ, hφ, fun e v hv => (hrest 1 φ (Or.inl (Or.inr hφ)) e v hv).symm⟩,
      fun φ hφ => ⟨φ, hφ, fun e v hv => (hrest 1 φ (Or.inl (Or.inr hφ)) e v hv).symm⟩⟩
  have hE := hC.isEmbedding hF
  obtain ⟨G, hG, hl, hr⟩ := hF.exists_inverse 1
  have hd := (hF.contDiff_apply 1).differentiable (by simp)
  refine ⟨Θ, hF, hC, r, fun φ hφ e v hv x => ?_, fun q hq hL => ?_, fun q τ ν hq => ?_⟩
  · conv_lhs => rw [← image_singleton, hE.trace_image, ← hrest 1 φ hφ e v hv]
    exact hl.injective.mem_set_image
  · have h1 : q ∈ Θ 1 '' W.region.trace (coreSet b) := hL.elim
      (hg.mem_image_lower hW (hfix 1) hfan (by linarith) hs hσ hε hq)
      (hg.mem_image_upper hW (hfix' 1) hfan (by linarith) ht hσ' hε' hq)
    rw [← hE.trace_image] at h1
    obtain ⟨hq', _, ⟨i, u, rfl⟩, h2⟩ := h1
    exact ⟨i, u, hq', h2.symm⟩
  · obtain ⟨p, τ, ν, hp, rfl, rfl, rfl⟩ := hE.exists_isFrame hG hl hr hq
    by_cases hlow : Θ 1 p 2 ≤ 11 / 10 ∧ ∃ i < s + m, ∃ e : Bool,
        distSq (2 * i + e.toNat) (if i < s then 0 else 1 / 2) p < 17 / 100
    · obtain ⟨hz, i, hi, e, hpi⟩ := hlow
      exact Or.inl ⟨hz, hg.isFrame_lower hW (hfix 1) hfan hb hw hd (by linarith) hs hσ hεK hp hi hpi
        hz⟩
    by_cases hup : W.height - 11 / 10 ≤ Θ 1 p 2 ∧ ∃ i < t, ∃ e : Bool,
        distSq (2 * i + e.toNat) W.height p < 17 / 100
    · obtain ⟨hz, i, hi, e, hpi⟩ := hup
      exact Or.inr (Or.inl ⟨hz, hg.isFrame_upper hW (hfix' 1) hfan hb hw hd (by linarith) ht hσ'
        hεK' hp hi hpi hz⟩)
    have hpd : p ∈ W.region.drawn (coreSet b) := by
      refine (mem_drawn_iff hW).2 ⟨(Region.mem_trace_coreSet_iff hb.1).2 ⟨τ, ν, hp⟩,
        fun i z e hi => not_lt.1 fun hlt => ?_⟩
      have h1 := abs_le.1 (abs_le_of_distSq_le hlt.le).2.2
      have h2 := hrest 1 _ hi e (footCoord i z e p) <| mem_closedBall_zero_iff.2 <|
        le_of_sq_le_sq (by
          rw [norm_footCoord_sq]
          linarith) zero_le_two
      rw [standardFoot_footCoord] at h2
      obtain ⟨hi', rfl⟩ | ⟨hi', rfl⟩ := (standardFoot_mem_feet_iff hW).1 hi
      · refine hlow ⟨?_, i, hi', e, hlt.trans (by norm_num)⟩
        rw [h2]
        split_ifs at h1 <;> linarith
      · refine hup ⟨?_, i, hi', e, hlt.trans (by norm_num)⟩
        rw [h2]
        linarith
    obtain ⟨h0, h0', h1⟩ := hg.mem_box p hpd
    refine Or.inr (Or.inr ⟨h0, h0', h1, not_le.1 fun hz => ?_, not_le.1 fun hz => ?_⟩)
    · have := hg.le_height p hpd fun j hj => not_lt.1 fun hlt => hlow (by
        obtain ⟨i, e, rfl⟩ := exists_eq_two_mul_add j
        rw [footHeight_two_mul_add] at hlt
        exact ⟨hz, i, by omega, e, hlt⟩)
      linarith
    · have := hg.height_le p hpd fun j hj => not_lt.1 fun hlt => hup (by
        obtain ⟨i, e, rfl⟩ := exists_eq_two_mul_add j
        rw [distSq_turnOver] at hlt
        exact ⟨hz, i, by omega, e, hlt⟩)
      linarith

end Standing

end FurtherNotions.RelativeHandlebody

end
