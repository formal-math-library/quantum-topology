/-
The normal field of bands and the picture of bands that cross.
-/
import Canon.Lemmas.Homfly.SpaceValue.Band
import Canon.Lemmas.Homfly.Writhe.CrossingPictures
import Canon.Lemmas.Skein.Fibred.SkeinPosition

/-!
# The normal field of bands

The side normal of the cores, taken twice, is the unit vector of the plane of the band across the
core, up to the order of the edges.  It has the writhe of the bands.  Bands in standard position
at a crossing show with it the standard crossing.

## Main definitions

* `Homfly.SpaceValue.normal b`: the field.

## Main results

* `Homfly.SpaceValue.writhe_normal`: the writhe.
* `Homfly.SpaceValue.exists_strip_of_mem`: the points of crossing bands in the cube.
* `Homfly.SpaceValue.core_crossing_point`, `Homfly.SpaceValue.shows_crossing`: the picture.
-/

noncomputable section

namespace Homfly

open Set Function Filter Skein
open Knot
open Knot.BallCurve (vec hasDerivAt_vec)
open scoped ContDiff Manifold Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

namespace SpaceValue

open Writhe (unitNormal unitNormal_smul crossArcs crossNormal)

variable {n : ℕ} {b : Fin n → ℝ × ℝ → R3}

/-- The side normal of the cores of bands, taken twice. -/
def normal (b : Fin n → ℝ × ℝ → R3) : Fin n → ℝ → R3 :=
  Writhe.sideNormal (core b) (Writhe.sideNormal (core b) (side b))

/-- The cores with this field are framed curves. -/
theorem isFramed_normal (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    Writhe.IsFramed (core b) (normal b) :=
  (isFramed_band hb).sideNormal.sideNormal

/-- The field has the writhe of the bands. -/
theorem writhe_normal (hb : IsBandFamily 𝓘(ℝ, R3) b) :
    Writhe.writhe (core b) (normal b) = Writhe.writhe (core b) (side b) :=
  (Writhe.writhe_sideNormal (isFramed_band hb).sideNormal).trans
    (Writhe.writhe_sideNormal (isFramed_band hb))

/-- The unit normal taken twice only sees the directed line of `T` and the side of `w`. -/
theorem unitNormal_unitNormal_smul (T w : R3) {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    unitNormal (a • T) (unitNormal (a • T) (e • w)) = unitNormal T (unitNormal T w) := by
  have h1 := unitNormal_smul T w ha he 0
  rw [zero_smul, add_zero] at h1
  rw [h1]
  simpa using unitNormal_smul T (unitNormal T w) ha one_pos 0

/-- A unit vector found along the double cross product is the unit normal taken twice. -/
theorem unitNormal_unitNormal_eq {T w N : R3} {k : ℝ} (hk : 0 < k) (hN : ‖N‖ = 1)
    (h : cross T (cross T w) = k • N) : unitNormal T (unitNormal T w) = N := by
  have hne : cross T w ≠ 0 := by
    intro h0
    rw [h0] at h
    have hz : cross T (0 : R3) = 0 := by
      ext i; fin_cases i <;> simp [cross]
    rw [hz] at h
    exact smul_ne_zero hk.ne' (norm_ne_zero_iff.1 (by simp [hN])) h.symm
  have h1 := unitNormal_smul T (cross T w) one_pos (inv_pos.2 (norm_pos_iff.2 hne)) 0
  rw [one_smul, zero_smul, add_zero] at h1
  rw [show unitNormal T w = ‖cross T w‖⁻¹ • cross T w from rfl, h1, unitNormal, h, norm_smul, hN,
    mul_one, Real.norm_of_nonneg hk.le, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- A band that is flat across its core has that direction as derivative across. -/
theorem side_eq_of_affine (hb : IsBandFamily 𝓘(ℝ, R3) b) {i : Fin n} {u : ℝ} {p w : R3}
    (h : ∀ a ∈ Icc (-1 : ℝ) 1, b i (u, a) = p + a • w) : side b i u = w := by
  have he : (fun a => b i (u, a)) =ᶠ[𝓝 0] fun a => p + a • w :=
    eventuallyEq_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) h
  have hd : HasDerivAt (fun a : ℝ => p + a • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  exact ((hasDerivAt_side hb i u).congr_of_eventuallyEq he.symm).unique hd

/-- The velocity of a core from an affine parametrisation over an interval. -/
theorem deriv_core_of_affine (hb : IsBandFamily 𝓘(ℝ, R3) b) {i : Fin n} {t₀ c x : ℝ}
    (hc : c ≠ 0) {γ : ℝ → R3} {v : R3} (h : ∀ y ∈ Icc (-3 : ℝ) 3, core b i (t₀ + c * y) = γ y)
    (hγ : HasDerivAt γ v x) (hx : x ∈ Icc (-3 : ℝ) 3) :
    deriv (core b i) (t₀ + c * x) = c⁻¹ • v := by
  have h1 : HasDerivAt (fun y => core b i (t₀ + c * y))
      (c • deriv (core b i) (t₀ + c * x)) x := by
    have := ((((isFramed_band hb).contDiff i).differentiable (by simp)) _).hasDerivAt.scomp x
      (((hasDerivAt_id' x).const_mul c).const_add t₀)
    simpa [Function.comp_def] using this
  have h2 := (uniqueDiffOn_Icc (by norm_num : (-3 : ℝ) < 3) x hx).eq_deriv _ h1.hasDerivWithinAt
    (hγ.hasDerivWithinAt.congr h (h x hx))
  rw [← h2, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- **The points of crossing bands in the cube** are the points of the two strips. -/
theorem exists_strip_of_mem (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = overStrip (x, s))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = underStrip (y, s))
    (hP : bandSet b ∩ standardBall = crossingTangle ∩ standardBall) {i : Fin n} {s t : ℝ}
    (ht : |t| ≤ 1) (h : b i (s, t) ∈ standardBall) :
    (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₁ + c₁ * x = s + k) ∨
      (i = i₂ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₂ + c₂ * x = s + k) := by
  have hm : b i (s, t) ∈ crossingTangle ∩ standardBall := hP ▸ ⟨⟨i, s, t, ht, rfl⟩, h⟩
  rw [crossingTangle_inter_standardBall] at hm
  have hb0 := isBandFamily_iff_fderiv.1 hb
  rcases hm with ⟨q, ⟨hq1, hq2⟩, e⟩ | ⟨q, ⟨hq1, hq2⟩, e⟩
  · obtain ⟨hi, -, k, hk⟩ := hb0.2.2.2 i i₁ s t _ _ ht (by rwa [one_mul, abs_le])
      (e.symm.trans (hover q.1 hq1 q.2 hq2).symm)
    exact Or.inl ⟨hi, q.1, hq1, k, hk⟩
  · obtain ⟨hi, -, k, hk⟩ := hb0.2.2.2 i i₂ s t _ _ ht
      (by rw [neg_one_mul, abs_neg]; exact abs_le.2 hq2)
      (e.symm.trans (hunder q.1 hq1 q.2 hq2).symm)
    exact Or.inr ⟨hi, q.1, hq1, k, hk⟩

/-- A band meets the cube only in whole fibres. -/
theorem core_mem_of_mem (hb : IsBandFamily 𝓘(ℝ, R3) b)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = overStrip (x, s))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = underStrip (y, s))
    (hP : bandSet b ∩ standardBall = crossingTangle ∩ standardBall) {i : Fin n} {s t : ℝ}
    (ht : |t| ≤ 1) (h : b i (s, t) ∈ standardBall) : b i (s, 0) ∈ standardBall := by
  have hper := fun i (k : ℤ) s t => apply_add_int_of_periodic (hb.2.1 i) k s t
  rcases exists_strip_of_mem hb hover hunder hP ht h with
    ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, x, hx, k, hk⟩
  · have := hover x hx 0 ⟨by norm_num, zero_le_one⟩
    rw [hk, mul_zero, hper] at this
    rw [this]
    exact overStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩
  · have := hunder x hx 0 ⟨by norm_num, zero_le_one⟩
    rw [hk, mul_zero, hper] at this
    rw [this]
    exact underStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩

/-- The two strands of a crossing with over strand at the height `σ` times the hill. -/
def heightArcs (σ : ℝ) : Fin 2 → ℝ → R3 :=
  ![fun x => vec x 0 (σ * hill x), fun x => vec 0 x (-(σ * hill x))]

/-- The positive crossing. -/
theorem heightArcs_one : heightArcs 1 = crossArcs := by
  funext r x
  fin_cases r <;>
    simp [heightArcs, crossArcs, Knot.overArc, Knot.underArc, AxisStrands.toLp_eq_vec]

/-- The negative crossing. -/
theorem heightArcs_neg_one :
    heightArcs (-1) = fun r x => Knot.mirrorMap (crossArcs r x) := by
  funext r x
  fin_cases r <;>
    simp [heightArcs, crossArcs, Knot.overArc, Knot.underArc, AxisStrands.toLp_eq_vec,
      Writhe.mirrorMap_vec]

/-- The directions across the two bands of a crossing. -/
def crossSide : Fin 2 → R3 := ![vec 0 (1 / 4) 0, vec (-1 / 4) 0 0]

/-- The velocities of the two strands. -/
theorem hasDerivAt_heightArcs (σ x : ℝ) :
    HasDerivAt (heightArcs σ 0) (vec 1 0 (σ * deriv hill x)) x ∧
      HasDerivAt (heightArcs σ 1) (vec 0 1 (-(σ * deriv hill x))) x := by
  have h : HasDerivAt hill (deriv hill x) x :=
    ((contDiff_hill.differentiable (by simp)) x).hasDerivAt
  exact ⟨hasDerivAt_vec (hasDerivAt_id' x) (hasDerivAt_const x 0) (h.const_mul σ),
    hasDerivAt_vec (hasDerivAt_const x 0) (hasDerivAt_id' x) (h.const_mul σ).neg⟩

variable {σ : ℝ}

/-- **The cores of crossing bands in the cube**, with their velocities and derivatives across. -/
theorem core_crossing_point (hb : IsBandFamily 𝓘(ℝ, R3) b) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = vec x (s / 4) (σ * hill x))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = vec (s / 4) y (-(σ * hill y)))
    {i : Fin n} {u : ℝ} (h : (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₁ + c₁ * x = u + k) ∨
      (i = i₂ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₂ + c₂ * x = u + k)) :
    ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3, ∃ p > (0 : ℝ), core b i u = heightArcs σ r x ∧
      deriv (core b i) u = p • deriv (heightArcs σ r) x ∧ side b i u = crossSide r := by
  have hf := isFramed_band hb
  have hper : ∀ i (u : ℝ) (k : ℤ), core b i (u + k) = core b i u ∧
      deriv (core b i) (u + k) = deriv (core b i) u ∧ side b i (u + k) = side b i u := fun i u k =>
    ⟨by simpa using (hf.periodic i).int_mul k u,
      by simpa using Function.Periodic.int_mul (c := (1 : ℝ)) (fun v => hf.periodic_deriv i v) k u,
      by simpa using (hf.periodic_field i).int_mul k u⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  rcases h with ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, x, hx, k, hk⟩
  · have hcore : ∀ y ∈ Icc (-3 : ℝ) 3, core b i (t₁ + c₁ * y) = heightArcs σ 0 y := fun y hy => by
      simpa [core, heightArcs] using hover y hy 0 h0
    refine ⟨0, x, hx, c₁⁻¹, inv_pos.2 hc₁, ?_, ?_, ?_⟩
    · rw [← (hper i u k).1, ← hk, hcore x hx]
    · rw [← (hper i u k).2.1, ← hk, (hasDerivAt_heightArcs σ x).1.deriv,
        deriv_core_of_affine hb hc₁.ne' hcore (hasDerivAt_heightArcs σ x).1 hx]
    · rw [← (hper i u k).2.2, ← hk]
      refine side_eq_of_affine hb (p := vec x 0 (σ * hill x)) fun a ha => ?_
      have := hover x hx a ha
      rw [one_mul] at this
      rw [this]
      ext j
      fin_cases j <;> simp [crossSide]
      ring
  · have hcore : ∀ y ∈ Icc (-3 : ℝ) 3, core b i (t₂ + c₂ * y) = heightArcs σ 1 y := fun y hy => by
      simpa [core, heightArcs] using hunder y hy 0 h0
    refine ⟨1, x, hx, c₂⁻¹, inv_pos.2 hc₂, ?_, ?_, ?_⟩
    · rw [← (hper i u k).1, ← hk, hcore x hx]
    · rw [← (hper i u k).2.1, ← hk, (hasDerivAt_heightArcs σ x).2.deriv,
        deriv_core_of_affine hb hc₂.ne' hcore (hasDerivAt_heightArcs σ x).2 hx]
    · rw [← (hper i u k).2.2, ← hk]
      refine side_eq_of_affine hb (p := vec 0 x (-(σ * hill x))) fun a ha => ?_
      have := hunder x hx (-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩
      rw [neg_one_mul, neg_neg] at this
      rw [this]
      ext j
      fin_cases j <;> simp [crossSide]
      ring

/-- The normals of a crossing. -/
theorem unitNormal_crossSide (σ : ℝ) (r : Fin 2) (x : ℝ) :
    unitNormal (deriv (heightArcs σ r) x) (unitNormal (deriv (heightArcs σ r) x) (crossSide r)) =
      crossNormal r x := by
  refine unitNormal_unitNormal_eq (k := (1 + (σ * deriv hill x) ^ 2) / 4) (by positivity) ?_ ?_
  · fin_cases r <;> simp [crossNormal, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · fin_cases r
    · simp only [Fin.isValue, Fin.zero_eta, (hasDerivAt_heightArcs σ x).1.deriv]
      ext j
      fin_cases j <;> simp [crossSide, crossNormal, cross]
      ring
    · simp only [Fin.isValue, Fin.mk_one, (hasDerivAt_heightArcs σ x).2.deriv]
      ext j
      fin_cases j <;> simp [crossSide, crossNormal, cross]
      ring

/-- **Crossing bands show the crossing with the normal field.** -/
theorem shows_crossing (hb : IsBandFamily 𝓘(ℝ, R3) b) (hσ : σ ≠ 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, 1 * s) = vec x (s / 4) (σ * hill x))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, -1 * s) = vec (s / 4) y (-(σ * hill y)))
    (hmem : ∀ i u, core b i u ∈ standardBall →
      (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₁ + c₁ * x = u + k) ∨
        (i = i₂ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₂ + c₂ * x = u + k)) :
    Writhe.Shows (heightArcs σ) crossNormal (core b) (normal b) := by
  refine ⟨fun i u hu => ?_, fun r x hx => ?_⟩
  · obtain ⟨r, x, hx, p, -, e, -⟩ := core_crossing_point hb hc₁ hc₂ hover hunder (hmem i u hu)
    exact ⟨r, x, hx, e⟩
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
    obtain ⟨i, u, hiu, e⟩ : ∃ i u,
        ((i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₁ + c₁ * x = u + k) ∨
          (i = i₂ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, t₂ + c₂ * x = u + k)) ∧
        core b i u = heightArcs σ r x := by
      fin_cases r
      · exact ⟨i₁, _, Or.inl ⟨rfl, x, hx, 0, by simp; rfl⟩, by
          simpa [core, heightArcs] using hover x hx 0 h0⟩
      · exact ⟨i₂, _, Or.inr ⟨rfl, x, hx, 0, by simp; rfl⟩, by
          simpa [core, heightArcs] using hunder x hx 0 h0⟩
    obtain ⟨r', x', hx', p, hp, e', hd, hs⟩ := core_crossing_point hb hc₁ hc₂ hover hunder hiu
    have hrx := e.symm.trans e'
    have hr : r = r' ∧ x = x' := by
      have g0 := congrArg (fun q : R3 => q 0) hrx
      have g1 := congrArg (fun q : R3 => q 1) hrx
      have g2 := congrArg (fun q : R3 => q 2) hrx
      fin_cases r <;> fin_cases r' <;> simp [heightArcs] at g0 g1 g2 ⊢
      · exact g0
      · subst g0; subst g1
        rw [hill_zero] at g2
        exact hσ (by linarith)
      · subst g0; subst g1
        rw [hill_zero] at g2
        exact hσ (by linarith)
      · exact g1
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨i, u, e, ⟨p, hp, hd⟩, ?_⟩
    show unitNormal (deriv (core b i) u) (unitNormal (deriv (core b i) u) (side b i u)) = _
    rw [hd, hs, ← one_smul ℝ (crossSide r), unitNormal_unitNormal_smul _ _ hp one_pos,
      unitNormal_crossSide]

end SpaceValue

end Homfly
