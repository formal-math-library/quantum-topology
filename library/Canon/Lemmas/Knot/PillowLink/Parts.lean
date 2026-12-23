/-
The complement of Schubert's normal form above the pillowcase.
-/
import Canon.Lemmas.FundamentalGroup.GreatArcs
import Canon.Lemmas.Topology.SphereCone
import Canon.Lemmas.TwoBridgeCover.LensCover

/-!
# The pieces of the complement of Schubert's normal form

The pillowcase, pushed up and down from the equator of the 3-sphere, cuts the sphere into an upper
body, a lower body and the space between them.  The arcs of Schubert's normal form lie on the two
copies of the pillowcase.  The cone over an arc is a wall which cuts the space between the bodies.

Both parts of the sphere that are left on the two sides of the pillowcase are simply connected.  The
upper one is completed by two caps, one around the wall beneath each bridge.

## Main definitions and results

* `Knot.PillowLink.wall Γ`, `Knot.PillowLink.part ε Γ`
* `Knot.PillowLink.isSimplyConnected_part`
* `Knot.PillowLink.cap i`, `Knot.PillowLink.halfCap δ i`
* `Knot.PillowLink.cap_inter_part`: the wall cuts a cap into two halves.
-/

open Real Set Metric Function Knot.TwoBridgeCover Homeomorph.SphereCone
open scoped Manifold

noncomputable section

/-- The radial extension is positively homogeneous. -/
theorem Homeomorph.SphereCone.cone_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : sphere (0 : E) 1 → sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (x : E) :
    cone k (c • x) = c • cone k x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero, cone_zero, smul_zero]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    have hd : dir (c • x) hcx = dir x hx := Subtype.ext (by
      simp only [dir, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
      congr 1
      field_simp)
    rw [cone_of_ne_zero k hcx, cone_of_ne_zero k hx, hd, norm_smul, Real.norm_of_nonneg hc.le,
      smul_smul]

namespace Knot.PillowLink

/-- The point of space under a point of the three-sphere, on the scale of the pillow body. -/
def shadow (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 3) :=
  √2 • vec (z.1 0) (z.1 1) (z.1 3)

/-- The point beneath depends continuously on the point. -/
theorem continuous_shadow : Continuous shadow := by
  have h : ∀ i : Fin 4, Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => z.1 i :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
  exact (continuous_vec (h 0) (h 1) (h 3)).const_smul √2

/-- The cone over the two bridges, carried over by the homeomorphism `Γ` of the sphere of
directions. -/
def wall (Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | cone Γ.symm (shadow z) 2 = 0 ∧ cone Γ.symm (shadow z) 0 ^ 2 ≤ cone Γ.symm (shadow z) 1 ^ 2}

/-- The part of the three-sphere on the side `ε` of the pillowcase and between the two pillowcases
off the wall. -/
def part (ε : ℝ)
    (Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | 0 < ε * z.1 2 ∧ gauge (shadow z) < 1 ∨
    z ∉ wall Γ ∧ (0 < ε * z.1 2 ∨ 1 < gauge (shadow z))}

variable {Γ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  {ε : ℝ}

/-- The wall is closed. -/
theorem isClosed_wall : IsClosed (wall Γ) := by
  have h : ∀ i : Fin 3, Continuous fun z => cone Γ.symm (shadow z) i := fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      ((continuous_cone Γ.symm.continuous).comp continuous_shadow)
  exact (isClosed_eq (h 2) continuous_const).inter (isClosed_le ((h 0).pow 2) ((h 1).pow 2))

/-- The two parts are open. -/
theorem isOpen_part (ε : ℝ) : IsOpen (part ε Γ) := by
  have h2 : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ε * z.1 2 :=
    continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).comp continuous_subtype_val)
  have hg : Continuous fun z => gauge (shadow z) := continuous_gauge.comp continuous_shadow
  exact ((isOpen_lt continuous_const h2).inter (isOpen_lt hg continuous_const)).union
    (isClosed_wall.isOpen_compl.inter
      ((isOpen_lt continuous_const h2).union (isOpen_lt continuous_const hg)))

/-- A point on the ray of a point of the wall lies on the wall. -/
theorem mem_wall_iff_of_smul {z w : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {μ : ℝ} (hμ : 0 < μ)
    (h : shadow w = μ • shadow z) : w ∈ wall Γ ↔ z ∈ wall Γ := by
  simp only [wall, mem_ofPred_eq, h, cone_smul _ hμ, PiLp.smul_apply, smul_eq_mul, mul_pow]
  exact and_congr (by simp [hμ.ne']) (mul_le_mul_iff_right₀ (by positivity))

/-- The pole on the side `ε`. -/
def pole (ε : ℝ) (hε : ε ^ 2 = 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[0, 0, ε, 0], mem_sphere_four (by simpa using hε)⟩

/-- The poles lie over the origin. -/
theorem shadow_pole (hε : ε ^ 2 = 1) : shadow (pole ε hε) = 0 := by
  ext i
  fin_cases i <;> simp [shadow, pole]

/-- The pole lies in the part on its side. -/
theorem pole_mem_part (hε : ε ^ 2 = 1) : pole ε hε ∈ part ε Γ := by
  refine .inl ⟨?_, ?_⟩
  · have : ε * (pole ε hε).1 2 = ε ^ 2 := by simp [pole, sq]
    rw [this, hε]
    exact one_pos
  · rw [shadow_pole]
    simp [TwoBridgeCover.gauge, gaugeSq]

/-- Each part is simply connected: it contracts to its pole. -/
theorem isSimplyConnected_part (hε : ε ^ 2 = 1) : IsSimplyConnected (part ε Γ) := by
  refine IsSimplyConnected.of_greatArcs (pole_mem_part hε) fun z hz s hs => ?_
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  set a := ε * z.1 2 with ha
  have hsum := sum_sq_eq_one z
  have ha2 : a ^ 2 = z.1 2 ^ 2 := by rw [ha, mul_pow, hε, one_mul]
  set x : EuclideanSpace ℝ (Fin 4) := (1 - s) • z.1 + s • (pole ε hε).1 with hx
  have x0 : x 0 = (1 - s) * z.1 0 := by simp [hx, pole]
  have x1 : x 1 = (1 - s) * z.1 1 := by simp [hx, pole]
  have x2 : x 2 = (1 - s) * z.1 2 + s * ε := by simp [hx, pole]
  have x3 : x 3 = (1 - s) * z.1 3 := by simp [hx, pole]
  have hx2 : ε * x 2 = (1 - s) * a + s := by
    rw [x2, ha]
    linear_combination s * hε
  have hn : ‖x‖ ^ 2 = (1 - s) ^ 2 + s * (2 * (1 - s) * a + s) := by
    rw [norm_sq_vec_four, x0, x1, x2, x3, ha]
    linear_combination (1 - s) ^ 2 * hsum + s ^ 2 * hε
  have hx0 : x ≠ 0 := fun h0 => by
    have e : ∀ i, x i = 0 := fun i => by rw [h0]; rfl
    have z0 : z.1 0 = 0 := by simpa [hs1.ne'] using x0.symm.trans (e 0)
    have z1 : z.1 1 = 0 := by simpa [hs1.ne'] using x1.symm.trans (e 1)
    have z3 : z.1 3 = 0 := by simpa [hs1.ne'] using x3.symm.trans (e 3)
    have hz0 : shadow z = 0 := by
      ext i
      fin_cases i <;> simp [shadow, z0, z1, z3]
    have hw : z ∈ wall Γ := by simp [wall, hz0, cone_zero]
    have hneg : a < 0 := by
      rw [e 2, mul_zero] at hx2
      nlinarith [hs.1]
    rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact absurd h1 hneg.not_gt
    · exact h1 hw
  have hr := norm_pos_iff.2 hx0
  set r := ‖x‖ with hrdef
  have hwmem : r⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  refine ⟨⟨r⁻¹ • x, hwmem⟩, ?_, r, hr, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
  have hμ : 0 < r⁻¹ * (1 - s) := by positivity
  have hsh : shadow ⟨r⁻¹ • x, hwmem⟩ = (r⁻¹ * (1 - s)) • shadow z := by
    ext i
    fin_cases i <;> simp [shadow, x0, x1, x3] <;> ring
  have hh : ε * (r⁻¹ • x) 2 = r⁻¹ * ((1 - s) * a + s) := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, hx2]
  have hup : 0 < a → 0 < r⁻¹ * ((1 - s) * a + s) := fun h =>
    mul_pos (inv_pos.2 hr) (add_pos_of_pos_of_nonneg (mul_pos hs1 h) hs.1)
  have hg : gauge (shadow ⟨r⁻¹ • x, hwmem⟩) = r⁻¹ * (1 - s) * gauge (shadow z) := by
    rw [hsh, gauge_smul hμ.le]
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨hh ▸ hup h1, ?_⟩
    rw [hg]
    have : r⁻¹ * (1 - s) ≤ 1 := by
      rw [inv_mul_le_one₀ hr, ← sq_le_sq₀ hs1.le hr.le, hn]
      have := mul_nonneg hs.1 (by nlinarith [hs.1, mul_pos hs1 h1] : 0 ≤ 2 * (1 - s) * a + s)
      linarith
    exact (mul_le_of_le_one_left (gauge_nonneg _) this).trans_lt h2
  · refine .inr ⟨fun h => h1 ((mem_wall_iff_of_smul hμ hsh).1 h), ?_⟩
    rcases h2 with h2 | h2
    · exact .inl (hh ▸ hup h2)
    · by_cases h3 : 0 < (1 - s) * a + s
      · exact .inl (hh ▸ mul_pos (inv_pos.2 hr) h3)
      · refine .inr ?_
        rw [hg]
        have ha0 : (1 - s) * a ≤ 0 := by linarith [hs.1]
        have : 1 ≤ r⁻¹ * (1 - s) := by
          rw [one_le_inv_mul₀ hr, ← sq_le_sq₀ hr.le hs1.le, hn]
          have := mul_nonneg hs.1 (by linarith : 0 ≤ -(2 * (1 - s) * a + s))
          linarith
        exact h2.trans_le (le_mul_of_one_le_left (gauge_nonneg _) this)

/-! ### The caps -/

/-- The side of the bridges: the bridge `1` starts from the corner `(0, 0)`, the bridge `0` from the
corner `(0, 1)`. -/
def sgn : Fin 2 → ℝ := ![-1, 1]

/-- The square of the sign is one. -/
theorem sgn_sq (i : Fin 2) : sgn i ^ 2 = 1 := by fin_cases i <;> simp [sgn]

/-- The cap around the part of the wall between a bridge and the lower pillowcase. -/
def cap (i : Fin 2) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | 1 < √2 * (sgn i * z.1 1)}

/-- One half of a cap. -/
def halfCap (δ : ℝ) (i : Fin 2) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | 1 < √2 * (sgn i * z.1 1) ∧ 0 < δ * (sgn i * z.1 3)}

/-- The wall beneath the bridges in coordinates. -/
theorem mem_wall_refl_iff {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    z ∈ wall (Homeomorph.refl _) ↔ z.1 3 = 0 ∧ z.1 0 ^ 2 ≤ z.1 1 ^ 2 := by
  have h : cone (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm (shadow z) =
      shadow z := cone_id _
  simp only [wall, mem_ofPred_eq, h]
  simp [shadow, mul_pow]

/-- The caps lie between the two pillowcases. -/
theorem one_lt_gauge_of_mem_cap {i : Fin 2} {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : z ∈ cap i) : 1 < gauge (shadow z) := by
  by_contra! hg
  have h1 := ((gauge_le_one_iff _).1 hg).2.1
  have h2 : shadow z 1 ^ 2 = (√2 * (sgn i * z.1 1)) ^ 2 := by
    simp only [shadow, PiLp.smul_apply, vec_apply_one, smul_eq_mul, mul_pow, sgn_sq, one_mul]
  have h3 : 1 < √2 * (sgn i * z.1 1) := h
  rw [h2] at h1
  nlinarith

/-- The second coordinate on a cap is large. -/
theorem two_mul_sq_of_mem_cap {i : Fin 2} {z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : z ∈ cap i) : 1 < 2 * z.1 1 ^ 2 := by
  have h3 : 1 < √2 * (sgn i * z.1 1) := h
  have h2 : 2 * z.1 1 ^ 2 = (√2 * (sgn i * z.1 1)) ^ 2 := by
    simp only [mul_pow, sgn_sq, one_mul, sq_sqrt zero_le_two]
  rw [h2]
  nlinarith

/-- The wall cuts a cap into its two halves. -/
theorem cap_inter_part (i : Fin 2) :
    cap i ∩ part 1 (Homeomorph.refl _) = halfCap 1 i ∪ halfCap (-1) i := by
  have hs : sgn i ≠ 0 := fun h => by simpa [h] using sgn_sq i
  ext z
  constructor
  · rintro ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩⟩
    · exact absurd h2 (one_lt_gauge_of_mem_cap h1).not_gt
    · have h3 : z.1 3 ≠ 0 := fun h3 => h2 (mem_wall_refl_iff.2 ⟨h3, by
        nlinarith [two_mul_sq_of_mem_cap h1, sum_sq_eq_one z, sq_nonneg (z.1 2),
          sq_nonneg (z.1 3)]⟩)
      rcases (mul_ne_zero hs h3).lt_or_gt with h | h
      · exact .inr ⟨h1, by linarith⟩
      · exact .inl ⟨h1, by linarith⟩
  · have key : ∀ {δ : ℝ}, z ∈ halfCap δ i → z ∈ cap i ∩ part 1 (Homeomorph.refl _) :=
      fun {δ} h => ⟨h.1, .inr ⟨fun hw => by
        have := h.2
        simp [(mem_wall_refl_iff.1 hw).1] at this, .inr (one_lt_gauge_of_mem_cap h.1)⟩⟩
    rintro (h | h)
    exacts [key h, key h]

/-- The caps are open. -/
theorem isOpen_cap (i : Fin 2) : IsOpen (cap i) :=
  isOpen_lt continuous_const (continuous_const.mul (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).comp continuous_subtype_val)))

/-- The halves of the caps are open. -/
theorem isOpen_halfCap (δ : ℝ) (i : Fin 2) : IsOpen (halfCap δ i) :=
  (isOpen_cap i).inter (isOpen_lt continuous_const (continuous_const.mul (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).comp continuous_subtype_val))))

/-- The halves of the caps are simply connected. -/
theorem isSimplyConnected_halfCap {δ : ℝ} (hδ : δ ^ 2 = 1) (i : Fin 2) :
    IsSimplyConnected (halfCap δ i) := by
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    (√2 * sgn i) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap
  let g : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    (δ * sgn i) • (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap
  have e : halfCap δ i = {z | 1 < f z.1 ∧ 0 < g z.1} := by
    ext z
    simp [halfCap, f, g, mul_assoc]
  have hs := sgn_sq i
  have h2 : (1 : ℝ) < √2 * (4 / 5) := by
    rw [← div_lt_iff₀ (by norm_num), lt_sqrt (by norm_num)]
    norm_num
  rw [e]
  refine IsSimplyConnected.of_lt_linear f g zero_le_one le_rfl ⟨⟨!₂[0, 4 / 5 * sgn i, 0,
    3 / 5 * (δ * sgn i)], mem_sphere_four ?_⟩, ?_, ?_⟩
  · rw [mul_pow, mul_pow, mul_pow, hs, hδ]
    norm_num
  · have : f !₂[0, 4 / 5 * sgn i, 0, 3 / 5 * (δ * sgn i)] = √2 * (4 / 5) * sgn i ^ 2 := by
      simp [f]
      ring
    rw [this, hs, mul_one]
    exact h2
  · have : g !₂[0, 4 / 5 * sgn i, 0, 3 / 5 * (δ * sgn i)] = 3 / 5 * (δ ^ 2 * sgn i ^ 2) := by
      simp [g]
      ring
    rw [this, hs, hδ]
    norm_num

/-- The caps are simply connected. -/
theorem isSimplyConnected_cap (i : Fin 2) : IsSimplyConnected (cap i) := by
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
    (√2 * sgn i) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap
  have e : cap i = {z | 1 < f z.1 ∧ 1 < f z.1} := by
    ext z
    simp [cap, f, mul_assoc]
  obtain ⟨z, hz⟩ := (isSimplyConnected_halfCap (one_pow 2) i).nonempty
  have hz' : z ∈ cap i := hz.1
  rw [e] at hz' ⊢
  exact IsSimplyConnected.of_lt_linear f f zero_le_one zero_le_one ⟨z, hz'⟩

/-- The two caps are disjoint. -/
theorem disjoint_cap {i j : Fin 2} (h : i ≠ j) : Disjoint (cap i) (cap j) := by
  refine disjoint_left.2 fun z h1 h2 => ?_
  have h1' : 1 < √2 * (sgn i * z.1 1) := h1
  have h2' : 1 < √2 * (sgn j * z.1 1) := h2
  have : sgn j = -sgn i := by fin_cases i <;> fin_cases j <;> simp_all [sgn]
  rw [this] at h2'
  linarith

end Knot.PillowLink
