/-
The square solid torus with two tunnels and the solid torus with two arches.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.PlanarHoles
import Canon.Lemmas.HandleCalculus.DiagramModels.SquareMaps
import Canon.Lemmas.Manifold3.Handlebody

/-!
# The square solid torus with tunnels or arches

The square ring `1 ≤ max |re| |im| ≤ 3` times `[-1, 1]` is a solid torus.  Without two vertical
tunnels over trapezoids about `±2` it is the disc with three holes times an interval, and so is
the solid torus with two arches attached to the sides `re = ±3` of another ring.

## Main definitions and results

* `HandleCalculus.DiagramModels.ringBody`, `tunnelBody`, `archBody`.
* `exists_homeomorph_ringBody`, `exists_homeomorph_tunnelBody`, `exists_homeomorph_archBody`:
  they are handlebodies of genus one, three and three.
* `frontier_ringBody`, `frontier_tunnelBody`, `frontier_archBody`.
-/

open Set Metric Filter Topology Manifold3

noncomputable section

namespace HandleCalculus.DiagramModels

/-- The point of the cross-section of the square solid torus under a point. -/
def cross (y : ℂ × ℝ) : ℂ := ⟨squareNorm y.1 - 2, y.2⟩

/-- The square solid torus. -/
def ringBody : Set (ℂ × ℝ) := {y | squareNorm (cross y) ≤ 1}

/-- The two open trapezoids about `±2`. -/
def openHoles : Set ℂ := {q | |(|q.re| - 2)| < 1 / 2 ∧ |q.im| < |q.re| / 8}

/-- The two closed trapezoids about `±2`. -/
def closedHoles : Set ℂ := {q | |(|q.re| - 2)| ≤ 1 / 2 ∧ |q.im| ≤ |q.re| / 8}

/-- The square solid torus without the two vertical tunnels. -/
def tunnelBody : Set (ℂ × ℝ) := {y | y ∈ ringBody ∧ y.1 ∉ openHoles}

/-- The norm of the ring under the arches, flattened in the imaginary direction. -/
def rimNorm (q : ℂ) : ℝ := max |q.re| (8 / 5 * |q.im|)

/-- A hexagon without a rectangle and two triangles. -/
def archBase : Set ℂ :=
  {q | 1 ≤ rimNorm q ∧ |q.im| ≤ 15 / 8 ∧ |q.re| + |q.im| ≤ 39 / 8 ∧
    ¬ (3 < |q.re| ∧ |q.re| + |q.im| < 33 / 8)}

/-- The solid torus with two arches. -/
def archBody : Set (ℂ × ℝ) := archBase ×ˢ Icc (-1) 1

theorem mem_ringBody_iff {y : ℂ × ℝ} :
    y ∈ ringBody ↔ (1 ≤ squareNorm y.1 ∧ squareNorm y.1 ≤ 3) ∧ |y.2| ≤ 1 := by
  show squareNorm (cross y) ≤ 1 ↔ _
  rw [squareNorm_le_iff]
  show |squareNorm y.1 - 2| ≤ 1 ∧ |y.2| ≤ 1 ↔ _
  rw [abs_le]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

@[fun_prop]
theorem continuous_cross : Continuous cross := by
  have : cross = fun y => Complex.equivRealProdCLM.symm (squareNorm y.1 - 2, y.2) := rfl
  rw [this]
  fun_prop

theorem isClosed_ringBody : IsClosed ringBody :=
  isClosed_le (continuous_squareNorm.comp continuous_cross) continuous_const

theorem isCompact_ringBody : IsCompact ringBody :=
  ((isBounded_squareNorm_le 3).isCompact_closure.prod isCompact_Icc).of_isClosed_subset
    isClosed_ringBody fun y hy => by
      obtain ⟨⟨-, h1⟩, h2⟩ := mem_ringBody_iff.1 hy
      exact ⟨subset_closure h1, abs_le.1 h2⟩

theorem isClosed_closedHoles : IsClosed closedHoles :=
  (isClosed_le (g := fun _ => (1 / 2 : ℝ))
    ((Complex.continuous_re.abs.sub continuous_const).abs) continuous_const).inter
    (isClosed_le Complex.continuous_im.abs (Complex.continuous_re.abs.div_const 8))

theorem isOpen_openHoles : IsOpen openHoles :=
  (isOpen_lt ((Complex.continuous_re.abs.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs (Complex.continuous_re.abs.div_const 8))

theorem openHoles_subset_closedHoles : openHoles ⊆ closedHoles :=
  fun _ h => ⟨h.1.le, h.2.le⟩

theorem isClosed_tunnelBody : IsClosed tunnelBody :=
  isClosed_ringBody.inter (isOpen_openHoles.isClosed_compl.preimage continuous_fst)

theorem isCompact_tunnelBody : IsCompact tunnelBody :=
  isCompact_ringBody.of_isClosed_subset isClosed_tunnelBody fun _ h => h.1

@[fun_prop]
theorem continuous_rimNorm : Continuous rimNorm :=
  Complex.continuous_re.abs.max (continuous_const.mul Complex.continuous_im.abs)

theorem isClosed_archBase : IsClosed archBase := by
  refine (isClosed_le continuous_const continuous_rimNorm).inter
    ((isClosed_le Complex.continuous_im.abs continuous_const).inter
      ((isClosed_le (Complex.continuous_re.abs.add Complex.continuous_im.abs)
        continuous_const).inter ?_))
  exact ((isOpen_lt continuous_const Complex.continuous_re.abs).inter
    (isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs)
      continuous_const)).isClosed_compl

/-- The strict half-planes are convex. -/
theorem convex_halfPlane_lt (a b r : ℝ) : Convex ℝ {q : ℂ | a * q.re + b * q.im < r} :=
  convex_halfSpace_lt (a • Complex.reLm + b • Complex.imLm).isLinear r

/-- The closed half-planes are convex. -/
theorem convex_halfPlane_le (a b r : ℝ) : Convex ℝ {q : ℂ | a * q.re + b * q.im ≤ r} :=
  convex_halfSpace_le (a • Complex.reLm + b • Complex.imLm).isLinear r

/-- An interval is added to a homeomorphism of the plane. -/
theorem exists_homeomorph_prod_Icc {g : ℕ} {P : Set ℂ}
    (h : ∃ Φ : ℂ ≃ₜ ℂ, ∀ w, Φ w ∈ discWithHoles g ↔ w ∈ P) :
    ∃ K : ℂ × ℝ ≃ₜ ℂ × ℝ, ∀ y, K y ∈ handlebody g ↔ y ∈ P ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ.prodCongr ((Homeomorph.addRight 1).trans
    (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num))), fun y => and_congr (hΦ y.1) ?_⟩
  show (1 / 2 : ℝ) * (y.2 + 1) ∈ Icc (0 : ℝ) 1 ↔ _
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The square solid torus is a handlebody of genus one. -/
theorem exists_homeomorph_ringBody :
    ∃ K : ℂ × ℝ ≃ₜ ℂ × ℝ, ∀ y, K y ∈ handlebody 1 ↔ y ∈ ringBody := by
  have hball : closedBall (0 : ℂ) (1 / 4) ⊆ {q | squareNorm q < 3} := fun q hq => by
    have := Complex.abs_re_le_norm q
    have := Complex.abs_im_le_norm q
    rw [mem_closedBall_zero_iff] at hq
    exact squareNorm_lt_iff.2 ⟨by linarith, by linarith⟩
  have h0 : {q : ℂ | squareNorm q < 1} ∈ 𝓝 0 :=
    (isOpen_squareNorm_lt 1).mem_nhds (by simp [squareNorm])
  have hi : {q : ℂ | squareNorm q < 3} ⊆ interior {q : ℂ | squareNorm q ≤ 3} :=
    interior_maximal (fun q (h : squareNorm q < 3) => h.le) (isOpen_squareNorm_lt 3)
  have hsq : NestedConvex {q : ℂ | squareNorm q < 1} {q : ℂ | squareNorm q ≤ 3} :=
    { convex_inner := convex_squareNorm_lt 1
      nhds_inner := h0
      convex_outer := convex_squareNorm_le 3
      isBounded_outer := isBounded_squareNorm_le 3
      closure_subset := (closure_minimal (fun q (h : squareNorm q < 1) => h.le)
        (isClosed_squareNorm_le 1)).trans fun q (h : squareNorm q ≤ 1) =>
          hi (show squareNorm q < 3 by linarith) }
  have hrd : NestedConvex (ball (0 : ℂ) (1 / 4)) {q : ℂ | squareNorm q ≤ 3} :=
    { convex_inner := convex_ball _ _
      nhds_inner := ball_mem_nhds _ (by norm_num)
      convex_outer := convex_squareNorm_le 3
      isBounded_outer := isBounded_squareNorm_le 3
      closure_subset := closure_ball_subset_closedBall.trans (hball.trans hi) }
  have hrd' : NestedConvex (ball (0 : ℂ) (1 / 4)) (closedBall (0 : ℂ) 2) :=
    { convex_inner := convex_ball _ _
      nhds_inner := ball_mem_nhds _ (by norm_num)
      convex_outer := convex_closedBall _ _
      isBounded_outer := isBounded_closedBall
      closure_subset := closure_ball_subset_closedBall.trans (by
        rw [interior_closedBall _ (two_ne_zero' ℝ)]
        exact closedBall_subset_ball (by norm_num)) }
  obtain ⟨Φ, -, h1, -, h2⟩ := NestedConvex.exists_homeomorph_inner hsq hrd
  obtain ⟨Ω, hfix, h3, -, h4⟩ := NestedConvex.exists_homeomorph_outer hrd hrd'
  rw [(isClosed_squareNorm_le 3).closure_eq] at h2 h3
  rw [isClosed_closedBall.closure_eq] at h3
  rw [(isOpen_squareNorm_lt 1).interior_eq, isOpen_ball.interior_eq] at h1
  have hin : ∀ w, Ω w ∈ ball (0 : ℂ) (1 / 4) ↔ w ∈ ball (0 : ℂ) (1 / 4) := fun w => by
    by_cases hw : w ∈ closure (ball (0 : ℂ) (1 / 4))
    · rw [hfix w hw]
    · exact iff_of_false (fun h => hw ((h4 w).1 (subset_closure h))) fun h => hw (subset_closure h)
  obtain ⟨K, hK⟩ := exists_homeomorph_prod_Icc (g := 1)
    (P := {q | 1 ≤ squareNorm q ∧ squareNorm q ≤ 3}) ⟨Φ.trans Ω, fun w => by
      rw [discWithHoles_one, Homeomorph.trans_apply]
      show ‖Ω (Φ w)‖ ≤ 2 ∧ 1 / 4 ≤ ‖Ω (Φ w)‖ ↔ _
      rw [← mem_closedBall_zero_iff (r := (2 : ℝ)), h3, h2, ← not_lt, ← mem_ball_zero_iff, hin, h1]
      exact and_comm.trans (and_congr_left' (not_lt (a := squareNorm w)))⟩
  refine ⟨K, fun y => (hK y).trans ?_⟩
  rw [mem_ringBody_iff, abs_le]
  rfl

/-- A point on the boundary of the square solid torus can be left. -/
theorem exists_escape_ringBody {y : ℂ × ℝ} (hy : squareNorm (cross y) = 1) :
    ∃ γ : ℝ → ℂ × ℝ, ContinuousAt γ 0 ∧ γ 0 = y ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ ringBody := by
  have hne : ¬ (|squareNorm y.1 - 2| < 1 ∧ |y.2| < 1) := fun h => (squareNorm_lt_iff.2 h).ne hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_ringBody_iff.1 (show squareNorm (cross y) ≤ 1 from hy.le)
  by_cases hz : |y.2| = 1
  · refine ⟨fun t => (y.1, (1 + t) * y.2), by fun_prop, by simp, fun t ht h => ?_⟩
    have := (mem_ringBody_iff.1 h).2
    rw [abs_mul, hz, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)] at this
    linarith [ht.1]
  · have hN : squareNorm y.1 = 1 ∨ squareNorm y.1 = 3 := by
      by_contra h
      push Not at h
      exact hne ⟨abs_lt.2 ⟨by linarith [lt_of_le_of_ne h1 (Ne.symm h.1)],
        by linarith [lt_of_le_of_ne h2 h.2]⟩, lt_of_le_of_ne h3 hz⟩
    rcases hN with hN | hN
    · refine ⟨fun t => ((1 - t) • y.1, y.2), by fun_prop, by simp, fun t ht h => ?_⟩
      have := (mem_ringBody_iff.1 h).1.1
      rw [squareNorm_smul_of_nonneg (by linarith [ht.2]), hN] at this
      linarith [ht.1]
    · refine ⟨fun t => ((1 + t) • y.1, y.2), by fun_prop, by simp, fun t ht h => ?_⟩
      have := (mem_ringBody_iff.1 h).1.2
      rw [squareNorm_smul_of_nonneg (by linarith [ht.1]), hN] at this
      linarith [ht.1]

/-- The frontier of the square solid torus. -/
theorem frontier_ringBody : frontier ringBody = {y | squareNorm (cross y) = 1} := by
  rw [frontier_eq_of_escape isClosed_ringBody
    (isOpen_lt (continuous_squareNorm.comp continuous_cross) continuous_const)
    (fun y (h : squareNorm (cross y) < 1) => h.le)
    fun y hy => exists_escape_ringBody (le_antisymm hy.1 (not_lt.1 hy.2))]
  ext y
  exact ⟨fun h => le_antisymm h.1 (not_lt.1 h.2), fun h => ⟨h.le, fun h' => h'.ne h⟩⟩

/-- The frontier of the solid torus with tunnels: its points on the solid torus's boundary or on
the walls of the tunnels. -/
theorem frontier_tunnelBody : frontier tunnelBody =
    {y | y ∈ tunnelBody ∧ (squareNorm (cross y) = 1 ∨ y.1 ∈ closedHoles)} := by
  rw [frontier_eq_of_escape isClosed_tunnelBody
    ((isOpen_lt (continuous_squareNorm.comp continuous_cross) continuous_const).inter
      (isClosed_closedHoles.isOpen_compl.preimage continuous_fst))
    (fun y ⟨(h1 : squareNorm (cross y) < 1), h2⟩ =>
      ⟨h1.le, fun h => h2 (openHoles_subset_closedHoles h)⟩) fun y hy => ?_]
  · ext y
    refine and_congr_right fun h => ?_
    show ¬ (squareNorm (cross y) < 1 ∧ y.1 ∉ closedHoles) ↔ _
    rw [not_and_or, not_not, not_lt]
    exact or_congr_left ⟨fun h' => le_antisymm h.1 h', fun h' => h'.ge⟩
  obtain ⟨⟨hy, -⟩, hy'⟩ := hy
  by_cases he : squareNorm (cross y) = 1
  · obtain ⟨γ, hγ, h0, hout⟩ := exists_escape_ringBody he
    exact ⟨γ, hγ, h0, fun t ht h => hout t ht h.1⟩
  have hh : y.1 ∈ closedHoles := by
    by_contra h
    exact hy' ⟨lt_of_le_of_ne hy he, h⟩
  obtain ⟨hh1, hh2⟩ := hh
  obtain ⟨hlo, hhi⟩ := abs_le.1 hh1
  obtain ⟨σ, hσ, hre⟩ : ∃ σ : ℝ, |σ| = 1 ∧ y.1.re = σ * |y.1.re| := by
    rcases le_total 0 y.1.re with h | h
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  refine ⟨fun t => ((1 - t) • y.1 + (t * (2 * σ)) • (1 : ℂ), y.2), by fun_prop, by simp,
    fun t ⟨ht0, ht1⟩ h => h.2 ?_⟩
  have e1 : ((1 - t) • y.1 + (t * (2 * σ)) • (1 : ℂ)).re = σ * ((1 - t) * |y.1.re| + 2 * t) := by
    simp
    linear_combination (1 - t) * hre
  have e2 : ((1 - t) • y.1 + (t * (2 * σ)) • (1 : ℂ)).im = (1 - t) * y.1.im := by simp
  show |_ - 2| < 1 / 2 ∧ _ < _
  rw [e1, e2, abs_mul σ, hσ, one_mul,
    abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (1 - t) * |y.1.re| + 2 * t),
    abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
  exact ⟨abs_lt.2 ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- The open and the closed set cut out by three linear inequalities about a side `σ re > 0`. -/
theorem isOpen_convex_closure_side {σ a b m n : ℝ} :
    IsOpen {q : ℂ | a < σ * q.re ∧ σ * q.re < b ∧ |q.im| < m * (σ * q.re) + n} ∧
    Convex ℝ {q : ℂ | a < σ * q.re ∧ σ * q.re < b ∧ |q.im| < m * (σ * q.re) + n} ∧
    closure {q : ℂ | a < σ * q.re ∧ σ * q.re < b ∧ |q.im| < m * (σ * q.re) + n} ⊆
      {q : ℂ | a ≤ σ * q.re ∧ σ * q.re ≤ b ∧ |q.im| ≤ m * (σ * q.re) + n} := by
  have h : Continuous fun q : ℂ => σ * q.re := continuous_const.mul Complex.continuous_re
  have h' : Continuous fun q : ℂ => m * (σ * q.re) + n :=
    (continuous_const.mul h).add continuous_const
  refine ⟨(isOpen_lt continuous_const h).inter ((isOpen_lt h continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs h')), ?_, closure_minimal
    (fun q h => show _ ∧ _ ∧ _ from ⟨h.1.le, h.2.1.le, h.2.2.le⟩)
    ((isClosed_le continuous_const h).inter ((isClosed_le h continuous_const).inter
      (isClosed_le Complex.continuous_im.abs h')))⟩
  convert (convex_halfPlane_lt (-σ) 0 (-a)).inter ((convex_halfPlane_lt σ 0 b).inter
    ((convex_halfPlane_lt (-(m * σ)) 1 n).inter (convex_halfPlane_lt (-(m * σ)) (-1) n))) using 1
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The three signs of the holes. -/
theorem sign_cases (i : Fin 3) :
    i = 1 ∧ ((i : ℕ) : ℝ) - 1 = 0 ∨
      i ≠ 1 ∧ (((i : ℕ) : ℝ) - 1 = 1 ∨ ((i : ℕ) : ℝ) - 1 = -1) := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · exact Or.inr ⟨by decide, Or.inr (by norm_num)⟩
  · exact Or.inl ⟨rfl, by norm_num⟩
  · exact Or.inr ⟨by decide, Or.inl (by norm_num)⟩

/-- A property of all three holes, written out for the middle one and for the two sides. -/
theorem forall_holes_iff {P : Set ℂ} {S : ℝ → Set ℂ} {q : ℂ} :
    (∀ i : Fin 3, q ∉ if i = 1 then P else S ((i : ℕ) - 1)) ↔ q ∉ P ∧ q ∉ S 1 ∧ q ∉ S (-1) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num
  tauto

/-- Rooms given by the middle one and the two sides are disjoint, once the middle one lies in
`|re| < a` and the side `σ` in `a < σ re`. -/
theorem disjoint_holes {P : Set ℂ} {S : ℝ → Set ℂ} {a : ℝ} (ha : 0 < a)
    (hP : ∀ q ∈ P, |q.re| < a) (hS : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ q ∈ S σ, a < σ * q.re)
    (i j : Fin 3) (hij : i ≠ j) :
    Disjoint (if i = 1 then P else S ((i : ℕ) - 1)) (if j = 1 then P else S ((j : ℕ) - 1)) := by
  refine disjoint_left.2 fun q hi hj => ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals first
    | exact absurd rfl hij
    | (norm_num at hi hj
       first
        | linarith [hS 1 (.inl rfl) q hi, hS (-1) (.inr rfl) q hj]
        | linarith [hS 1 (.inl rfl) q hj, hS (-1) (.inr rfl) q hi]
        | linarith [hS 1 (.inl rfl) q hi, (abs_lt.1 (hP q hj)).2]
        | linarith [hS 1 (.inl rfl) q hj, (abs_lt.1 (hP q hi)).2]
        | linarith [hS (-1) (.inr rfl) q hi, (abs_lt.1 (hP q hj)).1]
        | linarith [hS (-1) (.inr rfl) q hj, (abs_lt.1 (hP q hi)).1])

/-- The solid torus with tunnels is a handlebody of genus three. -/
theorem exists_homeomorph_tunnelBody :
    ∃ K : ℂ × ℝ ≃ₜ ℂ × ℝ, ∀ y, K y ∈ handlebody 3 ↔ y ∈ tunnelBody := by
  let S : ℝ → Set ℂ := fun σ =>
    {q | 3 / 2 < σ * q.re ∧ σ * q.re < 5 / 2 ∧ |q.im| < 1 / 8 * (σ * q.re) + 0}
  let R : ℝ → Set ℂ := fun σ =>
    {q | 13 / 10 < σ * q.re ∧ σ * q.re < 27 / 10 ∧ |q.im| < 0 * (σ * q.re) + 7 / 10}
  let K : Fin 3 → Set ℂ := fun i => if i = 1 then {q | squareNorm q < 1} else S ((i : ℕ) - 1)
  let C : Fin 3 → Set ℂ := fun i => if i = 1 then {q | squareNorm q < 5 / 4} else R ((i : ℕ) - 1)
  have hK : ∀ i, IsOpen (K i) ∧ Convex ℝ (K i) ∧ holeCentre 2 i ∈ K i ∧ closure (K i) ⊆ C i :=
    fun i => by
    rcases sign_cases i with ⟨hi, hσ⟩ | ⟨hi, hσ⟩
    · simp only [K, C, if_pos hi, holeCentre, hσ]
      exact ⟨isOpen_squareNorm_lt 1, convex_squareNorm_lt 1, by simp [squareNorm],
        (closure_minimal (fun q (h : squareNorm q < 1) => h.le)
          (isClosed_squareNorm_le 1)).trans fun q (h : squareNorm q ≤ 1) =>
            show squareNorm q < 5 / 4 by linarith⟩
    · simp only [K, C, if_neg hi, holeCentre]
      refine ⟨isOpen_convex_closure_side.1, isOpen_convex_closure_side.2.1, ?_,
        isOpen_convex_closure_side.2.2.trans fun q ⟨h1, h2, h3⟩ => ?_⟩
      · rcases hσ with h | h <;> simp [S, h] <;> norm_num
      · exact ⟨by linarith, by linarith, by linarith⟩
  have hC : ∀ i, IsOpen (C i) ∧ Convex ℝ (C i) ∧ C i ⊆ {q : ℂ | squareNorm q ≤ 11 / 4} ∧
      closedBall (holeCentre 2 i) (2 / 4) ⊆ C i := fun i => by
    rcases sign_cases i with ⟨hi, hσ⟩ | ⟨hi, hσ⟩
    · simp only [C, if_pos hi, holeCentre, hσ]
      refine ⟨isOpen_squareNorm_lt _, convex_squareNorm_lt _,
        fun q (h : squareNorm q < 5 / 4) => show squareNorm q ≤ 11 / 4 by linarith, fun q hq => ?_⟩
      have h1 := Complex.abs_re_le_norm q
      have h2 := Complex.abs_im_le_norm q
      rw [mem_closedBall, dist_eq_norm] at hq
      norm_num at hq
      exact squareNorm_lt_iff.2 ⟨by linarith, by linarith⟩
    · simp only [C, if_neg hi, holeCentre]
      generalize ((i : ℕ) : ℝ) - 1 = σ at hσ ⊢
      refine ⟨isOpen_convex_closure_side.1, isOpen_convex_closure_side.2.1,
        fun q ⟨h1, h2, h3⟩ => ?_, fun q hq => ?_⟩
      · refine squareNorm_le_iff.2 ⟨abs_le.2 ?_, by linarith⟩
        rcases hσ with rfl | rfl <;> constructor <;> linarith
      · rw [mem_closedBall, dist_eq_norm] at hq
        have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hq)
        have h2 := (Complex.abs_im_le_norm _).trans hq
        simp at h1 h2
        rcases hσ with rfl | rfl <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hA : NestedConvex {q : ℂ | squareNorm q ≤ 11 / 4} {q : ℂ | squareNorm q ≤ 3} :=
    { convex_inner := convex_squareNorm_le _
      nhds_inner := mem_of_superset ((isOpen_squareNorm_lt (11 / 4)).mem_nhds
        (by simp [squareNorm])) fun q (h : squareNorm q < 11 / 4) => h.le
      convex_outer := convex_squareNorm_le 3
      isBounded_outer := isBounded_squareNorm_le 3
      closure_subset := by
        rw [(isClosed_squareNorm_le _).closure_eq]
        exact fun q (h : squareNorm q ≤ 11 / 4) => interior_maximal
          (fun q (h : squareNorm q < 3) => h.le) (isOpen_squareNorm_lt 3)
          (show squareNorm q < 3 by linarith) }
  obtain ⟨L, hL⟩ := exists_homeomorph_prod_Icc (g := 3)
    (exists_homeomorph_threeHoles (c := 2) two_pos (isClosed_squareNorm_le 3) hA
      (isClosed_squareNorm_le _) (fun q (hq : squareNorm q ≤ 11 / 4) => by
        have := norm_le_two_mul_squareNorm q
        rw [mem_ball, dist_eq_norm]
        calc ‖q - -((2 : ℝ) : ℂ)‖ ≤ ‖q‖ + ‖-((2 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ < 4 * 2 := by rw [norm_neg, Complex.norm_real, Real.norm_two]; linarith)
      hK hC (disjoint_holes (a := 13 / 10) (by norm_num)
        (fun q (hq : squareNorm q < 5 / 4) => by linarith [(squareNorm_lt_iff.1 hq).1])
        fun σ _ q hq => hq.1))
  refine ⟨L, fun y => (hL y).trans ?_⟩
  show (squareNorm y.1 ≤ 3 ∧ ∀ i, y.1 ∉ K i) ∧ y.2 ∈ Icc (-1 : ℝ) 1 ↔ y ∈ ringBody ∧ _
  rw [mem_ringBody_iff, forall_holes_iff]
  simp only [S, openHoles, mem_ofPred_eq, not_lt, mem_Icc, abs_le (a := y.2)]
  constructor
  · rintro ⟨⟨h3, h1, hr, hl⟩, hz⟩
    refine ⟨⟨⟨h1, h3⟩, hz⟩, fun ⟨ha, hc⟩ => ?_⟩
    obtain ⟨ha, hb⟩ := abs_lt.1 ha
    rcases abs_choice y.1.re with e | e <;> rw [e] at ha hb hc
    · exact hr ⟨by linarith, by linarith, by linarith⟩
    · exact hl ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨⟨h1, h3⟩, hz⟩, hh⟩
    refine ⟨⟨h3, h1, fun ⟨ha, hb, hc⟩ => hh ?_, fun ⟨ha, hb, hc⟩ => hh ?_⟩, hz⟩
    · rw [abs_of_pos (by linarith : 0 < y.1.re)]
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
    · rw [abs_of_neg (by linarith : y.1.re < 0)]
      exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩

theorem rimNorm_le_iff {q : ℂ} {r : ℝ} : rimNorm q ≤ r ↔ |q.re| ≤ r ∧ 8 / 5 * |q.im| ≤ r :=
  max_le_iff

theorem rimNorm_lt_iff {q : ℂ} {r : ℝ} : rimNorm q < r ↔ |q.re| < r ∧ 8 / 5 * |q.im| < r :=
  max_lt_iff

theorem rimNorm_smul {r : ℝ} (hr : 0 ≤ r) (q : ℂ) : rimNorm (r • q) = r * rimNorm q := by
  simp [rimNorm, abs_mul, abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]
  ring_nf

/-- The sums of the absolute coordinates are bounded on a convex set. -/
theorem convex_abs_im_le_and_sum_le (a b : ℝ) :
    Convex ℝ {q : ℂ | |q.im| ≤ a ∧ |q.re| + |q.im| ≤ b} := by
  convert (convex_halfPlane_le 0 1 a).inter ((convex_halfPlane_le 0 (-1) a).inter
    ((convex_halfPlane_le 1 1 b).inter ((convex_halfPlane_le 1 (-1) b).inter
      ((convex_halfPlane_le (-1) 1 b).inter (convex_halfPlane_le (-1) (-1) b))))) using 1
  ext q
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := abs_le.1 h1
    have := le_abs_self q.re
    have := neg_abs_le q.re
    have := le_abs_self q.im
    have := neg_abs_le q.im
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rcases abs_choice q.re with e | e <;> rcases abs_choice q.im with e' | e' <;>
      rw [e, e'] <;> linarith

/-- The solid torus with arches is a handlebody of genus three. -/
theorem exists_homeomorph_archBody :
    ∃ K : ℂ × ℝ ≃ₜ ℂ × ℝ, ∀ y, K y ∈ handlebody 3 ↔ y ∈ archBody := by
  let S : ℝ → Set ℂ := fun σ =>
    {q | 3 < σ * q.re ∧ σ * q.re < 33 / 8 ∧ |q.im| < -1 * (σ * q.re) + 33 / 8}
  let R : ℝ → Set ℂ := fun σ =>
    {q | 9 / 4 < σ * q.re ∧ σ * q.re < 19 / 4 ∧ |q.im| < -1 * (σ * q.re) + 19 / 4} ∩
      {q | |q.im| < 3 / 2}
  let K : Fin 3 → Set ℂ := fun i => if i = 1 then {q | rimNorm q < 1} else S ((i : ℕ) - 1)
  let C : Fin 3 → Set ℂ := fun i =>
    if i = 1 then {q | |q.re - 0| < 2 ∧ |q.im| < 3 / 2} else R ((i : ℕ) - 1)
  have hK : ∀ i, IsOpen (K i) ∧ Convex ℝ (K i) ∧ holeCentre (7 / 2) i ∈ K i ∧
      closure (K i) ⊆ C i := fun i => by
    rcases sign_cases i with ⟨hi, hσ⟩ | ⟨hi, hσ⟩
    · simp only [K, C, if_pos hi, holeCentre, hσ]
      refine ⟨isOpen_lt continuous_rimNorm continuous_const, ?_, by simp [rimNorm],
        (closure_minimal (fun q (h : rimNorm q < 1) => h.le)
          (isClosed_le continuous_rimNorm continuous_const)).trans
          fun q (h : rimNorm q ≤ 1) => ?_⟩
      · convert (convex_halfPlane_lt 1 0 1).inter ((convex_halfPlane_lt (-1) 0 1).inter
          ((convex_halfPlane_lt 0 (8 / 5) 1).inter (convex_halfPlane_lt 0 (-(8 / 5)) 1))) using 1
        ext q
        simp only [mem_inter_iff, mem_ofPred_eq, rimNorm_lt_iff, abs_lt]
        rw [← lt_div_iff₀' (by norm_num : (0 : ℝ) < 8 / 5), abs_lt]
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · rintro ⟨a, b, c, d⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · obtain ⟨h1, h2⟩ := rimNorm_le_iff.1 h
        exact ⟨by rw [sub_zero]; linarith, by linarith⟩
    · simp only [K, C, if_neg hi, holeCentre]
      refine ⟨isOpen_convex_closure_side.1, isOpen_convex_closure_side.2.1, ?_,
        isOpen_convex_closure_side.2.2.trans fun q ⟨h1, h2, h3⟩ => ?_⟩
      · rcases hσ with h | h <;> simp [S, h] <;> norm_num
      · exact ⟨⟨by linarith, by linarith, by linarith⟩, show |q.im| < 3 / 2 by linarith⟩
  have hC : ∀ i, IsOpen (C i) ∧ Convex ℝ (C i) ∧
      C i ⊆ {q : ℂ | |q.im| ≤ 3 / 2 ∧ |q.re| + |q.im| ≤ 19 / 4} ∧
      closedBall (holeCentre (7 / 2) i) (7 / 2 / 4) ⊆ C i := fun i => by
    rcases sign_cases i with ⟨hi, hσ⟩ | ⟨hi, hσ⟩
    · simp only [C, if_pos hi, holeCentre, hσ, sub_zero]
      refine ⟨(isOpen_lt Complex.continuous_re.abs continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const), ?_,
        fun q ⟨h1, h2⟩ => ⟨h2.le, by linarith⟩, fun q hq => ?_⟩
      · convert (convex_halfPlane_lt 1 0 2).inter ((convex_halfPlane_lt (-1) 0 2).inter
          ((convex_halfPlane_lt 0 1 (3 / 2)).inter (convex_halfPlane_lt 0 (-1) (3 / 2)))) using 1
        ext q
        simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
        constructor
        · rintro ⟨⟨a, b⟩, c, d⟩
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · rintro ⟨a, b, c, d⟩
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · have h1 := Complex.abs_re_le_norm q
        have h2 := Complex.abs_im_le_norm q
        rw [mem_closedBall, dist_eq_norm] at hq
        norm_num at hq
        exact ⟨by linarith, by linarith⟩
    · simp only [C, if_neg hi, holeCentre]
      generalize ((i : ℕ) : ℝ) - 1 = σ at hσ ⊢
      have hband : Convex ℝ {q : ℂ | |q.im| < 3 / 2} := by
        convert (convex_halfPlane_lt 0 1 (3 / 2)).inter (convex_halfPlane_lt 0 (-1) (3 / 2))
          using 1
        ext q
        simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
        constructor
        · rintro ⟨a, b⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨a, b⟩
          exact ⟨by linarith, by linarith⟩
      refine ⟨isOpen_convex_closure_side.1.inter (isOpen_lt Complex.continuous_im.abs
          continuous_const), isOpen_convex_closure_side.2.1.inter hband,
        fun q ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨le_of_lt h4, ?_⟩, fun q hq => ?_⟩
      · rcases abs_choice q.re with e | e <;> rcases hσ with rfl | rfl <;> rw [e] <;> linarith
      · rw [mem_closedBall, dist_eq_norm] at hq
        have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hq)
        have h2 := (Complex.abs_im_le_norm _).trans hq
        have hsq : ‖q - ((7 / 2 * σ : ℝ) : ℂ)‖ ^ 2 = (q.re - 7 / 2 * σ) ^ 2 + q.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp
          ring
        have hsq' : (q.re - 7 / 2 * σ) ^ 2 + q.im ^ 2 ≤ (7 / 8) ^ 2 :=
          hsq ▸ pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        simp at h1 h2
        refine ⟨⟨?_, ?_, ?_⟩, show |q.im| < 3 / 2 by linarith⟩
        · rcases hσ with rfl | rfl <;> linarith
        · rcases hσ with rfl | rfl <;> linarith
        · rcases hσ with rfl | rfl <;>
            nlinarith [sq_nonneg (q.re - 7 / 2 - |q.im|), sq_nonneg (q.re + 7 / 2 + |q.im|),
              sq_abs q.im, abs_nonneg q.im]
  have hO : IsClosed {q : ℂ | |q.im| ≤ 15 / 8 ∧ |q.re| + |q.im| ≤ 39 / 8} :=
    (isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const)
  have hA' : IsClosed {q : ℂ | |q.im| ≤ 3 / 2 ∧ |q.re| + |q.im| ≤ 19 / 4} :=
    (isClosed_le Complex.continuous_im.abs continuous_const).inter
      (isClosed_le (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const)
  have hA : NestedConvex {q : ℂ | |q.im| ≤ 3 / 2 ∧ |q.re| + |q.im| ≤ 19 / 4}
      {q : ℂ | |q.im| ≤ 15 / 8 ∧ |q.re| + |q.im| ≤ 39 / 8} :=
    { convex_inner := convex_abs_im_le_and_sum_le _ _
      nhds_inner := mem_of_superset ((isOpen_squareNorm_lt 1).mem_nhds (by simp [squareNorm]))
        fun q (h : squareNorm q < 1) => by
          obtain ⟨h1, h2⟩ := squareNorm_lt_iff.1 h
          exact ⟨by linarith, by linarith⟩
      convex_outer := convex_abs_im_le_and_sum_le _ _
      isBounded_outer := (isBounded_squareNorm_le 5).subset fun q ⟨h1, h2⟩ => by
        exact squareNorm_le_iff.2 ⟨by linarith [abs_nonneg q.im], by linarith⟩
      closure_subset := by
        rw [hA'.closure_eq]
        exact fun q ⟨h1, h2⟩ => interior_maximal (fun q h => show _ ∧ _ from ⟨h.1.le, h.2.le⟩)
          ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
            (isOpen_lt (Complex.continuous_re.abs.add Complex.continuous_im.abs) continuous_const))
          ⟨show |q.im| < 15 / 8 by linarith, show |q.re| + |q.im| < 39 / 8 by linarith⟩ }
  obtain ⟨L, hL⟩ := exists_homeomorph_prod_Icc (g := 3)
    (exists_homeomorph_threeHoles (c := 7 / 2) (by norm_num) hO hA hA'
      (fun q ⟨h1, h2⟩ => by
        have := Complex.norm_le_abs_re_add_abs_im q
        rw [mem_ball, dist_eq_norm]
        calc ‖q - -((7 / 2 : ℝ) : ℂ)‖ ≤ ‖q‖ + ‖-((7 / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ < 4 * (7 / 2) := by
            rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
            linarith)
      hK hC (disjoint_holes (a := 9 / 4) (by norm_num)
        (fun q hq => by
          have : |q.re - 0| < 2 := hq.1
          rw [sub_zero] at this
          linarith)
        fun σ _ q hq => hq.1.1))
  refine ⟨L, fun y => (hL y).trans (and_congr_left' ?_)⟩
  show (_ ∧ ∀ i, y.1 ∉ K i) ↔ _
  rw [forall_holes_iff]
  simp only [S, archBase, mem_ofPred_eq, not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, hr, hl⟩
    refine ⟨h3, h1, h2, fun ⟨ha, hb⟩ => ?_⟩
    rcases abs_choice y.1.re with e | e <;> rw [e] at ha hb
    · exact hr ⟨by linarith, by linarith [abs_nonneg y.1.im], by linarith⟩
    · exact hl ⟨by linarith, by linarith [abs_nonneg y.1.im], by linarith⟩
  · rintro ⟨h3, h1, h2, hh⟩
    refine ⟨⟨h1, h2⟩, h3, fun ⟨ha, hb, hc⟩ => hh ?_, fun ⟨ha, hb, hc⟩ => hh ?_⟩
    · rw [abs_of_pos (by linarith : 0 < y.1.re)]
      exact ⟨by linarith, by linarith⟩
    · rw [abs_of_neg (by linarith : y.1.re < 0)]
      exact ⟨by linarith, by linarith⟩

/-- The frontier of the solid torus with arches: its points on one of the defining lines or
planes. -/
theorem frontier_archBody : frontier archBody = archBody \
    ({q | 1 < rimNorm q ∧ |q.im| < 15 / 8 ∧ |q.re| + |q.im| < 39 / 8 ∧
      ¬ (3 ≤ |q.re| ∧ |q.re| + |q.im| ≤ 33 / 8)} ×ˢ Ioo (-1) 1) := by
  have habs : Continuous fun q : ℂ => |q.re| + |q.im| :=
    Complex.continuous_re.abs.add Complex.continuous_im.abs
  refine frontier_eq_of_escape (isClosed_archBase.prod isClosed_Icc)
    (((isOpen_lt continuous_const continuous_rimNorm).inter
      ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
        ((isOpen_lt habs continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_re.abs).inter
            (isClosed_le habs continuous_const)).isOpen_compl))).prod isOpen_Ioo)
    (fun y ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨⟨h1.le, h2.le, h3.le, fun h => h4 ⟨h.1.le, h.2.le⟩⟩,
      Ioo_subset_Icc_self h5⟩) fun y ⟨⟨⟨hM, hi, hs, _⟩, hz1, hz2⟩, hy⟩ => ?_
  by_cases hz : |y.2| = 1
  · refine ⟨fun t => (y.1, (1 + t) * y.2), by fun_prop, by simp, fun t ht h => ?_⟩
    have : |(1 + t) * y.2| ≤ 1 := abs_le.2 h.2
    rw [abs_mul, hz, abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)] at this
    linarith [ht.1]
  have hz' : y.2 ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.1 (lt_of_le_of_ne (abs_le.2 ⟨hz1, hz2⟩) hz)
  by_cases hM' : rimNorm y.1 = 1
  · refine ⟨fun t => ((1 - t) • y.1, y.2), by fun_prop, by simp, fun t ht h => ?_⟩
    have : 1 ≤ rimNorm ((1 - t) • y.1) := h.1.1
    rw [rimNorm_smul (by linarith [ht.2]), hM'] at this
    linarith [ht.1]
  by_cases hi' : |y.1.im| = 15 / 8
  · refine ⟨fun t => ((1 + t) • y.1, y.2), by fun_prop, by simp, fun t ht h => ?_⟩
    have : |((1 + t) • y.1).im| ≤ 15 / 8 := h.1.2.1
    rw [Complex.smul_im, smul_eq_mul, abs_mul, hi',
      abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)] at this
    linarith [ht.1]
  by_cases hs' : |y.1.re| + |y.1.im| = 39 / 8
  · refine ⟨fun t => ((1 + t) • y.1, y.2), by fun_prop, by simp, fun t ht h => ?_⟩
    have : |((1 + t) • y.1).re| + |((1 + t) • y.1).im| ≤ 39 / 8 := h.1.2.2.1
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, ← mul_add,
      hs', abs_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)] at this
    linarith [ht.1]
  have hh : 3 ≤ |y.1.re| ∧ |y.1.re| + |y.1.im| ≤ 33 / 8 := by
    by_contra h
    exact hy ⟨⟨lt_of_le_of_ne hM (Ne.symm hM'), lt_of_le_of_ne hi hi', lt_of_le_of_ne hs hs', h⟩,
      hz'⟩
  obtain ⟨σ, hσ, hre⟩ : ∃ σ : ℝ, |σ| = 1 ∧ y.1.re = σ * |y.1.re| := by
    rcases le_total 0 y.1.re with h | h
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  refine ⟨fun t => ((1 - t) • y.1 + (t * (7 / 2 * σ)) • (1 : ℂ), y.2), by fun_prop, by simp,
    fun t ⟨ht0, ht1⟩ h => h.1.2.2.2 ?_⟩
  have e1 : ((1 - t) • y.1 + (t * (7 / 2 * σ)) • (1 : ℂ)).re =
      σ * ((1 - t) * |y.1.re| + 7 / 2 * t) := by
    simp
    linear_combination (1 - t) * hre
  have e2 : ((1 - t) • y.1 + (t * (7 / 2 * σ)) • (1 : ℂ)).im = (1 - t) * y.1.im := by simp
  show _ < _ ∧ _ < _
  rw [e1, e2, abs_mul σ, hσ, one_mul,
    abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ (1 - t) * |y.1.re| + 7 / 2 * t),
    abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
  exact ⟨by nlinarith, by nlinarith⟩

end HandleCalculus.DiagramModels

end
