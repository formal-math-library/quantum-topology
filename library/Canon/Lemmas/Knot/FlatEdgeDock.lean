/-
Docking: the last move of a flat edge, to face another flat edge.
-/
import Canon.Lemmas.Knot.TranslationFamily

/-!
# Docking

A surface `F` in space has two flat edges which face each other across a segment of the second
coordinate axis which does not meet `F`: one edge along the first coordinate axis, the other one
parallel to it at the distance `y₀`.  A translation move pushes the second edge along the
segment towards the first one, up to the distance `2 s`; afterwards the surface and the link are
given, in a cube around the origin, by the two half-planes `x 1 ≥ 0` and `x 1 ≤ -2 s` of the
plane `x 2 = 0` and by their edges (`Knot.exists_dock`).
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-! ### Coordinates -/

namespace Dock

/-- The square of the norm of a vector of space in coordinates. -/
theorem norm_sq (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- A point lies in a ball if the squares of its coordinates relative to the centre add up to
less than the square of the radius. -/
theorem mem_ball_of_sq_lt {x c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (h : (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 + (x 2 - c 2) ^ 2 < r ^ 2) : x ∈ ball c r := by
  rw [mem_ball_iff_norm]
  have h1 := norm_sq (x - c)
  simp only [PiLp.sub_apply] at h1
  rw [← h1] at h
  exact lt_of_pow_lt_pow_left₀ 2 hr.le h

/-- The half-plane through the origin along the first axis and towards the second axis is given
by `x 2 = 0`, `0 ≤ x 1`. -/
theorem mem_halfPlane_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ halfPlane (0 : EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ↔ x 2 = 0 ∧ 0 ≤ x 1 := by
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    simp [ha]
  · rintro ⟨h2, h1⟩
    refine ⟨x 1, x 0, h1, ?_⟩
    ext k
    fin_cases k <;> simp [h2]

/-- The half-plane through the point `(0, -y₀, 0)` along the first axis and away from the second
axis is given by `x 2 = 0`, `x 1 ≤ -y₀`. -/
theorem mem_halfPlane_neg_iff (x : EuclideanSpace ℝ (Fin 3)) (y₀ : ℝ) :
    x ∈ halfPlane (-y₀ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ↔ x 2 = 0 ∧ x 1 ≤ -y₀ := by
  constructor
  · rintro ⟨a, b, ha, rfl⟩
    simp [ha]
  · rintro ⟨h2, h1⟩
    refine ⟨-y₀ - x 1, x 0, by linarith, ?_⟩
    ext k
    fin_cases k <;> simp [h2]

/-- The first coordinate axis is given by `x 1 = 0`, `x 2 = 0`. -/
theorem mem_line_zero_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ {x : EuclideanSpace ℝ (Fin 3) | ∃ b : ℝ, x = 0 + b • EuclideanSpace.single (0 : Fin 3)
        (1 : ℝ)} ↔
      x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨x 0, ?_⟩
    ext k
    fin_cases k <;> simp [h1, h2]

/-- The parallel to the first coordinate axis through the point `(0, -y₀, 0)` is given by
`x 1 = -y₀`, `x 2 = 0`. -/
theorem mem_line_neg_iff (x : EuclideanSpace ℝ (Fin 3)) (y₀ : ℝ) :
    x ∈ {x : EuclideanSpace ℝ (Fin 3) | ∃ b : ℝ, x = -y₀ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
        +
      b • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} ↔ x 1 = -y₀ ∧ x 2 = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨x 0, ?_⟩
    ext k
    fin_cases k <;> simp [h1, h2]

/-- The coordinates of a point moved along the second axis. -/
theorem add_smul_apply (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    (x + a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 ∧
      (x + a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + a ∧
      (x + a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by
  simp

/-- The coordinates of a point moved along the second axis by a part of a vector. -/
theorem add_smul_smul_apply (x : EuclideanSpace ℝ (Fin 3)) (τ a : ℝ) :
    (x + τ • a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 ∧
      (x + τ • a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + τ * a ∧
      (x + τ • a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by
  simp

/-- The coordinates of a point moved back along the second axis. -/
theorem sub_smul_apply (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    (x - a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 ∧
      (x - a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 - a ∧
      (x - a • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by
  simp

/-- In the ball of a flat edge at the origin along the first axis, the surface is the half-plane
`x 2 = 0`, `0 ≤ x 1` and the link is the first axis. -/
theorem mem_iff_of_isFlatEdge_zero {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i : Fin n} {lam : ℝ}
    (h1 : IsFlatEdge L F i 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) lam) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < lam ^ 2) :
    (x ∈ F ↔ x 2 = 0 ∧ 0 ≤ x 1) ∧ (x ∈ L.carrier ↔ x 1 = 0 ∧ x 2 = 0) := by
  have hb : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) lam := mem_ball_of_sq_lt h1.pos
      (by simpa using hx)
  constructor
  · have h := Set.ext_iff.1 h1.surface x
    simp only [mem_inter_iff, hb, and_true] at h
    rw [h, mem_halfPlane_zero_iff]
  · have h := Set.ext_iff.1 h1.carrier x
    simp only [mem_inter_iff, hb, and_true] at h
    rw [h, mem_line_zero_iff]

/-- In the ball of a flat edge at the point `(0, -y₀, 0)` along the first axis and away from the
second axis, the surface is the half-plane `x 2 = 0`, `x 1 ≤ -y₀` and the link is its edge. -/
theorem mem_iff_of_isFlatEdge_neg {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n} {ρ' y₀ : ℝ}
    (h2 : IsFlatEdge L F j (-y₀ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ρ') {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 0 ^ 2 + (x 1 + y₀) ^ 2 + x 2 ^ 2 < ρ' ^ 2) :
    (x ∈ F ↔ x 2 = 0 ∧ x 1 ≤ -y₀) ∧ (x ∈ L.carrier ↔ x 1 = -y₀ ∧ x 2 = 0) := by
  have hb : x ∈ ball (-y₀ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ρ'
      :=
    mem_ball_of_sq_lt h2.pos (by simpa using hx)
  constructor
  · have h := Set.ext_iff.1 h2.surface x
    simp only [mem_inter_iff, hb, and_true] at h
    rw [h, mem_halfPlane_neg_iff]
  · have h := Set.ext_iff.1 h2.carrier x
    simp only [mem_inter_iff, hb, and_true] at h
    rw [h, mem_line_neg_iff]

/-- A closed set which misses a segment of the second coordinate axis misses all the points
whose distance to the segment, measured across the axis, is small. -/
theorem exists_forall_notMem {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsClosed F) {a b : ℝ}
    (h : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → x 2 = 0 → a ≤ x 1 → x 1 ≤ b → x ∉ F) :
    ∃ μ > 0, ∀ x : EuclideanSpace ℝ (Fin 3), a ≤ x 1 → x 1 ≤ b → x 0 ^ 2 + x 2 ^ 2 < μ ^ 2 → x ∉ F
        := by
  have hG : IsCompact ((fun y : ℝ =>
      (y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) ''
      Icc a b) :=
    isCompact_Icc.image (by fun_prop)
  have hGF : (fun y : ℝ =>
      (y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) '' Icc a b ⊆
      Fᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact h _ (by simp) (by simp) (by simpa using hy.1) (by simpa using hy.2)
  obtain ⟨μ, hμ, hμF⟩ := hG.exists_cthickening_subset_open hF.isOpen_compl hGF
  refine ⟨μ, hμ, fun x hx1 hx2 hx3 hxF => ?_⟩
  have hmem : x ∈ thickening μ
      ((fun y : ℝ => (y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) ''
          Icc a b) := by
    rw [mem_thickening_iff]
    refine ⟨_, ⟨x 1, ⟨hx1, hx2⟩, rfl⟩, ?_⟩
    rw [← mem_ball]
    exact mem_ball_of_sq_lt hμ (by simpa using hx3)
  exact hμF (thickening_subset_cthickening _ _ hmem) hxF

/-- The compact box around the second edge which is translated as a whole. -/
def box (s y₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0| ≤ 10 * s ∧ |x 2| ≤ 10 * s ∧ -y₀ - 10 * s ≤ x 1 ∧ x 1 ≤ -y₀ + s}

/-- The open box outside of which nothing is moved. -/
def channel (s y₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | |x 0| < 11 * s ∧ |x 2| < 11 * s ∧ -y₀ - 11 * s < x 1 ∧ x 1 < -s / 2}

/-- The box is compact. -/
theorem isCompact_box (s y₀ : ℝ) : IsCompact (box s y₀) := by
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le (by fun_prop) continuous_const).and
      ((isClosed_le (by fun_prop) continuous_const).and
        ((isClosed_le continuous_const (by fun_prop)).and
          (isClosed_le (by fun_prop) continuous_const)))
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨10 * s + (|y₀| + 10 * s) + 10 * s, ?_⟩
    rintro x ⟨h0, h2, h1a, h1b⟩
    have hs : 0 ≤ s := by linarith [abs_nonneg (x 0)]
    have h1 : |x 1| ≤ |y₀| + 10 * s := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le y₀, le_abs_self y₀]
    have hC : 0 ≤ 10 * s + (|y₀| + 10 * s) + 10 * s := by positivity
    refine (sq_le_sq₀ (norm_nonneg x) hC).1 ?_
    rw [norm_sq]
    nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2), abs_nonneg (x 0), abs_nonneg (x 1),
      abs_nonneg (x 2), abs_nonneg y₀,
      mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
      mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)),
      mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2)),
      pow_le_pow_left₀ (add_nonneg (add_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)))
        (abs_nonneg (x 2))) (add_le_add (add_le_add h0 h1) h2) 2]

/-- The channel is open. -/
theorem isOpen_channel (s y₀ : ℝ) : IsOpen (channel s y₀) :=
  (isOpen_lt (by fun_prop) continuous_const).and
    ((isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt continuous_const (by fun_prop)).and
        (isOpen_lt (by fun_prop) continuous_const)))

end Dock

/-! ### Docking -/

/-- **Docking.**  Two flat edges of a surface which face each other across a free segment are
brought to the distance `2 s` by a translation move: afterwards the surface is, in the cube of
half side `9 s` around the origin, the union of the two half-planes `0 ≤ x 1` and `x 1 ≤ -2 s`
of the plane `x 2 = 0`, and the link is the union of their edges. -/
theorem exists_dock {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin n} {lam ρ' y₀ y₁ : ℝ}
    (hF : IsClosed F) (hLF : L.carrier ⊆ F)
    (h1 : IsFlatEdge L F i 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) lam)
    (h2 : IsFlatEdge L F j (-y₀ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ρ')
    (hy₁ : 0 < y₁) (hy₁lam : y₁ < lam) (hy : y₁ < y₀)
    (hfree : ∀ y ∈ Ico y₁ y₀, -y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∉ F) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (s : ℝ),
        IsDiffeoFamily ψ ∧ 0 < s ∧
      ψ 1 '' F ∩ {x | ∀ k, |x k| ≤ 9 * s} =
        {x | x 2 = 0 ∧ (0 ≤ x 1 ∨ x 1 ≤ -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s} ∧
      (L.mapDiffeo (ψ 1)).carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} =
        {x | x 2 = 0 ∧ (x 1 = 0 ∨ x 1 = -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s} ∧
      (∃ t₁ κ₁ : ℝ, 0 < κ₁ ∧ L.mapDiffeo (ψ 1) i t₁ = 0 ∧
        deriv (L.mapDiffeo (ψ 1) i) t₁ = κ₁ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      ∃ t₂ κ₂ : ℝ, 0 < κ₂ ∧
        L.mapDiffeo (ψ 1) j t₂ = -(2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∧
        deriv (L.mapDiffeo (ψ 1) j) t₂ = κ₂ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hlam := h1.pos
  have hρ := h2.pos
  have hy₀ : 0 < y₀ := hy₁.trans hy
  have hE1 : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < lam ^ 2 →
      (x ∈ F ↔ x 2 = 0 ∧ 0 ≤ x 1) ∧ (x ∈ L.carrier ↔ x 1 = 0 ∧ x 2 = 0) :=
    fun x hx => Dock.mem_iff_of_isFlatEdge_zero h1 hx
  have hE2 : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ^ 2 + (x 1 + y₀) ^ 2 + x 2 ^ 2 < ρ' ^ 2 →
      (x ∈ F ↔ x 2 = 0 ∧ x 1 ≤ -y₀) ∧ (x ∈ L.carrier ↔ x 1 = -y₀ ∧ x 2 = 0) :=
    fun x hx => Dock.mem_iff_of_isFlatEdge_neg h2 hx
  -- the open segment between the two edges misses the surface
  have hoffF : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 → x 2 = 0 → x 1 < 0 → -y₀ < x 1 → x ∉ F := by
    intro x h0 h2' h1neg h1gt
    by_cases hyy₁ : y₁ ≤ -x 1
    · have hx : x = -(-x 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        ext k
        fin_cases k <;> simp [h0, h2']
      rw [hx]
      exact hfree (-x 1) ⟨hyy₁, by linarith⟩
    · rw [not_le] at hyy₁
      intro hmem
      have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < lam ^ 2 := by
        have a1 : x 1 ^ 2 < lam ^ 2 := sq_lt_sq' (by linarith) (by linarith)
        rw [h0, h2']
        linarith
      linarith [((hE1 x hx).1.1 hmem).2]
  -- a neighbourhood of uniform width of the middle part of the segment misses the surface
  obtain ⟨μ, hμ, hμF⟩ : ∃ μ > 0, ∀ x : EuclideanSpace ℝ (Fin 3), -(y₀ - ρ' / 2) ≤ x 1 → x 1 ≤
      -(lam / 2) →
      x 0 ^ 2 + x 2 ^ 2 < μ ^ 2 → x ∉ F :=
    Dock.exists_forall_notMem hF fun x h0 h2' ha hb =>
      hoffF x h0 h2' (by linarith) (by linarith)
  -- the scale
  obtain ⟨s, hs, hs1, hs2, hs3, hs4⟩ :
      ∃ s > 0, 40 * s < lam ∧ 40 * s < ρ' ∧ 40 * s < μ ∧ 40 * s < y₀ := by
    have hM : 0 < min (min lam ρ') (min μ y₀) := lt_min (lt_min hlam hρ) (lt_min hμ hy₀)
    have h1' : min (min lam ρ') (min μ y₀) ≤ lam := (min_le_left _ _).trans (min_le_left _ _)
    have h2' : min (min lam ρ') (min μ y₀) ≤ ρ' := (min_le_left _ _).trans (min_le_right _ _)
    have h3' : min (min lam ρ') (min μ y₀) ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
    have h4' : min (min lam ρ') (min μ y₀) ≤ y₀ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨min (min lam ρ') (min μ y₀) / 41, by positivity, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hss : 0 ≤ s ^ 2 := sq_nonneg s
  have hslam : (40 * s) ^ 2 < lam ^ 2 := sq_lt_sq' (by linarith) hs1
  have hsρ : (40 * s) ^ 2 < ρ' ^ 2 := sq_lt_sq' (by linarith) hs2
  have hsμ : (40 * s) ^ 2 < μ ^ 2 := sq_lt_sq' (by linarith) hs3
  -- the translation move
  have hKU : ∀ x ∈ Dock.box s y₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      x + τ • (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ Dock.channel s y₀ := by
    rintro x ⟨h0, h2', h1a, h1b⟩ τ ⟨hτ0, hτ1⟩
    obtain ⟨c0, c1, c2⟩ := Dock.add_smul_smul_apply x τ (y₀ - 2 * s)
    have hτd : 0 ≤ τ * (y₀ - 2 * s) := mul_nonneg hτ0 (by linarith)
    have hτd' : τ * (y₀ - 2 * s) ≤ y₀ - 2 * s := by
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c0]
      exact lt_of_le_of_lt h0 (by linarith)
    · rw [c2]
      exact lt_of_le_of_lt h2' (by linarith)
    · rw [c1]
      linarith
    · rw [c1]
      linarith
  obtain ⟨ψ, hψ, hoff, hon, hseg⟩ := exists_translation_family
    ((y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (Dock.isCompact_box s y₀)
    (Dock.isOpen_channel s y₀) hKU
  have hinj : Function.Injective (ψ 1) := (ψ 1).injective
  -- in the channel the surface is the second half-plane and the link is its edge
  have hKF : ∀ x ∈ Dock.channel s y₀, x ∈ F → x 2 = 0 ∧ x 1 ≤ -y₀ := by
    rintro x ⟨h0, h2', h1a, h1b⟩ hxF
    rw [abs_lt] at h0 h2'
    have a0 : x 0 ^ 2 < (11 * s) ^ 2 := sq_lt_sq' h0.1 h0.2
    have a2 : x 2 ^ 2 < (11 * s) ^ 2 := sq_lt_sq' h2'.1 h2'.2
    by_cases hc1 : x 1 < -y₀ + ρ' / 2
    · have a1 : (x 1 + y₀) ^ 2 < (ρ' / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      exact (hE2 x (by nlinarith [sq_nonneg ρ'])).1.1 hxF
    · rw [not_lt] at hc1
      exfalso
      by_cases hc2 : -(lam / 2) < x 1
      · have a1 : x 1 ^ 2 < (lam / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
        have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < lam ^ 2 := by nlinarith [sq_nonneg lam]
        linarith [((hE1 x hx).1.1 hxF).2]
      · rw [not_lt] at hc2
        exact hμF x (by linarith) hc2 (by nlinarith) hxF
  have hKL : ∀ x ∈ Dock.channel s y₀, x ∈ L.carrier → x 1 = -y₀ ∧ x 2 = 0 := by
    intro x hxU hxL
    obtain ⟨h2', h1'⟩ := hKF x hxU (hLF hxL)
    obtain ⟨h0, -, h1a, -⟩ := hxU
    rw [abs_lt] at h0
    have a0 : x 0 ^ 2 < (11 * s) ^ 2 := sq_lt_sq' h0.1 h0.2
    have a1 : (x 1 + y₀) ^ 2 < (11 * s) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    refine (hE2 x ?_).2.1 hxL
    rw [h2']
    nlinarith
  -- the cube lies in the ball of the first edge
  have hQ1 : ∀ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 9 * s) → y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 <
      lam ^ 2 := by
    intro y hy
    have b0 := sq_le_sq' (abs_le.1 (hy 0)).1 (abs_le.1 (hy 0)).2
    have b1 := sq_le_sq' (abs_le.1 (hy 1)).1 (abs_le.1 (hy 1)).2
    have b2 := sq_le_sq' (abs_le.1 (hy 2)).1 (abs_le.1 (hy 2)).2
    nlinarith
  -- the points of the cube beyond the second edge come from the box
  have hback : ∀ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 9 * s) → y 1 ≤ -(2 * s) →
      ψ 1 (y - (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = y ∧
      (y - (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = y 0 ∧
      (y - (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = y 1 - (y₀ - 2 * s) ∧
      (y - (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = y 2 := by
    intro y hy hy1
    obtain ⟨c0, c1, c2⟩ := Dock.sub_smul_apply y (y₀ - 2 * s)
    have hK : y - (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ Dock.box s y₀ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [c0]
        exact (hy 0).trans (by linarith)
      · rw [c2]
        exact (hy 2).trans (by linarith)
      · rw [c1]
        linarith [(abs_le.1 (hy 1)).1]
      · rw [c1]
        linarith
    exact ⟨by rw [hon _ hK, sub_add_cancel], c0, c1, c2⟩
  refine ⟨ψ, s, hψ, hs, ?_, ?_, ?_, ?_⟩
  · -- the surface
    ext y
    constructor
    · rintro ⟨⟨x, hxF, rfl⟩, hQ⟩
      refine ⟨?_, hQ⟩
      by_cases hxU : x ∈ Dock.channel s y₀
      · obtain ⟨hx2, hx1⟩ := hKF x hxU hxF
        obtain ⟨τ, hτ, hτx⟩ := hseg x
        obtain ⟨c0, c1, c2⟩ := Dock.add_smul_smul_apply x τ (y₀ - 2 * s)
        rw [hτx]
        refine ⟨by rw [c2]; exact hx2, Or.inr ?_⟩
        rw [c1]
        nlinarith [hτ.1, hτ.2]
      · rw [hoff x hxU] at hQ ⊢
        obtain ⟨h2', h1'⟩ := (hE1 x (hQ1 x hQ)).1.1 hxF
        exact ⟨h2', Or.inl h1'⟩
    · rintro ⟨⟨h2', h01⟩, hQ⟩
      refine ⟨?_, hQ⟩
      rcases h01 with h01 | h01
      · have hyU : y ∉ Dock.channel s y₀ := fun hU => by linarith [hU.2.2.2]
        exact ⟨y, (hE1 y (hQ1 y hQ)).1.2 ⟨h2', h01⟩, hoff y hyU⟩
      · obtain ⟨hΦ, c0, c1, c2⟩ := hback y hQ h01
        have b0 := sq_le_sq' (abs_le.1 (hQ 0)).1 (abs_le.1 (hQ 0)).2
        have b1 : (y 1 + 2 * s) ^ 2 ≤ (9 * s) ^ 2 :=
          sq_le_sq' (by linarith [(abs_le.1 (hQ 1)).1]) (by linarith)
        refine ⟨_, (hE2 _ ?_).1.2 ⟨by rw [c2]; exact h2', by rw [c1]; linarith⟩, hΦ⟩
        rw [c0, c1, c2, h2']
        nlinarith
  · -- the link
    rw [Link.carrier_mapDiffeo]
    ext y
    constructor
    · rintro ⟨⟨x, hxL, rfl⟩, hQ⟩
      refine ⟨?_, hQ⟩
      by_cases hxU : x ∈ Dock.channel s y₀
      · obtain ⟨hx1, hx2⟩ := hKL x hxU hxL
        obtain ⟨τ, hτ, hτx⟩ := hseg x
        obtain ⟨c0, c1, c2⟩ := Dock.add_smul_smul_apply x τ (y₀ - 2 * s)
        have hx0 : |x 0| ≤ 9 * s := by
          have h0 := hQ 0
          rw [hτx, c0] at h0
          exact h0
        have hxK : x ∈ Dock.box s y₀ :=
          ⟨hx0.trans (by linarith), by rw [hx2, abs_zero]; linarith, by linarith, by linarith⟩
        obtain ⟨e0, e1, e2⟩ := Dock.add_smul_apply x (y₀ - 2 * s)
        rw [hon x hxK]
        exact ⟨by rw [e2]; exact hx2, Or.inr (by rw [e1, hx1]; ring)⟩
      · rw [hoff x hxU] at hQ ⊢
        obtain ⟨h1', h2'⟩ := (hE1 x (hQ1 x hQ)).2.1 hxL
        exact ⟨h2', Or.inl h1'⟩
    · rintro ⟨⟨h2', h01⟩, hQ⟩
      refine ⟨?_, hQ⟩
      rcases h01 with h01 | h01
      · have hyU : y ∉ Dock.channel s y₀ := fun hU => by linarith [hU.2.2.2]
        exact ⟨y, (hE1 y (hQ1 y hQ)).2.2 ⟨h01, h2'⟩, hoff y hyU⟩
      · obtain ⟨hΦ, c0, c1, c2⟩ := hback y hQ h01.le
        have b0 := sq_le_sq' (abs_le.1 (hQ 0)).1 (abs_le.1 (hQ 0)).2
        refine ⟨_, (hE2 _ ?_).2.2 ⟨by rw [c1, h01]; ring, by rw [c2]; exact h2'⟩, hΦ⟩
        rw [c0, c1, c2, h2', h01]
        nlinarith
  · -- the first component
    obtain ⟨t₀, κ, hκ, hLt, hder⟩ := h1.through
    have h0U : ∀ x : EuclideanSpace ℝ (Fin 3), -s / 2 < x 1 → ψ 1 x = x := fun x hx =>
      hoff x fun hU => by linarith [hU.2.2.2]
    refine ⟨t₀, κ, hκ, ?_, ?_⟩
    · rw [Link.mapDiffeo_apply, hLt]
      exact h0U 0 (by simp; linarith)
    · have hev : L.mapDiffeo (ψ 1) i =ᶠ[nhds t₀] L i := by
        have hV : IsOpen {x : EuclideanSpace ℝ (Fin 3) | -s / 2 < x 1} := isOpen_lt continuous_const
            (by fun_prop)
        have hmem : L i ⁻¹' {x : EuclideanSpace ℝ (Fin 3) | -s / 2 < x 1} ∈ nhds t₀ :=
          (hV.preimage (L.contMDiff i).continuous).mem_nhds (by
            rw [mem_preimage, hLt]
            simp
            linarith)
        filter_upwards [hmem] with t ht
        exact (Link.mapDiffeo_apply L (ψ 1) i t).trans (h0U _ ht)
      rw [hev.deriv_eq, hder]
  · -- the second component
    obtain ⟨t₀, κ, hκ, hLt, hder⟩ := h2.through
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 10 * s ∧ |x 2| < 10 * s ∧ -y₀ - 10 *
        s < x 1 ∧
        x 1 < -y₀ + s} :=
      (isOpen_lt (by fun_prop) continuous_const).and
        ((isOpen_lt (by fun_prop) continuous_const).and
          ((isOpen_lt continuous_const (by fun_prop)).and
            (isOpen_lt (by fun_prop) continuous_const)))
    have hcmem : (-y₀ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∈
        {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 10 * s ∧ |x 2| < 10 * s ∧ -y₀ - 10 * s < x 1 ∧ x 1 <
            -y₀ + s} := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
    have honV : ∀ x ∈ {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 10 * s ∧ |x 2| < 10 * s ∧ -y₀ - 10 * s
        < x 1 ∧
        x 1 < -y₀ + s}, ψ 1 x = x + (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
      fun x hx => hon x ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩
    refine ⟨t₀, κ, hκ, ?_, ?_⟩
    · rw [Link.mapDiffeo_apply, hLt, honV _ hcmem, ← add_smul]
      congr 1
      ring
    · have hev : L.mapDiffeo (ψ 1) j =ᶠ[nhds t₀]
          fun t => L j t + (y₀ - 2 * s) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        have hmem : L j ⁻¹' {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 10 * s ∧ |x 2| < 10 * s ∧ -y₀ -
            10 * s < x 1 ∧
            x 1 < -y₀ + s} ∈ nhds t₀ :=
          (hopen.preimage (L.contMDiff j).continuous).mem_nhds (by
            rw [mem_preimage, hLt]
            exact hcmem)
        filter_upwards [hmem] with t ht
        exact (Link.mapDiffeo_apply L (ψ 1) j t).trans (honV _ ht)
      rw [hev.deriv_eq, deriv_add_const, hder]

end Knot
