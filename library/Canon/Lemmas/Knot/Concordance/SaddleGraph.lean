/-
The diagrams of the level links below and above a flat saddle in the disc of the chart.
-/
import Canon.Lemmas.Knot.Concordance.SaddleChart
import Canon.Lemmas.Diagram.PlaneSaddleGraph

/-!
# The two diagrams in the disc of a saddle chart

In the disc of a saddle chart the diagram of a level link just below the critical level consists
of two graphs over the first coordinate axis (the two branches of the hyperbola
`X² - Y² = -ε`), and the diagram of a level link, at the same height, of the map whose height
is pushed down by the bump function consists of two graphs over the second axis.  The maps are
slab maps (`Knot.IsSlabMap`), which include concordances.

## Main results

* `Knot.IsSaddleChart.exists_model`: the equation of the level and the velocity at a point of the
  diagram in the disc, in plane coordinates.
* `Knot.IsSaddleChart.exists_entry`: the points of the boundary circle at which the diagram
  enters the disc.
* `Knot.IsSaddleChart.isGraphArcsIn_lower`, `Knot.IsSaddleChart.isGraphArcsIn_upper`: the two
  diagrams consist of two graphs in the disc.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Knot

namespace IsSaddleChart

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ} {c : ℝ × ℝ}
  {x₀ : EuclideanSpace ℝ (Fin 3)} {σ : ℝ}
  {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)} {X Y : ℝ × ℝ →L[ℝ] ℝ} {ρ δ r : ℝ} {χ : ℝ → ℝ}
  {β : ℝ × ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
  {Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- The first coordinate of a vector of the plane as an inner product. -/
private theorem inner_vec_single_zero (a b : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = a := by
  simp [EuclideanSpace.inner_single_right]

/-- The second coordinate of a vector of the plane as an inner product. -/
private theorem inner_vec_single_one (a b : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = b := by
  simp [EuclideanSpace.inner_single_right]

/-- **The model of a projected level link in a saddle chart.**  A point of the diagram in the
disc of the chart has plane coordinates `(a, b)` which satisfy the equation of the level, and the
velocity of the diagram there is a positive multiple of the rotated gradient of the model
function. -/
theorem exists_model (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ ε : ℝ} (hε : 0 ≤ ε) (hδ : ε + |τ| ≤ δ)
    (hG : IsSlabMap (fun p => ((F p).1, (F p).2 + τ * β p)) S) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) {i : Fin n} {s : ℝ}
    (hball : D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r) :
    ∃ a b κ : ℝ, D i s = Diagram.vertProj (Φ x₀) + !₂[a, b] ∧ a ^ 2 + b ^ 2 ≤ r ^ 2 ∧
      (D i s ∈ sphere (Diagram.vertProj (Φ x₀)) r → a ^ 2 + b ^ 2 = r ^ 2) ∧
      a ^ 2 - b ^ 2 + τ * χ ((a ^ 2 + b ^ 2) / r ^ 2) = -ε ∧ 0 < κ ∧
      deriv (D i) s = κ • !₂[2 * b * (1 - τ * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2),
        2 * a * (1 + τ * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2)] := by
  obtain ⟨w, k, -, -, hDw, hlev⟩ := hS.exists_chart hF hε hδ hΛ hD hball
  obtain ⟨κ, hκ, hd⟩ := hS.exists_deriv_eq hF hε hδ hG hΛ hD hball
  have hz : D i s - Diagram.vertProj (Φ x₀) = !₂[X w, Y w] := by
    rw [hDw, add_sub_cancel_left]
  have hn : ‖D i s - Diagram.vertProj (Φ x₀)‖ ^ 2 = X w ^ 2 + Y w ^ 2 := by
    rw [plane_norm_sq, hz]
    simp
  refine ⟨X w, Y w, κ, hDw, ?_, fun hsph => ?_, hlev, hκ, ?_⟩
  · rw [← hn]
    exact pow_le_pow_left₀ (norm_nonneg _) (by rwa [mem_closedBall, dist_eq_norm] at hball) 2
  · rw [← hn, ← dist_eq_norm, mem_sphere.1 hsph]
  · rw [hd, hz]
    simp

/-- The inner product of two vectors of the plane given by their coordinates. -/
private theorem inner_vec_vec (a b a' b' : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)), !₂[a', b']⟫ = a * a' + b * b' := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **Entry points.**  A point `(a, b)` of the boundary circle of the disc of a saddle chart
which satisfies the equation of the level and lies in an open quadrant where `a b < 0` is a point
of the diagram, and the diagram enters the disc there. -/
theorem exists_entry (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {τ ε : ℝ} (hε : 0 ≤ ε) (hδ : ε + |τ| ≤ δ)
    (hG : IsSlabMap (fun p => ((F p).1, (F p).2 + τ * β p)) S) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + τ * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = r ^ 2) (hlev : a ^ 2 - b ^ 2 = -ε) (hneg : a * b < 0) :
    ∃ i s, D i s = Diagram.vertProj (Φ x₀) + !₂[a, b] ∧
      ⟪deriv (D i) s, D i s - Diagram.vertProj (Φ x₀)⟫ < 0 := by
  have hr := hS.pos
  have hχ : χ ((a ^ 2 + b ^ 2) / r ^ 2) = 0 := by
    rw [hab, div_self (pow_ne_zero 2 hr.ne')]
    exact hS.zero 1 (by norm_num)
  obtain ⟨i, s, his⟩ := hS.exists_apply_eq hF hΛ hD (z := !₂[a, b])
    (by simpa using hab.le) (by simpa [hχ] using hlev)
  have hball : D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r := by
    rw [his, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      ← sq_le_sq₀ (norm_nonneg _) hr.le, plane_norm_sq]
    simpa using hab.le
  obtain ⟨a', b', κ, h1, -, -, -, hκ, h6⟩ := hS.exists_model hF hε hδ hG hΛ hD hball
  have heq : (!₂[a', b'] : EuclideanSpace ℝ (Fin 2)) = !₂[a, b] :=
    add_left_cancel (h1.symm.trans his)
  have ha : a' = a := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) heq
  have hb : b' = b := by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) heq
  rw [ha, hb] at h6
  refine ⟨i, s, his, ?_⟩
  rw [h6, his, add_sub_cancel_left, real_inner_smul_left, inner_vec_vec]
  have h4 : 2 * b * (1 - τ * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2) * a +
      2 * a * (1 + τ * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2) * b = 4 * (a * b) := by ring
  rw [h4]
  nlinarith

/-- **Below a flat saddle.**  In the disc of a saddle chart the diagram of a level link of the
slab map at the height `σ - ε` consists of two graphs over the first coordinate axis. -/
theorem isGraphArcsIn_lower (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r ^ 2 / 4) (hδ : ε ≤ δ) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hΛ : IsLevelLink F (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) :
    D.IsGraphArcsIn (Diagram.vertProj (Φ x₀)) r (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 1 1) (Real.sqrt ((r ^ 2 - ε) / 2))
      (Real.sqrt ((r ^ 2 + ε) / 2)) := by
  have hr := hS.pos
  have hF0 : (fun p => ((F p).1, (F p).2 + 0 * β p)) = F := by
    funext p
    simp
  have hG : IsSlabMap (fun p => ((F p).1, (F p).2 + 0 * β p)) S := by
    rw [hF0]
    exact hF
  have hΛ0 : IsLevelLink (fun p => ((F p).1, (F p).2 + 0 * β p)) (σ - ε) Λ γ := by
    rw [hF0]
    exact hΛ
  have hδ0 : ε + |(0 : ℝ)| ≤ δ := by simpa using hδ
  have hX₁ : Real.sqrt ((r ^ 2 - ε) / 2) ^ 2 = (r ^ 2 - ε) / 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have hY₁ : Real.sqrt ((r ^ 2 + ε) / 2) ^ 2 = (r ^ 2 + ε) / 2 :=
    Real.sq_sqrt (by positivity)
  have hX₁pos : 0 < Real.sqrt ((r ^ 2 - ε) / 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hr])
  have hY₁pos : 0 < Real.sqrt ((r ^ 2 + ε) / 2) := Real.sqrt_pos.2 (by positivity)
  -- the model at a point of the disc
  have key : ∀ i s, D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r → ∃ a b κ : ℝ,
      D i s = Diagram.vertProj (Φ x₀) + !₂[a, b] ∧ a ^ 2 + b ^ 2 ≤ r ^ 2 ∧
      (D i s ∈ sphere (Diagram.vertProj (Φ x₀)) r → a ^ 2 + b ^ 2 = r ^ 2) ∧
      a ^ 2 - b ^ 2 = -ε ∧ 0 < κ ∧ deriv (D i) s = κ • !₂[2 * b, 2 * a] := by
    intro i s hball
    obtain ⟨a, b, κ, h1, h2, h3, h4, h5, h6⟩ := hS.exists_model hF hε.le hδ0 hG hΛ0 hD hball
    exact ⟨a, b, κ, h1, h2, h3, by simpa using h4, h5, by simpa using h6⟩
  refine ⟨fun i s hball => ?_, fun i s j t hi hj hX hY => ?_, ?_, ?_⟩
  · obtain ⟨a, b, κ, h1, h2, h3, h4, h5, h6⟩ := key i s hball
    have hb : b ≠ 0 := by
      intro hb
      rw [hb] at h4
      nlinarith [sq_nonneg a]
    rw [h6, real_inner_smul_left, h1, add_sub_cancel_left, inner_vec_single_zero,
      inner_vec_single_one, inner_vec_single_zero]
    refine ⟨hb, ?_, Real.abs_le_sqrt (by linarith), fun hsph => ?_⟩
    · nlinarith [mul_pos h5 (sq_pos_of_ne_zero hb)]
    · rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith [h3 (h1 ▸ hsph)]
  · obtain ⟨a, b, κ, h1, -, -, h4, -, -⟩ := key i s hi
    obtain ⟨a', b', κ', h1', -, -, h4', -, -⟩ := key j t hj
    rw [h1, h1', add_sub_cancel_left, add_sub_cancel_left, inner_vec_single_zero,
      inner_vec_single_zero] at hX
    rw [h1, h1', add_sub_cancel_left, add_sub_cancel_left, inner_vec_single_one,
      inner_vec_single_one] at hY
    have hbb : b = b' := by
      have h7 : (b - b') * (b + b') = 0 := by
        rw [hX] at h4
        linear_combination h4' - h4
      rcases mul_eq_zero.1 h7 with h | h
      · linarith
      · exfalso
        have h8 : b' = -b := by linarith
        rw [h8] at hY
        nlinarith [sq_nonneg b]
    refine hS.sameParam hF hε.le hδ0 hG hΛ0 hD ?_ hi
    rw [h1, h1', hX, hbb]
  · obtain ⟨i, s, his, hin⟩ := hS.exists_entry hF hε.le hδ0 hG hΛ0 hD
      (a := -Real.sqrt ((r ^ 2 - ε) / 2)) (b := Real.sqrt ((r ^ 2 + ε) / 2))
      (by rw [neg_sq, hX₁, hY₁]; ring) (by rw [neg_sq, hX₁, hY₁]; ring)
      (by nlinarith [mul_pos hX₁pos hY₁pos])
    refine ⟨i, s, ?_, hin⟩
    rw [his]
    ext j
    fin_cases j <;> simp [sub_eq_add_neg]
  · obtain ⟨i, s, his, hin⟩ := hS.exists_entry hF hε.le hδ0 hG hΛ0 hD
      (a := Real.sqrt ((r ^ 2 - ε) / 2)) (b := -Real.sqrt ((r ^ 2 + ε) / 2))
      (by rw [neg_sq, hX₁, hY₁]; ring) (by rw [neg_sq, hX₁, hY₁]; ring)
      (by nlinarith [mul_pos hX₁pos hY₁pos])
    refine ⟨i, s, ?_, hin⟩
    rw [his]
    ext j
    fin_cases j <;> simp [sub_eq_add_neg]

/-- **Above a flat saddle.**  In the disc of a saddle chart the diagram of a level link, at the
height `σ - ε`, of the slab map whose height is pushed down by `2 ε` times the bump function
consists of two graphs over the second coordinate axis. -/
theorem isGraphArcsIn_upper (hS : IsSaddleChart F c x₀ σ A X Y ρ δ r χ β v Φ)
    (hF : IsSlabMap F S) {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r ^ 2 / 4) (hδ : 3 * ε ≤ δ)
    (hG : IsSlabMap (fun p => ((F p).1, (F p).2 + -(2 * ε) * β p)) S) {n : ℕ}
    {Λ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ}
    (hΛ : IsLevelLink (fun p => ((F p).1, (F p).2 + -(2 * ε) * β p)) (σ - ε) Λ γ)
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf (Λ.mapEquiv Φ)) :
    D.IsGraphArcsIn (Diagram.vertProj (Φ x₀)) r (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 0 1) (Real.sqrt ((r ^ 2 + ε) / 2))
      (Real.sqrt ((r ^ 2 - ε) / 2)) := by
  have hr := hS.pos
  have hδ' : ε + |-(2 * ε)| ≤ δ := by
    rw [abs_neg, abs_of_pos (by positivity)]
    linarith
  have hX₁ : Real.sqrt ((r ^ 2 - ε) / 2) ^ 2 = (r ^ 2 - ε) / 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg r])
  have hY₁ : Real.sqrt ((r ^ 2 + ε) / 2) ^ 2 = (r ^ 2 + ε) / 2 :=
    Real.sq_sqrt (by positivity)
  have hX₁pos : 0 < Real.sqrt ((r ^ 2 - ε) / 2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hr])
  have hY₁pos : 0 < Real.sqrt ((r ^ 2 + ε) / 2) := Real.sqrt_pos.2 (by positivity)
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => by
    have h := hS.antitone (le_max_left t (1 / 2))
    rwa [hS.zero _ (le_max_right _ _)] at h
  have key := fun (i : Fin n) (s : ℝ)
      (hball : D i s ∈ closedBall (Diagram.vertProj (Φ x₀)) r) =>
    hS.exists_model hF hε.le hδ' hG hΛ hD hball
  refine ⟨fun i s hball => ?_, fun i s j t hi hj hX hY => ?_, ?_, ?_⟩
  · obtain ⟨a, b, κ, h1, h2, h3, h4, h5, h6⟩ := key i s hball
    have ha : a ≠ 0 := by
      intro ha
      rw [ha] at h4
      by_cases hq : ((0 : ℝ) ^ 2 + b ^ 2) / r ^ 2 ≤ 1 / 4
      · rw [hS.one _ hq] at h4
        nlinarith [sq_nonneg b]
      · rw [not_le, lt_div_iff₀ (by positivity)] at hq
        nlinarith [mul_nonneg hε.le (hχ0 (((0 : ℝ) ^ 2 + b ^ 2) / r ^ 2))]
    rw [h6, real_inner_smul_left, h1, add_sub_cancel_left, inner_vec_single_zero,
      inner_vec_single_one, inner_vec_single_one]
    refine ⟨ha, ?_, Real.abs_le_sqrt ?_, fun hsph => ?_⟩
    · have h7 : 0 ≤ -(2 * ε) * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2 :=
        div_nonneg (by nlinarith [hS.antitone.deriv_nonpos (x := (a ^ 2 + b ^ 2) / r ^ 2)])
          (sq_nonneg r)
      have h8 : 0 < κ * a ^ 2 := mul_pos h5 (sq_pos_of_ne_zero ha)
      have h9 : a * (κ * (2 * a *
          (1 + -(2 * ε) * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2))) = 2 * (κ * a ^ 2) +
          2 * (κ * a ^ 2 * (-(2 * ε) * deriv χ ((a ^ 2 + b ^ 2) / r ^ 2) / r ^ 2)) := by ring
      rw [h9]
      linarith [mul_nonneg h8.le h7]
    · linarith [mul_nonneg hε.le (hχ0 ((a ^ 2 + b ^ 2) / r ^ 2))]
    · have h7 := h3 (h1 ▸ hsph)
      rw [h7, div_self (pow_ne_zero 2 hr.ne'), hS.zero 1 (by norm_num)] at h4
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
  · obtain ⟨a, b, κ, h1, -, -, h4, -, -⟩ := key i s hi
    obtain ⟨a', b', κ', h1', -, -, h4', -, -⟩ := key j t hj
    rw [h1, h1', add_sub_cancel_left, add_sub_cancel_left, inner_vec_single_one,
      inner_vec_single_one] at hX
    rw [h1, h1', add_sub_cancel_left, add_sub_cancel_left, inner_vec_single_zero,
      inner_vec_single_zero] at hY
    rw [← hX] at h4'
    have hsq : a ^ 2 = a' ^ 2 := by
      rcases lt_trichotomy (a ^ 2) (a' ^ 2) with h | h | h
      · have hm := hS.antitone (div_le_div_of_nonneg_right
          (show a ^ 2 + b ^ 2 ≤ a' ^ 2 + b ^ 2 by linarith) (sq_nonneg r))
        nlinarith [mul_le_mul_of_nonneg_left hm hε.le]
      · exact h
      · have hm := hS.antitone (div_le_div_of_nonneg_right
          (show a' ^ 2 + b ^ 2 ≤ a ^ 2 + b ^ 2 by linarith) (sq_nonneg r))
        nlinarith [mul_le_mul_of_nonneg_left hm hε.le]
    have haa : a = a' := by
      have h7 : (a - a') * (a + a') = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 h7 with h | h
      · linarith
      · exfalso
        have h8 : a' = -a := by linarith
        rw [h8] at hY
        nlinarith [sq_nonneg a]
    refine hS.sameParam hF hε.le hδ' hG hΛ hD ?_ hi
    rw [h1, h1', haa, hX]
  · obtain ⟨i, s, his, hin⟩ := hS.exists_entry hF hε.le hδ' hG hΛ hD
      (a := Real.sqrt ((r ^ 2 - ε) / 2)) (b := -Real.sqrt ((r ^ 2 + ε) / 2))
      (by rw [neg_sq, hX₁, hY₁]; ring) (by rw [neg_sq, hX₁, hY₁]; ring)
      (by nlinarith [mul_pos hX₁pos hY₁pos])
    refine ⟨i, s, ?_, hin⟩
    rw [his]
    ext j
    fin_cases j <;> simp [sub_eq_add_neg]
  · obtain ⟨i, s, his, hin⟩ := hS.exists_entry hF hε.le hδ' hG hΛ hD
      (a := -Real.sqrt ((r ^ 2 - ε) / 2)) (b := Real.sqrt ((r ^ 2 + ε) / 2))
      (by rw [neg_sq, hX₁, hY₁]; ring) (by rw [neg_sq, hX₁, hY₁]; ring)
      (by nlinarith [mul_pos hX₁pos hY₁pos])
    refine ⟨i, s, ?_, hin⟩
    rw [his]
    ext j
    fin_cases j <;> simp [sub_eq_add_neg]

end IsSaddleChart

end Knot
