/-
A trivial knot through three prescribed germs at a sphere and a level disc.
-/
import Canon.Lemmas.Knot.SphereParametrisation
import Canon.Lemmas.Knot.SumPrinciple.CrossingGerm
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.SumPrinciple.LevelGerm
import Canon.Lemmas.Knot.SumPrinciple.MeridianChart
import Canon.Lemmas.Knot.SumPrinciple.SameSide
import Canon.Lemmas.Knot.SumPrinciple.SidePush

/-!
# A trivial knot through three germs

Let `S` be a smooth sphere of `ℝ³` cut by a regular level plane `x₀ = a` in a curve `γ` whose
inside is free of `S`, and let `j` be a knot that crosses `S` exactly at the parameters with
`cos t = 0` and the open disc bounded by `γ` exactly at the parameters `ta + 2πn`, transversally
to the plane.  If the two crossing points of `S` lie on the two pieces of `S` minus the curve
that the direction of `j` through the disc dictates, then some **trivial** knot agrees with `j`
near the three crossing parameters and crosses `S` and the open disc at the same parameters
(`Knot.IsSmoothSphere.exists_unknot_through_germs`).

The trivial knot is the image of the unit circle under a smooth injective map of `ℝ³` with
positive Jacobian determinant, made of

* a chart of `S` at a point of the curve whose meridian circle crosses `S` and the disc in the
  required pattern (`Knot.exists_meridianChart`),
* pushes of the three crossing points of the meridian to those of `j`, along the two pieces of
  `S` and inside the disc (`Knot.IsSmoothSphere.exists_sidePush`, `Knot.exists_discPush`),
* adjustments of the three germs, supported near the crossing points
  (`Knot.CrossesAt.exists_germ_adjustment`, `Knot.exists_levelGerm_adjustment`).
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-! ### Maps that are the identity off a set -/

section Support

variable {α : Type*} {Ψ : α → α} {K T : Set α}

/-- A map that is the identity off `K` and maps `K` into itself preserves every set disjoint from
`K`. -/
private theorem apply_mem_iff_of_disjoint (hfix : ∀ y, y ∉ K → Ψ y = y) (hK : ∀ y ∈ K, Ψ y ∈ K)
    (hT : Disjoint T K) (y : α) : Ψ y ∈ T ↔ y ∈ T := by
  by_cases hy : y ∈ K
  · exact ⟨fun h => absurd (hK y hy) (Set.disjoint_left.1 hT h),
      fun h => absurd hy (Set.disjoint_left.1 hT h)⟩
  · rw [hfix y hy]

/-- An injective map that is the identity off `K` maps `K` into itself. -/
private theorem apply_mem_of_injective (hinj : Function.Injective Ψ)
    (hfix : ∀ y, y ∉ K → Ψ y = y) {y : α} (hy : y ∈ K) : Ψ y ∈ K := by
  by_contra h
  have h1 : Ψ y = y := hinj (hfix _ h)
  rw [h1] at h
  exact h hy

end Support

/-- Two real numbers `u` and `y * c` with the same sign, `c ≠ 0`: the sign of `u * c` is that of
`y`. -/
private theorem mul_pos_and_neg_of_sign_eq {u y c : ℝ} (hc : c ≠ 0) (h1 : 0 < u ↔ 0 < y * c)
    (h2 : u = 0 ↔ y * c = 0) : (0 < y → 0 < u * c) ∧ (y < 0 → u * c < 0) := by
  have hneg : u < 0 ↔ y * c < 0 := by
    constructor
    · intro hu
      rcases lt_trichotomy (y * c) 0 with h | h | h
      · exact h
      · exact absurd (h2.2 h) hu.ne
      · exact absurd (h1.2 h) (not_lt.2 hu.le)
    · intro hv
      rcases lt_trichotomy u 0 with h | h | h
      · exact h
      · exact absurd (h2.1 h) hv.ne
      · exact absurd (h1.1 h) (not_lt.2 hv.le)
  rcases lt_or_gt_of_ne hc with hc | hc
  · refine ⟨fun hy => ?_, fun hy => ?_⟩
    · exact mul_pos_of_neg_of_neg (hneg.2 (mul_neg_of_pos_of_neg hy hc)) hc
    · exact mul_neg_of_pos_of_neg (h1.2 (mul_pos_of_neg_of_neg hy hc)) hc
  · refine ⟨fun hy => ?_, fun hy => ?_⟩
    · exact mul_pos (h1.2 (mul_pos hy hc)) hc
    · exact mul_neg_of_neg_of_pos (hneg.2 (mul_neg_of_neg_of_pos hy hc)) hc

/-- A map of `ℝ³` that preserves the plane `x₀ = a` and the half-space below it preserves the
sign of `d * (x₀ - a)`. -/
private theorem mul_sub_pos_iff_of_level
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hlt : ∀ y, Ψ y 0 < a ↔ y 0 < a) (heq : ∀ y, Ψ y 0 = a ↔ y 0 = a) (d : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : 0 < d * (Ψ y 0 - a) ↔ 0 < d * (y 0 - a) := by
  have hgt : a < Ψ y 0 ↔ a < y 0 := by
    constructor
    · intro h
      rcases lt_trichotomy (y 0) a with h' | h' | h'
      · exact absurd ((hlt y).2 h') (not_lt.2 h.le)
      · exact absurd ((heq y).2 h') h.ne'
      · exact h'
    · intro h
      rcases lt_trichotomy (Ψ y 0) a with h' | h' | h'
      · exact absurd ((hlt y).1 h') (not_lt.2 h.le)
      · exact absurd ((heq y).1 h') h.ne'
      · exact h'
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have key : ∀ u : ℝ, 0 < d * u ↔ u < 0 := fun u =>
      ⟨fun h => by
        by_contra hu
        exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hd.le (not_lt.1 hu))),
        fun h => mul_pos_of_neg_of_neg hd h⟩
    rw [key, key, sub_neg, sub_neg]
    exact hlt y
  · simp [hd]
  · rw [mul_pos_iff_of_pos_left hd, mul_pos_iff_of_pos_left hd, sub_pos, sub_pos]
    exact hgt

/-! ### The trivial knot -/

/-- **A trivial knot through three crossing germs.**  Let `S` be a smooth sphere of `ℝ³`, let
`x₀ = a` be a regular level of `S`, and let `γ` be a Jordan curve of that plane, read in its
complex coordinate, which lies in `S`, is isolated in the cut of `S` by the plane and has no
point of `S` inside.  Let the knot `j` meet `S` exactly at the parameters with `cos t = 0`,
crossing it at `π / 2` and `3π / 2`, and meet the open disc bounded by `γ` exactly at the
parameters `ta + 2πn`, with velocity not parallel to the plane at `ta`.  Let `O₁` and `O₂` be
open sets with disjoint connected traces on `S` that miss `γ`, with `j (π / 2)` in `O₁` and
`j (3π / 2)` in `O₂`, such that near one point `g` of `γ` the points of `S` on the side of the
plane where `(x₀ - a) · ẋ₀(ta) · cos ta` is positive lie in `O₁` and those on the other side in
`O₂`.  Then there is a knot `j₀`, isotopic to the unknot, which agrees with `j` near the
parameters `π / 2`, `3π / 2` and `ta`, meets `S` exactly at the parameters with `cos t = 0` and
meets the open disc exactly at the parameters `ta + 2πn`. -/
theorem IsSmoothSphere.exists_unknot_through_germs {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) {a : ℝ} (hreg : IsRegularLevel ∅ S a) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Function.Injective γ) (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    (j : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {ta : ℝ}
    (hjS : ∀ t, j 0 t ∈ S ↔ Real.cos t = 0) (hj₁ : CrossesAt S (j 0) (Real.pi / 2))
    (hj₂ : CrossesAt S (j 0) (3 * Real.pi / 2))
    (hja : ∀ t, j 0 t ∈ levelPoint a '' Jordan.inside (range γ) ↔
      ∃ n : ℤ, t = ta + n * (2 * Real.pi))
    (hjt : deriv (fun t => j 0 t 0) ta ≠ 0) {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hc₁ : IsPreconnected (S ∩ O₁))
    (hc₂ : IsPreconnected (S ∩ O₂)) (hd : Disjoint (S ∩ O₁) (S ∩ O₂))
    (hγO : ∀ z ∈ range γ, levelPoint a z ∉ O₁ ∪ O₂) (hp : j 0 (Real.pi / 2) ∈ O₁)
    (hq : j 0 (3 * Real.pi / 2) ∈ O₂) {g : ℂ} (hg : g ∈ range γ)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : W ∈ 𝓝 (levelPoint a g))
    (hW₁ : ∀ y ∈ W ∩ S,
      0 < (y 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta → y ∈ O₁)
    (hW₂ : ∀ y ∈ W ∩ S,
      (y 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta < 0 → y ∈ O₂) :
    ∃ j₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, j₀.IsotopicB unknot ∧
      (∀ᶠ t in 𝓝 (Real.pi / 2), j₀ 0 t = j 0 t) ∧
      (∀ᶠ t in 𝓝 (3 * Real.pi / 2), j₀ 0 t = j 0 t) ∧ (∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t) ∧
      (∀ t, j₀ 0 t ∈ S ↔ Real.cos t = 0) ∧
      ∀ t, j₀ 0 t ∈ levelPoint a '' Jordan.inside (range γ) ↔
        ∃ n : ℤ, t = ta + n * (2 * Real.pi) := by
  have hjs : ContDiff ℝ ∞ (j 0) := j.contDiff 0
  have hjper : Function.Periodic (j 0) (2 * Real.pi) := j.periodic 0
  have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  have hγc : IsClosed (range γ) := (isCompact_range hγ).isClosed
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h1, Real.sin_add_pi, Real.sin_pi_div_two]
  -- the point of the knot in the disc
  obtain ⟨z₁, hz₁, hz₁j⟩ := (hja ta).2 ⟨0, by simp⟩
  have hjaS : j 0 ta ∉ S := hz₁j ▸ hin z₁ hz₁
  have hcos : Real.cos ta ≠ 0 := fun h => hjaS ((hjS ta).2 h)
  -- the closed disc meets the sphere only in the curve, which the two pieces miss
  have hcellO : ∀ y ∈ levelPoint a '' Jordan.cell (range γ), y ∈ S → y ∉ O₁ ∪ O₂ := by
    rintro _ ⟨z, hz, rfl⟩ hzS
    rcases hz with hz | hz
    · exact absurd hzS (hin z hz)
    · exact hγO z hz
  have hDc : IsClosed (levelPoint a '' Jordan.cell (range γ)) :=
    (hJ.isCompact_cell.image (continuous_levelPoint a)).isClosed
  have hDD : levelPoint a '' Jordan.inside (range γ) ⊆ levelPoint a '' Jordan.cell (range γ) :=
    image_mono (Jordan.inside_subset_cell _)
  -- the two sides of the sphere
  obtain ⟨A, B, hAB⟩ := hS.isPresentedSphere.exists_isSidePair
  -- the meridian chart at the point `g` of the curve
  have hgS : levelPoint a g ∈ S := hγS g hg
  obtain ⟨w, hw, hw0⟩ := hreg.1 (levelPoint a g) hgS (levelPoint_apply_zero a g)
  obtain ⟨τ₀, hτ₀s, hτ₀i, hτ₀d, hτ₀W, hτ₀S, hτ₀a, hτ₀pos, hτ₀D⟩ :=
    exists_meridianChart hγ hinj hγS hcl hg (hS.isSurfaceAt hgS) hw hw0 isOpen_interior
      (mem_interior_iff_mem_nhds.2 hW) hcos hjt
  have hτ₀box : IsBoxChart S univ τ₀ := ⟨hτ₀s, hτ₀i, hτ₀d, hτ₀S, subset_univ _⟩
  -- the side of the level plane of a point of the chart on the sphere
  have hside : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 = 0 →
      (0 < x 1 → 0 < (τ₀ x 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta) ∧
        (x 1 < 0 → (τ₀ x 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta < 0) := by
    intro x hx
    have h1 := hτ₀pos x
    have h2 := hτ₀a x
    rw [hx, zero_mul] at h1 h2
    have h3 : deriv (fun t => j 0 t 0) ta * (τ₀ x 0 - a) = 0 ↔ x 1 * Real.cos ta = 0 := by
      rw [mul_eq_zero, sub_eq_zero]
      exact ⟨fun h => h2.1 (h.resolve_left hjt), fun h => Or.inr (h2.2 h)⟩
    have h4 := mul_pos_and_neg_of_sign_eq hcos h1 h3
    have h5 : (τ₀ x 0 - a) * deriv (fun t => j 0 t 0) ta * Real.cos ta =
        deriv (fun t => j 0 t 0) ta * (τ₀ x 0 - a) * Real.cos ta := by ring
    rw [h5]
    exact h4
  -- the two crossing points of the meridian lie on the two pieces
  have hp₀S : τ₀ (unknotCurve (Real.pi / 2)) ∈ S :=
    (hτ₀S _).2 (by simp [unknotCurve])
  have hq₀S : τ₀ (unknotCurve (3 * Real.pi / 2)) ∈ S :=
    (hτ₀S _).2 (by simp [unknotCurve, hcos3])
  have hp₀O : τ₀ (unknotCurve (Real.pi / 2)) ∈ O₁ :=
    hW₁ _ ⟨interior_subset (hτ₀W (mem_range_self _)), hp₀S⟩
      ((hside _ (by simp [unknotCurve])).1 (by simp [unknotCurve]))
  have hq₀O : τ₀ (unknotCurve (3 * Real.pi / 2)) ∈ O₂ :=
    hW₂ _ ⟨interior_subset (hτ₀W (mem_range_self _)), hq₀S⟩
      ((hside _ (by simp [unknotCurve, hcos3])).2 (by simp [unknotCurve, hsin3]))
  have hpS : j 0 (Real.pi / 2) ∈ S := (hjS _).2 Real.cos_pi_div_two
  have hqS : j 0 (3 * Real.pi / 2) ∈ S := (hjS _).2 hcos3
  -- the pushes
  obtain ⟨Θ, K, hΘs, hΘi, hΘd, hΘS, hK, hKD, hΘK, hΘKK, hΘp, hΘq⟩ :=
    hS.exists_sidePush hγ hinj hin hO₁ hO₂ hc₁ hc₂ hd hγO ⟨hp₀S, hp₀O⟩ ⟨hpS, hp⟩
      ⟨hq₀S, hq₀O⟩ ⟨hqS, hq⟩
  obtain ⟨z₀, hz₀, hz₀a⟩ := (hτ₀D ta).2 ⟨0, by simp⟩
  obtain ⟨Ψ₃, hΨ₃s, hΨ₃i, hΨ₃d, hΨ₃fix, hΨ₃S, hΨ₃D, hΨ₃lt, hΨ₃eq, hΨ₃z⟩ :=
    exists_discPush hS.isClosed hγ hinj hin hz₀ hz₁
  have hΘD : ∀ y, Θ y ∈ levelPoint a '' Jordan.inside (range γ) ↔
      y ∈ levelPoint a '' Jordan.inside (range γ) :=
    apply_mem_iff_of_disjoint hΘK hΘKK (hKD.symm.mono_left hDD)
  have ha₀K : τ₀ (unknotCurve ta) ∉ K := fun h =>
    Set.disjoint_left.1 hKD h (hDD ⟨z₀, hz₀, hz₀a⟩)
  -- the pushed chart, and the chart of the level plane near the disc
  have hτ₁box : IsBoxChart S univ (Ψ₃ ∘ (Θ ∘ τ₀)) :=
    (hτ₀box.comp_left hΘs hΘi hΘd hΘS fun _ _ => mem_univ _).comp_left hΨ₃s hΨ₃i hΨ₃d hΨ₃S
      fun _ _ => mem_univ _
  have hκbox : IsBoxChart S univ (Ψ₃ ∘ τ₀) :=
    hτ₀box.comp_left hΨ₃s hΨ₃i hΨ₃d hΨ₃S fun _ _ => mem_univ _
  set τ₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := Ψ₃ ∘ (Θ ∘ τ₀)
  set κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := Ψ₃ ∘ τ₀
  have hτ₁p : τ₁ (unknotCurve (Real.pi / 2)) = j 0 (Real.pi / 2) := by
    show Ψ₃ (Θ (τ₀ (unknotCurve (Real.pi / 2)))) = _
    rw [hΘp]
    exact hΨ₃fix _ hpS
  have hτ₁q : τ₁ (unknotCurve (3 * Real.pi / 2)) = j 0 (3 * Real.pi / 2) := by
    show Ψ₃ (Θ (τ₀ (unknotCurve (3 * Real.pi / 2)))) = _
    rw [hΘq]
    exact hΨ₃fix _ hqS
  have hκa₀ : κ (unknotCurve ta) = j 0 ta := by
    show Ψ₃ (τ₀ (unknotCurve ta)) = _
    rw [← hz₀a, hΨ₃z, hz₁j]
  have hτ₁a : τ₁ (unknotCurve ta) = j 0 ta := by
    show Ψ₃ (Θ (τ₀ (unknotCurve ta))) = _
    rw [hΘK _ ha₀K]
    exact hκa₀
  have hτ₁near : ∀ᶠ t in 𝓝 ta, τ₁ (unknotCurve t) = κ (unknotCurve t) := by
    have hc : Continuous fun t => τ₀ (unknotCurve t) :=
      hτ₀s.continuous.comp contDiff_unknotCurve.continuous
    filter_upwards [hc.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds ha₀K)]
      with t ht
    show Ψ₃ (Θ (τ₀ (unknotCurve t))) = Ψ₃ (τ₀ (unknotCurve t))
    rw [hΘK _ ht]
  -- the three points are distinct
  have hpq : j 0 (Real.pi / 2) ≠ j 0 (3 * Real.pi / 2) := fun h =>
    Set.disjoint_left.1 hd ⟨hpS, hp⟩ (h ▸ ⟨hqS, hq⟩)
  have hpa : j 0 (Real.pi / 2) ≠ j 0 ta := fun h => hjaS (h ▸ hpS)
  have hqa : j 0 (3 * Real.pi / 2) ≠ j 0 ta := fun h => hjaS (h ▸ hqS)
  obtain ⟨r, hr, hrpq, hrpa, hrqa⟩ : ∃ r : ℝ, 0 < r ∧
      r < dist (j 0 (Real.pi / 2)) (j 0 (3 * Real.pi / 2)) ∧
      r < dist (j 0 (Real.pi / 2)) (j 0 ta) ∧ r < dist (j 0 (3 * Real.pi / 2)) (j 0 ta) := by
    have h1 := dist_pos.2 hpq
    have h2 := dist_pos.2 hpa
    have h3 := dist_pos.2 hqa
    refine ⟨min (dist (j 0 (Real.pi / 2)) (j 0 (3 * Real.pi / 2)))
      (min (dist (j 0 (Real.pi / 2)) (j 0 ta)) (dist (j 0 (3 * Real.pi / 2)) (j 0 ta))) / 2,
      by positivity, ?_, ?_, ?_⟩
    · exact (half_lt_self (by positivity)).trans_le (min_le_left _ _)
    · exact (half_lt_self (by positivity)).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    · exact (half_lt_self (by positivity)).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
  -- the three supports
  set Op : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (j 0 (Real.pi / 2)) r ∩
    (levelPoint a '' Jordan.cell (range γ))ᶜ
  set Oq : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (j 0 (3 * Real.pi / 2)) r ∩
    (levelPoint a '' Jordan.cell (range γ))ᶜ
  set Oa : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (j 0 ta) r ∩ Sᶜ ∩
    planeCoord ⁻¹' Jordan.inside (range γ)
  have hOpo : IsOpen Op := Metric.isOpen_ball.inter hDc.isOpen_compl
  have hOqo : IsOpen Oq := Metric.isOpen_ball.inter hDc.isOpen_compl
  have hOao : IsOpen Oa := (Metric.isOpen_ball.inter hS.isClosed.isOpen_compl).inter
    ((Jordan.isOpen_inside hγc).preimage continuous_planeCoord)
  have hpOp : j 0 (Real.pi / 2) ∈ Op :=
    ⟨Metric.mem_ball_self hr, fun h => hcellO _ h hpS (Or.inl hp)⟩
  have hqOq : j 0 (3 * Real.pi / 2) ∈ Oq :=
    ⟨Metric.mem_ball_self hr, fun h => hcellO _ h hqS (Or.inr hq)⟩
  have haOa : j 0 ta ∈ Oa := by
    refine ⟨⟨Metric.mem_ball_self hr, hjaS⟩, ?_⟩
    show planeCoord (j 0 ta) ∈ Jordan.inside (range γ)
    rw [← hz₁j, planeCoord_levelPoint]
    exact hz₁
  -- the adjustments at the two crossings of the sphere
  have hτ₁o : IsOpenMap τ₁ :=
    SmoothPush.isOpenMap_of_det_ne_zero hτ₁box.contDiff fun x => (hτ₁box.det_pos x).ne'
  have hcosfun : (fun t => unknotCurve t 0) = Real.cos := rfl
  obtain ⟨Ψp, hΨps, hΨpi, hΨpd, hΨpS, hΨpO, hΨpg⟩ :=
    hj₁.exists_germ_adjustment hτ₁box.contDiff hτ₁box.injective hτ₁box.det_pos hτ₁box.mem_iff
      contDiff_unknotCurve hjs (show unknotCurve (Real.pi / 2) 0 = 0 from Real.cos_pi_div_two)
      (by rw [hcosfun, Real.deriv_cos, Real.sin_pi_div_two]; norm_num) hτ₁p
      (hAB.frequently_exists_chart_of_cos hτ₁box.contDiff.continuous hτ₁o hτ₁box.mem_iff
        hjs.continuous hjper hjS hτ₁a.symm hcos Real.cos_pi_div_two ⟨_, hτ₁p⟩) hOpo hpOp
  obtain ⟨Ψq, hΨqs, hΨqi, hΨqd, hΨqS, hΨqO, hΨqg⟩ :=
    hj₂.exists_germ_adjustment hτ₁box.contDiff hτ₁box.injective hτ₁box.det_pos hτ₁box.mem_iff
      contDiff_unknotCurve hjs (show unknotCurve (3 * Real.pi / 2) 0 = 0 from hcos3)
      (by rw [hcosfun, Real.deriv_cos, hsin3]; norm_num) hτ₁q
      (hAB.frequently_exists_chart_of_cos hτ₁box.contDiff.continuous hτ₁o hτ₁box.mem_iff
        hjs.continuous hjper hjS hτ₁a.symm hcos hcos3 ⟨_, hτ₁q⟩) hOqo hqOq
  -- the adjustment at the disc
  set ℓa : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := Real.cos ta • EuclideanSpace.proj (1 : Fin 3) -
    Real.sin ta • EuclideanSpace.proj (0 : Fin 3)
  have hℓ : ∀ x : EuclideanSpace ℝ (Fin 3),
      ℓa x = x 1 * Real.cos ta - x 0 * Real.sin ta := by
    intro x
    show Real.cos ta * x 1 - Real.sin ta * x 0 = _
    ring
  obtain ⟨Ψa, hΨas, hΨai, hΨad, hΨaeq, hΨaO, hΨag⟩ :=
    exists_levelGerm_adjustment (a := a) hκbox.contDiff hκbox.injective hκbox.det_pos (ℓ := ℓa)
      (fun x => (hΨ₃eq _).trans ((hτ₀a x).trans (by rw [hℓ, sub_eq_zero])))
      (fun x => (mul_sub_pos_iff_of_level hΨ₃lt hΨ₃eq _ _).trans
        ((hτ₀pos x).trans (by rw [hℓ, sub_pos])))
      contDiff_unknotCurve hjs (by rw [hℓ]; simp [unknotCurve]; ring)
      (by
        rw [(hasDerivAt_unknotCurve ta).deriv, hℓ]
        simp
        nlinarith [Real.sin_sq_add_cos_sq ta]) hκa₀ rfl hjt hOao haOa
  -- the adjustments preserve the sphere and the open disc
  have hΨpD : ∀ y, Ψp y ∈ levelPoint a '' Jordan.inside (range γ) ↔
      y ∈ levelPoint a '' Jordan.inside (range γ) :=
    apply_mem_iff_of_disjoint hΨpO (fun y hy => apply_mem_of_injective hΨpi hΨpO hy)
      (Set.disjoint_left.2 fun y hy hyO => hyO.2 (hDD hy))
  have hΨqD : ∀ y, Ψq y ∈ levelPoint a '' Jordan.inside (range γ) ↔
      y ∈ levelPoint a '' Jordan.inside (range γ) :=
    apply_mem_iff_of_disjoint hΨqO (fun y hy => apply_mem_of_injective hΨqi hΨqO hy)
      (Set.disjoint_left.2 fun y hy hyO => hyO.2 (hDD hy))
  have hΨaS : ∀ y, Ψa y ∈ S ↔ y ∈ S :=
    apply_mem_iff_of_disjoint hΨaO (fun y hy => apply_mem_of_injective hΨai hΨaO hy)
      (Set.disjoint_left.2 fun y hy hyO => hyO.1.2 hy)
  have hΨaD : ∀ y, Ψa y ∈ levelPoint a '' Jordan.inside (range γ) ↔
      y ∈ levelPoint a '' Jordan.inside (range γ) := by
    intro y
    by_cases hy : y ∈ Oa
    · have key : ∀ u ∈ Oa, u ∈ levelPoint a '' Jordan.inside (range γ) ↔ u 0 = a := by
        intro u hu
        constructor
        · rintro ⟨z, -, rfl⟩
          rfl
        · exact fun h => ⟨planeCoord u, hu.2, levelPoint_planeCoord_of_eq h⟩
      rw [key _ (apply_mem_of_injective hΨai hΨaO hy), key _ hy]
      exact hΨaeq y
    · rw [hΨaO y hy]
  -- the knot
  have hΦbox : IsBoxChart S univ (Ψa ∘ (Ψq ∘ (Ψp ∘ τ₁))) :=
    ((hτ₁box.comp_left hΨps hΨpi hΨpd hΨpS fun _ _ => mem_univ _).comp_left hΨqs hΨqi hΨqd hΨqS
      fun _ _ => mem_univ _).comp_left hΨas hΨai hΨad hΨaS fun _ _ => mem_univ _
  obtain ⟨j₀, hj₀, hiso⟩ := Link.exists_comp_isotopic_of_det_pos hΦbox.contDiff
    hΦbox.injective hΦbox.det_pos unknot
  have hj₀' : ∀ t, j₀ 0 t = Ψa (Ψq (Ψp (τ₁ (unknotCurve t)))) := fun t => hj₀ 0 t
  have hmc : Continuous fun t => τ₁ (unknotCurve t) :=
    hτ₁box.contDiff.continuous.comp contDiff_unknotCurve.continuous
  -- a curve that starts far from the centre of a support stays off the support for a while
  have far : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ} {c : EuclideanSpace ℝ (Fin 3)}
      {O : Set (EuclideanSpace ℝ (Fin 3))}, Continuous f → O ⊆ Metric.ball c r →
      r < dist (f t₀) c → ∀ᶠ t in 𝓝 t₀, f t ∉ O := by
    intro f t₀ c O hf hO hdist
    have h1 : f t₀ ∈ (Metric.closedBall c r)ᶜ := fun h =>
      absurd (Metric.mem_closedBall.1 h) (not_le.2 hdist)
    filter_upwards [hf.continuousAt.eventually
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1)] with t ht hO'
    exact ht (Metric.ball_subset_closedBall (hO hO'))
  have hOpb : Op ⊆ Metric.ball (j 0 (Real.pi / 2)) r := inter_subset_left
  have hOqb : Oq ⊆ Metric.ball (j 0 (3 * Real.pi / 2)) r := inter_subset_left
  have hOab : Oa ⊆ Metric.ball (j 0 ta) r := fun y hy => hy.1.1
  refine ⟨j₀, hiso, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hΨpg, far hjs.continuous hOqb hrpq, far hjs.continuous hOab hrpa]
      with t h1 h2 h3
    rw [hj₀', h1, hΨqO _ h2, hΨaO _ h3]
  · filter_upwards [far hmc hOpb (by rw [hτ₁q, dist_comm]; exact hrpq), hΨqg,
      far hjs.continuous hOab hrqa] with t h1 h2 h3
    rw [hj₀', hΨpO _ h1, h2, hΨaO _ h3]
  · filter_upwards [far hmc hOpb (by rw [hτ₁a, dist_comm]; exact hrpa),
      far hmc hOqb (by rw [hτ₁a, dist_comm]; exact hrqa), hτ₁near, hΨag] with t h1 h2 h3 h4
    rw [hj₀', hΨpO _ h1, hΨqO _ h2, h3, h4]
  · intro t
    rw [hj₀']
    exact hΦbox.mem_iff (unknotCurve t)
  · intro t
    rw [hj₀', hΨaD, hΨqD, hΨpD]
    show Ψ₃ (Θ (τ₀ (unknotCurve t))) ∈ _ ↔ _
    rw [hΨ₃D, hΘD]
    exact hτ₀D t

end Knot
