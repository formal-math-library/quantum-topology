/-
The slide to standard position of a link which is the standard crossing in a coordinate ball.
-/
import Canon.Lemmas.Knot.SkeinTriple.Pictures
import Canon.Lemmas.Skein.Kauffman.Standardise

/-!
# Standard position of a link at a crossing in a coordinate ball

A link of `ℝ³` which is the standard crossing in an oriented coordinate ball is moved, by one
slide of `ℝ³`, to a position in which the coordinate ball is the identity chart, the vertical
column over the box of the crossing contains nothing but the crossing, and the link projects
regularly onto a plane diagram.  This is the version for links of the standard position of a
family of bands (`Skein.KauffmanSphere.exists_isSlide_standard`), with the same three slides: the
chart is made the identity, the column over the standard ball is cleared, and a tilt makes the
projection regular.

## Main results

* `Knot.eventually_eq_arc_of_norm_lt`: a link which is the standard crossing in the standard ball
  follows one of the two strands near each of its points at distance less than `2` from the
  origin.
* `Knot.exists_tilt_regular_link`: a link which is the standard crossing in the standard ball and
  has a free column is made to project regularly by a tilt.
* `Knot.exists_isSlide_standard_link`: the slide to standard position of a link which is the
  standard crossing in an oriented coordinate ball.
-/

open Set Function Metric
open scoped ContDiff Manifold Topology

open Diagram Knot.RegularProjection Skein Skein.KauffmanSphere

open Skein.BallStandard hiding E3

noncomputable section

namespace Knot

/-! ### The standard strands -/

/-- The upper strand of the standard crossing is the core of its upper band. -/
theorem overArc_eq_overStrip (t : ℝ) : overArc t = overStrip (t, 0) := by
  simp [overArc, overStrip]

/-- The lower strand of the standard crossing is the core of its lower band. -/
theorem underArc_eq_underStrip (t : ℝ) : underArc t = underStrip (t, 0) := by
  simp [underArc, underStrip]

/-- The standard crossing lies in its bands. -/
theorem crossingArcs_subset_crossingTangle : crossingArcs ⊆ crossingTangle := by
  rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by rw [h1]; norm_num, h2⟩
  · exact Or.inr ⟨by rw [h1]; norm_num, h2⟩

/-- The standard crossing with the other strand on top lies in its bands. -/
theorem oppositeArcs_subset_oppositeCrossingTangle : oppositeArcs ⊆ oppositeCrossingTangle := by
  rintro p (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by rw [h1]; norm_num, h2⟩
  · exact Or.inr ⟨by rw [h1]; norm_num, h2⟩

/-- The points of the upper strand lie on the standard crossing. -/
theorem overArc_mem_crossingArcs (t : ℝ) : overArc t ∈ crossingArcs :=
  Or.inl ⟨by simp [overArc], by simp [overArc]⟩

/-- The points of the lower strand lie on the standard crossing. -/
theorem underArc_mem_crossingArcs (t : ℝ) : underArc t ∈ crossingArcs :=
  Or.inr ⟨by simp [underArc], by simp [underArc]⟩

/-- A point of the first branch of the standard crossing is a point of the upper strand. -/
theorem eq_overArc_of_mem {p : E3} (h1 : p 1 = 0) (h2 : p 2 = hill (p 0)) : p = overArc (p 0) :=
  ext3 (by simp [overArc]) (by simp [overArc, h1]) (by simp [overArc, h2])

/-- A point of the second branch of the standard crossing is a point of the lower strand. -/
theorem eq_underArc_of_mem {p : E3} (h0 : p 0 = 0) (h2 : p 2 = -hill (p 1)) :
    p = underArc (p 1) :=
  ext3 (by simp [underArc, h0]) (by simp [underArc]) (by simp [underArc, h2])

variable {n : ℕ}

/-- The image of a link under a slide has the image set as underlying set. -/
theorem carrier_mapLink {J : E3 → E3} (hJ : IsSlide J) (K : Link 𝓘(ℝ, E3) E3 n) :
    (hJ.mapLink K).carrier = J '' K.carrier :=
  Link.carrier_map K J _ _ _

/-! ### The link inside the ball -/

/-- A link that follows a curve `σ` along an affine piece of a component follows it, with an
affine change of the parameter, near every parameter of this piece. -/
theorem eventually_eq_of_affine (K : Link 𝓘(ℝ, E3) E3 n) {σ : ℝ → E3} {i : Fin n} {a c : ℝ}
    (hc : c ≠ 0) (h : ∀ t ∈ Icc (-3 : ℝ) 3, K i (a + c * t) = σ t) {θ t : ℝ} {m : ℤ}
    (ht : |t| < 3) (hθ : a + c * t - θ = m * (2 * Real.pi)) :
    ∃ a' β : ℝ, a' ≠ 0 ∧ ∀ᶠ θ' in 𝓝 θ, K i θ' = σ (a' * θ' + β) := by
  refine ⟨c⁻¹, (m * (2 * Real.pi) - a) / c, inv_ne_zero hc, ?_⟩
  have hat : c⁻¹ * θ + (m * (2 * Real.pi) - a) / c = t := by
    field_simp
    linarith
  have hcont : Continuous fun θ' : ℝ => |c⁻¹ * θ' + (m * (2 * Real.pi) - a) / c| := by fun_prop
  have hev : ∀ᶠ θ' in 𝓝 θ, |c⁻¹ * θ' + (m * (2 * Real.pi) - a) / c| < 3 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by
      show |c⁻¹ * θ + (m * (2 * Real.pi) - a) / c| < 3
      rw [hat]
      exact ht))
  refine hev.mono fun θ' h' => ?_
  have h3 := abs_lt.1 h'
  rw [← h _ ⟨h3.1.le, h3.2.le⟩]
  have e : a + c * (c⁻¹ * θ' + (m * (2 * Real.pi) - a) / c) = θ' + m * (2 * Real.pi) := by
    field_simp
    ring
  rw [e]
  exact (((K.periodic i).int_mul m) θ').symm

/-- **The link inside the ball.**  Let `K` be a link of `ℝ³` which is the standard crossing
inside the standard ball, the two strands of the crossing being affine pieces of components of
`K`.  Near a point of `K` at distance less than `2` from the origin, `K` follows one of the two
strands of the crossing, with an affine change of the parameter. -/
theorem eventually_eq_arc_of_norm_lt (K : Link 𝓘(ℝ, E3) E3 n) {i j : Fin n} {a b c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hov : ∀ t ∈ Icc (-3 : ℝ) 3, K i (a + c * t) = overArc t)
    (hun : ∀ t ∈ Icc (-3 : ℝ) 3, K j (b + d * t) = underArc t)
    (hint : K.carrier ∩ standardBall = crossingArcs ∩ standardBall) (k : Fin n) (θ : ℝ)
    (hθ : ‖K k θ‖ < 2) :
    ∃ a' β : ℝ, a' ≠ 0 ∧
      ((∀ᶠ θ' in 𝓝 θ, K k θ' = overStrip (a' * θ' + β, 0)) ∨
        ∀ᶠ θ' in 𝓝 θ, K k θ' = underStrip (a' * θ' + β, 0)) := by
  set x : E3 := K k θ with hx
  have hxB : x ∈ standardBall := fun l =>
    (RegularProjection.abs_coord_le_norm x l).trans (by linarith)
  have hxS : x ∈ K.carrier := mem_iUnion.2 ⟨k, θ, rfl⟩
  have hmem : x ∈ crossingArcs ∩ standardBall := by
    rw [← hint]
    exact ⟨hxS, hxB⟩
  rcases hmem.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ht : |x 0| < 3 := lt_of_le_of_lt (RegularProjection.abs_coord_le_norm x 0) (by linarith)
    have heq : K i (a + c * x 0) = K k θ := by
      rw [hov _ ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩, ← hx]
      exact (eq_overArc_of_mem h1 h2).symm
    obtain ⟨rfl, m, hm⟩ := K.injective heq
    obtain ⟨a', β, ha', hev⟩ := eventually_eq_of_affine K hc hov ht hm
    exact ⟨a', β, ha', Or.inl (hev.mono fun θ' h => by rw [h, overArc_eq_overStrip])⟩
  · have ht : |x 1| < 3 := lt_of_le_of_lt (RegularProjection.abs_coord_le_norm x 1) (by linarith)
    have heq : K j (b + d * x 1) = K k θ := by
      rw [hun _ ⟨(abs_lt.1 ht).1.le, (abs_lt.1 ht).2.le⟩, ← hx]
      exact (eq_underArc_of_mem h1 h2).symm
    obtain ⟨rfl, m, hm⟩ := K.injective heq
    obtain ⟨a', β, ha', hev⟩ := eventually_eq_of_affine K hd hun ht hm
    exact ⟨a', β, ha', Or.inr (hev.mono fun θ' h => by rw [h, underArc_eq_underStrip])⟩

/-! ### Bands without width -/

/-- The components of a link of `ℝ³`, read as bands without width: `(s, t) ↦ K i (2π s)`. -/
def Link.flatBand (K : Link 𝓘(ℝ, E3) E3 n) (i : Fin n) (p : ℝ × ℝ) : E3 :=
  K i (2 * Real.pi * p.1)

theorem Link.contDiff_flatBand (K : Link 𝓘(ℝ, E3) E3 n) (i : Fin n) :
    ContDiff ℝ ∞ (K.flatBand i) :=
  (K.contDiff i).comp (contDiff_const.mul contDiff_fst)

theorem Link.flatBand_add_one (K : Link 𝓘(ℝ, E3) E3 n) (i : Fin n) (s t : ℝ) :
    K.flatBand i (s + 1, t) = K.flatBand i (s, t) := by
  show K i (2 * Real.pi * (s + 1)) = K i (2 * Real.pi * s)
  rw [mul_add, mul_one]
  exact K.periodic i _

theorem Link.flatBand_div (K : Link 𝓘(ℝ, E3) E3 n) (i : Fin n) (θ : ℝ) :
    K.flatBand i (θ / (2 * Real.pi), 0) = K i θ := by
  show K i (2 * Real.pi * (θ / (2 * Real.pi))) = K i θ
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- The heights of the points of a link of `ℝ³` are bounded. -/
theorem Link.exists_height_bound (K : Link 𝓘(ℝ, E3) E3 n) :
    ∃ M : ℝ, 0 < M ∧ ∀ i θ, |K i θ 2| ≤ M := by
  obtain ⟨M, hM, h⟩ := Skein.KauffmanSphere.exists_height_bound K.contDiff_flatBand
    K.flatBand_add_one
  refine ⟨M, hM, fun i θ => ?_⟩
  have := h i (θ / (2 * Real.pi))
  rwa [K.flatBand_div] at this

/-- Some slide of `ℝ³` fixes the part of the standard ball of height at most `3/2`, keeps the
complement of the standard ball outside the standard ball and moves the points of a given link
outside the standard ball off the column over the square of half-side `3`. -/
theorem Link.exists_isSlide_column (K : Link 𝓘(ℝ, E3) E3 n) :
    ∃ Z : E3 → E3, IsSlide Z ∧
      (∀ x : E3, |x 0| ≤ 3 → |x 1| ≤ 3 → |x 2| ≤ 3 / 2 → Z x = x) ∧
      (∀ x : E3, x ∉ standardBall → Z x ∉ standardBall) ∧
      ∀ i θ, K i θ ∈ standardBall ∨ 3 < |Z (K i θ) 0| ∨ 3 < |Z (K i θ) 1| := by
  obtain ⟨Z, hZ, hfix, hout, hcol⟩ := Skein.BallStandard.exists_isSlide_column
    K.contDiff_flatBand K.flatBand_add_one
  refine ⟨Z, hZ, hfix, hout, fun i θ => ?_⟩
  have := hcol i (θ / (2 * Real.pi))
  rwa [K.flatBand_div] at this

/-! ### Standard position: the projection -/

/-- **The projection is made regular.**  Let `K` be a link of `ℝ³` which is the standard crossing
inside the standard ball, the two strands of the crossing being affine pieces of components of
`K`, such that every point of `K` lies in the standard ball or off the column over the square
`|x₀|, |x₁| ≤ 3`.  For some short horizontal vector `w` the tilt along `w` is a slide, the tilted
link projects regularly onto a plane diagram, and its points over the square of half-side `5/2`
lie in the box of half-side `5/2`. -/
theorem exists_tilt_regular_link (K : Link 𝓘(ℝ, E3) E3 n) {i j : Fin n} {a b c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hov : ∀ t ∈ Icc (-3 : ℝ) 3, K i (a + c * t) = overArc t)
    (hun : ∀ t ∈ Icc (-3 : ℝ) 3, K j (b + d * t) = underArc t)
    (hint : K.carrier ∩ standardBall = crossingArcs ∩ standardBall)
    (hcol : ∀ k θ, K k θ ∈ standardBall ∨ 3 < |K k θ 0| ∨ 3 < |K k θ 1|) :
    ∃ w : E3, w 2 = 0 ∧ (∀ k, |w k| ≤ 1 / 10) ∧ ∃ hW : IsSlide (tilt w),
      (∃ D : PlaneDiagram n, D.IsProjectionOf (hW.mapLink K)) ∧
        ∀ k θ, |tilt w (K k θ) 0| ≤ 5 / 2 → |tilt w (K k θ) 1| ≤ 5 / 2 →
          tilt w (K k θ) ∈ crossBox := by
  obtain ⟨M, hM, hMb⟩ := K.exists_height_bound
  obtain ⟨C, hC, hslide⟩ := exists_isSlide_tilt
  have hδ : 0 < min (1 / 10) (min (1 / (2 * M)) (C / 2)) :=
    lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨w, hw2, hw0, hw1, hr1, hr2, hr3⟩ := exists_shear_regular K hδ
  have hw0b : |w 0| ≤ 1 / (2 * M) :=
    hw0.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw1b : |w 1| ≤ 1 / (2 * M) :=
    hw1.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwn : ‖w‖ ≤ C := by
    have h1 := norm_le_sum_abs w
    have h2 : |w 0| ≤ C / 2 := hw0.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : |w 1| ≤ C / 2 := hw1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hw2, abs_zero] at h1
    linarith
  have hW := hslide w hwn
  have hwk : ∀ k : Fin 3, |w k| ≤ 1 / 10 := by
    intro k
    fin_cases k
    · exact hw0.le.trans (min_le_left _ _)
    · exact hw1.le.trans (min_le_left _ _)
    · show |w 2| ≤ 1 / 10
      rw [hw2, abs_zero]
      norm_num
  -- the tilt moves a horizontal coordinate of a point of the link by at most `1/2`
  have hmove : ∀ k θ (l : Fin 3), |w l| ≤ 1 / (2 * M) →
      |K k θ l| - 1 / 2 ≤ |tilt w (K k θ) l| := by
    intro k θ l hl
    have h3 := abs_tilt_apply_sub_le w (K k θ) l
    have h4 : |K k θ 2| * |w l| ≤ M * (1 / (2 * M)) :=
      mul_le_mul (hMb k θ) hl (abs_nonneg _) hM.le
    have h5 : M * (1 / (2 * M)) = 1 / 2 := by field_simp
    have h6 := abs_sub_abs_le_abs_sub (K k θ l) (tilt w (K k θ) l)
    rw [abs_sub_comm] at h6
    linarith
  have hcore : ∀ k θ, K k θ ∈ standardBall → K k θ ∈ crossingTangle := by
    intro k θ hin
    have hmem : K k θ ∈ crossingArcs ∩ standardBall := by
      rw [← hint]
      exact ⟨mem_iUnion.2 ⟨k, θ, rfl⟩, hin⟩
    exact crossingArcs_subset_crossingTangle hmem.1
  have hin : ∀ k θ, ‖K k θ‖ < 2 → ∃ a' β : ℝ, a' ≠ 0 ∧
      ((∀ᶠ θ' in 𝓝 θ, K k θ' = overStrip (a' * θ' + β, 0)) ∨
        ∀ᶠ θ' in 𝓝 θ, K k θ' = underStrip (a' * θ' + β, 0)) :=
    fun k θ hθ => eventually_eq_arc_of_norm_lt K hc hd hov hun hint k θ hθ
  have hout : ∀ k θ, 19 / 10 ≤ ‖K k θ‖ →
      19 / 10 ≤ max |hW.mapLink K k θ 0| |hW.mapLink K k θ 1| := by
    intro k θ hθ
    rw [hW.mapLink_apply]
    rcases hcol k θ with hball | hfar | hfar
    · have hT := hcore k θ hball
      rw [tilt_of_mem_crossingTangle w hT]
      rcases lt_or_ge ‖K k θ‖ 2 with hlt | hge
      · obtain ⟨a', β, -, hc'⟩ := hin k θ hlt
        rcases hc' with hc' | hc'
        · have e : K k θ = overStrip (a' * θ + β, 0) := hc'.self_of_nhds
          have hn := norm_sq_overStrip (a' * θ + β)
          rw [← e] at hn
          have ht := le_abs_of_le_norm_sq hθ hn
          rw [e, overStrip_apply_zero]
          exact le_max_of_le_left ht
        · have e : K k θ = underStrip (a' * θ + β, 0) := hc'.self_of_nhds
          have hn := norm_sq_underStrip (a' * θ + β)
          rw [← e] at hn
          have ht := le_abs_of_le_norm_sq hθ hn
          rw [e, underStrip_apply_one]
          exact le_max_of_le_right ht
      · exact le_max_abs_of_mem_crossingTangle hT hge
    · have := hmove k θ 0 hw0b
      exact le_max_of_le_left (by linarith)
    · have := hmove k θ 1 hw1b
      exact le_max_of_le_right (by linarith)
  obtain ⟨D, hD⟩ := exists_isProjectionOf_tilt K (hW.mapLink K) (fun _ _ => rfl) hr1 hr2 hr3 hin
    hout
  refine ⟨w, hw2, hwk, hW, ⟨D, hD⟩, fun k θ h0 h1 => ?_⟩
  rcases hcol k θ with hball | hfar | hfar
  · have hT := hcore k θ hball
    rw [tilt_of_mem_crossingTangle w hT] at h0 h1 ⊢
    intro l
    fin_cases l
    · exact h0
    · exact h1
    · exact (abs_apply_two_le_of_mem_crossingTangle hT).trans (by norm_num)
  · have := hmove k θ 0 hw0b
    linarith
  · have := hmove k θ 1 hw1b
    linarith

/-! ### Standard position -/

/-- **The slide to standard position.**  Let `K` be a link of `ℝ³` which is the standard crossing
in an oriented coordinate ball `φ`, the two strands of the crossing being affine pieces of
components of `K`.  Some slide `J` of `ℝ³` undoes the chart on the standard crossing, on the
crossing with the other strand on top and on the points of height `0` of the standard ball, sends
the complement of the coordinate ball outside the box of half-side `5/2` and the points of `K`
outside the coordinate ball off the column over the shadow square of the box, and makes the
projection regular: the link `J ∘ K` projects onto a plane diagram. -/
theorem exists_isSlide_standard_link {φ : E3 → E3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) (K : Link 𝓘(ℝ, E3) E3 n)
    {i j : Fin n} {a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hov : ∀ t ∈ Icc (-3 : ℝ) 3, K i (a + c * t) = φ (overArc t))
    (hun : ∀ t ∈ Icc (-3 : ℝ) 3, K j (b + d * t) = φ (underArc t))
    (hp : K.carrier ∩ φ '' standardBall = φ '' (crossingArcs ∩ standardBall)) :
    ∃ (J : E3 → E3) (hJ : IsSlide J),
      (∀ p ∈ standardBall, p ∈ crossingArcs ∪ oppositeArcs ∪ {q : E3 | q 2 = 0} → J (φ p) = p) ∧
      (∀ y, y ∉ φ '' standardBall → J y ∉ crossBox) ∧
      (∀ k θ, K k θ ∉ φ '' standardBall → 5 / 2 < |J (K k θ) 0| ∨ 5 / 2 < |J (K k θ) 1|) ∧
      ∃ D : PlaneDiagram n, D.IsProjectionOf (hJ.mapLink K) := by
  -- the chart becomes the identity
  obtain ⟨J₁, hJ₁, hJφ⟩ := exists_isSlide_comp_eq hφ
  have hJ₁out : ∀ y, y ∉ φ '' standardBall → J₁ y ∉ standardBall := fun y hy hin =>
    hy ⟨J₁ y, hin, hJ₁.2.1 (hJφ _ hin)⟩
  set K₁ := hJ₁.mapLink K with hK₁
  have hov₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K₁ i (a + c * t) = overArc t := fun t ht => by
    rw [hK₁, hJ₁.mapLink_apply, hov t ht, hJφ _ (overArc_mem_standardBall ht)]
  have hun₁ : ∀ t ∈ Icc (-3 : ℝ) 3, K₁ j (b + d * t) = underArc t := fun t ht => by
    rw [hK₁, hJ₁.mapLink_apply, hun t ht, hJφ _ (underArc_mem_standardBall ht)]
  have hint₁ : K₁.carrier ∩ standardBall = crossingArcs ∩ standardBall := by
    rw [hK₁, carrier_mapLink hJ₁]
    exact image_inter_of_chart hJ₁.2.1 hJφ hp
  -- the column over the standard ball is freed
  obtain ⟨Z, hZ, hZfix, hZout, hZcol⟩ := K₁.exists_isSlide_column
  have hZp : ∀ x ∈ crossingArcs ∩ standardBall, Z x = x := fun x hx =>
    hZfix x (hx.2 0) (hx.2 1) ((abs_apply_two_le_of_mem_crossingTangle
      (crossingArcs_subset_crossingTangle hx.1)).trans (by norm_num))
  set K₂ := hZ.mapLink K₁ with hK₂
  have hint₂ : K₂.carrier ∩ standardBall = crossingArcs ∩ standardBall := by
    rw [hK₂, carrier_mapLink hZ]
    exact image_inter_of_fix (Subset.refl _) hZp hZout hint₁
  have hov₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K₂ i (a + c * t) = overArc t := fun t ht => by
    rw [hK₂, hZ.mapLink_apply, hov₁ t ht]
    exact hZp _ ⟨overArc_mem_crossingArcs t, overArc_mem_standardBall ht⟩
  have hun₂ : ∀ t ∈ Icc (-3 : ℝ) 3, K₂ j (b + d * t) = underArc t := fun t ht => by
    rw [hK₂, hZ.mapLink_apply, hun₁ t ht]
    exact hZp _ ⟨underArc_mem_crossingArcs t, underArc_mem_standardBall ht⟩
  have hcol₂ : ∀ k θ, K₂ k θ ∈ standardBall ∨ 3 < |K₂ k θ 0| ∨ 3 < |K₂ k θ 1| := by
    intro k θ
    rcases hZcol k θ with hin | hout
    · left
      have hmem : K₁ k θ ∈ crossingArcs ∩ standardBall := by
        rw [← hint₁]
        exact ⟨mem_iUnion.2 ⟨k, θ, rfl⟩, hin⟩
      rw [hK₂, hZ.mapLink_apply, hZp _ hmem]
      exact hin
    · exact Or.inr hout
  -- the projection is made regular
  obtain ⟨w, hw2, hwk, hW, ⟨D, hD⟩, hcol'⟩ :=
    exists_tilt_regular_link K₂ hc hd hov₂ hun₂ hint₂ hcol₂
  refine ⟨tilt w ∘ Z ∘ J₁, hW.comp (hZ.comp hJ₁), fun p hpB hpT => ?_, fun y hy => ?_,
    fun k θ hy => ?_, D, ?_⟩
  · show tilt w (Z (J₁ (φ p))) = p
    rw [hJφ p hpB]
    rcases hpT with (hT | hT) | hT
    · rw [hZp p ⟨hT, hpB⟩]
      exact tilt_of_mem_crossingTangle w (crossingArcs_subset_crossingTangle hT)
    · have hT' := oppositeArcs_subset_oppositeCrossingTangle hT
      rw [hZfix p (hpB 0) (hpB 1)
        ((abs_apply_two_le_of_mem_oppositeCrossingTangle hT').trans (by norm_num))]
      exact tilt_of_mem_oppositeCrossingTangle w hT'
    · have hT' : p 2 = 0 := hT
      rw [hZfix p (hpB 0) (hpB 1) (by rw [hT']; norm_num)]
      exact tilt_of_apply_two_eq_zero w hT'
  · exact tilt_notMem_crossBox hw2 hwk (hZout _ (hJ₁out y hy))
  · have hout : tilt w (K₂ k θ) ∉ crossBox :=
      tilt_notMem_crossBox hw2 hwk (hZout _ (hJ₁out _ hy))
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hout (hcol' k θ hcon.1 hcon.2)
  · exact hD

end Knot
