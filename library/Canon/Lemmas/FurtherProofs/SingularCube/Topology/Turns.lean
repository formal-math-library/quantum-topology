/-
The darts of a link diagram and the ends of the strands in the balls at its crossings.
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.FurtherProofs.SingularCube.Corners
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ChartColours
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Passage

/-!
# The darts of a diagram in the charts at its crossings

Each dart of a marked diagram is one of the four ends of the strands in the ball of its crossing.
The four darts of a crossing are these ends in their order.

## Main definitions and results

* `FurtherProofs.SingularCube.IsMarkedSystem`: charts at the crossings of a marked diagram.
* `FurtherProofs.SingularCube.IsTurn`: the darts as ends of the strands in the balls.
* `FurtherProofs.SingularCube.IsMarkedSystem.exists_isTurn`: the darts are the ends of the
  strands.
-/

open Set Filter Topology Metric Diagram
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The chart of the plane is one-to-one. -/
theorem IsColumnChart.injective_planeChart
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsColumnChart φ) :
    Function.Injective (planeChart φ) := by
  intro p p' h
  obtain ⟨a, ha, hsh⟩ := hφ.exists_shift
  have h1 : φ (!₂[0, p.1, p.2] + ((φ !₂[0, p'.1, p'.2] 2 - φ !₂[0, p.1, p.2] 2) / a) •
      EuclideanSpace.single 0 1) = φ !₂[0, p'.1, p'.2] := by
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · refine (hφ.vertProj_apply _).trans (Eq.trans ?_ h)
      simp
    · rw [hsh]
      simp
      field_simp
      ring
  have h2 := hφ.injective h1
  refine Prod.ext ?_ ?_
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h2
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h2

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The ends of the arcs of the picture in the ball. -/
theorem pictureArc_end {e s : ℝ} (he : e ^ 2 = 1) (hs : s ^ 2 = 1) :
    pictureArc e (s * (√3)⁻¹) = (√3)⁻¹ • !₂[e, e * s, s] := by
  set q : EuclideanSpace ℝ (Fin 3) := (√3)⁻¹ • !₂[e, e * s, s] with hq
  have h3 : ((√3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h0 : q 0 = (√3)⁻¹ * e := rfl
  have h1 : q 1 = (√3)⁻¹ * (e * s) := rfl
  have h2 : q 2 = (√3)⁻¹ * s := rfl
  have hn : ‖q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, mul_pow, he, hs, h3]
    norm_num
  have hr : IsRayPoint q := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [h0, h1, mul_pow, he, hs, mul_one]
    · simp only [h0, h2, mul_pow, he, hs]
    · rw [h0, h1, h2, show (√3)⁻¹ * e * ((√3)⁻¹ * (e * s)) * ((√3)⁻¹ * s) =
        (√3)⁻¹ ^ 3 * (e ^ 2 * s ^ 2) by ring, he, hs]
      positivity
  have hl : q ∈ longArcs := (ballEquation_eq_zero_iff_ray (by rw [hn]; norm_num)).2 hr
  have h4 := eq_pictureArc hl he (by
    rw [h0, mul_left_comm, ← sq, he]
    positivity)
  rw [h4, h2, mul_comm]

namespace IsPassage

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b e ε t : ℝ} (h : IsPassage φ γ a b e ε)
  (hφ : Function.Injective φ)
include h hφ

/-- In the chart a passage runs along its arc. -/
theorem chartCurve_eq (ht : t ∈ Icc a b) :
    chartCurve φ γ t = pictureArc e (chartCurve φ γ t 2) := by
  conv_lhs => rw [chartCurve, h.apply_eq t ht]
  exact Function.leftInverse_invFun hφ _

/-- The direction of a passage in the plane. -/
theorem deriv_one (ht : t ∈ Ioo a b) :
    deriv (chartCurve φ γ) t 1 = e * deriv (chartCurve φ γ) t 2 := by
  have hc : ∀ k, HasDerivAt (fun u => chartCurve φ γ u k) (deriv (chartCurve φ γ) t k) t :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (h.differentiableAt t (Ioo_subset_Icc_self ht)).hasDerivAt
  refine (hc 1).unique (((hc 2).const_mul e).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu using congrArg
    (fun x : EuclideanSpace ℝ (Fin 3) => x 1) (h.chartCurve_eq hφ (Ioo_subset_Icc_self hu))

end IsPassage

/-- The maps `φ i` are charts at the crossings of the diagram `D` of the link `K`, marked by the
code `(P, o)`. -/
structure IsMarkedSystem {P : PD} (o : P.Orientation) (D : PlaneDiagram n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (comp : P.Dart → Fin n) (par : P.Dart → ℝ)
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isProjectionOf : D.IsProjectionOf K
  isChartSystem : IsChartSystem K φ
  isMarking : P.IsMarking o D comp par
  vertProj_zero : ∀ i, vertProj (φ i 0) = D (comp (i, 0)) (par (i, 0))

/-- The point on the sphere of its crossing at which a dart leaves the ball, where the dart of
number `turn c` at the crossing `c` is the end `0` of the upper strand. -/
def cornerPoint {P : PD} (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (turn : P.Crossing → ZMod 4) (d : P.Dart) : EuclideanSpace ℝ (Fin 3) :=
  φ d.1 (cornerVertex (d.2 - turn d.1))

/-- The dart of number `turn c` at the crossing `c` is the end `0` of the upper strand in the ball,
and the link leaves the ball or enters it at the points of the darts. -/
structure IsTurn {P : PD} (o : P.Orientation)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (comp : P.Dart → Fin n) (par : P.Dart → ℝ)
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (turn : P.Crossing → ZMod 4) : Prop where
  isOver_iff : ∀ d, P.isOver d = true ↔ d.2 - turn d.1 = 0 ∨ d.2 - turn d.1 = 2
  exists_isPassage : ∀ d, ∃ a b e ε, par d ∈ Ioo a b ∧ IsPassage (φ d.1) (K (comp d)) a b e ε ∧
    K (comp d) (if o.out d then b else a) = cornerPoint φ turn d

namespace IsMarkedSystem

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (h : IsMarkedSystem o D K comp par φ)
include h

/-- **The crossings on a passage.**  On a passage through a ball the link is over a crossing exactly
when it is over the centre of the ball. -/
theorem mem_crossings_iff {i : Fin n} {c : P.Crossing} {a b e ε : ℝ}
    (hp : IsPassage (φ c) (K i) a b e ε) {t : ℝ} (ht : t ∈ Icc a b) :
    D i t ∈ D.crossings ↔ chartCurve (φ c) (K i) t 2 = 0 := by
  have hc := h.isChartSystem.isCrossingChart c
  have h0 : D i t = planeChart (φ c) (e * chartCurve (φ c) (K i) t 2,
      chartCurve (φ c) (K i) t 2) := by
    rw [h.isProjectionOf.1, hp.apply_eq t ht, hc.vertProj_apply]
    rfl
  constructor
  · intro h1
    obtain ⟨c', -, h2⟩ := h.isMarking.2.2.2.2.1.surjOn h1
    have h3 : vertProj (φ c' 0) = vertProj (φ c (pictureArc e (chartCurve (φ c) (K i) t 2))) := by
      rw [h.vertProj_zero, ← hp.apply_eq t ht, ← h.isProjectionOf.1]
      exact h2
    obtain rfl := h.isChartSystem.eq_of_vertProj _ _ _ _ h3
    rw [hc.vertProj_apply, hc.vertProj_apply] at h3
    exact (congrArg Prod.snd (hc.injective_planeChart h3)).symm
  · intro h1
    have h2 := h.vertProj_zero c
    rw [hc.vertProj_apply] at h2
    rw [h0, h1, mul_zero, show ((0 : ℝ), (0 : ℝ)) = ((0 : EuclideanSpace ℝ (Fin 3)) 1,
      (0 : EuclideanSpace ℝ (Fin 3)) 2) from rfl, h2]
    exact h.isMarking.mem_crossings (c, 0)

/-- Each dart lies on a passage through the ball of its crossing. -/
theorem exists_isPassage (d : P.Dart) :
    ∃ a b e ε, par d ∈ Ioo a b ∧ IsPassage (φ d.1) (K (comp d)) a b e ε ∧
      chartCurve (φ d.1) (K (comp d)) (par d) 2 = 0 := by
  have hc := h.isChartSystem.isCrossingChart d.1
  obtain ⟨q, hq, hq0, hK⟩ := hc.exists_mem_longArcs h.isProjectionOf (i := comp d) (t := par d)
    (p := (0, 0)) (by
      rw [h.isMarking.apply_dart_eq, ← h.vertProj_zero, hc.vertProj_apply]
      rfl)
  rw [Prod.mk.injEq] at hq0
  have h1 : ‖q‖ ≤ 1 := (norm_le_one_iff_of_mem_longArcs hq).2 (by rw [hq0.2, abs_zero]; positivity)
  have h2 : ‖q‖ < 1 := h1.lt_of_ne fun h2 => by
    have h3 := abs_eq_of_norm_eq_one hq h2
    rw [hq0.2, abs_zero] at h3
    exact (show (0 : ℝ) < (√3)⁻¹ by positivity).ne h3
  obtain ⟨a, b, e, ε, ht, hp⟩ := hc.exists_isPassage (i := comp d) (s := par d)
    ⟨q, mem_ball_zero_iff.2 h2, hK.symm⟩
  refine ⟨a, b, e, ε, ht, hp, ?_⟩
  rw [chartCurve, hK, Function.leftInverse_invFun hc.injective]
  exact hq0.2

/-- The two strands of a crossing are its two arcs, the higher one first, and their directions
form a positive pair exactly when the code says so. -/
theorem sign_eq {c : P.Crossing} {a₀ b₀ e₀ ε₀ a₁ b₁ e₁ ε₁ : ℝ} (ht₀ : par (c, 0) ∈ Ioo a₀ b₀)
    (hp₀ : IsPassage (φ c) (K (comp (c, 0))) a₀ b₀ e₀ ε₀)
    (hz₀ : chartCurve (φ c) (K (comp (c, 0))) (par (c, 0)) 2 = 0)
    (ht₁ : par (c, 1) ∈ Ioo a₁ b₁) (hp₁ : IsPassage (φ c) (K (comp (c, 1))) a₁ b₁ e₁ ε₁)
    (hz₁ : chartCurve (φ c) (K (comp (c, 1))) (par (c, 1)) 2 = 0) :
    e₁ = -e₀ ∧ (P.oddOver c = true ↔ e₀ = -1) ∧
      (o.out (c, 0) = o.out (c, 1) ↔ 0 < e₀ * ε₀ * ε₁) := by
  have hc := h.isChartSystem.isCrossingChart c
  obtain ⟨a, ha, hsh⟩ := hc.exists_shift
  have hM := h.isMarking
  have hK₀ : K (comp (c, 0)) (par (c, 0)) = φ c (pictureArc e₀ 0) := by
    rw [hp₀.apply_eq _ (Ioo_subset_Icc_self ht₀), hz₀]
  have hK₁ : K (comp (c, 1)) (par (c, 1)) = φ c (pictureArc e₁ 0) := by
    rw [hp₁.apply_eq _ (Ioo_subset_Icc_self ht₁), hz₁]
  have hne : e₀ ≠ e₁ := fun he => (hM.2.1 c).2 (K.injective (by rw [hK₀, hK₁, he]))
  have he : e₁ = -e₀ := by
    rcases sq_eq_one_iff.1 hp₀.sq_arc with h0 | h0 <;>
      rcases sq_eq_one_iff.1 hp₁.sq_arc with h1 | h1 <;> rw [h0, h1] at hne ⊢ <;> simp at hne ⊢
  have hz : ∀ e, φ c (pictureArc e 0) 2 = φ c 0 2 + a * (e * pictureHeight 0) := fun e => by
    have h1 : pictureArc e 0 = 0 + (e * pictureHeight 0) • EuclideanSpace.single 0 1 := by
      ext k
      fin_cases k <;> simp [pictureArc]
    rw [h1, hsh]
    simp
  refine ⟨he, ?_, ?_⟩
  · rw [hM.2.2.1, h.isProjectionOf.2 _ _ _ _ (hM.2.1 c).1.symm fun h1 => (hM.2.1 c).2 h1.symm,
      hK₀, hK₁, hz, hz, add_lt_add_iff_left, mul_lt_mul_iff_right₀ ha,
      mul_lt_mul_iff_left₀ (pictureHeight_pos 0), he]
    rcases sq_eq_one_iff.1 hp₀.sq_arc with h0 | h0 <;> rw [h0] <;> norm_num
  · obtain ⟨A, -, hA, κ, hκ, hdet⟩ := hc.exists_hasStrictFDerivAt_planeChart (0, 0)
    have hD : ∀ {i t a b e ε}, IsPassage (φ c) (K i) a b e ε → t ∈ Ioo a b →
        chartCurve (φ c) (K i) t 2 = 0 → deriv (D i) t =
          A (e * deriv (chartCurve (φ c) (K i)) t 2, deriv (chartCurve (φ c) (K i)) t 2) := by
      intro i t a b e ε hp ht hz
      have hr : K i t ∈ range (φ c) := by
        rw [hp.apply_eq t (Ioo_subset_Icc_self ht)]
        exact mem_range_self _
      rw [funext (h.isProjectionOf.1 i),
        deriv_vertProj_comp ((K.contDiff i).differentiable (by simp) t),
        ← hc.fderiv_deriv_chartCurve (K.contDiff i) hr, hA _ _ ?_, hp.deriv_one hc.injective ht]
      have h1 := hp.chartCurve_eq hc.injective (Ioo_subset_Icc_self ht)
      rw [hz] at h1
      rw [h1]
      exact Prod.ext (mul_zero e) rfl
    have h₀ := hp₀.deriv_pos _ (Ioo_subset_Icc_self ht₀)
    have h₁ := hp₁.deriv_pos _ (Ioo_subset_Icc_self ht₁)
    rw [hM.2.2.2.1, hD hp₀ ht₀ hz₀, hD hp₁ ht₁ hz₁, hdet, he]
    set w₀ := deriv (chartCurve (φ c) (K (comp (c, 0)))) (par (c, 0)) 2
    set w₁ := deriv (chartCurve (φ c) (K (comp (c, 1)))) (par (c, 1)) 2
    rw [show κ * (e₀ * w₀ * w₁ - w₀ * (-e₀ * w₁)) =
      e₀ * ε₀ * ε₁ * (2 * κ * ((ε₀ * w₀) * (ε₁ * w₁))) by
        linear_combination (-2 * κ * e₀ * w₀ * w₁) * hp₀.sq_direction -
          2 * κ * e₀ * w₀ * w₁ * ε₀ ^ 2 * hp₁.sq_direction]
    exact mul_pos_iff_of_pos_right (by positivity)

/-- **The darts are the ends of the strands.**  In the ball of its crossing each dart is one of the
four ends of the strands, counterclockwise, and the link leaves the ball there or enters it. -/
theorem exists_isTurn : ∃ turn, IsTurn o K comp par φ turn := by
  suffices H : ∀ c, ∃ t : ZMod 4, ∀ k, (P.isOver (c, k) = true ↔ k - t = 0 ∨ k - t = 2) ∧
      ∃ a b e ε, par (c, k) ∈ Ioo a b ∧ IsPassage (φ c) (K (comp (c, k))) a b e ε ∧
        K (comp (c, k)) (if o.out (c, k) then b else a) = φ c (cornerVertex (k - t)) by
    choose turn hturn using H
    exact ⟨turn, fun d => (hturn d.1 d.2).1, fun d => (hturn d.1 d.2).2⟩
  intro c
  have hM := h.isMarking
  obtain ⟨a₀, b₀, e₀, ε₀, ht₀, hp₀, hz₀⟩ := h.exists_isPassage (c, 0)
  obtain ⟨a₁, b₁, e₁, ε₁, ht₁, hp₁, hz₁⟩ := h.exists_isPassage (c, 1)
  obtain ⟨he, hover, hout⟩ := h.sign_eq ht₀ hp₀ hz₀ ht₁ hp₁ hz₁
  have hend : ∀ {i a b e ε t}, IsPassage (φ c) (K i) a b e ε → t ∈ Ioo a b → ∀ x : Bool,
      K i (if x then b else a) =
        φ c ((√3)⁻¹ • !₂[e, e * ((if x then 1 else -1) * ε), (if x then 1 else -1) * ε]) := by
    intro i a b e ε t hp ht x
    rw [← pictureArc_end hp.sq_arc (by cases x <;> simp [hp.sq_direction])]
    cases x
    · simpa using hp.apply_left (ht.1.trans ht.2).le
    · simpa using hp.apply_right (ht.1.trans ht.2).le
  have ho2 := o.out_opp (c, 0)
  have ho3 := o.out_opp (c, 1)
  have hs : (if o.out (c, 1) then 1 else -1) * ε₁ =
      e₀ * ((if o.out (c, 0) then 1 else -1) * ε₀) := by
    revert hout
    generalize o.out (c, 0) = x
    generalize o.out (c, 1) = y
    rcases sq_eq_one_iff.1 hp₀.sq_arc with h0 | h0 <;>
    rcases sq_eq_one_iff.1 hp₀.sq_direction with h1 | h1 <;>
    rcases sq_eq_one_iff.1 hp₁.sq_direction with h2 | h2 <;>
    cases x <;> cases y <;> rw [h0, h1, h2] <;> norm_num
  set s₀ := (if o.out (c, 0) then 1 else -1) * ε₀ with hs₀
  let E : ZMod 4 → ℝ → ℝ → Prop := fun k e s => (P.isOver (c, k) = true ↔ e = 1) ∧
    ∃ a b ε, par (c, k) ∈ Ioo a b ∧ IsPassage (φ c) (K (comp (c, k))) a b e ε ∧
      (if o.out (c, k) then 1 else -1) * ε = s
  have hrot : ∀ k, P.isOver (c, k + 1) = !P.isOver (c, k) := P.isOver_rot c
  have hE1 : E 1 (-e₀) (e₀ * s₀) := by
    refine ⟨hover.trans ?_, a₁, b₁, ε₁, ht₁, he ▸ hp₁, hs⟩
    rw [neg_eq_iff_eq_neg]
  have hE0 : E 0 e₀ s₀ := by
    refine ⟨?_, a₀, b₀, ε₀, ht₀, hp₀, rfl⟩
    have h1 := hrot 0
    have h2 := hE1.1
    rw [zero_add] at h1
    rw [h1, Bool.not_eq_true', ← Bool.not_eq_true, not_iff_comm] at h2
    rw [← h2]
    rcases sq_eq_one_iff.1 hp₀.sq_arc with h0 | h0 <;> rw [h0] <;> norm_num
  have hopp : ∀ {k e s}, E k e s → E (k + 2) e (-s) := by
    rintro k e s ⟨h0, a, b, ε, ht, hp, hK⟩
    obtain ⟨h1, h2⟩ := hM.1 (c, k)
    have h3 := o.out_opp (c, k)
    simp only [PD.opp] at h1 h2 h3
    refine ⟨?_, a, b, ε, h2 ▸ ht, h1 ▸ hp, ?_⟩
    · rw [← h0, show k + 2 = k + 1 + 1 by ring, hrot, hrot, Bool.not_not]
    · rw [h3, ← hK]
      cases o.out (c, k) <;> simp
  have hv : ∀ {e s : ℝ} {k t : ZMod 4}, E k e s → (e = 1 ∧ s = 1 ∧ k = t ∨
      e = -1 ∧ s = 1 ∧ k = t + 1 ∨ e = 1 ∧ s = -1 ∧ k = t + 2 ∨ e = -1 ∧ s = -1 ∧ k = t + 3) →
      (P.isOver (c, k) = true ↔ k - t = 0 ∨ k - t = 2) ∧
        ∃ a b e ε, par (c, k) ∈ Ioo a b ∧ IsPassage (φ c) (K (comp (c, k))) a b e ε ∧
          K (comp (c, k)) (if o.out (c, k) then b else a) = φ c (cornerVertex (k - t)) := by
    rintro e s k t ⟨h0, a, b, ε, h1, h2, hε⟩ hk
    have h3 := hend h2 h1 (o.out (c, k))
    rw [hε] at h3
    rw [h0]
    have h4 : (e = 1 ↔ k - t = 0 ∨ k - t = 2) ∧
        (√3)⁻¹ • !₂[e, e * s, s] = cornerVertex (k - t) := by
      rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [sub_self]
        simp [cornerVertex, Knot.tetraVertex]
      all_goals
        rw [add_sub_cancel_left]
        refine ⟨?_, by simp [cornerVertex, Knot.tetraVertex]⟩
      · exact iff_of_false (by norm_num) (by decide)
      · exact iff_of_true rfl (by decide)
      · exact iff_of_false (by norm_num) (by decide)
    exact ⟨h4.1, a, b, e, ε, h1, h2, h3.trans (by rw [h4.2])⟩
  have hs₀2 : s₀ ^ 2 = 1 := by
    rw [hs₀, mul_pow, hp₀.sq_direction]
    split <;> norm_num
  have hcases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 0 + 2 ∨ k = 1 + 2 := by decide
  rcases sq_eq_one_iff.1 hp₀.sq_arc with h0 | h0 <;>
  rcases sq_eq_one_iff.1 hs₀2 with h1 | h1 <;>
  rw [h0, h1] at hE0 hE1 <;> norm_num at hE1
  · refine ⟨0, fun k => ?_⟩
    rcases hcases k with rfl | rfl | rfl | rfl
    exacts [hv hE0 (by simp), hv hE1 (by simp), hv (hopp hE0) (by simp),
      hv (hopp hE1) (by norm_num)]
  · refine ⟨2, fun k => ?_⟩
    rcases hcases k with rfl | rfl | rfl | rfl
    exacts [hv hE0 (by norm_num; rfl), hv hE1 (by norm_num; rfl), hv (hopp hE0) (by simp),
      hv (hopp hE1) (by norm_num)]
  · refine ⟨3, fun k => ?_⟩
    rcases hcases k with rfl | rfl | rfl | rfl
    exacts [hv hE0 (by norm_num; rfl), hv hE1 (by norm_num; rfl), hv (hopp hE0) (by norm_num; rfl),
      hv (hopp hE1) (by norm_num)]
  · refine ⟨1, fun k => ?_⟩
    rcases hcases k with rfl | rfl | rfl | rfl
    exacts [hv hE0 (by norm_num; rfl), hv hE1 (by simp), hv (hopp hE0) (by norm_num),
      hv (hopp hE1) (by norm_num)]

end IsMarkedSystem

end FurtherProofs.SingularCube
