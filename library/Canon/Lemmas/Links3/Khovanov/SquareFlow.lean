/-
Curves in the half-plane as maps of the flow category of the square.
-/
import Canon.Lemmas.Analysis.Calculus.AlongConvex
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.KhovanovFlow.Dropped
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronSpan
import Canon.StatementNotions.FlowFraming
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Curves in the half-plane as maps of the flow category of the square

The longest morphisms of the flow category of the square form a segment. A curve in the half-plane
`ℝ × ℝ₊` from the line `r = 0` to itself gives a point of the half-plane for each of them. The two
morphisms at the ends are composites, and the ends of the curve belong to their second factors.

## Main definition

* `Published3.SquareFlow.curve a c`: the points that belong to the curve `t ↦ (a(t), c(t))`.

## Main results

* `Published3.SquareFlow.curve_comp`, `Published3.SquareFlow.curve_eq_zero_iff`: the rules of a
  neat immersion.
* `Published3.fderiv_eq_of_mem_vectorSpan`: the derivative of a function on a convex set in the
  directions along the set is determined by its values on the set.
-/

open CategoryTheory Finset StatementNotions StatementNotions.FlowCategory
open scoped ContDiff

namespace Published3

/-- Two functions that agree on a convex set have the same derivatives along it. -/
theorem fderiv_eq_of_mem_vectorSpan {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {C : Set E} (hC : Convex ℝ C) {f g : E → G} {p : E}
    (hp : p ∈ C) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h : C.EqOn f g)
    {τ : E} (hτ : τ ∈ vectorSpan ℝ C) : fderiv ℝ f p τ = fderiv ℝ g p τ :=
  fderiv_eq_of_eventuallyEq_convex hC hp hf hg h.eventuallyEq_nhdsWithin hτ

namespace SquareFlow

/-- The point `(s, r)` of the half-plane `ℝ × ℝ₊`. -/
noncomputable def vec (s r : ℝ) : FlowSpace ![1, 0] :=
  s • EuclideanSpace.single (.inr ⟨0, (0 : Fin 1)⟩) 1 + r • EuclideanSpace.single (.inl 1) 1

theorem eq_mk (k : Σ i : Fin 2, Fin (![1, 0] i)) : k = ⟨0, (0 : Fin 1)⟩ := by
  obtain ⟨i, k⟩ := k
  fin_cases i
  · exact congrArg (Sigma.mk (β := fun i : Fin 2 => Fin (![1, 0] i)) 0)
      (Subsingleton.elim (α := Fin 1) k 0)
  · exact (k : Fin 0).elim0

theorem vec_inr (s r : ℝ) (k : Σ i : Fin 2, Fin (![1, 0] i)) : vec s r (.inr k) = s := by
  rw [eq_mk k]
  simp [vec]

theorem vec_one (s r : ℝ) : vec s r (.inl 1) = r := by
  simp [vec]

theorem vec_zero (s r : ℝ) : vec s r (.inl 0) = 0 := by
  simp [vec]

/-- The time at which a curve passes through the point of a morphism: between `-1` and `1` on the
segment of the longest morphisms, and `-1` or `1` for the morphisms along the last edges. -/
noncomputable def time {x y : CubeFlowCategory.{0} 2} (f : x ⟶ y) : ℝ :=
  (2 * x.vertex.weight - 3) * (f.2.1 0 - f.2.1 1)

/-- The points of the half-plane that belong to the curve `t ↦ (a(t), c(t))`. -/
noncomputable def curve (a c : ℝ → ℝ) : PointMap (pointDiagram.{0} 2) ![1, 0] := fun x y f =>
  vec (if y.vertex.weight = 0 ∧ x.vertex.weight ≠ 0 then a (time f) else 0)
    (if y.vertex.weight = 0 ∧ x.vertex.weight = 2 then c (time f) else 0)

/-- The function `1 - t²` is positive between its zeros `-1` and `1`. -/
theorem one_sub_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 - t ^ 2 ∧ (1 - t ^ 2 = 0 ↔ |t| = 1) := by
  refine ⟨by nlinarith [ht.1, ht.2], ?_⟩
  rw [sub_eq_zero, eq_comm, sq_eq_one_iff, abs_eq zero_le_one]

theorem deriv_one_sub_sq (t : ℝ) : deriv (fun t : ℝ => 1 - t ^ 2) t = -(2 * t) := by
  simp

theorem deriv_cubic (t : ℝ) : deriv (fun t : ℝ => 3 * t - t ^ 3) t = 3 - 3 * t ^ 2 := by
  have h : HasDerivAt (fun t : ℝ => 3 * t - t ^ 3) (3 * 1 - (3 : ℕ) * t ^ (3 - 1)) t :=
    ((hasDerivAt_id t).const_mul 3).sub (hasDerivAt_pow 3 t)
  rw [h.deriv]
  norm_num

variable {x y z : CubeFlowCategory.{0} 2}

theorem dropped_eq_univ (f : x ⟶ y) (hx : x.vertex.weight = 2) (hy : y.vertex.weight = 0) :
    dropped x.vertex y.vertex = univ := by
  refine (card_eq_iff_eq_univ _).1 ?_
  have h := card_dropped_add_weight f.1.1
  rw [Fintype.card_fin]
  omega

theorem mem_univ (f : x ⟶ y) (hx : x.vertex.weight = 2) (hy : y.vertex.weight = 0) :
    (f.2 : Fin 2 → ℝ) ∈ permutohedron univ :=
  (Set.ext_iff.1 (congrArg permutohedron (dropped_eq_univ f hx hy)) _).1 f.2.2

theorem add_eq_three {p : Fin 2 → ℝ} (hp : p ∈ permutohedron univ) : p 0 + p 1 = 3 := by
  have h := hp.2.1
  rw [Fin.sum_univ_two, card_univ, Fintype.card_fin] at h
  norm_num at h
  exact h

theorem one_le_apply {p : Fin 2 → ℝ} (hp : p ∈ permutohedron univ) (i : Fin 2) : 1 ≤ p i := by
  have h := hp.2.2 {i} (subset_univ _)
  rw [sum_singleton, card_singleton] at h
  norm_num at h
  exact h

theorem time_eq (f : x ⟶ y) (hx : x.vertex.weight = 2) : time f = f.2.1 0 - f.2.1 1 := by
  rw [time, hx]
  push_cast
  ring

theorem time_mem (f : x ⟶ y) (hx : x.vertex.weight = 2) (hy : y.vertex.weight = 0) :
    time f ∈ Set.Icc (-1) 1 := by
  have h := add_eq_three (mem_univ f hx hy)
  have h₀ := one_le_apply (mem_univ f hx hy) 0
  have h₁ := one_le_apply (mem_univ f hx hy) 1
  rw [time_eq f hx]
  constructor <;> linarith

/-- At the two ends of the segment the morphisms are composites. -/
theorem exists_comp_eq (f : x ⟶ y) (hx : x.vertex.weight = 2) (hy : y.vertex.weight = 0)
    (h : |time f| = 1) :
    ∃ (z : CubeFlowCategory.{0} 2) (g : x ⟶ z) (g' : z ⟶ y),
      z.vertex.weight = 1 ∧ g ≫ g' = f := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, f.2.1 i = 1 := by
    have h₁ := add_eq_three (mem_univ f hx hy)
    rw [time_eq f hx] at h
    rcases (abs_eq zero_le_one).1 h with h | h
    · exact ⟨1, by linarith⟩
    · exact ⟨0, by linarith⟩
  obtain ⟨z, g, g', hz, h₁⟩ := KhovanovFlow.exists_comp_eq_of_slack_eq_zero f (T := {i})
    (by rw [dropped_eq_univ f hx hy]; exact subset_univ _) (by
      rw [KhovanovFlow.slack, sum_singleton, card_singleton, hi]
      norm_num)
  refine ⟨z, g, g', ?_, h₁⟩
  have h₂ := card_dropped_add_weight g'.1.1
  rw [hz, card_singleton] at h₂
  omega

/-- Every time belongs to a morphism of the segment. -/
theorem exists_time_eq {t : ℝ} (ht : t ∈ Set.Icc (-1) 1) :
    ∃ (x y : CubeFlowCategory.{0} 2) (f : x ⟶ y),
      x.vertex.weight = 2 ∧ y.vertex.weight = 0 ∧ time f = t := by
  let x : CubeFlowCategory.{0} 2 := mk ⟨fun _ => true⟩ PUnit.unit
  let y : CubeFlowCategory.{0} 2 := mk ⟨fun _ => false⟩ PUnit.unit
  have hx : x.vertex.weight = 2 := by decide
  have hp : ![(3 + t) / 2, (3 - t) / 2] ∈ permutohedron (dropped x.vertex y.vertex) := by
    rw [show dropped x.vertex y.vertex = univ by decide]
    refine ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_, fun T _ => ?_⟩
    · rw [Fin.sum_univ_two, card_univ, Fintype.card_fin]
      norm_num
      ring
    · have hT : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = univ := by
        revert T
        decide
      obtain ⟨h₁, h₂⟩ := ht
      rcases hT with rfl | rfl | rfl | rfl
      · simp
      · simp
        linarith
      · simp
        linarith
      · rw [Fin.sum_univ_two, card_univ, Fintype.card_fin]
        norm_num
        linarith
  let f : x ⟶ y := (pointSheet ⟨⟨fun _ => Bool.false_le _⟩⟩, ⟨_, hp⟩)
  refine ⟨x, y, f, hx, by decide, (time_eq f hx).trans ?_⟩
  change (3 + t) / 2 - (3 - t) / 2 = t
  ring

/-- The last edges have the times `-1` and `1`. -/
theorem abs_time_eq_one (f : x ⟶ y) (hx : x.vertex.weight = 1) (hy : y.vertex.weight = 0) :
    |time f| = 1 := by
  have h₁ := card_dropped_add_weight f.1.1
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by omega : #(dropped x.vertex y.vertex) = 1)
  have hf : (f.2 : Fin 2 → ℝ) ∈ permutohedron {j} :=
    (Set.ext_iff.1 (congrArg permutohedron hj) _).1 f.2.2
  have h₂ : f.2.1 j = 1 := by
    have := hf.2.1
    rw [sum_singleton, card_singleton] at this
    norm_num at this
    exact this
  have h₃ (i : Fin 2) (hi : i ≠ j) : f.2.1 i = 0 := hf.1 i (by rwa [mem_singleton])
  rw [time, hx]
  fin_cases j
  · have h₄ := h₃ 1 (by decide)
    dsimp only [Fin.zero_eta] at h₂
    rw [h₂, h₄]
    norm_num
  · have h₄ := h₃ 0 (by decide)
    dsimp only [Fin.mk_one] at h₂
    rw [h₂, h₄]
    norm_num

/-- A composite of two edges lies at the end of the segment that belongs to its second edge. -/
theorem time_comp (f : x ⟶ y) (g : y ⟶ z) (hx : x.vertex.weight = 2) (hy : y.vertex.weight = 1)
    (hz : z.vertex.weight = 0) : time (f ≫ g) = time g ∧ |time g| = 1 := by
  refine ⟨?_, abs_time_eq_one g hy hz⟩
  have h₁ := card_dropped_add_weight g.1.1
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by omega : #(dropped y.vertex z.vertex) = 1)
  have h₂ : (f ≫ g).2.1 j = g.2.1 j := if_neg fun h =>
    Finset.disjoint_left.1 (disjoint_dropped x.vertex y.vertex z.vertex) h
      (by rw [hj]; exact mem_singleton_self j)
  have hg : (g.2 : Fin 2 → ℝ) ∈ permutohedron {j} :=
    (Set.ext_iff.1 (congrArg permutohedron hj) _).1 g.2.2
  have h₃ : g.2.1 j = 1 := by
    have := hg.2.1
    rw [sum_singleton, card_singleton] at this
    norm_num at this
    exact this
  have h₄ (i : Fin 2) (hi : i ≠ j) : g.2.1 i = 0 :=
    hg.1 i (by rwa [mem_singleton])
  have h₅ := add_eq_three (mem_univ (f ≫ g) hx hz)
  rw [time_eq _ hx, time, hy]
  fin_cases j
  · have h₆ := h₄ 1 (by decide)
    dsimp only [Fin.zero_eta] at h₂ h₃
    rw [h₂, h₃] at h₅
    rw [h₂, h₃, h₆]
    norm_num
    linarith
  · have h₆ := h₄ 0 (by decide)
    dsimp only [Fin.mk_one] at h₂ h₃
    rw [h₂, h₃] at h₅
    rw [h₂, h₃, h₆]
    norm_num
    linarith

section Curve

variable {a c : ℝ → ℝ}

/-- The points of the longest morphisms are those of the curve. -/
theorem curve_eq (f : x ⟶ y) (hx : x.vertex.weight = 2) (hy : y.vertex.weight = 0) :
    curve a c f = vec (a (time f)) (c (time f)) := by
  rw [curve, if_pos ⟨hy, by omega⟩, if_pos ⟨hy, hx⟩]

/-- The points of the last edges are those at the ends of the curve. -/
theorem curve_eq_of_edge (f : x ⟶ y) (hx : x.vertex.weight = 1) (hy : y.vertex.weight = 0) :
    curve a c f = vec (a (time f)) 0 := by
  rw [curve, if_pos ⟨hy, by omega⟩, if_neg fun h => by omega]

/-- The other morphisms have the point zero. -/
theorem curve_eq_zero (f : x ⟶ y) (h : ¬ (y.vertex.weight = 0 ∧ x.vertex.weight ≠ 0)) :
    curve a c f = 0 := by
  rw [curve, if_neg h, if_neg fun h' => h ⟨h'.1, by omega⟩, vec, zero_smul, zero_smul, add_zero]

/-- The points of the morphisms from `x` to `y` lie in the space that belongs to `x` and `y`. -/
theorem isBetween_curve (f : x ⟶ y) : (curve a c f).IsBetween (y.level 0) (x.level 0) := by
  simp only [level, zero_add]
  refine ⟨fun i hi => ?_, fun k hk => ?_⟩
  · fin_cases i
    · exact vec_zero _ _
    · refine (vec_one _ _).trans (if_neg fun h => hi ?_)
      rw [h.1, h.2]
      decide
  · refine (vec_inr _ _ _).trans (if_neg fun h => hk ?_)
    rw [eq_mk k]
    exact ⟨h.1.le, Nat.pos_of_ne_zero h.2⟩

/-- The points lie in the half-plane if the curve does. -/
theorem curve_nonneg (hc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ c t) (f : x ⟶ y) (i : Fin 2) :
    0 ≤ curve a c f (.inl i) := by
  fin_cases i
  · exact (vec_zero _ _).ge
  · refine (vec_one _ _).ge.trans' ?_
    split_ifs with h
    exacts [hc _ (time_mem f h.2 h.1), le_rfl]

/-- The points are compatible with the composition if the ends of the curve lie on the line. -/
theorem curve_comp (hc : ∀ t, |t| = 1 → c t = 0) (f : x ⟶ y) (g : y ⟶ z) :
    curve a c (f ≫ g) = curve a c f + curve a c g := by
  have h₀ (x : CubeFlowCategory.{0} 2) : curve a c (𝟙 x) = 0 := curve_eq_zero _ fun h => h.2 h.1
  rcases eq_id_or_weight_lt f with hf | hf
  · cases hf
    rw [Category.id_comp, h₀, zero_add]
  rcases eq_id_or_weight_lt g with hg | hg
  · cases hg
    rw [Category.comp_id, h₀, add_zero]
  have hx := x.vertex.weight_le
  have hx' : x.vertex.weight = 2 := by omega
  have hy' : y.vertex.weight = 1 := by omega
  have hz' : z.vertex.weight = 0 := by omega
  obtain ⟨h₁, h₂⟩ := time_comp f g hx' hy' hz'
  simp only [curve, h₁, hx', hy', hz', hc _ h₂]
  simp [vec]

/-- The points on the line are those of the composites if only the ends of the curve lie on it. -/
theorem curve_eq_zero_iff (hc : ∀ t ∈ Set.Icc (-1 : ℝ) 1, c t = 0 ↔ |t| = 1) (f : x ⟶ y) (i : Fin 2)
    (h : y.level 0 < i) (h' : i < x.level 0) : curve a c f (.inl i) = 0 ↔
      ∃ (z : CubeFlowCategory.{0} 2) (g : x ⟶ z) (g' : z ⟶ y), z.level 0 = i ∧ g ≫ g' = f := by
  simp only [level, zero_add] at h h' ⊢
  have hx := x.vertex.weight_le
  have hx' : x.vertex.weight = 2 := by omega
  have hy' : y.vertex.weight = 0 := by omega
  obtain rfl : i = 1 := Fin.ext (by change (i : ℕ) = 1; omega)
  rw [curve, vec_one, if_pos ⟨hy', hx'⟩, hc _ (time_mem f hx' hy')]
  refine ⟨exists_comp_eq f hx' hy', ?_⟩
  rintro ⟨z, g, g', hz, rfl⟩
  obtain ⟨h₁, h₂⟩ := time_comp g g' hx' hz hy'
  rwa [h₁]

/-- The smooth map on the plane that gives the points of the morphisms from `x` to `y`. -/
noncomputable def extension (a c : ℝ → ℝ) (x y : CubeFlowCategory.{0} 2) (p : Fin 2 → ℝ) :
    FlowSpace ![1, 0] :=
  vec (if y.vertex.weight = 0 ∧ x.vertex.weight ≠ 0 then
      a ((2 * x.vertex.weight - 3) * (p 0 - p 1)) else 0)
    (if y.vertex.weight = 0 ∧ x.vertex.weight = 2 then
      c ((2 * x.vertex.weight - 3) * (p 0 - p 1)) else 0)

theorem contDiff_extension (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (extension a c x y) := by
  unfold extension vec
  split_ifs <;> fun_prop

/-- Except on the segment there are no directions along a permutohedron. -/
theorem vectorSpan_eq_bot (f : x.vertex ⟶ y.vertex)
    (h : ¬ (x.vertex.weight = 2 ∧ y.vertex.weight = 0)) :
    vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)) = ⊥ := by
  have h₁ := card_dropped_add_weight f
  have h₂ := x.vertex.weight_le
  have h₃ : #(dropped x.vertex y.vertex) ≤ 1 := by omega
  rw [KhovanovFlow.vectorSpan_permutohedron, eq_bot_iff]
  refine fun τ hτ => funext fun i => ?_
  by_cases hi : i ∈ dropped x.vertex y.vertex
  · exact (sum_eq_single_of_mem i hi fun j hj hij =>
      absurd (card_le_one.1 h₃ j hj i hi) hij).symm.trans hτ.2
  · exact hτ.1 i hi

/-- The directions along the segment. -/
theorem mem_vectorSpan_iff (f : x.vertex ⟶ y.vertex) (hx : x.vertex.weight = 2)
    (hy : y.vertex.weight = 0) {τ : Fin 2 → ℝ} :
    τ ∈ vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)) ↔ τ 1 = -τ 0 := by
  have h₁ := card_dropped_add_weight f
  have h₂ : dropped x.vertex y.vertex = univ :=
    (card_eq_iff_eq_univ _).1 (by rw [Fintype.card_fin]; omega)
  rw [KhovanovFlow.vectorSpan_permutohedron, h₂]
  refine ⟨fun h => ?_, fun h => ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩⟩
  · have := h.2
    rw [Fin.sum_univ_two] at this
    linarith
  · rw [Fin.sum_univ_two, h, add_neg_cancel]

theorem fderiv_extension (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hx : x.vertex.weight = 2)
    (hy : y.vertex.weight = 0) (p τ : Fin 2 → ℝ) : fderiv ℝ (extension a c x y) p τ =
      (τ 0 - τ 1) • vec (deriv a (p 0 - p 1)) (deriv c (p 0 - p 1)) := by
  have h : extension a c x y = fun p => vec (a (p 0 - p 1)) (c (p 0 - p 1)) := by
    funext p
    rw [extension, if_pos ⟨hy, by omega⟩, if_pos ⟨hy, hx⟩, hx]
    congr 2 <;> push_cast <;> ring
  have h₀ : HasFDerivAt (fun p : Fin 2 → ℝ => p 0 - p 1)
      ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj 1) p :=
    (hasFDerivAt_apply 0 p).sub (hasFDerivAt_apply 1 p)
  have h₁ {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (e : FlowSpace ![1, 0]) :=
    HasFDerivAt.smul_const (((hk.differentiable (by simp)).differentiableAt
      (x := p 0 - p 1)).hasDerivAt.comp_hasFDerivAt p h₀) e
  rw [h]
  refine (congrArg (· τ) ((h₁ ha _).add (h₁ hc _)).fderiv).trans ?_
  simp [vec, smul_smul, mul_comm]

theorem vec_eq_zero_iff {s r : ℝ} : vec s r = 0 ↔ s = 0 ∧ r = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by simp [vec, h.1, h.2]⟩
  · rw [← vec_inr s r ⟨0, (0 : Fin 1)⟩, h, PiLp.zero_apply]
  · rw [← vec_one s r, h, PiLp.zero_apply]

/-- If the velocity of the curve is never zero, then the extension is an immersion. -/
theorem eq_zero_of_fderiv_eq_zero (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, deriv a t ≠ 0 ∨ deriv c t ≠ 0) (f : x ⟶ y) {τ : Fin 2 → ℝ}
    (hτ : τ ∈ vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex)))
    (h₀ : fderiv ℝ (extension a c x y) f.2 τ = 0) : τ = 0 := by
  by_cases hxy : x.vertex.weight = 2 ∧ y.vertex.weight = 0
  · have h₁ := time_mem f hxy.1 hxy.2
    rw [time_eq f hxy.1] at h₁
    rw [fderiv_extension ha hc hxy.1 hxy.2, smul_eq_zero, vec_eq_zero_iff] at h₀
    have h₃ := h₀.resolve_right fun h' => (h _ h₁).elim (fun h => h h'.1) fun h => h h'.2
    rw [mem_vectorSpan_iff f.1.1 hxy.1 hxy.2] at hτ
    have h₂ : τ 0 = 0 := by linarith
    refine funext fun i => ?_
    fin_cases i
    exacts [h₂, hτ.trans (by rw [h₂, neg_zero]; rfl)]
  · rwa [vectorSpan_eq_bot f.1.1 hxy, Submodule.mem_bot] at hτ

/-- If the curve leaves and meets the line at right angles, then so does the extension. -/
theorem single_mem_map (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hc' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, c t = 0 ↔ |t| = 1)
    (h : ∀ t, |t| = 1 → deriv a t = 0 ∧ deriv c t ≠ 0) (f : x ⟶ y) (i : Fin 2)
    (hy : y.level 0 < i) (hx : i < x.level 0) (h₀ : extension a c x y f.2 (.inl i) = 0) :
    EuclideanSpace.single (.inl i) 1 ∈
      (vectorSpan ℝ (permutohedron (dropped x.vertex y.vertex))).map
        (fderiv ℝ (extension a c x y) f.2).toLinearMap := by
  simp only [level, zero_add] at hy hx
  have hx₂ := x.vertex.weight_le
  have hx' : x.vertex.weight = 2 := by omega
  have hy' : y.vertex.weight = 0 := by omega
  obtain rfl : i = 1 := Fin.ext (by change (i : ℕ) = 1; omega)
  have h₁ : c (time f) = 0 := by
    rw [← vec_one (a (time f)) (c (time f)), ← curve_eq f hx' hy']
    exact h₀
  obtain ⟨h₂, h₃⟩ := h _ ((hc' _ (time_mem f hx' hy')).1 h₁)
  rw [time_eq f hx'] at h₂ h₃
  refine ⟨![(2 * deriv c (f.2.1 0 - f.2.1 1))⁻¹, -(2 * deriv c (f.2.1 0 - f.2.1 1))⁻¹],
    (mem_vectorSpan_iff f.1.1 hx' hy').2 rfl, ?_⟩
  refine (fderiv_extension ha hc hx' hy' _ _).trans ?_
  rw [h₂, vec, zero_smul, zero_add, smul_smul]
  convert one_smul ℝ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  norm_num

end Curve

end SquareFlow

end Published3
