/-
Small steps in leaf planes that keep off closed transversals.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneSlide

/-!
# Steps

A loop in a leaf is cut into steps: short paths in the leaf plane that keep off the closed
transversals `γ`.  The size of a step is a number `w`: its diameter is less than `w * r`, and its
distance from `γ` is more than `ρ / w`.

## Main definitions

* `IsSmallPath γ r ρ p v δ`: the path `δ` has size less than `v`.
* `IsStep γ r ρ p w a b`: a path of size less than some `v < w` joins `a` to `b`.

## Main results

* `exists_isSmallPath_of_close`: paths close to small paths are small.
* `IsStep.eventually`, `IsStep.eventually_of_slides`: steps remain steps under small changes.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {T : Type*} [MetricSpace T] {Y : Type u} [MetricSpace Y] {γ : C(T, Y)} {r ρ v w : ℝ}
  {p q : ℂ → Y} {a b c d : ℂ}

/-- The path `δ` in the plane over `p` has size less than `v`: its diameter is less than `v * r` and
its distance from the transversals `γ` is more than `ρ / v`. -/
def IsSmallPath (γ : C(T, Y)) (r ρ : ℝ) (p : ℂ → Y) (v : ℝ) (δ : Path a b) : Prop :=
  ∀ s, (∀ u, dist (p (δ s)) (p (δ u)) < v * r) ∧ ∀ t, ρ < v * dist (p (δ s)) (γ t)

/-- A path of size less than some `v < w` joins the points `a` and `b`. -/
def IsStep (γ : C(T, Y)) (r ρ : ℝ) (p : ℂ → Y) (w : ℝ) (a b : ℂ) : Prop :=
  ∃ v < w, ∃ δ : Path a b, IsSmallPath γ r ρ p v δ

theorem IsSmallPath.pos (hr : 0 < r) {δ : Path a b} (h : IsSmallPath γ r ρ p v δ) : 0 < v :=
  pos_of_mul_pos_left (dist_nonneg.trans_lt ((h 0).1 0)) hr.le

theorem IsSmallPath.mono (hr : 0 < r) {δ : Path a b} (h : IsSmallPath γ r ρ p v δ) (hvw : v ≤ w) :
    IsSmallPath γ r ρ p w δ := fun s =>
  ⟨fun u => ((h s).1 u).trans_le (by gcongr), fun t => ((h s).2 t).trans_le (by gcongr)⟩

/-- **Paths close to small paths are small.** -/
theorem exists_isSmallPath_of_close (γ : C(T, Y)) (hr : 0 < r) (hρ : 0 < ρ) (hv : 0 < v)
    (hvw : v < w) : ∃ θ > 0, ∀ (p q : ℂ → Y) (a b c d : ℂ) (δ : Path a b) (ε : Path c d),
      IsSmallPath γ r ρ p v δ → (∀ s, ∃ u, dist (q (ε s)) (p (δ u)) < θ) →
        IsSmallPath γ r ρ q w ε := by
  have hw := hv.trans hvw
  have hd := sub_pos.2 hvw
  refine ⟨min ((w - v) * r / 2) ((w - v) * ρ / (v * w)), by positivity,
    fun p q a b c d δ ε h hε s => ⟨fun u => ?_, fun t => ?_⟩⟩
  · obtain ⟨s', hs⟩ := hε s
    obtain ⟨u', hu⟩ := hε u
    have := (h s').1 u'
    have := dist_triangle4_right (q (ε s)) (q (ε u)) (p (δ s')) (p (δ u'))
    have := min_le_left ((w - v) * r / 2) ((w - v) * ρ / (v * w))
    linarith
  · obtain ⟨s', hs⟩ := hε s
    have h1 := (h s').2 t
    have h2 := hs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : dist (p (δ s')) (γ t) ≤ dist (q (ε s)) (p (δ s')) + dist (q (ε s)) (γ t) :=
      dist_triangle_left _ _ _
    refine lt_of_mul_lt_mul_left ?_ hv.le
    nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos hv hw).le]

namespace IsStep

theorem symm (h : IsStep γ r ρ p w a b) : IsStep γ r ρ p w b a :=
  let ⟨v, hv, δ, hδ⟩ := h
  ⟨v, hv, δ.symm, fun s => ⟨fun _ => (hδ _).1 _, (hδ (σ s)).2⟩⟩

theorem mono (h : IsStep γ r ρ p v a b) (hvw : v ≤ w) : IsStep γ r ρ p w a b :=
  let ⟨u, hu, h⟩ := h
  ⟨u, hu.trans_le hvw, h⟩

theorem isNear (hr : 0 < r) (h : IsStep γ r ρ p w a b) : IsNear p (w * r) a b :=
  let ⟨_, hv, δ, hδ⟩ := h
  ⟨δ, fun s u => ((hδ s).1 u).trans (by gcongr)⟩

/-- The points of a step keep off the transversals. -/
theorem lt_dist (h : IsStep γ r ρ p w a b) (hw : w ≤ 1) (t : T) :
    ρ < dist (p a) (γ t) := by
  obtain ⟨v, hv, δ, hδ⟩ := h
  have h1 := (hδ 0).2 t
  rw [δ.source] at h1
  exact h1.trans_le (mul_le_of_le_one_left dist_nonneg (hv.le.trans hw))

theorem of_path {δ : Path a b} (hδ : IsSmallPath γ r ρ p v δ) (hvw : v < w) (t : I) :
    IsStep γ r ρ p w a (δ t) :=
  ⟨v, hvw, (δ.subpath 0 t).cast δ.source.symm rfl, fun _ => ⟨fun _ => (hδ _).1 _, (hδ _).2⟩⟩

/-- A path close to a step is a step. -/
theorem exists_of_close (hr : 0 < r) (hρ : 0 < ρ) (h : IsStep γ r ρ p w a b) :
    ∃ θ > 0, ∃ δ : Path a b, ∀ (q : ℂ → Y) (c d : ℂ) (ε : Path c d),
      (∀ s, ∃ u, dist (q (ε s)) (p (δ u)) < θ) → IsStep γ r ρ q w c d := by
  obtain ⟨v, hvw, δ, hδ⟩ := h
  obtain ⟨u, hvu, huw⟩ := exists_between hvw
  obtain ⟨θ, hθ, H⟩ := exists_isSmallPath_of_close γ hr hρ (hδ.pos hr) hvu
  exact ⟨θ, hθ, δ, fun q c d ε hε => ⟨u, huw, ε, H p q a b c d δ ε hδ hε⟩⟩

/-- Steps remain steps when the end moves a little. -/
theorem eventually (hr : 0 < r) (hρ : 0 < ρ) (hp : Continuous p) (h : IsStep γ r ρ p w a b) :
    ∀ᶠ c in 𝓝 b, IsStep γ r ρ p w a c := by
  obtain ⟨θ, hθ, δ, H⟩ := h.exists_of_close hr hρ
  filter_upwards [eventually_isNear hp hθ b] with c ⟨ε, hε⟩
  refine H p a c (δ.trans ε) fun s => ?_
  rw [Path.trans_apply]
  split_ifs
  · exact ⟨_, by rwa [dist_self]⟩
  · exact ⟨1, by simpa using hε _ 0⟩

theorem isOpen_setOf (hr : 0 < r) (hρ : 0 < ρ) (hp : Continuous p) :
    IsOpen {b | IsStep γ r ρ p w a b} :=
  isOpen_iff_mem_nhds.2 fun _ h => h.eventually hr hρ hp

/-- Steps slide to steps. -/
theorem eventually_of_slides (hr : 0 < r) (hρ : 0 < ρ) (h : IsStep γ r ρ p w a b) {J : Type*}
    {l : Filter J} {q : J → ℂ → Y} {x y : J → ℂ}
    (hxy : ∀ (δ : Path a b) (W : Set Y), IsOpen W → (∀ t, p (δ t) ∈ W) →
      ∀ᶠ j in l, ∃ d : Path (x j) (y j), ∀ t, q j (d t) ∈ W) :
    ∀ᶠ j in l, IsStep γ r ρ (q j) w (x j) (y j) := by
  obtain ⟨θ, hθ, δ, H⟩ := h.exists_of_close hr hρ
  filter_upwards [hxy δ (⋃ t, Metric.ball (p (δ t)) θ) (isOpen_iUnion fun t => Metric.isOpen_ball)
    fun t => mem_iUnion.2 ⟨t, Metric.mem_ball_self hθ⟩] with j ⟨d, hd⟩
  refine H _ _ _ d fun s => ?_
  obtain ⟨u, hu⟩ := mem_iUnion.1 (hd s)
  exact ⟨u, hu⟩

end IsStep

end FurtherProofs.GraphManifold
