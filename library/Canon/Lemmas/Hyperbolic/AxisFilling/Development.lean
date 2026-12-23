/-
Developing maps about a piece of the singular locus.
-/
import Canon.Lemmas.Hyperbolic.AxisFilling.LocalInverse
import Canon.Lemmas.Hyperbolic.Branched.AxisSheet
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Developing maps about the axis

A neighbourhood `ℂ × ℝ` of a piece `{0} × ℝ` of the locus `Sing`, with a developing map of the
complement of the locus to the cone of infinite angle: it is given in the logarithm of the complex
coordinate, and a turn acts as the rotation through a positive angle.

## Main definitions

* `Hyperbolic.AxisDevelopment`: such a neighbourhood.
* `Hyperbolic.IsLengthOff`: the distance off a set is the infimum of the lengths of the paths that
  miss the set.

## Main result

* `Hyperbolic.AxisDevelopment.exists_int_dist_le`.
-/

open Set Metric Topology Real unitInterval
open scoped ENNReal

noncomputable section

namespace Hyperbolic

open ConeModel InfiniteCone

/-- The distance off `Sing` is the infimum of the lengths of the paths off `Sing`. -/
def IsLengthOff {Y : Type*} [MetricSpace Y] (Sing : Set Y) : Prop :=
  ∀ x ∉ Sing, ∀ x' ∉ Sing, ∀ δ > 0, ∃ γ : Path x x', (∀ t, γ t ∉ Sing) ∧
    eVariationOn γ univ ≤ edist x x' + ENNReal.ofReal δ

/-- A neighbourhood of a piece of `Sing` with a developing map of its complement. -/
structure AxisDevelopment (Y : Type*) [MetricSpace Y] (Sing : Set Y) where
  /-- The point with given coordinates. -/
  chart : ℂ × ℝ → Y
  /-- The angle of the rotation of a turn. -/
  angle : ℝ
  /-- The developing map. -/
  dev : ℂ × ℝ → InfiniteCone
  isOpenEmbedding : IsOpenEmbedding chart
  mem_sing_iff : ∀ v, chart v ∈ Sing ↔ v.1 = 0
  angle_pos : 0 < angle
  rad_pos : ∀ p, 0 < (dev p).rad
  dev_turn : ∀ w s, dev (w + 2 * π * Complex.I, s) = shift angle (dev (w, s))
  exists_dist_eq : ∀ p, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
    dist (dev a) (dev b) = dist (chart (Complex.exp a.1, a.2)) (chart (Complex.exp b.1, b.2))

namespace AxisDevelopment

variable {Y : Type*} [MetricSpace Y] {Sing : Set Y} (D : AxisDevelopment Y Sing)

/-- The point over which a point of the logarithmic coordinates lies. -/
def proj (p : ℂ × ℝ) : Y :=
  D.chart (Complex.exp p.1, p.2)

/-- The `k`-fold turn. -/
def turn (k : ℤ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1 + k * (2 * π * Complex.I), p.2)

/-- The projection is continuous. -/
theorem continuous_proj : Continuous D.proj :=
  D.isOpenEmbedding.continuous.comp (by fun_prop)

/-- The projection misses the locus. -/
theorem proj_notMem (p : ℂ × ℝ) : D.proj p ∉ Sing := fun h =>
  Complex.exp_ne_zero _ ((D.mem_sing_iff _).1 h)

/-- The points of the chart are limits of points off the locus. -/
theorem chart_mem_closure (v : ℂ × ℝ) : D.chart v ∈ closure Singᶜ := by
  have h1 : v ∈ closure ({0}ᶜ ×ˢ univ) := by
    rw [closure_prod_eq, closure_univ, (dense_compl_singleton 0).closure_eq]
    exact ⟨mem_univ _, mem_univ _⟩
  exact map_mem_closure D.isOpenEmbedding.continuous h1 fun v hv h => hv.1 ((D.mem_sing_iff v).1 h)

/-- The fibres of the projection are the orbits of the turns. -/
theorem proj_eq_iff {p q : ℂ × ℝ} : D.proj p = D.proj q ↔ ∃ k : ℤ, p = turn k q := by
  refine D.isOpenEmbedding.injective.eq_iff.trans ?_
  rw [Prod.mk.injEq, Complex.exp_eq_exp_iff_exists_int]
  simp only [turn, Prod.ext_iff, exists_and_right]

/-- Turns act as rotations. -/
theorem dev_turn_int (k : ℤ) (p : ℂ × ℝ) : D.dev (turn k p) = shift (k * D.angle) (D.dev p) := by
  have h1 : ∀ k : ℤ, turn (k + 1) p = ((turn k p).1 + 2 * π * Complex.I, (turn k p).2) := fun k =>
    Prod.ext (by simp only [turn]; push_cast; ring) rfl
  have h2 : ∀ k : ℤ, D.dev (turn (k + 1) p) = shift D.angle (D.dev (turn k p)) := fun k => by
    rw [h1, D.dev_turn]
  have h3 : ∀ k : ℤ, shift ((k + 1 : ℤ) * D.angle) (D.dev p) =
      shift D.angle (shift (k * D.angle) (D.dev p)) := fun k => by
    refine Eq.trans ?_ (shiftFun_shiftFun _ _ _).symm
    push_cast
    rw [add_mul, one_mul]
    rfl
  induction k using Int.induction_on with
  | zero =>
    have h4 : turn 0 p = p := Prod.ext (by simp [turn]) rfl
    rw [h4, Int.cast_zero, zero_mul, shift_apply]
    simp only [add_zero]
    exact (ofPolar_rad_ang_height _).symm
  | succ k ih => rw [h2, h3, ih]
  | pred k ih =>
    refine (shift D.angle).injective ?_
    rw [← h2, ← h3, sub_add_cancel, ih]

/-- A path in the chart off the locus lifts. -/
theorem exists_lift {γ : C(I, Y)} (h1 : ∀ t, γ t ∈ range D.chart) (h2 : ∀ t, γ t ∉ Sing)
    {p : ℂ × ℝ} (hp : D.proj p = γ 0) : ∃ c : C(I, ℂ × ℝ), c 0 = p ∧ ∀ t, D.proj (c t) = γ t := by
  let u : I → ℂ × ℝ := fun t => D.isOpenEmbedding.toHomeomorph.symm ⟨γ t, h1 t⟩
  have hu : Continuous u :=
    D.isOpenEmbedding.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk h1)
  have hu' : ∀ t, D.chart (u t) = γ t := fun t =>
    congrArg Subtype.val (D.isOpenEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, h1 t⟩)
  have hu0 : ∀ t, (u t).1 ≠ 0 := fun t h => h2 t (hu' t ▸ (D.mem_sing_iff _).2 h)
  have hp' : u 0 = (Complex.exp p.1, p.2) :=
    D.isOpenEmbedding.injective ((hu' 0).trans hp.symm)
  obtain ⟨Γ, h3, h4⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => ⟨(u t).1, hu0 t⟩, (continuous_fst.comp hu).subtype_mk _⟩ p.1
    (Subtype.ext (congrArg Prod.fst hp'))
  have h5 : (u 0).2 = p.2 := by rw [hp']
  refine ⟨⟨fun t => (Γ t, (u t).2), by fun_prop⟩, Prod.ext h4 h5, fun t => ?_⟩
  rw [← hu' t]
  exact congrArg D.chart (Prod.ext (congrArg Subtype.val (congrFun h3 t)) rfl)

/-- The developing map keeps the lengths of paths. -/
theorem eVariationOn_dev (c : C(I, ℂ × ℝ)) :
    eVariationOn (fun t => D.dev (c t)) univ = eVariationOn (fun t => D.proj (c t)) univ := by
  refine eVariationOn.eq_of_locally_edist_eq fun t => ?_
  obtain ⟨U, hU, h⟩ := D.exists_dist_eq (c t)
  refine ⟨c ⁻¹' interior U, isOpen_interior.preimage c.continuous,
    mem_interior_iff_mem_nhds.2 hU, fun a ha b hb => ?_⟩
  rw [edist_dist, edist_dist, h _ (interior_subset ha) _ (interior_subset hb)]
  rfl

/-- **Points near each other have, up to turns, images near each other.** -/
theorem exists_int_dist_le (hlen : IsLengthOff Sing) {p q : ℂ × ℝ} {r : ℝ}
    (hr : ball (D.proj p) r ⊆ range D.chart) {d : ℝ} (hpq : dist (D.proj p) (D.proj q) < d)
    (hd : d ≤ r) : ∃ k : ℤ, dist (D.dev p) (shift (k * D.angle) (D.dev q)) < d := by
  have hd0 : 0 < d := dist_nonneg.trans_lt hpq
  obtain ⟨γ, h1, h2⟩ := hlen _ (D.proj_notMem p) _ (D.proj_notMem q) ((d - dist (D.proj p)
    (D.proj q)) / 2) (half_pos (sub_pos.2 hpq))
  have h3 : eVariationOn γ univ < ENNReal.ofReal d := by
    refine h2.trans_lt ?_
    rw [edist_dist, ← ENNReal.ofReal_add dist_nonneg (half_pos (sub_pos.2 hpq)).le]
    exact (ENNReal.ofReal_lt_ofReal_iff hd0).2 (by linarith)
  have h4 : ∀ t, γ t ∈ range D.chart := fun t => hr <| by
    have := (eVariationOn.edist_le γ (mem_univ t) (mem_univ 0)).trans_lt h3
    rw [γ.source, edist_dist, ENNReal.ofReal_lt_ofReal_iff hd0] at this
    exact this.trans_le hd
  obtain ⟨c, h5, h6⟩ := D.exists_lift (γ := γ.toContinuousMap) h4 h1 (p := p) γ.source.symm
  obtain ⟨k, hk⟩ := D.proj_eq_iff.1 ((h6 1).trans γ.target)
  refine ⟨k, ?_⟩
  have h7 := eVariationOn.edist_le (fun t => D.dev (c t)) (mem_univ (0 : I)) (mem_univ (1 : I))
  rw [D.eVariationOn_dev c, funext h6, h5, hk, D.dev_turn_int] at h7
  have h8 := h7.trans_lt h3
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hd0] at h8

end AxisDevelopment

end Hyperbolic
