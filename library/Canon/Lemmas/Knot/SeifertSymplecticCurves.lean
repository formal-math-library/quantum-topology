/-
Closed curves on a surface of Euclidean 3-space that cross in pairs exactly once.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Diagram.CornerChart
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Knot.SeifertPushOffHoms
import Canon.Lemmas.Reidemeister.Periodic
import Canon.Lemmas.Surface.ChordPath
import Canon.Lemmas.Tangle.CollaredCurves

/-!
# Closed curves on a surface crossing in pairs

Let `F` be a subset of `ℝ³` and `C` a subset of `F`, thought of as a surface and its boundary
curve.  This file builds smooth closed curves on `F` out of chords of smooth discs and arcs
outside the discs.

Let `W k`, `k < g`, be smooth discs in `F`: open embeddings of the plane in `F`, smooth and
immersive as maps to `ℝ³`, with pairwise disjoint closed unit discs.  In the disc `W k` take two
chords of the unit disc that cross, with four distinct end points on the unit circle, and join
the two ends of each chord by an arc of `F` off `C` that meets the closed discs only at its end
points, all arcs being pairwise disjoint.  After the arcs have been made smooth, by a small
homotopy, each chord and its arc form a smooth closed curve.  The two curves `α k`, `β k` through
the disc `W k` meet only where the chords cross, transversally, and curves through different
discs are disjoint.  If the loops `chord · arc` generate the first homology of `F`, so do the
closed curves.

## Main results

* `Knot.exists_contDiff_periodic_of_pieces`: two smooth curves that rest near their ends, the
  second running back from the end of the first to its start, form a smooth periodic curve.
* `Knot.exists_chord_arc_curve`: the closed curve along a chord of a smooth disc and an arc, and
  its class in the fundamental group.
* `Knot.exists_unique_crossing`: two such closed curves whose chords cross and whose arcs keep
  away from each other and from the chord of the other curve meet for exactly one pair of
  parameters modulo `2π`, with linearly independent velocities.
* `Knot.exists_symplectic_curves_of_chords_of_motive`: the `2g` closed curves obtained from `g`
  discs with chords and arcs, given a way to make arcs of `F \ C` smooth; every property of the
  classes of the loops `chord · arc` passes to the classes of the curves.
* `Knot.exists_symplectic_curves_of_chords`: the case in which the classes generate the
  abelianised fundamental group.
* `Knot.nonempty_diff_of_isSurfaceWithEdgeAt`: a non-empty surface with edge `C` has a point off
  `C`.
-/

open scoped Manifold ContDiff Topology unitInterval
open Metric Set

namespace TangleB.Curve

/-- The derivative of the smooth step is positive strictly between `1/3` and `2/3`. -/
theorem deriv_smoothStep_pos {u : ℝ} (h1 : 1 / 3 < u) (h2 : u < 2 / 3) :
    0 < deriv smoothStep u := by
  have hσ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (3 * u - 1))
      (3 * u - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 u := by
    simpa using ((hasDerivAt_id u).const_mul 3).sub_const 1
  have h := hσ.comp u hin
  have e : deriv smoothStep u = deriv Real.smoothTransition (3 * u - 1) * 3 := h.deriv
  rw [e]
  exact mul_pos (Real.deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num)

/-- The smooth step takes each value strictly between `0` and `1` at most once. -/
theorem eq_of_smoothStep_eq {x y : ℝ} (hx0 : 0 < smoothStep x) (hx1 : smoothStep x < 1)
    (h : smoothStep y = smoothStep x) : y = x := by
  have hx : 1 / 3 < x ∧ x < 2 / 3 := by
    constructor
    · by_contra hc
      rw [smoothStep_of_le (not_lt.1 hc)] at hx0
      exact lt_irrefl _ hx0
    · by_contra hc
      rw [smoothStep_of_ge (not_lt.1 hc)] at hx1
      exact lt_irrefl _ hx1
  have hy : 1 / 3 < y ∧ y < 2 / 3 := by
    rw [← h] at hx0 hx1
    constructor
    · by_contra hc
      rw [smoothStep_of_le (not_lt.1 hc)] at hx0
      exact lt_irrefl _ hx0
    · by_contra hc
      rw [smoothStep_of_ge (not_lt.1 hc)] at hx1
      exact lt_irrefl _ hx1
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact absurd h (smoothStep_lt_of_lt hy.1.le hx.2.le hlt).ne
  · exact heq
  · exact absurd h (smoothStep_lt_of_lt hx.1.le hy.2.le hgt).ne'

/-- The smooth step takes every value strictly between `0` and `1`, at a time strictly between
`1/3` and `2/3`. -/
theorem exists_smoothStep_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ u ∈ Ioo (1 / 3 : ℝ) (2 / 3), smoothStep u = s := by
  have h := intermediate_value_Ioo (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
    smoothStep_contDiff.continuous.continuousOn
  rw [smoothStep_of_le le_rfl, smoothStep_of_ge le_rfl] at h
  exact h hs

end TangleB.Curve

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- If the class of a loop `ℓ` at `a` represents a free loop, so does the class of the loop
`q · ℓ · q⁻¹` for every path `q` ending at `a`. -/
theorem RepresentsLoop.trans_trans_symm {x a : X} (q : Path x a) {ℓ : Path a a}
    {γ : C(Circle, X)} (h : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk ℓ)) γ) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (q.trans (ℓ.trans q.symm)))) γ := by
  have e : Path.Homotopic.Quotient.mk (q.trans (ℓ.trans q.symm)) =
      Path.Homotopic.Quotient.mk ((q.trans ℓ).trans q.symm) :=
    Quotient.sound ⟨(Path.Homotopy.transAssoc q ℓ q.symm).symm⟩
  rw [e, mk_trans_trans_symm, representsLoop_mulEquivOfPath_iff]
  exact h

end FundamentalGroup

namespace Knot

open TangleB.Curve (smoothStep)

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A closed curve from two pieces.**  Let `c` be a smooth curve that rests at `p` up to the
time `1/3` and at `q` from the time `2/3` on, and `f` a smooth curve that rests at `q` up to
`1/3` and at `p` from `2/3` on.  Then there is a smooth curve of period `2π` that runs along `c`
during `[0, π]` and along `f` during `[π, 2π]`. -/
theorem exists_contDiff_periodic_of_pieces {c f : ℝ → E} (hc : ContDiff ℝ ∞ c)
    (hf : ContDiff ℝ ∞ f) {p q : E} (hc0 : ∀ u : ℝ, u ≤ 1 / 3 → c u = p)
    (hc1 : ∀ u : ℝ, 2 / 3 ≤ u → c u = q) (hf0 : ∀ u : ℝ, u ≤ 1 / 3 → f u = q)
    (hf1 : ∀ u : ℝ, 2 / 3 ≤ u → f u = p) :
    ∃ A : ℝ → E, ContDiff ℝ ∞ A ∧ Function.Periodic A (2 * Real.pi) ∧
      (∀ t ∈ Icc 0 Real.pi, A t = c (t / Real.pi)) ∧
      ∀ t ∈ Icc Real.pi (2 * Real.pi), A t = f (t / Real.pi - 1) := by
  have hπ := Real.pi_pos
  have hsm : ContDiff ℝ ∞ fun t : ℝ => c (t / Real.pi) + f (t / Real.pi - 1) - q :=
    ((hc.comp (contDiff_id.div_const _)).add
      (hf.comp ((contDiff_id.div_const _).sub contDiff_const))).sub contDiff_const
  obtain ⟨A, hA, hper, hAeq⟩ := Function.exists_contDiff_periodic_eqOn hsm (T := 2 * Real.pi)
    (η := Real.pi / 3) (by positivity) (by linarith) fun t ht => by
      have h1 := abs_le.1 ht
      have e1 : t / Real.pi ≤ 1 / 3 := by rw [div_le_iff₀ hπ]; linarith [h1.2]
      have e2 : -(1 / 3) ≤ t / Real.pi := by rw [le_div_iff₀ hπ]; linarith [h1.1]
      have e3 : (t + 2 * Real.pi) / Real.pi = t / Real.pi + 2 := by field_simp
      simp only [e3]
      rw [hc1 _ (by linarith), hf1 _ (by linarith), hc0 _ e1, hf0 _ (by linarith)]
      abel
  refine ⟨A, hA, hper, fun t ht => ?_, fun t ht => ?_⟩
  · have e1 : t / Real.pi ≤ 1 := by rw [div_le_one hπ]; exact ht.2
    rw [hAeq t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hf0 _ (by linarith)]
    simp
  · have e1 : 1 ≤ t / Real.pi := by rw [le_div_iff₀ hπ]; linarith [ht.1]
    rw [hAeq t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hc1 _ (by linarith)]
    simp

end Pieces

/-- A continuous curve of period `2π` is a closed curve: it factors through the circle. -/
theorem exists_circleMap_of_periodic {X : Type*} [TopologicalSpace X] {f : ℝ → X}
    (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ γ : C(Circle, X), ∀ t : ℝ, γ (Circle.exp t) = f t := by
  have hc : Continuous (hp.lift : AddCircle (2 * Real.pi) → X) := continuous_quot_lift _ hf
  refine ⟨⟨hp.lift ∘ AddCircle.homeomorphCircle'.symm,
    hc.comp AddCircle.homeomorphCircle'.symm.continuous⟩, fun t => ?_⟩
  have e : Circle.exp t = AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)) := rfl
  change hp.lift (AddCircle.homeomorphCircle'.symm (Circle.exp t)) = f t
  rw [e, Homeomorph.symm_apply_apply]
  rfl

section Chords

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A line meets the unit sphere in at most two points: if `p ≠ q` are unit vectors and the point
with parameter `u` on the line through `p` and `q` is a unit vector, then `u = 0` or `u = 1`. -/
theorem eq_zero_or_eq_one_of_norm_lineMap_eq_one {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : p ≠ q) {u : ℝ} (h : ‖AffineMap.lineMap p q u‖ = 1) : u = 0 ∨ u = 1 := by
  have e : AffineMap.lineMap p q u = p + u • (q - p) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hd : 0 < ‖q - p‖ ^ 2 := by
    have : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hpq)
    positivity
  have h1 : ‖p + u • (q - p)‖ ^ 2 = 1 := by rw [← e, h]; norm_num
  have h2 : ‖p + (1 : ℝ) • (q - p)‖ ^ 2 = 1 := by
    rw [one_smul, add_sub_cancel, hq]; norm_num
  rw [norm_add_sq_real, norm_smul, mul_pow, inner_smul_right, hp] at h1 h2
  simp only [Real.norm_eq_abs, sq_abs] at h1 h2
  have h3 : u * (u - 1) * ‖q - p‖ ^ 2 = 0 := by linear_combination h1 - u * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl h5
    · exact Or.inr (by linarith)
  · exact absurd h4 hd.ne'

/-- Two chords of the unit circle with four distinct end points that lie on lines with a common
point have linearly independent directions. -/
theorem linearIndependent_chords {p : Fin 4 → V} (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Function.Injective p) {s t : ℝ}
    (h : AffineMap.lineMap (p 0) (p 2) s = AffineMap.lineMap (p 1) (p 3) t) :
    LinearIndependent ℝ ![p 2 - p 0, p 3 - p 1] := by
  have h02 : p 0 ≠ p 2 := fun h' => by simpa using hinj h'
  have h10 : p 1 ≠ p 0 := fun h' => by simpa using hinj h'
  have h12 : p 1 ≠ p 2 := fun h' => by simpa using hinj h'
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    rw [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right (sub_ne_zero.2 (Ne.symm h02)), rfl⟩
  · exfalso
    have hd : p 3 - p 1 = (-a / b) • (p 2 - p 0) := by
      have : b • (p 3 - p 1) = (-a) • (p 2 - p 0) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hb, one_smul]
    have h1 : p 1 = AffineMap.lineMap (p 0) (p 2) (s - t * (-a / b)) := by
      have e1 : AffineMap.lineMap (p 1) (p 3) t = p 1 + t • (p 3 - p 1) := by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      have e2 : ∀ v : ℝ, AffineMap.lineMap (p 0) (p 2) v = p 0 + v • (p 2 - p 0) := fun v => by
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      rw [e1, e2, hd] at h
      rw [e2, sub_smul, mul_smul, ← add_sub_assoc, h, add_sub_cancel_right]
    rcases eq_zero_or_eq_one_of_norm_lineMap_eq_one (hp 0) (hp 2) h02
      (u := s - t * (-a / b)) (by rw [← h1]; exact hp 1) with h0 | h0
    · rw [h0, AffineMap.lineMap_apply_zero] at h1
      exact h10 h1
    · rw [h0, AffineMap.lineMap_apply_one] at h1
      exact h12 h1

/-- Two chords as in `Knot.linearIndependent_chords` meet in at most one point. -/
theorem lineMap_eq_lineMap_unique {p : Fin 4 → V} (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Function.Injective p) {s t s' t' : ℝ}
    (h : AffineMap.lineMap (p 0) (p 2) s = AffineMap.lineMap (p 1) (p 3) t)
    (h' : AffineMap.lineMap (p 0) (p 2) s' = AffineMap.lineMap (p 1) (p 3) t') :
    s' = s ∧ t' = t := by
  have hli := linearIndependent_chords hp hinj h
  rw [LinearIndependent.pair_iff] at hli
  have e : ∀ (a b : V) (v : ℝ), AffineMap.lineMap a b v = a + v • (b - a) := fun a b v => by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  rw [e, e] at h h'
  have key : (s' - s) • (p 2 - p 0) + (t - t') • (p 3 - p 1) = 0 := by
    rw [sub_smul, sub_smul]
    have := congrArg₂ (· - ·) h' h
    simp only [add_sub_add_left_eq_sub] at this
    rw [this]
    abel
  obtain ⟨h1, h2⟩ := hli _ _ key
  exact ⟨by linarith, by linarith⟩

end Chords

section Curve

variable {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The smooth step as a map of the unit interval to itself. -/
noncomputable def stepI : C(I, I) :=
  ⟨fun t => ⟨smoothStep t, TangleB.Curve.smoothStep_nonneg t, TangleB.Curve.smoothStep_le_one t⟩,
    (TangleB.Curve.smoothStep_contDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **The closed curve along a chord and an arc.**  Let `W` be a map of the plane to a subset
`F` of `ℝ³`, smooth as a map to `ℝ³`, and let `γ` be an arc in `F` from `W q` back to `W p` with
a smooth parametrisation `f` that rests near both ends.  Then there is a closed curve in `F`,
smooth as a periodic curve of `ℝ³`, that runs along the chord `W [p, q]` during `[0, π]` and along
the arc during `[π, 2π]`; it is the closed curve of the loop `chord · γ`. -/
theorem exists_chord_arc_curve {W : EuclideanSpace ℝ (Fin 2) → F} (hW : Continuous W)
    (hsm : ContDiff ℝ ∞ fun x => (W x : EuclideanSpace ℝ (Fin 3)))
    (p q : EuclideanSpace ℝ (Fin 2)) (γ : Path (W q) (W p))
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f)
    (hfγ : ∀ t : I, f t = (γ t : EuclideanSpace ℝ (Fin 3)))
    (hf0 : ∀ t : ℝ, t ≤ 1 / 3 → f t = W q) (hf1 : ∀ t : ℝ, 2 / 3 ≤ t → f t = W p) :
    ∃ α : C(Circle, F),
      ContDiff ℝ ∞ (fun t : ℝ => (α (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ t ∈ Icc 0 Real.pi, (α (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) =
        W (AffineMap.lineMap p q (smoothStep (t / Real.pi)))) ∧
      (∀ t ∈ Icc Real.pi (2 * Real.pi),
        (α (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = f (t / Real.pi - 1)) ∧
      FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((Surface.chordPath W hW p q).trans γ))) α := by
  have hπ := Real.pi_pos
  -- the chord, run with the smooth step
  have hc : ContDiff ℝ ∞ fun u : ℝ =>
      (W (AffineMap.lineMap p q (smoothStep u)) : EuclideanSpace ℝ (Fin 3)) := by
    have h1 : ContDiff ℝ ∞ fun u : ℝ => AffineMap.lineMap p q (smoothStep u) := by
      simp only [AffineMap.lineMap_apply]
      exact (TangleB.Curve.smoothStep_contDiff.smul contDiff_const).add contDiff_const
    exact hsm.comp h1
  obtain ⟨A, hA, hper, hA1, hA2⟩ := exists_contDiff_periodic_of_pieces hc hf
    (p := (W p : EuclideanSpace ℝ (Fin 3))) (q := (W q : EuclideanSpace ℝ (Fin 3)))
    (fun u hu => by rw [TangleB.Curve.smoothStep_of_le hu, AffineMap.lineMap_apply_zero])
    (fun u hu => by rw [TangleB.Curve.smoothStep_of_ge hu, AffineMap.lineMap_apply_one]) hf0 hf1
  -- the curve stays in `F`
  have hAF : ∀ t, A t ∈ F := by
    intro t
    obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ (by positivity) t
    rw [e]
    rcases le_or_gt t' Real.pi with h | h
    · rw [hA1 t' ⟨ht'.1, h⟩]
      exact Subtype.coe_prop _
    · have e1 : 0 ≤ t' / Real.pi - 1 := by rw [sub_nonneg, le_div_iff₀ hπ]; linarith
      have e2 : t' / Real.pi - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hπ]; linarith [ht'.2]
      rw [hA2 t' ⟨h.le, ht'.2.le⟩, hfγ ⟨_, e1, e2⟩]
      exact Subtype.coe_prop _
  obtain ⟨α, hα⟩ := exists_circleMap_of_periodic (f := fun t => (⟨A t, hAF t⟩ : F))
    (hA.continuous.subtype_mk _) (fun t => Subtype.ext (hper t))
  have hαA : ∀ t : ℝ, (α (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = A t := fun t => by
    rw [hα t]
  refine ⟨α, ?_, fun t ht => by rw [hαA, hA1 t ht], fun t ht => by rw [hαA, hA2 t ht], ?_⟩
  · have e : (fun t : ℝ => (α (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = A := funext hαA
    rw [e]
    exact hA
  · -- the loop that runs along the reparametrised chord and then along the arc
    have h0 : stepI 0 = 0 := Subtype.ext (TangleB.Curve.smoothStep_of_le (by norm_num))
    have h1 : stepI 1 = 1 := Subtype.ext (TangleB.Curve.smoothStep_of_ge (by norm_num))
    have hrep : FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (((Surface.chordPath W hW p q).reparam stepI
          stepI.continuous h0 h1).trans γ))) α := by
      refine FundamentalGroup.representsLoop_fromPath _ α fun t => ?_
      apply Subtype.ext
      rw [hαA, Path.trans_apply]
      split_ifs with h
      · have e1 : 2 * Real.pi * (t : ℝ) ∈ Icc 0 Real.pi :=
          ⟨by have := t.2.1; positivity, by nlinarith [t.2.1]⟩
        have e2 : 2 * Real.pi * (t : ℝ) / Real.pi = 2 * t := by field_simp
        rw [hA1 _ e1, e2]
        rfl
      · have h' : 1 / 2 < (t : ℝ) := not_le.1 h
        have e1 : 2 * Real.pi * (t : ℝ) ∈ Icc Real.pi (2 * Real.pi) :=
          ⟨by nlinarith, by nlinarith [t.2.2]⟩
        have e2 : 2 * Real.pi * (t : ℝ) / Real.pi - 1 = 2 * t - 1 := by field_simp
        rw [hA2 _ e1, e2]
        exact hfγ ⟨2 * (t : ℝ) - 1, _⟩
    have hhom : (((Surface.chordPath W hW p q).reparam stepI stepI.continuous h0 h1).trans
        γ).Homotopic ((Surface.chordPath W hW p q).trans γ) :=
      Path.Homotopic.hcomp ⟨(Path.Homotopy.reparam _ _ stepI.continuous h0 h1).symm⟩
        (Path.Homotopic.refl γ)
    rwa [show Path.Homotopic.Quotient.mk (((Surface.chordPath W hW p q).reparam stepI
      stepI.continuous h0 h1).trans γ) = Path.Homotopic.Quotient.mk
        ((Surface.chordPath W hW p q).trans γ) from Quotient.sound hhom] at hrep

end Curve

section Crossing

/-- The velocity of a chord run with the smooth step and carried along by a smooth map `ψ`. -/
theorem hasDerivAt_lineMap_smoothStep {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ ψ) (a b : EuclideanSpace ℝ (Fin 2)) {A : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ u ∈ Icc 0 Real.pi, A u = ψ (AffineMap.lineMap a b (smoothStep (u / Real.pi))))
    {u : ℝ} (hu : u ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    HasDerivAt A (fderiv ℝ ψ (AffineMap.lineMap a b (smoothStep u))
      ((deriv smoothStep u * (1 / Real.pi)) • (b - a))) (Real.pi * u) := by
  have hπ := Real.pi_pos
  have e0 : Real.pi * u / Real.pi = u := by field_simp
  have h1 : HasDerivAt (fun v : ℝ => smoothStep (v / Real.pi))
      (deriv smoothStep u * (1 / Real.pi)) (Real.pi * u) := by
    have hin : HasDerivAt (fun v : ℝ => v / Real.pi) (1 / Real.pi) (Real.pi * u) := by
      simpa using (hasDerivAt_id (Real.pi * u)).div_const Real.pi
    have hs : HasDerivAt smoothStep (deriv smoothStep u) (Real.pi * u / Real.pi) := by
      rw [e0]
      exact (TangleB.Curve.smoothStep_differentiableAt u).hasDerivAt
    exact HasDerivAt.comp (h := fun v : ℝ => v / Real.pi) (Real.pi * u) hs hin
  have h2 : HasDerivAt (fun v : ℝ => AffineMap.lineMap a b (smoothStep (v / Real.pi)))
      ((deriv smoothStep u * (1 / Real.pi)) • (b - a)) (Real.pi * u) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (h1.smul_const (b - a)).add_const a
  have h3 : HasFDerivAt ψ (fderiv ℝ ψ (AffineMap.lineMap a b (smoothStep u)))
      (AffineMap.lineMap a b (smoothStep (Real.pi * u / Real.pi))) := by
    rw [e0]
    exact ((hψ.differentiable (by simp)) _).hasFDerivAt
  have h4 := h3.comp_hasDerivAt (Real.pi * u) h2
  refine h4.congr_of_eventuallyEq ?_
  have hmem : Ioo 0 Real.pi ∈ 𝓝 (Real.pi * u) :=
    Ioo_mem_nhds (by have := hu.1; positivity) (by nlinarith [hu.2])
  filter_upwards [hmem] with v hv
  exact hA v ⟨hv.1.le, hv.2.le⟩

/-- **Two closed curves crossing once.**  Let `A` and `B` be curves of period `2π` that run
during `[0, π]` along two chords of the unit disc, carried along by an injective immersion `ψ`,
and during `[π, 2π]` in sets `SA` and `SB`.  If the chords have four distinct end points on the
unit circle and cross, if `SA` and `SB` are disjoint and each of them misses the chord of the
other curve, then `A` and `B` meet for exactly one pair of parameters modulo `2π`, and their
velocities there are linearly independent. -/
theorem exists_unique_crossing {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContDiff ℝ ∞ ψ) (hinj : Function.Injective ψ)
    (hder : ∀ x, Function.Injective (fderiv ℝ ψ x)) {p : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, ‖p i‖ = 1) (hpi : Function.Injective p) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hst : AffineMap.lineMap (p 0) (p 2) s = AffineMap.lineMap (p 1) (p 3) t)
    {A B : ℝ → EuclideanSpace ℝ (Fin 3)} (hAp : Function.Periodic A (2 * Real.pi))
    (hBp : Function.Periodic B (2 * Real.pi))
    (hA1 : ∀ u ∈ Icc 0 Real.pi,
      A u = ψ (AffineMap.lineMap (p 0) (p 2) (smoothStep (u / Real.pi))))
    (hB1 : ∀ u ∈ Icc 0 Real.pi,
      B u = ψ (AffineMap.lineMap (p 1) (p 3) (smoothStep (u / Real.pi))))
    {SA SB : Set (EuclideanSpace ℝ (Fin 3))} (hA2 : ∀ u ∈ Icc Real.pi (2 * Real.pi), A u ∈ SA)
    (hB2 : ∀ u ∈ Icc Real.pi (2 * Real.pi), B u ∈ SB) (hSAB : Disjoint SA SB)
    (hSA : ∀ v ∈ Icc (0 : ℝ) 1, ψ (AffineMap.lineMap (p 1) (p 3) v) ∉ SA)
    (hSB : ∀ v ∈ Icc (0 : ℝ) 1, ψ (AffineMap.lineMap (p 0) (p 2) v) ∉ SB) :
    ∃ s₀ t₀ : ℝ, A s₀ = B t₀ ∧
      (∀ s t : ℝ, A s = B t →
        (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
      LinearIndependent ℝ ![deriv A s₀, deriv B t₀] := by
  have hπ := Real.pi_pos
  obtain ⟨ua, hua, hsa⟩ := TangleB.Curve.exists_smoothStep_eq hs
  obtain ⟨ub, hub, hsb⟩ := TangleB.Curve.exists_smoothStep_eq ht
  have ea : Real.pi * ua / Real.pi = ua := by field_simp
  have eb : Real.pi * ub / Real.pi = ub := by field_simp
  have hma : Real.pi * ua ∈ Icc 0 Real.pi :=
    ⟨by have := hua.1; positivity, by nlinarith [hua.2]⟩
  have hmb : Real.pi * ub ∈ Icc 0 Real.pi :=
    ⟨by have := hub.1; positivity, by nlinarith [hub.2]⟩
  have hstep : ∀ v : ℝ, smoothStep v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨TangleB.Curve.smoothStep_nonneg v, TangleB.Curve.smoothStep_le_one v⟩
  refine ⟨Real.pi * ua, Real.pi * ub, ?_, ?_, ?_⟩
  · rw [hA1 _ hma, hB1 _ hmb, ea, eb, hsa, hsb, hst]
  · intro s' t' h
    obtain ⟨m, hm⟩ := Reidemeister.exists_int_sub_mem_Ico (mul_pos two_pos hπ) s'
    obtain ⟨n, hn⟩ := Reidemeister.exists_int_sub_mem_Ico (mul_pos two_pos hπ) t'
    have h' : A (s' - m * (2 * Real.pi)) = B (t' - n * (2 * Real.pi)) := by
      rw [hAp.sub_int_mul_eq, hBp.sub_int_mul_eq, h]
    rcases le_or_gt (s' - m * (2 * Real.pi)) Real.pi with c1 | c1 <;>
      rcases le_or_gt (t' - n * (2 * Real.pi)) Real.pi with c2 | c2
    · rw [hA1 _ ⟨hm.1, c1⟩, hB1 _ ⟨hn.1, c2⟩] at h'
      obtain ⟨h1, h2⟩ := lineMap_eq_lineMap_unique hp hpi hst (hinj h')
      have k1 := TangleB.Curve.eq_of_smoothStep_eq (x := ua) (by rw [hsa]; exact hs.1)
        (by rw [hsa]; exact hs.2) (h1.trans hsa.symm)
      have k2 := TangleB.Curve.eq_of_smoothStep_eq (x := ub) (by rw [hsb]; exact ht.1)
        (by rw [hsb]; exact ht.2) (h2.trans hsb.symm)
      rw [div_eq_iff hπ.ne'] at k1 k2
      exact ⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩
    · exfalso
      rw [hA1 _ ⟨hm.1, c1⟩] at h'
      exact hSB _ (hstep _) (h' ▸ hB2 _ ⟨c2.le, hn.2.le⟩)
    · exfalso
      rw [hB1 _ ⟨hn.1, c2⟩] at h'
      exact hSA _ (hstep _) (h' ▸ hA2 _ ⟨c1.le, hm.2.le⟩)
    · exfalso
      exact Set.disjoint_left.1 hSAB (hA2 _ ⟨c1.le, hm.2.le⟩) (h' ▸ hB2 _ ⟨c2.le, hn.2.le⟩)
  · have dA := (hasDerivAt_lineMap_smoothStep hψ (p 0) (p 2) hA1 hua).deriv
    have dB := (hasDerivAt_lineMap_smoothStep hψ (p 1) (p 3) hB1 hub).deriv
    rw [hsa] at dA
    rw [hsb, ← hst] at dB
    rw [dA, dB]
    have hli := linearIndependent_chords hp hpi hst
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro a b hab
    have pa : 0 < deriv smoothStep ua * (1 / Real.pi) :=
      mul_pos (TangleB.Curve.deriv_smoothStep_pos hua.1 hua.2) (by positivity)
    have pb : 0 < deriv smoothStep ub * (1 / Real.pi) :=
      mul_pos (TangleB.Curve.deriv_smoothStep_pos hub.1 hub.2) (by positivity)
    have hab' : fderiv ℝ ψ (AffineMap.lineMap (p 0) (p 2) s)
        ((a * (deriv smoothStep ua * (1 / Real.pi))) • (p 2 - p 0) +
          (b * (deriv smoothStep ub * (1 / Real.pi))) • (p 3 - p 1)) =
        fderiv ℝ ψ (AffineMap.lineMap (p 0) (p 2) s) 0 := by
      rw [map_add, map_smul, map_smul, map_zero, ← hab, map_smul, map_smul, smul_smul, smul_smul]
    obtain ⟨h1, h2⟩ := hli _ _ (hder _ hab')
    exact ⟨(mul_eq_zero.1 h1).resolve_right pa.ne', (mul_eq_zero.1 h2).resolve_right pb.ne'⟩

end Crossing

section Main

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- Disjoint sets, one compact and one closed, have disjoint `η`-neighbourhoods for all small
`η > 0`. -/
theorem eventually_disjoint_thickening {X : Type*} [PseudoMetricSpace X] {s t : Set X}
    (hs : IsCompact s) (ht : IsClosed t) (hst : Disjoint s t) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), Disjoint (thickening η s) (thickening η t) := by
  obtain ⟨δ, hδ, h⟩ := hst.exists_thickenings hs ht
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη
  exact h.mono (thickening_mono hη.2.le _) (thickening_mono hη.2.le _)

/-- A path of `F` that stays off `C`, as a path of `F \ C`. -/
def pathDiff {x y : F} (γ : Path x y) (h : ∀ t, (γ t : EuclideanSpace ℝ (Fin 3)) ∉ C) :
    Path (⟨x, x.2, by simpa using h 0⟩ : ↥(F \ C)) ⟨y, y.2, by simpa using h 1⟩ where
  toFun t := ⟨γ t, (γ t).2, h t⟩
  continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The points of a chord of the unit disc lie in the closed unit disc. -/
theorem lineMap_mem_closedBall {p q : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap p q v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h : segment ℝ p q ⊆ closedBall 0 1 :=
    (convex_closedBall 0 1).segment_subset (by simp [hp]) (by simp [hq])
  exact h (by rw [segment_eq_image_lineMap]; exact ⟨v, hv, rfl⟩)

/-- An arc from one end of a chord of the unit disc to the other end that meets the closed disc
only at its end points misses every chord with other end points. -/
theorem arc_ne_chord {W : EuclideanSpace ℝ (Fin 2) → F} (hW : Function.Injective W)
    {p₁ p₂ q₁ q₂ : EuclideanSpace ℝ (Fin 2)} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hq₁ : ‖q₁‖ = 1) (hq₂ : ‖q₂‖ = 1) (hq : q₁ ≠ q₂) (h11 : p₁ ≠ q₁) (h12 : p₁ ≠ q₂)
    (h21 : p₂ ≠ q₁) (h22 : p₂ ≠ q₂) (γ : Path (W p₁) (W p₂))
    (hγ : ∀ t, γ t ∈ W '' closedBall 0 1 → t = 0 ∨ t = 1) (t : I) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : γ t ≠ W (AffineMap.lineMap q₁ q₂ v) := by
  intro h
  have hend : AffineMap.lineMap q₁ q₂ v = p₁ ∨ AffineMap.lineMap q₁ q₂ v = p₂ := by
    rcases hγ t ⟨_, lineMap_mem_closedBall hq₁ hq₂ hv, h.symm⟩ with rfl | rfl
    · exact Or.inl (hW (h.symm.trans γ.source))
    · exact Or.inr (hW (h.symm.trans γ.target))
  have hnorm : ‖AffineMap.lineMap q₁ q₂ v‖ = 1 := by
    rcases hend with h' | h' <;> rw [h'] <;> assumption
  rcases eq_zero_or_eq_one_of_norm_lineMap_eq_one hq₁ hq₂ hq hnorm with rfl | rfl
  · rw [AffineMap.lineMap_apply_zero] at hend
    rcases hend with h' | h'
    · exact h11 h'.symm
    · exact h21 h'.symm
  · rw [AffineMap.lineMap_apply_one] at hend
    rcases hend with h' | h'
    · exact h12 h'.symm
    · exact h22 h'.symm

/-- **Closed curves from chords and arcs, for any property of the classes.**  Let `W k`,
`k < g`, be smooth discs in the subset `F` of `ℝ³`, open embeddings of the plane with pairwise
disjoint closed unit discs, and in each of them two crossing chords with four distinct end
points on the unit circle; let the ends of each chord be joined outside the discs by an arc of
`F` off `C`, all arcs being pairwise disjoint.  If the arcs of `F \ C` can be made smooth, by a
homotopy and as close to the given arc as one likes, then there are `2g` closed curves `α k`,
`β k` in `F`, smooth as periodic curves of `ℝ³`, each of them running in its disc `W k` or off
`C`, such that `α k` and `β k` meet for exactly one pair of parameters modulo `2π`,
transversally, and curves with different indices are disjoint.  Every property `Φ` of two
families of elements of the abelianised fundamental group that holds for the classes of the
loops `chord · arc`, carried to the base point along any paths, holds for the classes of the
curves `α k` and `β k`. -/
theorem exists_symplectic_curves_of_chords_of_motive {g : ℕ}
    (hsmooth : ∀ {a b : ↥(F \ C)} (γ : Path a b) {η : ℝ}, 0 < η →
      ∃ (γ' : Path a b) (f : ℝ → EuclideanSpace ℝ (Fin 3)), γ'.Homotopic γ ∧ ContDiff ℝ ∞ f ∧
        (∀ t : I, f t = (γ' t : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ t : ℝ, t ≤ 1 / 3 → f t = a) ∧ (∀ t : ℝ, 2 / 3 ≤ t → f t = b) ∧
        ∀ t : I, ∃ t' : I,
          dist (γ' t : EuclideanSpace ℝ (Fin 3)) (γ t' : EuclideanSpace ℝ (Fin 3)) < η)
    (W : Fin g → EuclideanSpace ℝ (Fin 2) → F) (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (hWsm : ∀ k, ContDiff ℝ ∞ fun x => (W k x : EuclideanSpace ℝ (Fin 3)))
    (hWder : ∀ k x, Function.Injective
      (fderiv ℝ (fun x => (W k x : EuclideanSpace ℝ (Fin 3))) x))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1))
    (P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2)) (hPn : ∀ k i, ‖P k i‖ = 1)
    (hPi : ∀ k, Function.Injective (P k))
    (hcross : ∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t)
    (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1)))
    (hcaC : ∀ k t, (ca k t : EuclideanSpace ℝ (Fin 3)) ∉ C)
    (hcbC : ∀ k t, (cb k t : EuclideanSpace ℝ (Fin 3)) ∉ C)
    (hcad : ∀ k l t, ca k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1))
    (hcbd : ∀ k l t, cb k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1))
    (hcacb : ∀ k l t t', ca k t ≠ cb l t')
    (hcc : ∀ k l, k ≠ l → ∀ t t', ca k t ≠ ca l t' ∧ cb k t ≠ cb l t')
    (Φ : ∀ x₀ : F, (Fin g → Abelianization (FundamentalGroup F x₀)) →
      (Fin g → Abelianization (FundamentalGroup F x₀)) → Prop)
    (hgen : ∀ (x₀ : F) (qa : ∀ k, Path x₀ (W k (P k 0))) (qb : ∀ k, Path x₀ (W k (P k 1))),
      Φ x₀
        (fun k => Abelianization.of (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((qa k).trans
              (((Surface.chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
                (qa k).symm)))))
        (fun k => Abelianization.of (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((qb k).trans
              (((Surface.chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
                (qb k).symm)))))) :
    ∃ α β : Fin g → C(Circle, F),
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k z, (α k z : EuclideanSpace ℝ (Fin 3)) ∉ C ∨ ∃ x, α k z = W k x) ∧
      (∀ k z, (β k z : EuclideanSpace ℝ (Fin 3)) ∉ C ∨ ∃ x, β k z = W k x) ∧
      (∀ k, ∃ s₀ t₀ : ℝ,
        (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
        (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
          (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
        LinearIndependent ℝ
          ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
            deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀]) ∧
      (∀ k l, k ≠ l → ∀ z w,
        (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
          (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w) ∧
      ∀ (x₀ : F) (γα γβ : Fin g → FundamentalGroup F x₀),
        (∀ k, FundamentalGroup.RepresentsLoop (γα k) (α k)) →
        (∀ k, FundamentalGroup.RepresentsLoop (γβ k) (β k)) →
          Φ x₀ (fun k => Abelianization.of (γα k)) (fun k => Abelianization.of (γβ k)) := by
  classical
  have hπ := Real.pi_pos
  have hWc : ∀ k, Continuous (W k) := fun k => (hW k).continuous
  have hWinj : ∀ k, Function.Injective (W k) := fun k => (hW k).injective
  have hWE : ∀ k, Continuous fun x => (W k x : EuclideanSpace ℝ (Fin 3)) := fun k =>
    continuous_subtype_val.comp (hWc k)
  have hP : ∀ k (i j : Fin 4), i ≠ j → P k i ≠ P k j := fun k i j hij h => hij (hPi k h)
  -- the compact sets: the arcs, the closed discs and the chords
  let Ka : Fin g → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
    range fun t : I => (ca k t : EuclideanSpace ℝ (Fin 3))
  let Kb : Fin g → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
    range fun t : I => (cb k t : EuclideanSpace ℝ (Fin 3))
  let D : Fin g → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
    (fun x => (W k x : EuclideanSpace ℝ (Fin 3))) '' closedBall 0 1
  let Da : Fin g → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
    (fun v : ℝ => (W k (AffineMap.lineMap (P k 0) (P k 2) v) : EuclideanSpace ℝ (Fin 3))) ''
      Icc 0 1
  let Db : Fin g → Set (EuclideanSpace ℝ (Fin 3)) := fun k =>
    (fun v : ℝ => (W k (AffineMap.lineMap (P k 1) (P k 3) v) : EuclideanSpace ℝ (Fin 3))) ''
      Icc 0 1
  have hKa : ∀ k, IsCompact (Ka k) := fun k =>
    isCompact_range (continuous_subtype_val.comp (ca k).continuous)
  have hKb : ∀ k, IsCompact (Kb k) := fun k =>
    isCompact_range (continuous_subtype_val.comp (cb k).continuous)
  have hD : ∀ k, IsCompact (D k) := fun k => (isCompact_closedBall 0 1).image (hWE k)
  have hDa : ∀ k, IsCompact (Da k) := fun k =>
    isCompact_Icc.image ((hWE k).comp AffineMap.lineMap_continuous)
  have hDb : ∀ k, IsCompact (Db k) := fun k =>
    isCompact_Icc.image ((hWE k).comp AffineMap.lineMap_continuous)
  have hchordD : ∀ k (i j : Fin 4) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      (W k (AffineMap.lineMap (P k i) (P k j) v) : EuclideanSpace ℝ (Fin 3)) ∈ D k :=
    fun k i j v hv => ⟨_, lineMap_mem_closedBall (hPn k i) (hPn k j) hv, rfl⟩
  -- the disjoint pairs among them
  have d1 : ∀ k, Disjoint (Ka k) (Db k) := by
    intro k
    rw [Set.disjoint_left]
    rintro x ⟨t, rfl⟩ ⟨v, hv, hx⟩
    exact arc_ne_chord (hWinj k) (hPn k 2) (hPn k 0) (hPn k 1) (hPn k 3)
      (hP k 1 3 (by decide)) (hP k 2 1 (by decide)) (hP k 2 3 (by decide))
      (hP k 0 1 (by decide)) (hP k 0 3 (by decide)) (ca k) (fun t h => (hcad k k t h).2) t hv
      (Subtype.ext hx.symm)
  have d2 : ∀ k, Disjoint (Kb k) (Da k) := by
    intro k
    rw [Set.disjoint_left]
    rintro x ⟨t, rfl⟩ ⟨v, hv, hx⟩
    exact arc_ne_chord (hWinj k) (hPn k 3) (hPn k 1) (hPn k 0) (hPn k 2)
      (hP k 0 2 (by decide)) (hP k 3 0 (by decide)) (hP k 3 2 (by decide))
      (hP k 1 0 (by decide)) (hP k 1 2 (by decide)) (cb k) (fun t h => (hcbd k k t h).2) t hv
      (Subtype.ext hx.symm)
  have d3 : ∀ k l, Disjoint (Ka k) (Kb l) := by
    intro k l
    rw [Set.disjoint_left]
    rintro x ⟨t, rfl⟩ ⟨t', hx⟩
    exact hcacb k l t t' (Subtype.ext hx.symm)
  have d4 : ∀ k l, k ≠ l → Disjoint (Ka k) (Ka l) ∧ Disjoint (Kb k) (Kb l) ∧
      Disjoint (Ka k) (D l) ∧ Disjoint (Kb k) (D l) := by
    intro k l hkl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ ⟨t', hx⟩
      exact (hcc k l hkl t t').1 (Subtype.ext hx.symm)
    · rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ ⟨t', hx⟩
      exact (hcc k l hkl t t').2 (Subtype.ext hx.symm)
    · rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ ⟨y, hy, hx⟩
      exact hkl (hcad k l t ⟨y, hy, Subtype.ext hx⟩).1.symm
    · rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ ⟨y, hy, hx⟩
      exact hkl (hcbd k l t ⟨y, hy, Subtype.ext hx⟩).1.symm
  -- a distance `η` that keeps them apart
  have ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧
      (∀ k, Disjoint (thickening η (Ka k)) (thickening η (Db k))) ∧
      (∀ k, Disjoint (thickening η (Kb k)) (thickening η (Da k))) ∧
      (∀ k l, Disjoint (thickening η (Ka k)) (thickening η (Kb l))) ∧
      ∀ k l, k ≠ l → Disjoint (thickening η (Ka k)) (thickening η (Ka l)) ∧
        Disjoint (thickening η (Kb k)) (thickening η (Kb l)) ∧
        Disjoint (thickening η (Ka k)) (thickening η (D l)) ∧
        Disjoint (thickening η (Kb k)) (thickening η (D l)) := by
    refine eventually_mem_nhdsWithin.and ((Filter.eventually_all.2 fun k =>
      eventually_disjoint_thickening (hKa k) (hDb k).isClosed (d1 k)).and
      ((Filter.eventually_all.2 fun k =>
        eventually_disjoint_thickening (hKb k) (hDa k).isClosed (d2 k)).and
      ((Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l =>
        eventually_disjoint_thickening (hKa k) (hKb l).isClosed (d3 k l)).and
      (Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_))))
    by_cases hkl : k = l
    · exact Filter.Eventually.of_forall fun η h => absurd hkl h
    · obtain ⟨h1, h2, h3, h4⟩ := d4 k l hkl
      filter_upwards [eventually_disjoint_thickening (hKa k) (hKa l).isClosed h1,
        eventually_disjoint_thickening (hKb k) (hKb l).isClosed h2,
        eventually_disjoint_thickening (hKa k) (hD l).isClosed h3,
        eventually_disjoint_thickening (hKb k) (hD l).isClosed h4] with η e1 e2 e3 e4 _
      exact ⟨e1, e2, e3, e4⟩
  obtain ⟨η, hη, E1, E2, E3, E4⟩ := ev.exists
  -- the smooth arcs
  have hSa := fun k => hsmooth (pathDiff (ca k) (hcaC k)) hη
  have hSb := fun k => hsmooth (pathDiff (cb k) (hcbC k)) hη
  choose γa fa hγa hfa hfaγ hfa0 hfa1 hneara using hSa
  choose γb fb hγb hfb hfbγ hfb0 hfb1 hnearb using hSb
  let γaF : ∀ k, Path (W k (P k 2)) (W k (P k 0)) := fun k =>
    (γa k).map (inclDiff F C).continuous
  let γbF : ∀ k, Path (W k (P k 3)) (W k (P k 1)) := fun k =>
    (γb k).map (inclDiff F C).continuous
  have hγaF : ∀ k, (γaF k).Homotopic (ca k) := fun k => (hγa k).map (inclDiff F C)
  have hγbF : ∀ k, (γbF k).Homotopic (cb k) := fun k => (hγb k).map (inclDiff F C)
  -- the closed curves
  have hcurveA := fun k => exists_chord_arc_curve (hWc k) (hWsm k) (P k 0) (P k 2) (γaF k)
    (hfa k) (fun t => hfaγ k t) (hfa0 k) (hfa1 k)
  have hcurveB := fun k => exists_chord_arc_curve (hWc k) (hWsm k) (P k 1) (P k 3) (γbF k)
    (hfb k) (fun t => hfbγ k t) (hfb0 k) (hfb1 k)
  choose α hαsm hα1 hα2 hαrep using hcurveA
  choose β hβsm hβ1 hβ2 hβrep using hcurveB
  -- where the curves run
  have hstep : ∀ v : ℝ, smoothStep v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨TangleB.Curve.smoothStep_nonneg v, TangleB.Curve.smoothStep_le_one v⟩
  have hunit : ∀ u ∈ Icc Real.pi (2 * Real.pi), u / Real.pi - 1 ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    constructor
    · rw [sub_nonneg, le_div_iff₀ hπ]; linarith [hu.1]
    · rw [sub_le_iff_le_add, div_le_iff₀ hπ]; linarith [hu.2]
  have hαth : ∀ k, ∀ u ∈ Icc Real.pi (2 * Real.pi),
      (α k (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) ∈ thickening η (Ka k) := by
    intro k u hu
    obtain ⟨t', ht'⟩ := hneara k ⟨_, hunit u hu⟩
    rw [hα2 k u hu, hfaγ k ⟨_, hunit u hu⟩]
    exact mem_thickening_iff.2 ⟨_, ⟨t', rfl⟩, ht'⟩
  have hβth : ∀ k, ∀ u ∈ Icc Real.pi (2 * Real.pi),
      (β k (Circle.exp u) : EuclideanSpace ℝ (Fin 3)) ∈ thickening η (Kb k) := by
    intro k u hu
    obtain ⟨t', ht'⟩ := hnearb k ⟨_, hunit u hu⟩
    rw [hβ2 k u hu, hfbγ k ⟨_, hunit u hu⟩]
    exact mem_thickening_iff.2 ⟨_, ⟨t', rfl⟩, ht'⟩
  have hexp : ∀ z : Circle, ∃ u ∈ Ico 0 (2 * Real.pi), Circle.exp u = z := by
    intro z
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    obtain ⟨m, hm⟩ := Reidemeister.exists_int_sub_mem_Ico (mul_pos two_pos hπ) x
    exact ⟨_, hm, Circle.periodic_exp.sub_int_mul_eq m⟩
  have hαrange : ∀ k z, (α k z : EuclideanSpace ℝ (Fin 3)) ∈ D k ∪ thickening η (Ka k) := by
    intro k z
    obtain ⟨u, hu, rfl⟩ := hexp z
    rcases le_or_gt u Real.pi with h | h
    · rw [hα1 k u ⟨hu.1, h⟩]
      exact Or.inl (hchordD k 0 2 _ (hstep _))
    · exact Or.inr (hαth k u ⟨h.le, hu.2.le⟩)
  have hβrange : ∀ k z, (β k z : EuclideanSpace ℝ (Fin 3)) ∈ D k ∪ thickening η (Kb k) := by
    intro k z
    obtain ⟨u, hu, rfl⟩ := hexp z
    rcases le_or_gt u Real.pi with h | h
    · rw [hβ1 k u ⟨hu.1, h⟩]
      exact Or.inl (hchordD k 1 3 _ (hstep _))
    · exact Or.inr (hβth k u ⟨h.le, hu.2.le⟩)
  have hsub : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), s ⊆ thickening η s := fun s =>
    self_subset_thickening hη s
  refine ⟨α, β, hαsm, hβsm, fun k z => ?_, fun k z => ?_, fun k => ?_, fun k l hkl z w => ?_,
    fun x₀ γα γβ hγα hγβ => ?_⟩
  · -- the curve `α k` runs in the disc or off `C`
    obtain ⟨u, hu, rfl⟩ := hexp z
    rcases le_or_gt u Real.pi with h | h
    · exact Or.inr ⟨_, Subtype.ext (hα1 k u ⟨hu.1, h⟩)⟩
    · left
      rw [hα2 k u ⟨h.le, hu.2.le⟩, hfaγ k ⟨_, hunit u ⟨h.le, hu.2.le⟩⟩]
      exact (γa k ⟨_, hunit u ⟨h.le, hu.2.le⟩⟩).2.2
  · -- the curve `β k` runs in the disc or off `C`
    obtain ⟨u, hu, rfl⟩ := hexp z
    rcases le_or_gt u Real.pi with h | h
    · exact Or.inr ⟨_, Subtype.ext (hβ1 k u ⟨hu.1, h⟩)⟩
    · left
      rw [hβ2 k u ⟨h.le, hu.2.le⟩, hfbγ k ⟨_, hunit u ⟨h.le, hu.2.le⟩⟩]
      exact (γb k ⟨_, hunit u ⟨h.le, hu.2.le⟩⟩).2.2
  · -- the two curves of one disc cross once
    obtain ⟨s, hs, t, ht, hst⟩ := hcross k
    exact exists_unique_crossing (hWsm k) (fun x y h => hWinj k (Subtype.ext h)) (hWder k)
      (hPn k) (hPi k) hs ht hst
      (A := fun t => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (B := fun t => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => by simp only [Circle.exp_add_two_pi])
      (fun t => by simp only [Circle.exp_add_two_pi]) (hα1 k) (hβ1 k) (hαth k) (hβth k)
      (E3 k k)
      (fun v hv => Set.disjoint_right.1 (E1 k) (hsub _ ⟨v, hv, rfl⟩))
      (fun v hv => Set.disjoint_right.1 (E2 k) (hsub _ ⟨v, hv, rfl⟩))
  · -- curves of different discs are disjoint
    have hDD : Disjoint (D k) (D l) := by
      rw [Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      exact Set.disjoint_left.1 (hdisj hkl) ⟨a, ha, rfl⟩ ⟨b, hb, Subtype.ext hab⟩
    obtain ⟨e1, e2, e3, e4⟩ := E4 k l hkl
    obtain ⟨-, -, e3', e4'⟩ := E4 l k (Ne.symm hkl)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := hαrange k z
      have h2 := hαrange l w
      rw [h] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Set.disjoint_left.1 hDD h1 h2
      · exact Set.disjoint_left.1 e3' h2 (hsub _ h1)
      · exact Set.disjoint_left.1 e3 h1 (hsub _ h2)
      · exact Set.disjoint_left.1 e1 h1 h2
    · have h1 := hαrange k z
      have h2 := hβrange l w
      rw [h] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Set.disjoint_left.1 hDD h1 h2
      · exact Set.disjoint_left.1 e4' h2 (hsub _ h1)
      · exact Set.disjoint_left.1 e3 h1 (hsub _ h2)
      · exact Set.disjoint_left.1 (E3 k l) h1 h2
    · have h1 := hβrange k z
      have h2 := hβrange l w
      rw [h] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Set.disjoint_left.1 hDD h1 h2
      · exact Set.disjoint_left.1 e4' h2 (hsub _ h1)
      · exact Set.disjoint_left.1 e4 h1 (hsub _ h2)
      · exact Set.disjoint_left.1 e2 h1 h2
  · -- the classes of the curves generate
    have hJa : ∀ k, Joined x₀ (W k (P k 0)) := fun k =>
      (hγα k).joined.trans (hαrep k).joined.symm
    have hJb : ∀ k, Joined x₀ (W k (P k 1)) := fun k =>
      (hγβ k).joined.trans (hβrep k).joined.symm
    have key := hgen x₀ (fun k => (hJa k).somePath) (fun k => (hJb k).somePath)
    have ea : ∀ k, Abelianization.of (γα k) = Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((hJa k).somePath.trans
          (((Surface.chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
            (hJa k).somePath.symm)))) := by
      intro k
      refine Abelianization.of_eq_of_isConj
        ((hγα k).isConj (FundamentalGroup.RepresentsLoop.trans_trans_symm _ ?_))
      have e : Path.Homotopic.Quotient.mk
          ((Surface.chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)) =
          Path.Homotopic.Quotient.mk
            ((Surface.chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (γaF k)) :=
        Quotient.sound (Path.Homotopic.hcomp (Path.Homotopic.refl _) (hγaF k).symm)
      rw [e]
      exact hαrep k
    have eb : ∀ k, Abelianization.of (γβ k) = Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((hJb k).somePath.trans
          (((Surface.chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
            (hJb k).somePath.symm)))) := by
      intro k
      refine Abelianization.of_eq_of_isConj
        ((hγβ k).isConj (FundamentalGroup.RepresentsLoop.trans_trans_symm _ ?_))
      have e : Path.Homotopic.Quotient.mk
          ((Surface.chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)) =
          Path.Homotopic.Quotient.mk
            ((Surface.chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (γbF k)) :=
        Quotient.sound (Path.Homotopic.hcomp (Path.Homotopic.refl _) (hγbF k).symm)
      rw [e]
      exact hβrep k
    rw [show (fun k => Abelianization.of (γα k)) = _ from funext ea,
      show (fun k => Abelianization.of (γβ k)) = _ from funext eb]
    exact key

/-- **Closed curves from chords and arcs.**  Let `W k`, `k < g`, be smooth discs in the subset
`F` of `ℝ³`, open embeddings of the plane with pairwise disjoint closed unit discs, and in each
of them two crossing chords with four distinct end points on the unit circle; let the ends of
each chord be joined outside the discs by an arc of `F` off `C`, all arcs being pairwise
disjoint, such that the loops `chord · arc` generate the abelianised fundamental group of `F`.
If the arcs of `F \ C` can be made smooth, by a homotopy and as close to the given arc as one
likes, then there are `2g` closed curves `α k`, `β k` in `F`, smooth as periodic curves of `ℝ³`,
such that `α k` and `β k` meet for exactly one pair of parameters modulo `2π`, transversally,
curves with different indices are disjoint, and the classes of the curves generate the
abelianised fundamental group of `F`. -/
theorem exists_symplectic_curves_of_chords {g : ℕ}
    (hsmooth : ∀ {a b : ↥(F \ C)} (γ : Path a b) {η : ℝ}, 0 < η →
      ∃ (γ' : Path a b) (f : ℝ → EuclideanSpace ℝ (Fin 3)), γ'.Homotopic γ ∧ ContDiff ℝ ∞ f ∧
        (∀ t : I, f t = (γ' t : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ t : ℝ, t ≤ 1 / 3 → f t = a) ∧ (∀ t : ℝ, 2 / 3 ≤ t → f t = b) ∧
        ∀ t : I, ∃ t' : I,
          dist (γ' t : EuclideanSpace ℝ (Fin 3)) (γ t' : EuclideanSpace ℝ (Fin 3)) < η)
    (W : Fin g → EuclideanSpace ℝ (Fin 2) → F) (hW : ∀ k, Topology.IsOpenEmbedding (W k))
    (hWsm : ∀ k, ContDiff ℝ ∞ fun x => (W k x : EuclideanSpace ℝ (Fin 3)))
    (hWder : ∀ k x, Function.Injective
      (fderiv ℝ (fun x => (W k x : EuclideanSpace ℝ (Fin 3))) x))
    (hdisj : Pairwise fun k l => Disjoint (W k '' closedBall 0 1) (W l '' closedBall 0 1))
    (P : Fin g → Fin 4 → EuclideanSpace ℝ (Fin 2)) (hPn : ∀ k i, ‖P k i‖ = 1)
    (hPi : ∀ k, Function.Injective (P k))
    (hcross : ∀ k, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      AffineMap.lineMap (P k 0) (P k 2) s = AffineMap.lineMap (P k 1) (P k 3) t)
    (ca : ∀ k, Path (W k (P k 2)) (W k (P k 0))) (cb : ∀ k, Path (W k (P k 3)) (W k (P k 1)))
    (hcaC : ∀ k t, (ca k t : EuclideanSpace ℝ (Fin 3)) ∉ C)
    (hcbC : ∀ k t, (cb k t : EuclideanSpace ℝ (Fin 3)) ∉ C)
    (hcad : ∀ k l t, ca k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1))
    (hcbd : ∀ k l t, cb k t ∈ W l '' closedBall 0 1 → l = k ∧ (t = 0 ∨ t = 1))
    (hcacb : ∀ k l t t', ca k t ≠ cb l t')
    (hcc : ∀ k l, k ≠ l → ∀ t t', ca k t ≠ ca l t' ∧ cb k t ≠ cb l t')
    (hgen : ∀ (x₀ : F) (qa : ∀ k, Path x₀ (W k (P k 0))) (qb : ∀ k, Path x₀ (W k (P k 1))),
      Subgroup.closure
        (Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((qa k).trans
              (((Surface.chordPath (W k) (hW k).continuous (P k 0) (P k 2)).trans (ca k)).trans
                (qa k).symm))))) ∪
          Set.range (fun k => Abelianization.of (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((qb k).trans
              (((Surface.chordPath (W k) (hW k).continuous (P k 1) (P k 3)).trans (cb k)).trans
                (qb k).symm)))))) = ⊤) :
    ∃ α β : Fin g → C(Circle, F),
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ k, ∃ s₀ t₀ : ℝ,
        (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
        (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
          (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
        LinearIndependent ℝ
          ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
            deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀]) ∧
      (∀ k l, k ≠ l → ∀ z w,
        (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
          (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w) ∧
      ∀ (x₀ : F) (γα γβ : Fin g → FundamentalGroup F x₀),
        (∀ k, FundamentalGroup.RepresentsLoop (γα k) (α k)) →
        (∀ k, FundamentalGroup.RepresentsLoop (γβ k) (β k)) →
          Subgroup.closure (Set.range (fun k => Abelianization.of (γα k)) ∪
            Set.range (fun k => Abelianization.of (γβ k))) = ⊤ := by
  obtain ⟨α, β, hαsm, hβsm, -, -, hcr, hdj, hΦ⟩ := exists_symplectic_curves_of_chords_of_motive
    hsmooth W hW hWsm hWder hdisj P hPn hPi hcross ca cb hcaC hcbC hcad hcbd hcacb hcc
    (fun _ A B => Subgroup.closure (Set.range A ∪ Set.range B) = ⊤) hgen
  exact ⟨α, β, hαsm, hβsm, hcr, hdj, hΦ⟩

/-- A non-empty surface in `ℝ³` with edge `C` has a point off `C`: next to a point of the edge
the surface looks like a half-plane. -/
theorem nonempty_diff_of_isSurfaceWithEdgeAt (hne : F.Nonempty)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) : (F \ C).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  by_cases hpC : p ∈ C
  · obtain ⟨φ, -, hpφ, hFφ, hCφ⟩ := hedge p hpC
    have h0 : φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
      rw [← hCφ]
      exact ⟨p, ⟨hpφ, hpC⟩, rfl⟩
    -- a point of the half-plane next to `φ p`, off the edge
    have hcont : Continuous fun ε : ℝ => φ p + ε • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      fun_prop
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        φ p + ε • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ φ.target :=
      (hcont.continuousAt.eventually (φ.open_target.mem_nhds (by simpa using h0.1))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨ε, hε, hεpos⟩ := (hmem.and eventually_mem_nhdsWithin).exists
    have hεpos' : 0 < ε := hεpos
    have hy : φ p + ε • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈
        φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := by
      refine ⟨hε, ?_, ?_⟩
      · simp [h0.2.1]
      · simp [h0.2.2, hεpos'.le]
    rw [← hFφ] at hy
    obtain ⟨q, ⟨hqφ, hqF⟩, hq⟩ := hy
    refine ⟨q, hqF, fun hqC => ?_⟩
    have h1 : φ q ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0} := by
      rw [← hCφ]
      exact ⟨q, ⟨hqφ, hqC⟩, rfl⟩
    rw [hq] at h1
    have h2 := h1.2.2
    simp [h0.2.2] at h2
    exact hεpos'.ne' h2
  · exact ⟨p, hp, hpC⟩

end Main

end Knot
