/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.AngleElement
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop
import Canon.Lemmas.FurtherTheory.SurgeryInvariant.SimplyConnected
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation

/-!
# The round loop over a loop in the target

The complement of the round loop in the 3-sphere maps to a pointed space such that the meridian goes
to a given loop, while everything on the side of the viewer goes to the base point.

## Main definitions

* `FurtherTheory.GraphHQFT.roundLoop.view`: this map.
* `FurtherTheory.GraphHQFT.roundLoop.xGraph`: the round loop with this map, as an X-graph.
* `FurtherTheory.GraphHQFT.roundLoop.track`: the straight tracks of its strata.

## Main results

* `FurtherTheory.GraphHQFT.roundLoop.degree_track`: the degree of the arc is the class of the loop.
* `FurtherTheory.GraphHQFT.roundLoop.exists_path_slotLoop`: the loop around the slot of the strand
  goes to the given loop.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT DefectTQFT RibbonGraphB
open scoped Manifold ContDiff unitInterval Real

universe v' w'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace roundLoop

/-- The angle of a point of the complement of the loop around it. -/
def angle : C(↥roundLoop.supportᶜ, Real.Angle) where
  toFun w := arg (coord w.1)
  continuous_toFun := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w : ↥roundLoop.supportᶜ => coord w.1)
      (continuousAt_arg_coe_angle (coord_ne_zero w.2))
      (continuous_coord.comp continuous_subtype_val).continuousAt

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- The map of the complement of the loop that carries its meridian to the loop `p` and rests on the
side of the viewer. -/
def view : C(↥roundLoop.supportᶜ, X) :=
  (angleLoop p).comp angle

/-- The points on the side of the viewer go to the base point. -/
theorem view_eq {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 ≤ q 2)
    (h : spaceSphere q ∉ roundLoop.support) : view p ⟨spaceSphere q, h⟩ = x := by
  refine angleLoop_of_mem p (arg_mem_restAngles (.inr ?_))
  rw [coord_spaceSphere, im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using hq)

/-- A path that turns once clockwise around the loop, starting on the side of the viewer, goes to a
path homotopic to `p`. -/
theorem homotopic_of_clockwise {q : Path x x} {ζ : I → ℂ} {ψ θ : I → ℝ} (hζ : Continuous ζ)
    (hψ : Continuous ψ) (hre : ∀ s, 0 < (ζ s).re)
    (h : ∀ s, ∃ ρ : ℝ, 0 < ρ ∧ ζ s = 1 + ρ * (Complex.I * cexp (-(ψ s * Complex.I))))
    (h₀ : ψ 0 = 0) (h₁ : ψ 1 = 2 * π)
    (hq : ∀ s, ∃ hs, q s =
      view p ⟨spaceSphere (Braid.ClosedBraid.cyl ((ζ s).re, (ζ s).im) (θ s)), hs⟩) :
    q.Homotopic p := by
  have hre' : ∀ s, 0 < (ζ s + 1).re := fun s => by
    rw [add_re, one_re]
    linarith [hre s]
  have hne : ∀ s, ζ s + 1 ≠ 0 := fun s h => (hre' s).ne' (congrArg Complex.re h)
  have hle : ∀ s : I, ψ s = 0 ∨ ψ s = 2 * π → arg (ζ s + 1) ∈ Icc 0 (π / 2) := fun s hs => by
    obtain ⟨ρ, hρ, e⟩ := h s
    have he : cexp (-(ψ s * Complex.I)) = 1 := by
      rcases hs with hs | hs
      · simp [hs]
      · rw [hs, Complex.exp_neg]
        simp
    rw [he, mul_one] at e
    refine ⟨arg_nonneg_iff.2 ?_, (abs_le.1 (abs_arg_le_pi_div_two_iff.2 (hre' s).le)).2⟩
    rw [e]
    simpa using hρ.le
  refine homotopic_of_turn p (θ := fun s => ψ s - π / 2 + arg (ζ s + 1)) ?_ ?_ ?_ fun s => ?_
  · refine .add (by fun_prop) (continuous_iff_continuousAt.2 fun s => ?_)
    exact ContinuousAt.comp (f := fun s => ζ s + 1) (continuousAt_arg (.inl (hre' s)))
      (by fun_prop)
  · have := hle 0 (.inl h₀)
    simp only [h₀]
    exact ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2]⟩
  · have := hle 1 (.inr h₁)
    simp only [h₁]
    exact ⟨by linarith [this.1, Real.pi_pos], by linarith [this.2]⟩
  · obtain ⟨hs, e⟩ := hq s
    obtain ⟨ρ, hρ, e'⟩ := h s
    rw [e]
    refine congrArg (angleLoop p) ?_
    have hn : ‖Braid.ClosedBraid.cyl ((ζ s).re, (ζ s).im) (θ s)‖ ^ 2 =
        (ζ s).re ^ 2 + (ζ s).im ^ 2 := by
      rw [Knot.norm_sq_eq_sum_three]
      simp only [Braid.ClosedBraid.cyl, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination (ζ s).re ^ 2 * Real.cos_sq_add_sin_sq (θ s)
    have hc : (⟨(ζ s).re ^ 2 + (ζ s).im ^ 2 - 1, -(2 * (ζ s).im)⟩ : ℂ) =
        ρ * (-Complex.I * (cexp (ψ s * Complex.I) * (ζ s + 1))) := by
      have e'' : (starRingEnd ℂ) (ζ s) - 1 = ρ * (-Complex.I * cexp (ψ s * Complex.I)) := by
        rw [e', map_add, map_mul, map_mul, ← Complex.exp_conj]
        simp
      rw [← mul_assoc (-Complex.I), ← mul_assoc, ← e'']
      apply Complex.ext <;> simp <;> ring
    change ((arg (coord (spaceSphere _)) : ℝ) : Real.Angle) = _
    rw [coord_spaceSphere, hn, arg_real_mul _ (by positivity)]
    refine (congrArg (fun z : ℂ => ((arg z : ℝ) : Real.Angle)) hc).trans ?_
    rw [arg_real_mul _ hρ, arg_mul_coe_angle (neg_ne_zero.2 I_ne_zero)
      (mul_ne_zero (exp_ne_zero _) (hne s)), arg_mul_coe_angle (exp_ne_zero _) (hne s), arg_neg_I,
      ← Circle.coe_exp, ← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle]
    rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]
    exact congrArg _ (by ring)

/-- The point above the loop at the angle `θ`. -/
theorem above_notMem {h : ℝ} (hh : 0 < h) (θ : ℝ) :
    spaceSphere (Braid.ClosedBraid.cyl (1, h) θ) ∉ roundLoop.support := fun hm =>
  hh.ne' (height_of_mem_support (RibbonGraph.support_ofInputs loopGraph ▸ hm))

theorem view_above {h : ℝ} (hh : 0 < h) (θ : ℝ) (hm) :
    view p ⟨spaceSphere (Braid.ClosedBraid.cyl (1, h) θ), hm⟩ = x :=
  view_eq p hh.le hm

/-- The base point, high above the loop. -/
def base : sphereBare.W :=
  spaceSphere (Braid.ClosedBraid.cyl (1, 1) 0)

/-- The angle at the middle of a stratum. -/
def midAngle : roundLoop.Stratum → ℝ :=
  Sum.elim (fun _ => π) fun _ => 0

theorem copy_eq (e : roundLoop.Stratum) : roundLoop.copy e =
    ⟨spaceSphere (Braid.ClosedBraid.cyl (1, 1 / 8) (midAngle e)),
      above_notMem (by norm_num) _⟩ := by
  refine Subtype.ext ?_
  rcases e with r | c
  · change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · norm_num [RibbonGraph.centre]
    · simp only [midAngle, Sum.elim_inl, RibbonGraph.centre]
      ring
  · change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · norm_num [RibbonGraph.centre]
    · simp only [midAngle, Sum.elim_inr, RibbonGraph.centre]
      ring

/-- The path from the base point down to the parallel copy of a stratum. -/
def drop (e : roundLoop.Stratum) :
    Path (⟨base, above_notMem one_pos 0⟩ : ↥roundLoop.supportᶜ) (roundLoop.copy e) where
  toFun s := ⟨spaceSphere (Braid.ClosedBraid.cyl (1, 1 - 7 / 8 * s) (midAngle e * s)),
    above_notMem (by linarith [s.2.2]) _⟩
  continuous_toFun := by
    refine .subtype_mk (contMDiff_spaceSphere.continuous.comp ?_) _
    unfold Braid.ClosedBraid.cyl
    fun_prop
  source' := by simp [base]
  target' := by
    rw [copy_eq]
    norm_num

theorem view_drop (e : roundLoop.Stratum) (s : I) : view p (drop e s) = x :=
  view_above p (by linarith [s.2.2]) _ _

/-- The round loop with the map that carries its meridian to the loop `p`. -/
def xGraph : MappedGraph X x where
  space := sphereBare.toCobordism
  graph := roundLoop
  points := {base}
  point_mem := by
    rintro _ rfl
    exact point_mem_of_notMem (above_notMem one_pos 0)
  existsUnique_point w _ _ := by
    rw [connectedComponent_eq_univ]
    exact ⟨_, ⟨rfl, mem_univ _⟩, fun _ h => h.1⟩
  map := view p
  map_basepoint := by
    rintro ⟨w, hw'⟩ ((⟨m, -, -⟩ | ⟨m, -, -⟩) | hw)
    · exact m.elim
    · exact m.elim
    · obtain rfl : w = base := hw
      exact view_above p one_pos 0 _
  mapClass := _
  mk_map := rfl

/-- The base point. -/
def point : (xGraph p).Point :=
  ⟨⟨base, above_notMem one_pos 0⟩, .inr rfl⟩

/-- The straight tracks. -/
def track (e : (xGraph p).graph.Stratum) : (xGraph p).Track (point p) e :=
  .mk (drop e)

/-- The map rests along the middle line of the parallel copy of a stratum. -/
theorem view_copyPoint (e : roundLoop.Stratum) {a : unitSquare} (ha : a.1.1 = 1 / 2) :
    view p (roundLoop.copyPoint e a) = x := by
  have h : ∃ θ, (roundLoop.copyPoint e a : sphereBare.W) =
      spaceSphere (Braid.ClosedBraid.cyl (1, 1 / 8) θ) := by
    rcases e with r | c
    · refine ⟨7 * π / 4 - 3 * π / 2 * a.1.2, ?_⟩
      change turnBox _ _ _ _ _ = _
      rw [turnBox_eq, ha]
      norm_num
    · refine ⟨π / 4 - π / 2 * a.1.2, ?_⟩
      change turnBox _ _ _ _ _ = _
      rw [turnBox_eq, ha]
      norm_num
  obtain ⟨θ, h⟩ := h
  have hm := above_notMem (h := 1 / 8) (by norm_num) θ
  exact (congrArg (view p) (Subtype.ext h)).trans (view_above p (by norm_num) θ hm)

end roundLoop

/-- A map that rests along the middle lines of the parallel copies rests along the path from a
coupon to the only arc on a base. -/
theorem RibbonGraph.legPath_eq {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {X : Type*} {x : X}
    {f : ↥Γ.supportᶜ → X} (hf : ∀ e {a : unitSquare}, a.1.1 = 1 / 2 → f (Γ.copyPoint e a) = x)
    {c : Fin Γ.coupons} {top : Bool} (hn : (Γ.legs c top).length = 1)
    (i : Fin (Γ.legs c top).length) (s : I) : f (Γ.legPath c top i s) = x := by
  have hc : ∀ (e : Γ.Stratum) {a b : unitSquare} (_ : a.1.1 = 1 / 2) (_ : b.1.1 = 1 / 2) (s : I),
      f (Γ.copyPath e a b s) = x := fun e a b ha hb s => by
    refine hf e ?_
    simp [AffineMap.lineMap_apply, ha, hb]
  have hl : (RibbonGraph.legPlace i top : ℝ × ℝ).1 = 1 / 2 := by
    have hi : (i : ℕ) = 0 := by omega
    simp only [RibbonGraph.legPlace, portPlace, hn, hi]
    norm_num
  rw [RibbonGraph.legPath, Path.trans_apply]
  split_ifs
  · exact hc _ (by norm_num [RibbonGraph.centre]) hl _
  · exact hc _ (by norm_num [RibbonGraph.endPlace]) (by norm_num [RibbonGraph.centre]) _

namespace MappedGraph

open GGraph (elem degree leg)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : MappedGraph X x} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {q : P.Point}

/-- The image of a path along which the map rests. -/
theorem image_of_rest {w : ↥P.graph.supportᶜ} {γ : Path q.1 w} (h : ∀ s, P.map (γ s) = x) :
    image (.mk γ) = .mk ((Path.refl x).cast rfl (γ.target ▸ h 1)) :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext h))

theorem elem_of_rest {c : Fin P.graph.coupons} {top : Bool} {i : Fin (P.graph.legs c top).length}
    {γ : Path q.1 (P.graph.copy (.inr c))}
    {δ : Path q.1 (P.graph.copy (.inl ((P.graph.legs c top).get i).1))}
    (hγ : ∀ s, P.map (γ s) = x) (hδ : ∀ s, P.map (δ s) = x)
    (h : ∀ s, P.map (P.graph.legPath c top i s) = x) :
    elem φ (p := q) (q := q) ((leg (.mk γ) top i).trans (.symm (.mk δ))) = 1 := by
  have hl : leg (.mk γ) top i = .mk (γ.trans (P.graph.legPath c top i)) := rfl
  have ht : ∀ s, P.map (γ.trans (P.graph.legPath c top i) s) = x := fun s => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hγ _, h _]
  refine (elem_trans_symm φ _ _).trans ?_
  rw [hl, image_of_rest ht, image_of_rest hδ, quot_self]

theorem degree_of_rest {r : Fin P.graph.arcs} {γ : Path q.1 (P.graph.copy (.inl r))}
    (hγ : ∀ s, P.map (γ s) = x) {l : Path x x} (hl : ∀ s, l s = P.map (P.graph.meridian r s)) :
    degree φ (.mk γ) = φ (FundamentalGroup.Concat.mk l) := by
  have hs : (Path.Homotopic.Quotient.refl x).symm = .refl x :=
    congrArg Path.Homotopic.Quotient.mk Path.refl_symm
  have key : ∀ {y : X} (h : y = x) (m : Path y y), (∀ s, l s = m s) →
      quot φ ((Path.Homotopic.Quotient.mk ((Path.refl x).cast rfl h)).trans (.mk m))
        (.mk ((Path.refl x).cast rfl h)) = φ (FundamentalGroup.Concat.mk l) := by
    rintro _ rfl m h
    obtain rfl : l = m := Path.ext (funext h)
    refine congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) ?_
    change ((Path.Homotopic.Quotient.refl _).trans (.mk l)).trans (.symm (.refl _)) = .mk l
    rw [hs]
    simp
  rw [degree_eq φ (.mk γ) (image (.mk γ)), quot_self, one_mul, inv_one, mul_one, imageDegree,
    image_of_rest hγ]
  exact key _ _ hl

end MappedGraph

namespace roundLoop

open MappedGraph GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

theorem view_legPath (c : Fin roundLoop.coupons) (top : Bool)
    (i : Fin (roundLoop.legs c top).length) (s : I) :
    view p (roundLoop.legPath c top i s) = x :=
  RibbonGraph.legPath_eq (view_copyPoint p)
    (RibbonGraph.length_legsOfInputs (Γ := loopGraph) c top) i s

/-- The straight tracks of the coupon and of the arc differ by the neutral element. -/
theorem elem_track (c : Fin (xGraph p).graph.coupons) (top : Bool)
    (i : Fin ((xGraph p).graph.legs c top).length) :
    elem φ (p := point p) (q := point p)
      ((leg (track p (.inr c)) top i).trans (track p (.inl _)).symm) = 1 :=
  elem_of_rest φ (view_drop p _) (view_drop p _) (view_legPath p c top i)

/-- The degree of the arc along its straight track is the class of the loop. -/
theorem degree_track (r : Fin (xGraph p).graph.arcs) :
    degree φ (track p (.inl r)) = φ (FundamentalGroup.Concat.mk p) := by
  have h : view p (roundLoop.copy (.inl r)) = x :=
    view_copyPoint p _ (by norm_num [RibbonGraph.centre])
  let l : Path x x := ((roundLoop.meridian r).map (view p).continuous).cast h.symm h.symm
  have hζ : ∀ t : ℝ, (1 + 1 / 8 * (Complex.I * cexp (-((t : ℝ) * Complex.I))) : ℂ) =
      ⟨1 + Real.sin t / 8, Real.cos t / 8⟩ := fun t => by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin] <;> ring
  have hl : l.Homotopic p := by
    refine homotopic_of_clockwise p
      (ζ := fun s => 1 + 1 / 8 * (Complex.I * cexp (-((2 * π * s : ℝ) * Complex.I))))
      (ψ := fun s => 2 * π * s) (θ := fun _ => π) (by fun_prop) (by fun_prop) (fun s => ?_)
      (fun s => ⟨1 / 8, by norm_num, by push_cast; ring⟩) (by simp) (by simp) fun s => ?_
    · simp only [hζ]
      linarith [Real.neg_one_le_sin (2 * π * s)]
    · have h : (roundLoop.meridian r s).1 = spaceSphere (Braid.ClosedBraid.cyl
          (1 + Real.sin (2 * π * s) / 8, Real.cos (2 * π * s) / 8) π) := by
        change turnBox _ _ _ _ _ = _
        rw [turnBox_eq]
        congr 2
        · refine Prod.ext ?_ rfl
          ring
        · ring
      simp only [hζ]
      exact ⟨h ▸ (roundLoop.meridian r s).2, congrArg (view p) (Subtype.ext h)⟩
  refine (degree_of_rest φ (view_drop p _) (l := l) fun _ => rfl).trans ?_
  exact congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) (Quotient.sound hl)

end roundLoop

/-- The loop of the first slot runs from the viewer to the strand, once clockwise around it, and
back. -/
theorem slotLoop_zero_eq (s : ℝ) : ∃ ρ : ℝ, 0 < ρ ∧ 1 - slotLoop 0 s =
    1 + ρ * (Complex.I * cexp (-((2 * π * max 0 (min 1 (3 * s - 1)) : ℝ) * Complex.I))) := by
  simp only [slotLoop]
  split_ifs with ha hb
  · refine ⟨1 - 9 / 4 * s, by linarith, ?_⟩
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    push_cast
    simp
    ring
  · refine ⟨1 / 4, by norm_num, ?_⟩
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    push_cast
    ring
  · refine ⟨1 - 9 / 4 * (1 - s), by linarith, ?_⟩
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    have : cexp (-((2 * π * 1 : ℝ) * Complex.I)) = 1 := by
      rw [Complex.exp_neg]
      simp
    rw [this]
    push_cast
    ring

namespace roundLoop

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x)

/-- The loop around the only slot misses the round loop. -/
theorem slotLoop_notMem (s : I) :
    spaceSphere (spacePoint 1 (slotLoop 0 s) (π / 2)) ∉ roundLoop.support := fun hmem => by
  rw [roundLoop, RibbonGraph.support_ofInputs] at hmem
  obtain ⟨hne, hre⟩ := slotLoop_zero_ne s
  have h2 := height_of_mem_support hmem
  rw [spacePoint, Braid.ClosedBraid.cyl_apply_two] at h2
  have h1 := radius_of_mem_support (by simpa using hre) rfl hmem
  simp only [Braid.ClosedBraid.pagePos, Nat.cast_one, neg_eq_zero] at h1 h2
  exact hne (Complex.ext (by simpa using h1) (by simpa using h2))

/-- The loop around the only slot, seen by the viewer, is the loop `p` up to homotopy. -/
theorem exists_path_slotLoop : ∃ q : Path x x, q.Homotopic p ∧
    ∀ s : I, q s = view p ⟨_, slotLoop_notMem s⟩ := by
  have h₀ : ∀ s : I, s = 0 ∨ s = 1 → view p ⟨_, slotLoop_notMem s⟩ = x := fun s hs => by
    have h : slotLoop 0 s = -Complex.I := by
      rcases hs with rfl | rfl <;> norm_num [slotLoop]
    exact view_eq p (by simp [spacePoint, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos, h]) _
  have hc : Continuous fun s : I => view p ⟨_, slotLoop_notMem s⟩ := by
    refine (view p).continuous.comp (.subtype_mk (contMDiff_spaceSphere.continuous.comp ?_) _)
    have h := FurtherTheory.XBraidSurgery.continuous_slotLoop 0
    unfold spacePoint Braid.ClosedBraid.cyl Braid.ClosedBraid.pagePos
    fun_prop
  let q : Path x x := ⟨⟨_, hc⟩, h₀ 0 (.inl rfl), h₀ 1 (.inr rfl)⟩
  have h : Continuous fun s : I => slotLoop 0 s :=
    (FurtherTheory.XBraidSurgery.continuous_slotLoop 0).comp continuous_subtype_val
  have hpos : ∀ s : I, ((1 - slotLoop 0 (s : ℝ)).re, (1 - slotLoop 0 (s : ℝ)).im) =
      Braid.ClosedBraid.pagePos 1 (slotLoop 0 s) := fun s => by
    simp [Braid.ClosedBraid.pagePos]
  refine ⟨q, ?_, fun _ => rfl⟩
  refine homotopic_of_clockwise p (ζ := fun s => 1 - slotLoop 0 s)
    (ψ := fun s => 2 * π * max 0 (min 1 (3 * (s : ℝ) - 1))) (θ := fun _ => π / 2)
    (continuous_const.sub h) (by fun_prop) (fun s => ?_) (fun s => slotLoop_zero_eq s)
    (by norm_num) (by norm_num) fun s => ?_
  · have := (slotLoop_zero_ne s).2
    simpa using this
  · rw [hpos s]
    exact ⟨slotLoop_notMem s, rfl⟩

end roundLoop

end FurtherTheory.GraphHQFT
