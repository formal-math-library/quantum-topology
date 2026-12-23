/-
Loops in the plane with round holes centred on the real line.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.HoledPlane
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops in the plane with holes on a line

In the plane less open discs centred on the real line each closed half plane is contractible,
vertical translations away from the line keeping it off the discs.  So a loop at a point above the
line that comes down above it to a point `u`, runs below it to a point `v` and comes back above
depends only on `u` and `v`: it is the span of the two points.  Spans compose, so the spans of
neighbouring gaps are lassos of the discs with the span of all as their product, and a circle
centred on the line is the span of the points where it crosses it.

## Main definitions

* `FloerTheory.AbsoluteGrading.LinePlane.arc`: the class of the paths in a half plane.
* `FloerTheory.AbsoluteGrading.LinePlane.span`: the loop that runs below the line between two points.

## Main results

* `FloerTheory.AbsoluteGrading.LinePlane.span_mul_span`: spans compose.
* `FloerTheory.AbsoluteGrading.LinePlane.map_span`: smaller discs keep spans.
* `FloerTheory.AbsoluteGrading.LinePlane.tie_circle_eq_span`: circles centred on the line.
-/

noncomputable section

open Set Complex
open scoped unitInterval Real
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace FloerTheory.AbsoluteGrading.LinePlane

variable {ι : Type*} {P : ι → ℂ} {r : ι → ℝ}

/-- The closed half plane on the side `ε`, less the discs. -/
def halfPlane (P : ι → ℂ) (r : ι → ℝ) (ε : ℝ) : Set ↥(holedPlane P r) := {w | 0 ≤ ε * (w : ℂ).im}

/-- The vertical translation away from the line keeps off the discs. -/
theorem mem_holedPlane_add {ε : ℝ} (hP : ∀ q, (P q).im = 0) {w : ℂ} (hw : w ∈ holedPlane P r)
    (hside : 0 ≤ ε * w.im) {s : ℝ} (hs : 0 ≤ s) :
    w + ((ε * s : ℝ) : ℂ) * Complex.I ∈ holedPlane P r := fun q => by
  refine (hw q).trans ?_
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  simp [hP q]
  nlinarith [mul_nonneg hside hs, mul_nonneg (mul_self_nonneg ε) (mul_self_nonneg s)]

/-- **Each half plane is contractible.** -/
theorem contractibleSpace_halfPlane [Finite ι] (hP : ∀ q, (P q).im = 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : ContractibleSpace (halfPlane P r ε) := by
  cases nonempty_fintype ι
  obtain ⟨H, hH0, hH⟩ : ∃ H : ℝ, 0 ≤ H ∧ ∀ q, r q ≤ H :=
    ⟨∑ q, |r q|, by positivity, fun q => (le_abs_self _).trans
      (Finset.single_le_sum (fun p _ => abs_nonneg (r p)) (Finset.mem_univ q))⟩
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  have hfar : ∀ w : ℂ, H ≤ ε * w.im → w ∈ holedPlane P r := fun w hw q => by
    refine ((hH q).trans hw).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, show |ε| = 1 by rcases hε with h | h <;> simp [h], one_mul]
    exact le_of_eq_of_le (by simp [hP q]) (Complex.abs_im_le_norm (w - P q))
  let o : halfPlane P r ε := ⟨⟨((ε * H : ℝ) : ℂ) * Complex.I, hfar _ (by simp [← mul_assoc, hεε])⟩, by
    show 0 ≤ ε * (((ε * H : ℝ) : ℂ) * Complex.I).im
    simp [← mul_assoc, hεε, hH0]⟩
  let up : C(halfPlane P r ε, halfPlane P r ε) :=
    ⟨fun w => ⟨⟨(w.1 : ℂ) + ((ε * H : ℝ) : ℂ) * Complex.I, mem_holedPlane_add hP w.1.2 w.2 hH0⟩, by
      show 0 ≤ ε * _
      have h0 : 0 ≤ ε * (w.1 : ℂ).im := w.2
      simp
      nlinarith⟩, by fun_prop⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨o, ContinuousMap.Homotopic.trans (g := up) ⟨{
    toFun := fun p => ⟨⟨(p.2.1 : ℂ) + ((ε * ((p.1 : ℝ) * H) : ℝ) : ℂ) * Complex.I,
      mem_holedPlane_add hP p.2.1.2 p.2.2 (mul_nonneg p.1.2.1 hH0)⟩, by
        show 0 ≤ ε * _
        have h0 : 0 ≤ ε * (p.2.1 : ℂ).im := p.2.2
        simp
        nlinarith [mul_nonneg p.1.2.1 hH0]⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun w => Subtype.ext (Subtype.ext (by simp))
    map_one_left := fun w => Subtype.ext (Subtype.ext (by simp [up])) }⟩ ⟨{
    toFun := fun p => ⟨⟨(1 - (p.1 : ℝ)) • ((up p.2).1 : ℂ) + (p.1 : ℝ) • ((o.1 : ℂ)), hfar _ (by
      have h0 : 0 ≤ ε * (p.2.1 : ℂ).im := p.2.2
      simp [up, o]
      nlinarith [p.1.2.1, p.1.2.2, mul_nonneg h0 (sub_nonneg.2 p.1.2.2)])⟩, by
        show 0 ≤ ε * _
        have h0 : 0 ≤ ε * (p.2.1 : ℂ).im := p.2.2
        simp [up, o]
        nlinarith [p.1.2.1, p.1.2.2, mul_nonneg h0 (sub_nonneg.2 p.1.2.2)]⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun w => Subtype.ext (Subtype.ext (by simp))
    map_one_left := fun w => Subtype.ext (Subtype.ext (by simp)) }⟩⟩

variable [Finite ι] (hP : ∀ q, (P q).im = 0)

/-- The class of the paths between two points in one half plane. -/
def arc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a b : halfPlane P r ε) :
    Quotient (a : ↥(holedPlane P r)) b :=
  haveI : ContractibleSpace (halfPlane P r ε) := contractibleSpace_halfPlane hP hε
  let p : Path a b := PathConnectedSpace.somePath a b
  (mk p).map (⟨Subtype.val, continuous_subtype_val⟩ : C(halfPlane P r ε, ↥(holedPlane P r)))

/-- **A path in a half plane has the class of the arcs.** -/
theorem mk_eq_arc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a b : halfPlane P r ε}
    (p : Path (a : ↥(holedPlane P r)) b) (hp : ∀ t, p t ∈ halfPlane P r ε) :
    mk p = arc hP hε a b := by
  have := contractibleSpace_halfPlane (r := r) hP hε
  let q : Path a b :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk hp
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  rw [arc, ← Path.Homotopic.Quotient.eq.2
    (SimplyConnectedSpace.paths_homotopic q (PathConnectedSpace.somePath a b)),
    ← Path.Homotopic.Quotient.mk_map]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- Arcs compose. -/
theorem arc_trans {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a b c : halfPlane P r ε) :
    (arc hP hε a b).trans (arc hP hε b c) = arc hP hε a c := by
  have := contractibleSpace_halfPlane (r := r) hP hε
  rw [arc, arc, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_arc hP hε _ fun t => ?_
  rw [Path.trans_apply]
  split_ifs <;> exact Subtype.coe_prop _

/-- The arc from a point to itself is trivial. -/
theorem arc_self {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a : halfPlane P r ε) :
    arc hP hε a a = Quotient.refl _ := by
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact (mk_eq_arc hP hε _ fun _ => a.2).symm

/-- The points of the line off the discs. -/
abbrev Axis (P : ι → ℂ) (r : ι → ℝ) : Type := {w : ↥(holedPlane P r) // (w : ℂ).im = 0}

/-- A point of the line in a half plane. -/
def side (ε : ℝ) (u : Axis P r) : halfPlane P r ε := ⟨u.1, by simp [halfPlane, u.2]⟩

variable (o : halfPlane P r 1)

/-- The arc from the base point down to a point of the line. -/
def descent (u : Axis P r) : Quotient (o : ↥(holedPlane P r)) u.1 :=
  arc hP (.inl rfl) o (side 1 u)

/-- The arc from a point of the line up to the base point. -/
def ascent (u : Axis P r) : Quotient u.1 (o : ↥(holedPlane P r)) :=
  arc hP (.inl rfl) (side 1 u) o

/-- The arc below the line. -/
def lower (u v : Axis P r) : Quotient u.1 v.1 :=
  arc hP (.inr rfl) (side (-1) u) (side (-1) v)

/-- Up and down again is no detour. -/
theorem ascent_trans_descent (u : Axis P r) :
    (ascent hP o u).trans (descent hP o u) = Quotient.refl u.1 :=
  (arc_trans hP _ _ _ _).trans (arc_self hP _ _)

/-- Down and up again is no detour. -/
theorem descent_trans_ascent (u : Axis P r) :
    (descent hP o u).trans (ascent hP o u) = Quotient.refl (o : ↥(holedPlane P r)) :=
  (arc_trans hP _ _ _ _).trans (arc_self hP _ _)

/-- **The span** of two points of the line. -/
def span (u v : Axis P r) : FundamentalGroup ↥(holedPlane P r) (o : ↥(holedPlane P r)) :=
  FundamentalGroup.fromPath (((descent hP o u).trans (lower hP u v)).trans (ascent hP o v))

/-- **Spans compose.** -/
theorem span_mul_span (u v x : Axis P r) :
    span hP o v x * span hP o u v = span hP o u x := by
  rw [FundamentalGroup.mul_def]
  simp only [span, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
  congr 1
  rw [← Path.Homotopic.Quotient.trans_assoc (ascent hP o v), ascent_trans_descent,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (lower hP u v),
    show (lower hP u v).trans (lower hP v x) = lower hP u x from arc_trans hP _ _ _ _]

/-- An empty span is trivial. -/
theorem span_self (u : Axis P r) : span hP o u u = 1 := by
  rw [span, show lower hP u u = Quotient.refl u.1 from arc_self hP _ _,
    Path.Homotopic.Quotient.trans_refl, descent_trans_ascent]
  rfl

/-- Points of one gap span nothing. -/
theorem span_eq_one_of_segment {u v : Axis P r}
    (h : segment ℝ (u.1 : ℂ) (v.1 : ℂ) ⊆ holedPlane P r) : span hP o u v = 1 := by
  have him : ∀ w ∈ segment ℝ (u.1 : ℂ) (v.1 : ℂ), w.im = 0 := by
    rintro w ⟨a, b, -, -, -, rfl⟩
    simp [u.2, v.2]
  let p : Path u.1 v.1 :=
    { toFun := fun t => ⟨Path.segment (u.1 : ℂ) v.1 t,
        h (Path.range_segment (u.1 : ℂ) v.1 ▸ mem_range_self t)⟩
      continuous_toFun := (Path.segment _ _).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment _ _).source
      target' := Subtype.ext (Path.segment _ _).target }
  have hp : ∀ t, (p t : ℂ).im = 0 := fun t =>
    him _ (Path.range_segment (u.1 : ℂ) v.1 ▸ mem_range_self t)
  have h₁ : lower hP u v = mk p :=
    (mk_eq_arc hP (.inr rfl) (a := side (-1) u) (b := side (-1) v) p
      fun t => show 0 ≤ -1 * (p t : ℂ).im by rw [hp t, mul_zero]).symm
  have h₂ : (descent hP o u).trans (mk p) = descent hP o v :=
    (congrArg (descent hP o u).trans (mk_eq_arc hP (.inl rfl) (a := side 1 u) (b := side 1 v) p
      fun t => show 0 ≤ 1 * (p t : ℂ).im by rw [hp t, mul_zero])).trans (arc_trans hP _ _ _ _)
  rw [span, h₁, h₂, descent_trans_ascent]
  rfl

/-- A loop, tied to the base point by an arc above the line. -/
def tie {a : halfPlane P r 1} (l : Quotient (a : ↥(holedPlane P r)) a) :
    FundamentalGroup ↥(holedPlane P r) (o : ↥(holedPlane P r)) :=
  FundamentalGroup.fromPath (((arc hP (.inl rfl) o a).trans l).trans (arc hP (.inl rfl) a o))

/-- **A loop that is above, below and above the line** is the span of the two changes. -/
theorem tie_eq_span {a : halfPlane P r 1} {u v : Axis P r}
    (p₁ : Path (a : ↥(holedPlane P r)) u.1) (p₂ : Path u.1 v.1) (p₃ : Path v.1 a.1)
    (h₁ : ∀ t, p₁ t ∈ halfPlane P r 1) (h₂ : ∀ t, p₂ t ∈ halfPlane P r (-1))
    (h₃ : ∀ t, p₃ t ∈ halfPlane P r 1) :
    tie hP o (mk (p₁.trans (p₂.trans p₃))) = span hP o u v := by
  have e₁ : (arc hP (.inl rfl) o a).trans (mk p₁) = descent hP o u :=
    (congrArg (arc hP _ o a).trans (mk_eq_arc hP (.inl rfl) (a := a) (b := side 1 u) p₁ h₁)).trans
      (arc_trans hP _ _ _ _)
  have e₂ : (mk p₃).trans (arc hP (.inl rfl) a o) = ascent hP o v :=
    (congrArg (fun q => Quotient.trans q (arc hP (.inl rfl) a o))
      (mk_eq_arc hP (.inl rfl) (a := side 1 v) (b := a) p₃ h₃)).trans (arc_trans hP _ _ _ _)
  have e₃ : mk p₂ = lower hP u v :=
    mk_eq_arc hP (.inr rfl) (a := side (-1) u) (b := side (-1) v) p₂ h₂
  rw [tie, span, ← e₁, ← e₂, ← e₃, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]

section map

variable {r' : ι → ℝ} (f : C(↥(holedPlane P r), ↥(holedPlane P r')))
  (hf : ∀ w, (f w : ℂ) = w)

/-- A point of a half plane, carried into the plane less other discs. -/
def pushHalf {ε : ℝ} (a : halfPlane P r ε) : halfPlane P r' ε :=
  ⟨f a.1, show 0 ≤ ε * (f a.1 : ℂ).im by rw [hf]; exact a.2⟩

/-- A point of the line, carried into the plane less other discs. -/
def pushAxis (u : Axis P r) : Axis P r' := ⟨f u.1, by rw [hf]; exact u.2⟩

/-- Arcs are carried to arcs. -/
theorem map_arc {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a b : halfPlane P r ε) :
    (arc hP hε a b).map f = arc hP hε (pushHalf f hf a) (pushHalf f hf b) := by
  have := contractibleSpace_halfPlane (r := r) hP hε
  rw [arc, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map]
  refine mk_eq_arc hP hε (a := pushHalf f hf a) (b := pushHalf f hf b) _ fun t => ?_
  show 0 ≤ ε * (f _ : ℂ).im
  rw [hf]
  exact Subtype.coe_prop ((PathConnectedSpace.somePath a b) t)

/-- **Spans are carried to spans.** -/
theorem map_span (u v : Axis P r) :
    FundamentalGroup.map f _ (span hP o u v) =
      span hP (pushHalf f hf o) (pushAxis f hf u) (pushAxis f hf v) := by
  show (((descent hP o u).trans (lower hP u v)).trans (ascent hP o v)).map f = _
  have htrans : ∀ {x y w : ↥(holedPlane P r)} (p : Quotient x y) (q : Quotient y w),
      (p.trans q).map f = (p.map f).trans (q.map f) := fun p q => by
    induction p, q using Path.Homotopic.Quotient.ind₂ with
    | mk p q => simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
        Path.map_trans]
  rw [htrans, htrans,
    show (descent hP o u).map f = descent hP (pushHalf f hf o) (pushAxis f hf u) from
      map_arc hP f hf _ _ _,
    show (lower hP u v).map f = lower hP (pushAxis f hf u) (pushAxis f hf v) from
      map_arc hP f hf _ _ _,
    show (ascent hP o v).map f = ascent hP (pushHalf f hf o) (pushAxis f hf v) from
      map_arc hP f hf _ _ _]
  rfl

end map

/-- **A loop once counterclockwise round a circle centred on the line**, from a point above it, is
the span from its left point to its right point. -/
theorem tie_circle_eq_span {c ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ θ : ℝ, (c : ℂ) + ρ * exp (θ * Complex.I) ∈ holedPlane P r) {a : halfPlane P r 1}
    (l : Path (a : ↥(holedPlane P r)) a) (θ : C(I, ℝ)) (h0 : θ 0 ∈ Icc 0 π)
    (h1 : θ 1 = θ 0 + 2 * π) (hl : ∀ t, (l t : ℂ) = c + ρ * exp (θ t * Complex.I)) {u v : Axis P r}
    (hu : (u.1 : ℂ) = (c - ρ : ℝ)) (hv : (v.1 : ℂ) = (c + ρ : ℝ)) :
    tie hP o (mk l) = span hP o u v := by
  let F : C(ℝ, ↥(holedPlane P r)) :=
    ⟨fun x => ⟨_, hc x⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hF : ∀ x, ((F x : ↥(holedPlane P r)) : ℂ).im = ρ * Real.sin x := fun x => by
    show ((c : ℂ) + ρ * exp (x * Complex.I)).im = _
    simp [Complex.exp_ofReal_mul_I_im]
  have hFa : F (θ 0) = a := Subtype.ext ((hl 0).symm.trans (by rw [l.source]))
  have hFa' : F (θ 1) = a := Subtype.ext ((hl 1).symm.trans (by rw [l.target]))
  have hFu : F π = u.1 := Subtype.ext (by
    show (c : ℂ) + ρ * exp (π * Complex.I) = _
    rw [hu, exp_pi_mul_I]
    push_cast
    ring)
  have hFv : F (2 * π) = v.1 := Subtype.ext (by
    show (c : ℂ) + ρ * exp (((2 * π : ℝ) : ℂ) * Complex.I) = _
    rw [hv, show ((2 * π : ℝ) : ℂ) * Complex.I = 2 * π * Complex.I by push_cast; rfl, exp_two_pi_mul_I]
    push_cast
    ring)
  have hmem : ∀ {x y : ℝ} (t : I), Path.segment x y t ∈ uIcc x y := fun t => by
    rw [← segment_eq_uIcc, ← Path.range_segment]; exact mem_range_self t
  let q₁ : Path (a : ↥(holedPlane P r)) u.1 :=
    ((Path.segment (θ 0) π).map F.continuous).cast hFa.symm hFu.symm
  let q₂ : Path u.1 v.1 := ((Path.segment π (2 * π)).map F.continuous).cast hFu.symm hFv.symm
  let q₃ : Path v.1 (a : ↥(holedPlane P r)) :=
    ((Path.segment (2 * π) (θ 1)).map F.continuous).cast hFv.symm hFa'.symm
  let θp : Path (θ 0) (θ 1) := ⟨θ, rfl, rfl⟩
  have hhom : mk l = mk (q₁.trans (q₂.trans q₃)) := Path.Homotopic.Quotient.eq.2 <| by
    have h := (SimplyConnectedSpace.paths_homotopic θp ((Path.segment (θ 0) π).trans
      ((Path.segment π (2 * π)).trans (Path.segment (2 * π) (θ 1))))).map F
    obtain ⟨H⟩ := h
    refine ⟨(H.pathCast hFa.symm hFa'.symm).cast ?_ ?_⟩
    · exact Path.ext (funext fun t => Subtype.ext (hl t).symm)
    · refine Path.ext (funext fun t => ?_)
      simp only [q₁, q₂, q₃, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl
  rw [hhom]
  refine tie_eq_span hP o q₁ q₂ q₃ (fun t => ?_) (fun t => ?_) fun t => ?_
  · show 0 ≤ 1 * ((F _ : ↥(holedPlane P r)) : ℂ).im
    rw [hF, one_mul]
    have := hmem (x := θ 0) (y := π) t
    rw [uIcc_of_le h0.2] at this
    exact mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (h0.1.trans this.1) this.2)
  · show 0 ≤ -1 * ((F _ : ↥(holedPlane P r)) : ℂ).im
    rw [hF]
    have := hmem (x := π) (y := 2 * π) t
    rw [uIcc_of_le (le_mul_of_one_le_left Real.pi_pos.le one_le_two)] at this
    have hs : 0 ≤ Real.sin (Path.segment π (2 * π) t - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 this.1)
          (sub_le_iff_le_add.2 (this.2.trans_eq (two_mul _)))
    rw [Real.sin_sub_pi] at hs
    nlinarith
  · show 0 ≤ 1 * ((F _ : ↥(holedPlane P r)) : ℂ).im
    rw [hF, one_mul]
    have := hmem (x := 2 * π) (y := θ 1) t
    rw [uIcc_of_le ((le_add_of_nonneg_left h0.1).trans_eq h1.symm)] at this
    refine mul_nonneg hρ ?_
    rw [← Real.sin_sub_two_pi]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 this.1)
      (by linarith [this.2, h0.2, h1])

end FloerTheory.AbsoluteGrading.LinePlane
