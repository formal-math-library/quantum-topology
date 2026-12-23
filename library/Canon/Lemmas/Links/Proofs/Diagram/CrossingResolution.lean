/-
Two notions of a long knot that resolves the double points of a singular long knot.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.GaussDiagram.Descending.Resolution
import Canon.Published.Diagram.CrossingResolution
import Mathlib.Order.Monotone.Odd

/-!
# Resolutions of singular long curves

A singular long knot may be given by the parameters of its double points, its projection and its
height (`Descending.LongCurve`) or as a curve in space (`Knot.SingularLongKnot`).  For the first
there are the resolutions `Descending.IsResolved`, for the second the crossing resolutions
`Published.Diagram.IsCrossingResolution`.  They are the same when the projection is immersed, as
it is for a diagram.  Where the projection stops, the first notion asks for one thing more: there
both knots go up or both go down.

* `Published.Links.CrossingResolution.longCurve`: the projection and the height of a singular long
  knot.
* `Published.Links.CrossingResolution.isResolved_iff`: the comparison.
* `Published.Links.CrossingResolution.exists_longCurve_eq`: it covers all singular long curves.
* `Published.Links.CrossingResolution.exists_not_isResolved`: the difference is a real one.
-/

open scoped ContDiff
open Diagram Knot Published.Diagram

noncomputable section

namespace Published.Links.CrossingResolution

variable {k : ℕ}

/-- The parameters of the double points, the projection and the height of a singular long knot. -/
def longCurve (K : SingularLongKnot k) : Descending.LongCurve k where
  times :=
    { L := fun i => K.branch i true
      R := fun i => K.branch i false
      lt := K.branch_lt'
      mono := K.branch_strictMono'
      R_ne_L := fun i j h => Bool.false_ne_true (K.branch_injective' i false j true h).2
      R_injective := fun i j h => (K.branch_injective' i false j false h).1 }
  proj t := (K.toFun t 0, K.toFun t 1)
  height t := K.toFun t 2

/-- The projection stops where both its coordinates stop. -/
theorem deriv_proj_eq_zero_iff (K : SingularLongKnot k) (t : ℝ) :
    deriv (longCurve K).proj t = 0 ↔ deriv (fun u => vertProj (K.toFun u)) t = 0 := by
  have hK := K.contDiff'.differentiable (by simp) t
  have h : ∀ i, HasDerivAt (fun u => K.toFun u i) (deriv K.toFun t i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hK.hasDerivAt
  have h1 : HasDerivAt (longCurve K).proj (deriv K.toFun t 0, deriv K.toFun t 1) t :=
    (h 0).prodMk (h 1)
  rw [h1.deriv, deriv_vertProj_comp hK, Prod.mk_eq_zero]
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · ext i
    fin_cases i <;> simp [vertProj, h.1, h.2]
  · simpa [vertProj] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  · simpa [vertProj] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h

/-- The projections of two curves agree at two parameters when the points of the plane do. -/
theorem proj_eq_iff (K : SingularLongKnot k) (s t : ℝ) :
    (longCurve K).proj s = (longCurve K).proj t ↔
      vertProj (K.toFun s) = vertProj (K.toFun t) :=
  ⟨fun h => congrArg Descending.toPlane h, fun h => Descending.toPlane_injective h⟩

/-- **Resolutions and crossing resolutions.**  A long knot resolves a singular long knot in the
sense of `Descending.IsResolved` exactly when it is a crossing resolution of it, in the sense of
`Published.Diagram.IsCrossingResolution`, with the same choices, and moreover both knots go up or
both go down wherever the projection stops. -/
theorem isResolved_iff (K : SingularLongKnot k) (σ : Fin k → Bool) (L : LongKnot) :
    Descending.IsResolved (longCurve K) σ L ↔ IsCrossingResolution K σ L ∧
      ∀ t, deriv (fun u => vertProj (K.toFun u)) t = 0 →
        0 < deriv (fun u => K.toFun u 2) t * deriv (fun u => L u 2) t := by
  constructor
  · intro h
    have hL : ∀ t, vertProj (L t) = vertProj (K.toFun t) := h.proj_eq
    refine ⟨⟨hL, fun j => ⟨?_, ?_⟩, fun s t hst => ⟨?_, ?_⟩⟩, fun t ht =>
      h.deriv_mul_pos t ((deriv_proj_eq_zero_iff K t).2 ht)⟩
    · rw [hL, hL, (K.eq_iff' _ _).2 (Or.inr ⟨j, σ j, rfl, rfl⟩)]
    · have hj := h.pair j
      cases hσ : σ j <;> simpa [hσ, longCurve] using hj
    · rw [hL, hL, hst.1]
    · exact h.lt_of_lt t s ((proj_eq_iff K t s).2 hst.1.symm) hst.2
  · rintro ⟨⟨hL, hj, hc⟩, hd⟩
    refine ⟨hL, fun i => ?_, fun t s hp hz => ?_, fun t ht =>
      hd t ((deriv_proj_eq_zero_iff K t).1 ht)⟩
    · have hi := (hj i).2
      cases hσ : σ i <;> simpa [hσ, longCurve] using hi
    · exact (hc s t ⟨((proj_eq_iff K t s).1 hp).symm, hz⟩).2

/-- For a singular long knot whose projection is immersed, as for a diagram, the two notions
`Descending.IsResolved` and `Published.Diagram.IsCrossingResolution` are the same. -/
theorem isResolved_iff_of_immersed (K : SingularLongKnot k)
    (hK : ∀ t, deriv (fun u => vertProj (K.toFun u)) t ≠ 0) (σ : Fin k → Bool) (L : LongKnot) :
    Descending.IsResolved (longCurve K) σ L ↔ IsCrossingResolution K σ L :=
  (isResolved_iff K σ L).trans (and_iff_left fun t ht => absurd ht (hK t))

/-- Every singular long curve, in the sense of `Descending.IsSingularLong`, is the projection and
the height of a singular long knot, so that `isResolved_iff` covers all of them. -/
theorem exists_longCurve_eq {ε : Fin k → ℝ} {M : ℝ} {γ : Descending.LongCurve k}
    (h : Descending.IsSingularLong ε M γ) : ∃ K : SingularLongKnot k, longCurve K = γ := by
  have hs := Descending.contDiff_toSpace h.contDiff_proj h.contDiff_height
  set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Descending.toSpace (γ.proj t) (γ.height t)
  have hd : ∀ t, deriv f t = Descending.toSpace (deriv γ.proj t) (deriv γ.height t) := by
    intro t
    have hp := (h.contDiff_proj.differentiable (by simp) t).hasDerivAt
    have hz := (h.contDiff_height.differentiable (by simp) t).hasDerivAt
    have hf := hs.differentiable (by simp) t
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hp
    ext i
    rw [deriv_euclidean_apply hf]
    fin_cases i
    · exact h1.deriv
    · exact h2.deriv
    · rfl
  have heq : ∀ s t, f s = f t ↔ γ.proj s = γ.proj t ∧ γ.height s = γ.height t := by
    refine fun s t => ⟨fun e => ⟨Descending.toPlane_injective ?_, ?_⟩, fun e => ?_⟩
    · exact congrArg vertProj e
    · simpa [f, Descending.toSpace] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) e
    · simp only [f, e.1, e.2]
  refine ⟨{
    toFun := f
    branch := fun j b => if b then γ.times.L j else γ.times.R j
    contDiff' := hs
    deriv_ne_zero' := fun t h0 => ?_
    eq_iff' := fun s t => ?_
    branch_injective' := fun i b j c e => ?_
    branch_lt' := fun j => by simpa using γ.times.lt j
    branch_strictMono' := by simpa using γ.times.mono
    transversal' := fun j => ?_
    eq_line' := ⟨M, fun t ht => ?_⟩ }, ?_⟩
  · rw [hd] at h0
    have e : ∀ i, Descending.toSpace (deriv γ.proj t) (deriv γ.height t) i = 0 := fun i => by
      rw [h0]; rfl
    rcases h.deriv_ne_zero t with h1 | h1
    · exact h1 (Prod.ext (by simpa [Descending.toSpace] using e 0)
        (by simpa [Descending.toSpace] using e 1))
    · exact h1 (by simpa [Descending.toSpace] using e 2)
  · rw [heq]
    refine ⟨fun e => (h.unique s t e.1 e.2).imp_right ?_, ?_⟩
    · rintro ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨j, true, by simp [h1], by simp [h2]⟩
      · exact ⟨j, false, by simp [h1], by simp [h2]⟩
    · rintro (rfl | ⟨j, b, rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · have hp := h.eq_pair j
        cases b
        · simpa using ⟨hp.1.symm, hp.2.symm⟩
        · simpa using hp
  · cases b <;> cases c <;> simp only [if_true, Bool.false_eq_true, if_false] at e
    · exact ⟨γ.times.R_injective e, rfl⟩
    · exact absurd e (γ.times.R_ne_L i j)
    · exact absurd e.symm (γ.times.R_ne_L j i)
    · exact ⟨γ.times.mono.injective e, rfl⟩
  · have hε := h.sign_pos j
    have hdet : Descending.det2 (deriv γ.proj (γ.times.L j)) (deriv γ.proj (γ.times.R j)) ≠ 0 := by
      rintro h0
      simp [h0] at hε
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [if_true, Bool.false_eq_true, if_false, hd] at hab
    set u := deriv γ.proj (γ.times.L j)
    set v := deriv γ.proj (γ.times.R j)
    have e0 : a * u.1 + b * v.1 = 0 := by
      simpa [Descending.toSpace] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hab
    have e1 : a * u.2 + b * v.2 = 0 := by
      simpa [Descending.toSpace] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hab
    refine ⟨(mul_eq_zero.1 ?_).resolve_right hdet, (mul_eq_zero.1 ?_).resolve_right hdet⟩
    · simp only [Descending.det2]
      linear_combination v.2 * e0 - v.1 * e1
    · simp only [Descending.det2]
      linear_combination u.1 * e1 - u.2 * e0
  · simp only [f, (h.eq_axis t ht).1, (h.eq_axis t ht).2]
    rfl
  · rfl

/-- The motion along the line that stops at the origin only. -/
def stopping (t : ℝ) : ℝ :=
  t * Real.smoothTransition (t ^ 2)

/-- The motion `stopping` is smooth. -/
theorem contDiff_stopping : ContDiff ℝ ∞ stopping :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.pow 2))

/-- The motion `stopping` stops at the origin. -/
theorem hasDerivAt_stopping_zero : HasDerivAt stopping 0 0 := by
  have h : HasDerivAt (fun t : ℝ => Real.smoothTransition (t ^ 2)) _ 0 :=
    (((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.pow 2)).differentiable (by simp)
      0).hasDerivAt
  have h1 := (hasDerivAt_id (0 : ℝ)).mul h
  simp only [id, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.smoothTransition.zero, mul_zero] at h1
  exact h1

/-- The motion `stopping` never turns back. -/
theorem strictMono_stopping : StrictMono stopping := by
  refine strictMono_of_odd_strictMonoOn_nonneg (fun t => by simp [stopping]) fun s hs t ht h => ?_
  have hs : 0 ≤ s := hs
  have h1 : Real.smoothTransition (s ^ 2) ≤ Real.smoothTransition (t ^ 2) :=
    Real.smoothTransition.monotone (by nlinarith)
  have h2 : 0 < Real.smoothTransition (t ^ 2) := Real.smoothTransition.pos_of_pos (by nlinarith)
  exact (mul_le_mul_of_nonneg_left h1 hs).trans_lt (mul_lt_mul_of_pos_right h h2)

/-- The velocity of the height `c * (t - stopping t)`. -/
theorem hasDerivAt_height (c : ℝ) {t d : ℝ} (h : HasDerivAt stopping d t) :
    HasDerivAt (fun u => c * (u - stopping u)) (c * (1 - d)) t :=
  ((hasDerivAt_id t).sub h).const_mul c

/-- The curve over the first axis with the heights `c * (t - stopping t)` is smooth. -/
theorem contDiff_verticalCurve (c : ℝ) :
    ContDiff ℝ ∞ fun t => (!₂[stopping t, 0, c * (t - stopping t)] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_euclidean.2 fun i => ?_
  have h := contDiff_stopping
  fin_cases i
  · simpa using h
  · simpa using contDiff_const
  · simpa using contDiff_const.mul (contDiff_id.sub h)

/-- A long knot over the first axis that goes through the origin vertically, upwards for `0 < c`
and downwards for `c < 0`. -/
def verticalKnot (c : ℝ) (hc : c ≠ 0) : LongKnot where
  toFun t := !₂[stopping t, 0, c * (t - stopping t)]
  contDiff' := contDiff_verticalCurve c
  deriv_ne_zero' t h := by
    have hd := (contDiff_verticalCurve c).differentiable (by simp) t
    have hs := (contDiff_stopping.differentiable (by simp) t).hasDerivAt
    have h0 : deriv stopping t = 0 := by
      simpa [h] using (deriv_euclidean_apply hd 0).symm
    have h2 : deriv (fun u => c * (u - stopping u)) t = 0 := by
      simpa [h] using (deriv_euclidean_apply hd 2).symm
    rw [(hasDerivAt_height c hs).deriv, h0] at h2
    simp [hc] at h2
  injective' s t h := by
    refine strictMono_stopping.injective ?_
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  eq_line' := ⟨1, fun t ht => by
    have h : (1 : ℝ) ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    simp [stopping, LongKnot.line, Real.smoothTransition.one_of_one_le h]⟩

/-- Without an immersed projection the notions `Descending.IsResolved` and
`Published.Diagram.IsCrossingResolution` differ: a long knot that goes down through a point over
which another one with the same projection goes up is a crossing resolution of the latter, without
being a resolution in the first sense. -/
theorem exists_not_isResolved : ∃ (K : SingularLongKnot 0) (σ : Fin 0 → Bool) (L : LongKnot),
    IsCrossingResolution K σ L ∧ ¬ Descending.IsResolved (longCurve K) σ L := by
  have hproj : ∀ c hc t, vertProj (verticalKnot c hc t) = !₂[stopping t, 0] := fun c hc t => by
    ext i
    fin_cases i <;> simp [vertProj, verticalKnot]
  set U := verticalKnot 1 one_ne_zero with hU
  refine ⟨{
    toFun := U
    branch := fun j => j.elim0
    contDiff' := U.contDiff'
    deriv_ne_zero' := U.deriv_ne_zero'
    eq_iff' := fun s t => by simpa using U.injective'.eq_iff
    branch_injective' := fun j => j.elim0
    branch_lt' := fun j => j.elim0
    branch_strictMono' := fun j => j.elim0
    transversal' := fun j => j.elim0
    eq_line' := U.eq_line' }, fun j => j.elim0, verticalKnot (-1) (by norm_num),
    ⟨fun t => by rw [hproj, hproj], fun j => j.elim0, fun s t h => ?_⟩, fun h => ?_⟩
  · have e : stopping s = stopping t := by
      have := h.1
      rw [hproj, hproj] at this
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) this
    exact absurd h.2 (by rw [strictMono_stopping.injective e]; exact lt_irrefl _)
  · have hz : ∀ c hc, deriv (fun u => verticalKnot c hc u 2) 0 = c := fun c hc =>
      (hasDerivAt_height c hasDerivAt_stopping_zero).deriv.trans (by ring)
    have hp : HasDerivAt (fun u => (U u 0, U u 1)) (0, 0) 0 :=
      hasDerivAt_stopping_zero.prodMk (hasDerivAt_const 0 0)
    have h1 := h.deriv_mul_pos 0 hp.deriv
    have h2 : 0 < deriv (fun u => U u 2) 0 * deriv (fun u => verticalKnot (-1) _ u 2) 0 := h1
    rw [hz, hz] at h2
    norm_num at h2

end Published.Links.CrossingResolution
