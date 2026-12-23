/-
Shears that put a long knot or a singular long knot in general position with respect to the
vertical projection.
-/
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.GaussDiagram.Formula.DiagramCode
import Canon.Lemmas.Vassiliev.RegularDir

/-!
# Shears to a generic projection

A shear of space along a horizontal vector fixes the line of long knots, so it carries long knots
to isotopic long knots and singular long knots to singular long knots.  For almost every direction
the shear that makes it vertical puts a given singular long knot in general position, its double
points included.

## Main results

* `Knot.LongKnot.shear`, `Knot.LongKnot.isotopic_shear`: sheared long knots are isotopic.
* `Knot.SingularLongKnot.exists_regular_shear`: some shear makes the projection of a singular
  long knot regular.
* `Knot.LongKnot.exists_isotopic_isRegular`: every long knot is isotopic to a regular one.
* `Knot.tripleProduct_shear`: shears keep the triple product.
-/

open Set MeasureTheory
open scoped ContDiff
open Diagram (vertProj)

noncomputable section

namespace Knot

/-- Shears along horizontal vectors keep the triple product. -/
theorem tripleProduct_shear {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) (u : ℝ)
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct (RegularProjection.shear w u x) (RegularProjection.shear w u y)
      (RegularProjection.shear w u z) = tripleProduct x y z := by
  simp [tripleProduct, Matrix.det_fin_three, RegularProjection.shear_apply, hw]
  ring

/-- Shears along horizontal vectors fix the line of long knots. -/
theorem shear_line (w : EuclideanSpace ℝ (Fin 3)) (u t : ℝ) :
    RegularProjection.shear w u (LongKnot.line t) = LongKnot.line t := by
  simp [RegularProjection.shear_apply, LongKnot.line]

namespace LongKnot

/-- The long knot moved by a shear along a horizontal vector. -/
def shear (K : LongKnot) (w : EuclideanSpace ℝ (Fin 3)) (hw : w 2 = 0) (u : ℝ) : LongKnot where
  toFun t := RegularProjection.shear w u (K t)
  contDiff' := (RegularProjection.shear w u).contDiff.comp K.contDiff'
  deriv_ne_zero' t := by
    rw [RegularProjection.deriv_shear_comp w u (K.contDiff'.differentiable (by simp) t)]
    exact fun h =>
      K.deriv_ne_zero' t (RegularProjection.shear_injective hw u (h.trans (map_zero _).symm))
  injective' := (RegularProjection.shear_injective hw u).comp K.injective'
  eq_line' := by
    obtain ⟨R, hR⟩ := K.eq_line'
    exact ⟨R, fun t ht => by simp [hR t ht, shear_line]⟩

/-- A sheared long knot is isotopic to the long knot. -/
theorem isotopic_shear (K : LongKnot) (w : EuclideanSpace ℝ (Fin 3)) (hw : w 2 = 0) (u : ℝ) :
    K.Isotopic (K.shear w hw u) := by
  obtain ⟨R, hR⟩ := K.eq_line'
  refine ⟨fun x => K.shear w hw (u * x), ?_, ⟨R, fun x t ht => ?_⟩, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.2 := K.contDiff'.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => RegularProjection.coord 2 (K p.2) :=
      (RegularProjection.coord 2).contDiff.comp h1
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        K p.2 - (u * p.1) • (RegularProjection.coord 2 (K p.2) • w) :=
      h1.sub ((contDiff_const.mul contDiff_fst).smul (h2.smul contDiff_const))
    simpa [shear, RegularProjection.shear_apply] using h3
  · simp [shear, hR t ht, shear_line]
  · exact LongKnot.ext fun t => by simp [shear, RegularProjection.shear_apply]
  · simp

end LongKnot

namespace SingularLongKnot

variable {k : ℕ} (K : SingularLongKnot k)

/-- Two vectors have linearly independent projections after the shear that makes `v` vertical if
they are linearly independent together with `v`. -/
theorem linearIndependent_vertProj_shear {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 ≠ 0)
    {x y : EuclideanSpace ℝ (Fin 3)} (h : LinearIndependent ℝ ![x, y, v]) :
    LinearIndependent ℝ
      ![vertProj (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 x),
        vertProj (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 y)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 : vertProj (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (a • x + b • y)) =
      vertProj (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 0) := by
    have : Diagram.vertProjL (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1
        (a • x + b • y)) = 0 := by
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      exact hab
    rw [map_zero]
    exact this.trans (map_zero Diagram.vertProjL).symm
  have h2 := RegularProjection.sub_eq_smul_of_vertProj_shear_eq hv h1
  rw [sub_zero] at h2
  rw [Fintype.linearIndependent_iff] at h
  have h3 := h ![a, b, -((((a • x + b • y) 2) - (0 : EuclideanSpace ℝ (Fin 3)) 2) / v 2)] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_smul]
    rw [← h2]
    abel)
  exact ⟨by simpa using h3 0, by simpa using h3 1⟩

/-- The two parameters over a double point differ. -/
theorem branch_ne (j : Fin k) (b : Bool) : K.branch j b ≠ K.branch j (!b) := fun h => by
  have := (K.branch_injective' j b j (!b) h).2
  simp at this

/-- **A generic shear.**  Some shear along a horizontal vector carries the singular long knot to a
curve with regular vertical projection. -/
theorem exists_regular_shear : ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧
    (∀ t, vertProj (RegularProjection.shear w 1 (deriv K.toFun t)) ≠ 0) ∧
    (∀ s t, s ≠ t → vertProj (RegularProjection.shear w 1 (K.toFun s)) =
      vertProj (RegularProjection.shear w 1 (K.toFun t)) →
      LinearIndependent ℝ ![vertProj (RegularProjection.shear w 1 (deriv K.toFun s)),
        vertProj (RegularProjection.shear w 1 (deriv K.toFun t))]) ∧
    ∀ s t u, vertProj (RegularProjection.shear w 1 (K.toFun s)) =
        vertProj (RegularProjection.shear w 1 (K.toFun t)) →
      vertProj (RegularProjection.shear w 1 (K.toFun t)) =
        vertProj (RegularProjection.shear w 1 (K.toFun u)) → s = t ∨ t = u ∨ s = u := by
  let a : Fin k → ℝ := fun j => K.branch j true
  let b : Fin k → ℝ := fun j => K.branch j false
  have hd : Dense (Vassiliev.badDirs K.toFun a b)ᶜ :=
    interior_eq_empty_iff_dense_compl.1
      (Measure.interior_eq_empty_of_null (Vassiliev.volume_badDirs K.contDiff' a b))
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0} :=
    isOpen_ne_fun (RegularProjection.coord 2).continuous continuous_const
  obtain ⟨v, hvbad, hv⟩ := hd.exists_mem_open hopen ⟨EuclideanSpace.single 2 1, by simp⟩
  simp only [Vassiliev.badDirs, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    at hvbad
  obtain ⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩, hv5⟩ := hvbad
  have hw2 : (!₂[v 0 / v 2, v 1 / v 2, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp
  have hv0 : v ≠ 0 := fun h => hv (by simp [h])
  -- the two branches of a double point
  have hbr : ∀ j, LinearIndependent ℝ ![deriv K.toFun (a j), deriv K.toFun (b j), v] := by
    intro j
    by_contra hli
    obtain ⟨α, β, hαβ⟩ := Vassiliev.exists_eq_add_of_not_linearIndependent (K.transversal' j) hli
    have hderiv : ∀ (w : EuclideanSpace ℝ (Fin 3)) (x : ℝ),
        deriv (fun t : ℝ => t • w) x = w := fun w x => by
      simpa using ((hasDerivAt_id x).smul_const w).deriv
    have h2 := RegularProjection.linearIndependent_of_notMem_secantCritical (hv5 j)
      (s := α) (t := -β) one_ne_zero (by simp [hαβ, a, b])
    rw [hderiv, hderiv] at h2
    exact hli h2
  -- a point of the curve over a double point is that double point
  have hfour : ∀ (s : ℝ) (j : Fin k) (r : ℝ), r ≠ 0 → K.toFun s - K.toFun (a j) ≠ r • v := by
    intro s j r hr h
    have h2 := RegularProjection.linearIndependent_of_notMem_secantCritical (hv4 j)
      (c₂ := fun _ => K.toFun (a j)) (t := 0) hr h
    simpa using h2.ne_zero 1
  have hbranch : ∀ j c, K.toFun (K.branch j c) = K.toFun (a j) := by
    intro j c
    cases c
    · exact (K.eq_iff' _ _).2 (Or.inr ⟨j, false, rfl, rfl⟩)
    · rfl
  -- pairs of parameters over one point
  have hpair : ∀ s t, vertProj (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (K.toFun s)) =
      vertProj (RegularProjection.shear !₂[v 0 / v 2, v 1 / v 2, 0] 1 (K.toFun t)) →
      ∃ r : ℝ, K.toFun s - K.toFun t = r • v := fun s t h =>
    ⟨_, RegularProjection.sub_eq_smul_of_vertProj_shear_eq hv h⟩
  refine ⟨_, hw2, fun t h => ?_, fun s t hst h => ?_, fun s t u h h' => ?_⟩
  · have h1 := RegularProjection.sub_eq_smul_of_vertProj_shear_eq hv (p := deriv K.toFun t)
      (q := 0) (by rw [h, map_zero]; ext i; fin_cases i <;> simp [Diagram.vertProj])
    rw [sub_zero] at h1
    exact RegularProjection.notMem_span_of_notMem_range_tangentCone hv1 (K.deriv_ne_zero' t)
      (Submodule.mem_span_singleton.2 ⟨_, h1.symm⟩)
  · apply linearIndependent_vertProj_shear hv
    obtain ⟨r, hr⟩ := hpair s t h
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_smul, sub_eq_zero] at hr
      obtain ⟨j, c, rfl, rfl⟩ := ((K.eq_iff' s t).1 hr).resolve_left hst
      cases c
      · have h3 := (hbr j).comp (Equiv.swap (0 : Fin 3) 1) (Equiv.injective _)
        convert h3 using 1
        funext i
        fin_cases i <;> rfl
      · exact hbr j
    · exact RegularProjection.linearIndependent_of_notMem_secantCritical hv2 hr0 hr
  · by_contra hcon
    push Not at hcon
    obtain ⟨hst, htu, hsu⟩ := hcon
    obtain ⟨r, hr⟩ := hpair s t h
    obtain ⟨r', hr'⟩ := hpair t u h'
    have hsum : K.toFun s - K.toFun u = (r + r') • v := by
      rw [add_smul, ← hr, ← hr']
      abel
    -- a third parameter at a double point
    have hdouble : ∀ p q x : ℝ, p ≠ q → x ≠ p → x ≠ q → ∀ c : ℝ,
        K.toFun p = K.toFun q → K.toFun x - K.toFun p = c • v → False := by
      intro p q x hpq hxp hxq c hpqe hx
      obtain ⟨j, d, rfl, rfl⟩ := ((K.eq_iff' p q).1 hpqe).resolve_left hpq
      rcases eq_or_ne c 0 with rfl | hc
      · rw [zero_smul, sub_eq_zero] at hx
        obtain ⟨j', d', rfl, hd'⟩ := ((K.eq_iff' x _).1 hx).resolve_left hxp
        obtain ⟨rfl, rfl⟩ := K.branch_injective' _ _ _ _ hd'
        exact hxq (by simp)
      · rw [hbranch j d] at hx
        exact hfour x j c hc hx
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_smul, sub_eq_zero] at hr
      exact hdouble s t u hst hsu.symm htu.symm (-r') hr
        (by rw [hr, neg_smul, ← hr', neg_sub])
    rcases eq_or_ne r' 0 with rfl | hr0'
    · rw [zero_smul, sub_eq_zero] at hr'
      exact hdouble t u s htu hst hsu r hr' hr
    rcases eq_or_ne (r + r') 0 with hr2 | hr2
    · rw [hr2, zero_smul, sub_eq_zero] at hsum
      exact hdouble s u t hsu hst.symm htu (-r) hsum (by rw [neg_smul, ← hr, neg_sub])
    exact RegularProjection.not_collinear_of_notMem hv2 hv3 hr0 hr0' hr2 hr hr'

end SingularLongKnot

namespace LongKnot

/-- **Every long knot is isotopic to a long knot with regular projection.** -/
theorem exists_isotopic_isRegular (K : LongKnot) : ∃ K', K.Isotopic K' ∧ K'.IsRegular := by
  let S : SingularLongKnot 0 :=
    ⟨K.toFun, fun j => j.elim0, K.contDiff', K.deriv_ne_zero',
      fun s t => ⟨fun h => Or.inl (K.injective' h),
        fun h => congrArg _ (h.resolve_right fun ⟨j, _⟩ => j.elim0)⟩,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, K.eq_line'⟩
  obtain ⟨w, hw, h1, h2, h3⟩ := S.exists_regular_shear
  refine ⟨K.shear w hw 1, K.isotopic_shear w hw 1, ?_⟩
  have hd : ∀ t, deriv (K.shear w hw 1).proj t =
      vertProj (RegularProjection.shear w 1 (deriv K.toFun t)) := fun t => by
    rw [← RegularProjection.deriv_shear_comp w 1 (K.contDiff'.differentiable (by simp) t)]
    exact deriv_proj_eq _ t
  refine ⟨fun t => by rw [hd]; exact h1 t, fun s t hst h => ?_, h3⟩
  rw [hd, hd]
  exact h2 s t hst h

end LongKnot

end Knot

end
