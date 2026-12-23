/-
Free homotopy classes of based loops, and the based loops of a closed curve.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Free classes of based loops

The free class of a loop at any point does not change when the loop is moved along a path or
rotated, and two loops with the same free class differ by a path.  The based loops of a closed
curve at two parameters differ by the arc between them.

* `Goldman.freeClassOf`: the free class of a class of based loops.
* `Goldman.freeClassOf_conj`, `Goldman.freeClassOf_trans_comm`: moving and rotating.
* `Goldman.exists_conj_of_freeClassOf_eq`: equal free classes differ by a path.
* `Goldman.loopFrom_eq_arc_conj`: the loops of a closed curve at two parameters.
-/

open Set CategoryTheory
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace Goldman

section Space

variable {S : Type*} [TopologicalSpace S]

/-- The map of the circle of a loop runs along the loop. -/
theorem circleMapOfLoop_exp {p : S} (L : Path p p) (t : I) :
    circleMapOfLoop L (Circle.exp (2 * π * t)) = L t := by
  have h : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (2 * π * (t : ℝ))) =
      ((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    simp
  show AddCircle.liftIco 1 0 L.extend _ = _
  rw [h]
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · rw [h1, AddCircle.coe_period, ← QuotientAddGroup.mk_zero,
      AddCircle.liftIco_coe_apply (by norm_num), L.extend_zero,
      show t = 1 from Subtype.ext h1, L.target]
  · rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by simpa using h1⟩, Path.extend_apply L t.2]

/-- The free homotopy class of a class of loops at a point. -/
def freeClassOf {p : S} (γ : Path.Homotopic.Quotient p p) : FreeLoopClass S :=
  Quotient.liftOn γ (fun L => FreeLoopClass.mk (circleMapOfLoop L)) fun L L' h =>
    Quotient.sound (FundamentalGroup.homotopic_of_path_homotopic h (circleMapOfLoop_exp L)
      (circleMapOfLoop_exp L'))

/-- A map of the circle that runs along a loop has the free class of the loop. -/
theorem mk_eq_freeClassOf {p : S} (L : Path p p) (c : C(Circle, S))
    (hc : ∀ t : I, c (Circle.exp (2 * π * t)) = L t) :
    FreeLoopClass.mk c = freeClassOf (Path.Homotopic.Quotient.mk L) :=
  Quotient.sound (FundamentalGroup.homotopic_of_path_homotopic (Path.Homotopic.refl L) hc
    (circleMapOfLoop_exp L))

/-- Every free class is the free class of a based loop. -/
theorem exists_freeClassOf_eq (x : FreeLoopClass S) :
    ∃ (p : S) (a : Path.Homotopic.Quotient p p), freeClassOf a = x := by
  induction x using Quotient.inductionOn with
  | _ c =>
    exact ⟨c 1, Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c),
      (mk_eq_freeClassOf _ c fun t => rfl).symm⟩

/-- A loop moved back along a path has the same free class. -/
theorem freeClassOf_conj {p p' : S} (c : Path.Homotopic.Quotient p' p)
    (γ : Path.Homotopic.Quotient p p) :
    freeClassOf ((c.trans γ).trans c.symm) = freeClassOf γ := by
  induction c using Path.Homotopic.Quotient.ind with | mk c =>
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact Quotient.sound
    (FundamentalGroup.homotopic_of_conj c γ (circleMapOfLoop_exp _) (circleMapOfLoop_exp _))

/-- Two factors of a loop can be exchanged. -/
theorem freeClassOf_trans_comm {p p' : S} (γ : Path.Homotopic.Quotient p p')
    (δ : Path.Homotopic.Quotient p' p) :
    freeClassOf (γ.trans δ) = freeClassOf (δ.trans γ) := by
  rw [← freeClassOf_conj γ (δ.trans γ)]
  congr 1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- Two loops have the same free class only if one is the other moved along a path. -/
theorem exists_conj_of_freeClassOf_eq {p p' : S} {a : Path.Homotopic.Quotient p p}
    {a' : Path.Homotopic.Quotient p' p'} (h : freeClassOf a = freeClassOf a') :
    ∃ e : Path.Homotopic.Quotient p' p, a' = (e.trans a).trans e.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction a' using Path.Homotopic.Quotient.ind with | mk a' =>
  have hh : (circleMapOfLoop a').Homotopic (circleMapOfLoop a) := Quotient.exact h.symm
  obtain ⟨q, hq⟩ := FundamentalGroup.representsLoop_iff_exists_hom.1
    (FundamentalGroup.representsLoop_fromPath a _ (circleMapOfLoop_exp a))
  obtain ⟨q', hq'⟩ := FundamentalGroup.representsLoop_iff_exists_hom.1
    ((FundamentalGroup.representsLoop_fromPath a' _ (circleMapOfLoop_exp a')).of_homotopic hh)
  refine ⟨q' ≫ Groupoid.inv q, ?_⟩
  show FundamentalGroup.toArrow (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a')) =
    ((q' ≫ Groupoid.inv q) ≫ FundamentalGroup.toArrow
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a))) ≫
        Groupoid.inv (q' ≫ Groupoid.inv q)
  rw [← hq'] at hq
  have h' : FundamentalGroup.toArrow (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk a')) = q' ≫ (Groupoid.inv q ≫ FundamentalGroup.toArrow
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) ≫ q) ≫ Groupoid.inv q' := by
    rw [hq]
    simp
  rw [h']
  simp

end Space

section Curve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A closed curve on the line of parameters counted from `t`. -/
def lineMap (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle) : C(ℝ, S) :=
  ⟨fun r => β (t * Circle.exp r), β.contMDiff.continuous.comp (by fun_prop)⟩

/-- The arc of a closed curve from `t` to `t * exp u`. -/
def arc (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle) (u : ℝ) :
    Path (β t) (β (t * Circle.exp u)) where
  toFun s := β (t * Circle.exp (u * s))
  continuous_toFun := β.contMDiff.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- The loops of a closed curve at two parameters differ by the arc between them. -/
theorem loopFrom_eq_arc_conj (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t : Circle) (u : ℝ) :
    Path.Homotopic.Quotient.mk (loopFrom β t) =
      ((Path.Homotopic.Quotient.mk (arc β t u)).trans
      (Path.Homotopic.Quotient.mk (loopFrom β (t * Circle.exp u)))).trans
        (Path.Homotopic.Quotient.mk (arc β t u)).symm := by
  set L := lineMap β t
  have h2 : L (2 * π) = L 0 := by simp [L, lineMap, Circle.exp_two_pi]
  have h3 : L (u + 2 * π) = L u := by simp [L, lineMap, Circle.exp_add, Circle.exp_two_pi]
  let seg : ∀ a b : ℝ, Path a b := fun a b =>
    { toFun := fun s => a + (b - a) * s
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hhom : ((seg 0 (2 * π)).trans (seg (2 * π) (u + 2 * π))).Homotopic
      ((seg 0 u).trans (seg u (u + 2 * π))) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hs : β t = L 0 := by simp [L, lineMap]
  have ht : β (t * Circle.exp u) = L (u + 2 * π) := by rw [h3]; rfl
  have e1 : (loopFrom β t).trans (arc β t u) =
      (((seg 0 (2 * π)).trans (seg (2 * π) (u + 2 * π))).map L.continuous).cast hs ht := by
    ext s
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · simp [seg, L, lineMap, loopFrom, mul_comm, mul_left_comm]
    · simp [seg, L, lineMap, arc, Circle.exp_add, mul_comm]
      simp [show Circle.exp (π * 2) = 1 by rw [mul_comm]; exact Circle.exp_two_pi]
  have e2 : (arc β t u).trans (loopFrom β (t * Circle.exp u)) =
      (((seg 0 u).trans (seg u (u + 2 * π))).map L.continuous).cast hs ht := by
    ext s
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;>
      simp [seg, L, lineMap, arc, loopFrom, Circle.exp_add, mul_comm, mul_left_comm]
  have e : (Path.Homotopic.Quotient.mk (loopFrom β t)).trans
      (Path.Homotopic.Quotient.mk (arc β t u)) =
      (Path.Homotopic.Quotient.mk (arc β t u)).trans
        (Path.Homotopic.Quotient.mk (loopFrom β (t * Circle.exp u))) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, e1, e2,
      Path.Homotopic.Quotient.eq]
    exact (hhom.map L).pathCast hs ht
  rw [← e, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

end Curve

end Goldman

end
