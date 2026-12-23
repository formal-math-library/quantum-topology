/-
The two closures by which two-bridge links are drawn.
-/
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsTurnOver
import Canon.Lemmas.Diagram.RationalReflect
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere

/-!
# Numerator and denominator drawings of links

A tangle seen from the other side of its plane and reflected in the diagonal through NE and SW
exchanges the two closures.  So a link drawn by one closure of a rational tangle is, run backwards,
drawn by the other closure of the reflected tangle.

## Main results

* `FurtherTheory.exists_denominator_reverse`, `FurtherTheory.exists_numerator_reverse`: a diagram
  in one closure gives one of the reverse in the other, with the directions at the ends known.
* `FurtherTheory.isReflection_map_neg`: the reflection of a rational tangle.
-/

open scoped Manifold
open Metric Diagram

namespace FurtherTheory

variable {n : ℕ} {T T' : TangleB.PD 2 2}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A reflection of tangle diagrams gives a relabelling of the turned over numerator closure as
the denominator closure, which moves the dart `i` of a crossing to `i + 2`, and it carries the
dart at every end to the dart at the reflected end. -/
theorem exists_isIsoVia_of_isReflection (h : IsReflection T T') :
    ∃ f : Fin T.numCrossings ≃ Fin T'.numCrossings,
      (∀ x, T'.edge (reflectDart f x) = reflectDart f (T.edge x)) ∧
        (numerator T).turnOver.IsIsoVia (denominator T') f fun _ => 2 := by
  obtain ⟨-, f, hf, ho⟩ := id h
  obtain ⟨e, r, hv⟩ := (PD.iso_iff _ _).1 h.numerator_turnOver_iso
  have hflip : ∀ i : ZMod 4, 2 - -i = i + 2 := by decide
  refine ⟨f, hf, hv.loops_eq, fun c i => ?_, fun c i => ?_⟩
  · have h₁ := denominator_edge_reflect (T' := T') hf (c, -i)
    rw [hflip] at h₁
    exact h₁.trans (Prod.ext rfl ((sub_eq_add_neg _ _).trans (add_comm _ _)))
  · have key : ∀ (t : Bool) (j : ZMod 4), (decide (j + 2 = 1 ∨ j + 2 = 3) == !t) =
        !(decide (-j = 1 ∨ -j = 3) == t) := by decide
    show PD.overOfOdd T'.oddOver (f c, i + 2) = !PD.overOfOdd T.oddOver (c, -i)
    exact (congrArg (fun t => decide (i + 2 = 1 ∨ i + 2 = 3) == t) (ho c)).trans (key _ i)

/-- If a numerator closure with some directions draws `K`, the denominator closure of the
reflected tangle has directions with which it draws the reverse of `K` and which at every end are
opposite to those at the reflected end. -/
theorem exists_denominator_reverse (hT : IsReflection T T')
    {o : (numerator T).Orientation} (hK : (numerator T).IsDiagramOfSphere o K) :
    ∃ o' : (denominator T').Orientation,
      (∀ v : Fin 2 ⊕ Fin 2 → Bool, (∀ e d, T.edge (Sum.inr e) = Sum.inl d → o.out d = v e) →
        ∀ e d, T'.edge (Sum.inr e) = Sum.inl d → o'.out d = !v (reflectEnd e)) ∧
      (denominator T').IsDiagramOfSphere o' K.reverse := by
  obtain ⟨f, hf, hv⟩ := exists_isIsoVia_of_isReflection hT
  obtain ⟨L, hL, hP⟩ := hK
  obtain ⟨D, hD, hDL⟩ := hP.turnOver
  obtain ⟨o', ho'⟩ := PD.Orientation.exists_reverse (hv.mapOrientation o.turnOver)
  refine ⟨o', fun v ho e d hd => ?_, L.reverse, ?_,
    PD.IsDiagramOf.reverse ⟨D, hv.presents hD, hDL⟩ ho'⟩
  · have he : T.edge (Sum.inr (reflectEnd e)) = (reflectDart f).symm (Sum.inl d) := by
      rw [← hd, Equiv.eq_symm_apply, ← hf]
      exact congrArg T'.edge (congrArg Sum.inr (Equiv.swap_apply_self _ _ e))
    have h := ho (reflectEnd e) (f.symm d.1, 2 - d.2) (he.trans
      (congrArg (fun i : ZMod 4 => Sum.inl (f.symm d.1, i)) (neg_add_eq_sub d.2 2)))
    refine (ho' d).trans ?_
    show (!o.out (f.symm d.1, -(d.2 - 2))) = _
    rw [neg_sub]
    exact congrArg (!·) h
  · rw [Knot.Link.toSphere_reverse]
    exact hL.reverse

/-- For directions of a denominator closure the numerator closure of a tangle whose reflection it
is has directions with which it draws the reverse of every link drawn by the denominator closure
and which at every end are opposite to those at the reflected end. -/
theorem exists_numerator_reverse (hT : IsReflection T T')
    (o' : (denominator T').Orientation) :
    ∃ o : (numerator T).Orientation,
      (∀ v : Fin 2 ⊕ Fin 2 → Bool, (∀ e d, T'.edge (Sum.inr e) = Sum.inl d → o'.out d = v e) →
        ∀ e d, T.edge (Sum.inr e) = Sum.inl d → o.out d = !v (reflectEnd e)) ∧
      ∀ {m : ℕ} (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (denominator T').IsDiagramOfSphere o' J → (numerator T).IsDiagramOfSphere o J.reverse := by
  obtain ⟨f, hf, hv⟩ := exists_isIsoVia_of_isReflection hT
  obtain ⟨o₁, ho₁⟩ := PD.Orientation.exists_reverse o'
  have hw : (numerator T).turnOver.turnOver.IsIsoVia (numerator T) (Equiv.refl _) fun _ => 0 :=
    ⟨rfl, fun c i => by simp, fun c i => by simp⟩
  refine ⟨hw.mapOrientation (hv.symm.mapOrientation o₁).turnOver, fun v ho' e d hd => ?_,
    fun J ⟨L, hL, hP⟩ => ?_⟩
  · have he : T'.edge (Sum.inr (reflectEnd e)) = Sum.inl (f d.1, 2 - d.2) :=
      (hf (Sum.inr e)).trans ((congrArg (reflectDart f) hd).trans rfl)
    have h := ho' _ _ he
    show o₁.out (f d.1, -(d.2 - 0) - -2) = _
    rw [sub_zero, sub_neg_eq_add, neg_add_eq_sub]
    exact (ho₁ _).trans (congrArg (!·) h)
  · obtain ⟨D, hD, hDL⟩ := hP.reverse ho₁
    obtain ⟨D', hD', hDL'⟩ := PD.IsDiagramOf.turnOver ⟨D, hv.symm.presents hD, hDL⟩
    refine ⟨L.reverse, ?_, D', hw.presents hD', hDL'⟩
    rw [Knot.Link.toSphere_reverse]
    exact hL.reverse

/-- The rational tangle of `b` is a reflection of that of the negated continued fraction with `0`
in front. -/
theorem isReflection_map_neg (b : List ℤ) :
    IsReflection (rationalTangle ((0 :: b).map Neg.neg)) (rationalTangle b) := by
  have h := isReflection_rationalAux true ((0 :: b).map Neg.neg)
  rwa [show ((0 :: b).map Neg.neg).map Neg.neg = 0 :: b by simp] at h

end FurtherTheory
