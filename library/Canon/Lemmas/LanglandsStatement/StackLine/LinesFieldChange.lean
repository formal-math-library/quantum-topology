import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UnderField
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses
import Canon.MainEquivalence.LinePrestack

/-!
# Lines over an extension of the ground ring

Let `K` be an algebra over `k`.  An invertible module over a `K`-algebra is one over the same ring
seen over `k`, so the prestack of lines over `K` is the base change of that over `k`.

## Main definitions

* `LanglandsStatement.linesRestrictField k K`: the morphism of prestacks.

## Main results

* `LanglandsStatement.isPointEquivalence_linesRestrictField`: it is an equivalence.
-/

universe u

open CategoryTheory CommAlgCat DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsStatement

variable (k : Type u) [CommRing k] (K : Type u) [CommRing K] [Algebra k K]

/-- An invertible module over a `K`-algebra, over the same ring seen over `k`. -/
def linesUnderField : LinePoint K ⥤ LinePoint k where
  obj M := ⟨(restrictScalarsAlgebraMap k K).obj M.base, M.module, M.invertible⟩
  map f := ⟨(restrictScalarsAlgebraMap k K).map f.base, f.map, f.span_range⟩

/-- The lines over `K`, as lines over `k` on the same rings. -/
def linesRestrictField :
    (linePrestack K).toBasedCategory ⥤ᵇ ((linePrestack k).restrictField K).toBasedCategory :=
  toRestrictField (linesUnderField k K) rfl

variable {k K}

/-- An invertible module over an algebra with scalars in `K` is over the same algebra over `k`. -/
theorem linesUnderField_ofScalars (M : LinePoint k) (s : K →ₐ[k] M.base) :
    (linesUnderField k K).obj ⟨ofScalars s, M.module, M.invertible⟩ = M := by
  obtain ⟨A, M, hM⟩ := M
  have h : (letI := s.toRingHom.toAlgebra; Algebra.compHom A (algebraMap k K)) = A.algebra :=
    Algebra.algebra_ext _ _ fun x => s.commutes x
  exact congrArg (fun a => (⟨@CommAlgCat.of k _ A _ a, M, hM⟩ : LinePoint k)) h

/-- **The prestack of lines over `K` is the base change of that over `k`.** -/
theorem isPointEquivalence_linesRestrictField :
    SatakeTheory.IsPointEquivalence (linesRestrictField k K) where
  bijective_map (M N : LinePoint K) := by
    refine ⟨fun f g h => ?_, fun f => ?_⟩
    · have h' : (linesUnderField k K).map f = (linesUnderField k K).map g :=
        congrArg ScalarPoint.Hom.hom h
      exact LinePoint.Hom.ext_apply ((restrictScalarsAlgebraMap k K).map_injective
        (congrArg LinePoint.Hom.base h')) fun x => congrArg
          (fun u : (linesUnderField k K).obj M ⟶ (linesUnderField k K).obj N => u.map x) h'
    · obtain ⟨⟨b, m, hm⟩, hb⟩ := f
      obtain ⟨g, rfl⟩ := exists_restrictScalars_map_eq b hb
      exact ⟨⟨g, m, hm⟩, rfl⟩
  reachesPoints (P : ScalarPoint K (linePrestack k)) := by
    let M : LinePoint K := ⟨ofScalars P.scalars, P.point.module, P.point.invertible⟩
    have h : (linesRestrictField k K).obj M = P := ScalarPoint.eq_of_point
      (linesUnderField_ofScalars P.point P.scalars) ((linesRestrictField k K).w_obj M)
    exact ⟨M, eqToHom h, IsHomLift.eqToHom_codomain_lift_id h rfl⟩

end LanglandsStatement

end
