import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarClifford
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointTensor

/-!
# Families over a point

A complete locally convex space with a grading is a family over the point, and a continuous bilinear
map that respects the gradings is one of families.

## Main results

* `FurtherTheory.ModuleSheaf.exists_pointModule`: the family of a graded complete space.
* `FurtherTheory.ModuleSheaf.exists_bilinear_point`: the bilinear maps.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory.ModuleSheaf

open CSManifold

variable {S : CSManifold.{0}}

/-- Every graded complete locally convex space is a family over the point. -/
theorem exists_pointModule (hS : S.IsPoint) {E : Type} [AddCommGroup E] [Module ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [CompleteSpace E] [T2Space E]
    [LocallyConvexSpace ℝ E] {P : E →ₗ[ℂ] E} (hPc : Continuous P) (hP : ∀ x, P (P x) = x) :
    ∃ (V : ModuleSheaf S) (i : E ≃L[ℂ] V.sections ⊤), ∀ x, V.parity ⊤ (i x) = i (P x) := by
  obtain ⟨s⟩ := hS.2.2
  obtain ⟨t, ht⟩ := S.locallyTrivial s.default
  let f := t.pointHom ht 0
  let : Unique (Opens.comap f.toContinuousMap ⊤) :=
    { default := ⟨⟨0, trivial⟩, trivial⟩
      uniq := fun x => Subtype.ext (Subtype.ext (Subsingleton.elim _ _)) }
  exact ⟨directImage f (mapFamily ⊤
    ((Algebra.ofId ℂ (Module.End ℂ E)).comp ExteriorAlgebra.algebraMapInv)
    (fun v => continuous_const_smul (ExteriorAlgebra.algebraMapInv v)) ⟨P, hPc⟩ hP
    fun v x => (map_smul P _ _).trans (congrArg (· • P x) (algebraMapInv_involute v).symm)),
    (ContinuousLinearEquiv.funUnique (Opens.comap f.toContinuousMap ⊤) ℂ E).symm, fun x => rfl⟩

/-- Over a point a continuous bilinear map of global sections that respects the gradings is a
bilinear map of families. -/
theorem exists_bilinear_point (hS : S.IsPoint) {V V' W : ModuleSheaf S}
    {F : V.sections ⊤ →ₗ[ℂ] V'.sections ⊤ →ₗ[ℂ] W.sections ⊤}
    (hF : Continuous fun p : V.sections ⊤ × V'.sections ⊤ => F p.1 p.2)
    (hp : ∀ x y, W.parity ⊤ (F x y) = F (V.parity ⊤ x) (V'.parity ⊤ y)) :
    ∃ m : Bilinear V V' W, m.app ⊤ = F := by
  obtain ⟨s⟩ := hS.2.2
  exact exists_bilinear_of_constant (fun U => or_iff_not_imp_right.2 fun h => by
    push Not at h
    exact top_unique fun y _ => Subsingleton.elim h.choose y ▸ h.choose_spec)
    hS.exists_eq_algebraMap hF hp

end FurtherTheory.ModuleSheaf

end
