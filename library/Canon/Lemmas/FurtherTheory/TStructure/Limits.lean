import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality
import Canon.Lemmas.FurtherTheory.TStructure.Degrees
import Canon.Lemmas.InfinityCat.OppositeClasses
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Limits of objects of bounded degree

For a t-structure on a stable infinity-category the objects of degree at most `n` are closed under
limits: in the opposite they are orthogonal to a class closed under loops.

See more: Lurie, *Higher algebra*, Corollary 1.2.1.6.

## Main result

* `FurtherTheory.coneApex_mem_coconnectiveUpTo`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FurtherTheory

variable {C : SSet.{u}}

/-- A suspension in the opposite of a stable category is a loop. -/
private theorem isSuspension_of_op (hC : IsStableCategory C) {w y : C.op _⦋0⦌}
    (h : InfinityCat.IsSuspension C.op w y) :
    InfinityCat.IsSuspension C (opObjEquiv y) (opObjEquiv w) := by
  have := hC.quasicategory
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ F).1 hF
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    opSquare (homOfVertex F) ≫ opFunctorCompOpFunctorIso.hom.app C
  have hz : homOfVertex F = opSquare z := by
    ext d ⟨s, t⟩
    refine congrArg ((homOfVertex F).app d) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun l =>
      ((Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))).symm
  rw [hz] at hpo
  simp only [squareCorner, hz] at h₀₁ h₁₀ ⊢
  have h₀ := isZeroVertex_opSquare.1 h₀₁
  rw [opSquare_app_vertex, isZeroVertex_op_iff] at h₁₀
  rw [opSquare_app_vertex, opSquare_app_vertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact isSuspension_of_square z h₀ h₁₀
    ((hC.pullback_iff_pushout _ _ h₀).1 ((isPullbackSquare_iff_opSquare z).2 hpo))

variable {P Q : Set (C _⦋0⦌)}

/-- A limit of objects of degree at most `n` has degree at most `n`. -/
theorem coneApex_mem_coconnectiveUpTo (h : IsTStructure C P Q) (n : ℤ) {K : SSet.{u}} {p : K ⟶ C}
    {c : (coneSpace p) _⦋0⦌} (hc : SSet.IsLimitCone c)
    (hp : ∀ k : K _⦋0⦌, p.app _ k ∈ coconnectiveUpTo C Q n) :
    coneApex c ∈ coconnectiveUpTo C Q n := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  have hCop := isStableCategory_op hC
  have := hCop.quasicategory
  have ht := isTStructure_degree h (n + 1)
  rw [SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h]
  intro x hx
  refine subsingleton_hom_op_iff.1 ?_
  have hcol := (isLimitCone_iff_isColimitCocone_coneOpIso _ p c).1 hc
  have key := subsingleton_hom_of_isColimitCocone hCop
    (N := {y : C.op _⦋0⦌ | opObjEquiv y ∈ connectiveFrom C P (n + 1)})
    (fun y hy w hw => ht.connective_suspension (isSuspension_of_op hC hw) hy)
    (exists_isSuspension_to hCop) (isColimitCocone_of_sset hcol) (fun v y hy => ?_)
    (y := opObjEquiv.symm x) (by simpa using hx)
  · have e : coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
        opObjEquiv.symm (coneApex c) :=
      congrArg (fun t => t.app (op ⦋0⦌) (opObjEquiv.symm c)) (coneOpIso_hom_snd K p)
    rwa [e] at key
  · rw [ι₀_coconeCylinder]
    exact subsingleton_hom_op_iff.2
      ((SatakeTheory.DerivedFoundations.mem_coconnectiveUpTo_iff h n _).1 (hp (opObjEquiv v))
        (opObjEquiv y) hy)

end FurtherTheory
