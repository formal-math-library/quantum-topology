/-
The algebra of Ginzburg and Kazhdan of one factor.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Symmetry

/-!
# One factor

For one factor every regular function is balanced, and the algebra of Ginzburg and Kazhdan is that
of the bundle `G × S` over the Kostant slice.

## Main results

* `FurtherTheory.GinzburgKazhdan.isIsomorphicAlong_bundle`: the isomorphism.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] [IsSemisimple ℂ G.LieAlg]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f) {α : Type} [Unique α]
  [DecidableEq α]

variable (α) in
/-- A function on `G × S` as a balanced function of one factor. -/
def oneLeg : bundleFunctions (kostantSlice hehf) →ₐ[ℂ] balancedFunctions (kostantSlice hehf) α :=
  ((AlgHom.pi fun g : α → PointGroup G ↦ AlgHom.pi fun s : kostantSlice hehf ↦
    Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (g default, s)).comp
      (bundleFunctions (kostantSlice hehf)).val).codRestrict _ fun F ↦ by
        obtain ⟨x, rfl⟩ := bundleMap_surjective F
        exact ⟨bundleMap_mem_regularFunctions default x, fun s x _ g a b ↦ by
          rw [Subsingleton.elim a b]⟩

/-- The values of the function. -/
theorem oneLeg_apply (F : bundleFunctions (kostantSlice hehf)) (g : α → PointGroup G)
    (s : kostantSlice hehf) : (oneLeg hehf α F).1 g s = F.1 (g default, s) :=
  rfl

/-- The function as a function of its factor. -/
theorem legFunction_oneLeg (F : bundleFunctions (kostantSlice hehf)) (a c : α)
    (g : α → PointGroup G) (s : kostantSlice hehf) :
    legFunction hehf a c g s (oneLeg hehf α F) = F := by
  obtain rfl := Subsingleton.elim a c
  refine Subtype.ext (funext fun y ↦ ?_)
  rw [legFunction_self, oneLeg_apply, Subsingleton.elim default a, Function.update_self]

variable (α) in
/-- The functions on `G × S` are the balanced functions of one factor. -/
def oneLegEquiv :
    bundleFunctions (kostantSlice hehf) ≃ₐ[ℂ] balancedFunctions (kostantSlice hehf) α :=
  AlgEquiv.ofBijective (oneLeg hehf α) (by
    refine ⟨fun F F' h ↦ Subtype.ext (funext fun y ↦
      congrFun (congrFun (congrArg Subtype.val h) fun _ ↦ y.1) y.2), fun F ↦ ?_⟩
    have s : kostantSlice hehf := ⟨_, (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).2
      ⟨0, lie_zero f, rfl⟩⟩
    refine ⟨legFunction hehf default default 1 s F, Subtype.ext (funext fun g ↦ funext fun t ↦ ?_)⟩
    rw [oneLeg_apply, legFunction_self]
    refine congrFun (congrArg F.1 (funext fun a ↦ ?_)) t
    rw [Subsingleton.elim a default, Function.update_self])

variable [Fintype α]

/-- The algebra of one factor is that of the bundle over the slice. -/
theorem isIsomorphicAlong_bundle (ε : Unit ≃ α) :
    (bundle hehf).IsIsomorphicAlong (balancedAlgebra hehf α) ε := by
  unfold HamiltonianAlgebra.IsIsomorphicAlong
  refine HamiltonianAlgebra.isomorphic_iff.2
    ⟨(bundleEquiv hehf).trans (oneLegEquiv hehf α), fun F F' ↦ ?_, fun _ k F ↦ ?_, fun _ ξ ↦ ?_⟩
  · refine Subtype.ext (funext fun g ↦ funext fun s ↦ ?_)
    refine Eq.trans ?_ (balancedPoisson_apply hehf default _ _ g s).symm
    rw [Fintype.sum_eq_single default fun c hc ↦ absurd (Subsingleton.elim _ _) hc]
    change (bundleEquiv hehf ((bundle hehf).poisson.bracket F F')).1 (g default, s) =
      ((bundlePoisson hehf).bracket (legFunction hehf default default g s (oneLeg hehf α _))
        (legFunction hehf default default g s (oneLeg hehf α _))).1 (g default, s)
    rw [legFunction_oneLeg, legFunction_oneLeg]
    exact congrArg (fun F ↦ F.1 (g default, s)) (bundlePoisson_bundleEquiv hehf F F').symm
  · refine Subtype.ext (funext fun g ↦ funext fun s ↦ ?_)
    refine Eq.trans ?_ (congrFun (congrFun (legAction_act hehf (ε ()) (toConv k) _) g) s).symm
    have h₁ := bundleAct_apply hehf (toConv k) (bundleEquiv hehf F) (g default, s)
    rw [bundleAct_bundleEquiv] at h₁
    refine h₁.trans ?_
    change _ = (bundleEquiv hehf F).1 ((Pi.mulSingle (ε ()) _ * g : α → PointGroup G) default, s)
    rw [Subsingleton.elim (ε ()) default, Pi.mul_apply, Pi.mulSingle_eq_same]
  · refine Subtype.ext (funext fun g ↦ funext fun s ↦ ?_)
    change (bundleMoment hehf ξ).1 (g default, s) = (bundleMoment hehf ξ).1 (g (ε ()), s)
    rw [Subsingleton.elim (ε ()) default]

end FurtherTheory.GinzburgKazhdan
