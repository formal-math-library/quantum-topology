import Canon.Lemmas.FurtherNotions.FredholmK.TwistedOp
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Star

/-!
# Even operators between twisted Hilbert bundles

Continuous equivariant families of operators between two twisted Hilbert bundles that keep the
gradation.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.IsEven`: the even families between two bundles.
* `FurtherNotions.TwistedHilbertBundle.adj`: the adjoint family.
* `FurtherNotions.TwistedHilbertBundle.even`: the even families on one bundle as a star subalgebra.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {H H' : TwistedHilbertBundle τ}

variable (H H') in
/-- A continuous equivariant family of even operators between two bundles. -/
structure IsEven (a : C(τ.space, H.fiber →L[ℂ] H'.fiber)) : Prop where
  /-- The operators commute with the action. -/
  map_op : ∀ e x v, a (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) = H'.op e x (a x v)
  /-- They are even. -/
  map_grading : ∀ x v, a x (H.grading x v) = H'.grading x (a x v)

/-- The adjoint family. -/
def adj (a : C(τ.space, H.fiber →L[ℂ] H'.fiber)) : C(τ.space, H'.fiber →L[ℂ] H.fiber) :=
  ⟨fun x => (a x).adjoint, (ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.comp a.continuous⟩

lemma adj_inner_left (a : C(τ.space, H.fiber →L[ℂ] H'.fiber)) (x : τ.space) (v : H'.fiber)
    (w : H.fiber) : ⟪adj a x v, w⟫_ℂ = ⟪v, a x w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

lemma adj_inner_right (a : C(τ.space, H.fiber →L[ℂ] H'.fiber)) (x : τ.space) (v : H.fiber)
    (w : H'.fiber) : ⟪v, adj a x w⟫_ℂ = ⟪a x v, w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

lemma IsEven.adj {a : C(τ.space, H.fiber →L[ℂ] H'.fiber)} (ha : H.IsEven H' a) :
    H'.IsEven H (adj a) where
  map_op e x v := adjoint_op (W := a) (ha.map_op e x) v
  map_grading x v := by
    refine ext_inner_right ℂ fun w => ?_
    have h (v w) : ⟪H.grading x v, w⟫_ℂ = ⟪v, H.grading x w⟫_ℂ :=
      (H.isSelfAdjoint_grading x).isSymmetric v w
    have h' (v w) : ⟪H'.grading x v, w⟫_ℂ = ⟪v, H'.grading x w⟫_ℂ :=
      (H'.isSelfAdjoint_grading x).isSymmetric v w
    rw [adj_inner_left, h, h', adj_inner_left, ha.map_grading]

variable (H) in
/-- The even families of operators on a bundle. -/
def even : StarSubalgebra ℝ C(τ.space, H.fiber →L[ℂ] H.fiber) where
  carrier := {a | H.IsEven H a}
  mul_mem' {a b} ha hb := ⟨fun e x v => (congrArg _ (hb.map_op e x v)).trans (ha.map_op e x _),
    fun x v => (congrArg _ (hb.map_grading x v)).trans (ha.map_grading x _)⟩
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' {a b} ha hb := ⟨fun e x v => by simp [ha.map_op, hb.map_op],
    fun x v => by simp [ha.map_grading, hb.map_grading]⟩
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩
  algebraMap_mem' r := ⟨fun e x v => by simp [Algebra.algebraMap_eq_smul_one],
    fun x v => by simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' ha := ha.adj

end TwistedHilbertBundle

end FurtherNotions
