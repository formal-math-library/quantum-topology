/-
Legs read through an involution and copies of the group acting through it.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist
import Canon.Lemmas.StatementNotions.ActThrough

/-!
# Acting through an involution

A leg of a Hamiltonian algebra that is read through an involution of the group is a copy of the group
that acts through it.

## Main results

* `GarsideBaxter.MooreTachikawa.isomorphic_twist_actThrough`: the two are the same.
* `GarsideBaxter.MooreTachikawa.exists_isCotangent_actThrough`: two legs, the second one read through
  the involution, that make a cotangent bundle.
-/

noncomputable section

open HopfAlgebra

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup}

/-- A leg read through an involution acts through it. -/
theorem isomorphic_twist_actThrough {α : Type} [DecidableEq α] (θ : GroupInvolution G)
    (X : HamiltonianAlgebra fun _ : α ↦ G) (j : α) :
    (twist θ X fun i ↦ decide (i = j)).Isomorphic (StatementNotions.actThrough θ.hom X j) := by
  refine StatementNotions.isomorphic_actThrough_iff.2 ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
    fun a ha g x ↦ ?_, fun g x ↦ ?_, fun a ha ξ ↦ ?_, fun ξ ↦ ?_⟩
  · exact (DFunLike.congr_fun (twistIf_act ..) x).trans (by simp only [ha, decide_false]; rfl)
  · exact (DFunLike.congr_fun (twistIf_act ..) x).trans (by simp only [decide_true]; rfl)
  · exact (twistIf_comoment ..).trans (by simp only [ha, decide_false]; rfl)
  · refine (twistIf_comoment ..).trans ?_
    simp only [decide_true]
    exact congrArg _ (PointDerivation.ext fun _ ↦ rfl)

/-- An algebra with two legs that is a cotangent bundle when the second leg is read through an
involution is one when the second copy of the group acts through an automorphism. -/
theorem exists_isCotangent_actThrough (θ : GroupInvolution G)
    {X : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G}
    (hX : (twist θ X Sum.isRight).split.IsCotangent) : ∃ φ : G.functions ≃ₐc[ℂ] G.functions,
      (StatementNotions.actThrough φ X (.inr ())).split.IsCotangent := by
  refine ⟨.ofBijective θ.hom (Function.Involutive.bijective θ.involutive),
    isCotangent_split_of_isomorphic ?_ hX⟩
  rw [show Sum.isRight = fun i : Unit ⊕ Unit ↦ decide (i = .inr ()) by decide]
  exact isomorphic_twist_actThrough θ X (.inr ())

end GarsideBaxter.MooreTachikawa
