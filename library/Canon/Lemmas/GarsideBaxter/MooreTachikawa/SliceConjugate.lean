/-
Moving a slice by the coadjoint action.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface

/-!
# Conjugate slices

The right translation of `T*G` by a point `a` carries `G × S` to `G × S'`, where `S'` is the image
of `S` under the coadjoint action of `a`, and it commutes with the left copy of `G`.  So the two
slices have the same bundle.

## Main results

* `GarsideBaxter.MooreTachikawa.isSliceBundle_coadjointImage`: the bundle of a conjugate slice.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup}

/-- A slice bundle is one of every conjugate of its slice that is a Kostant slice. -/
theorem isSliceBundle_coadjointImage {S : Set (Module.Dual ℂ (PointDerivation ℂ G.functions))}
    {Z : HamiltonianAlgebra fun _ : Unit ↦ G} (hZ : HamiltonianAlgebra.IsSliceBundle S Z)
    (a : G.Point) (hK : IsKostantSlice ((fun ν ↦ ν ∘ₗ PointDerivation.adjoint a) '' S)) :
    HamiltonianAlgebra.IsSliceBundle ((fun ν ↦ ν ∘ₗ PointDerivation.adjoint a) '' S) Z := by
  obtain ⟨-, T, e, π, hT, hπ, hker, hext, hbr, hact, hμ⟩ := isSliceBundle_iff.1 hZ
  let r : HamiltonianAction T.poisson G := T.action (.inr ())
  have hinv : ∀ x, r.act a (r.act (pointInv a) x) = x := r.act_act_pointInv a
  have hRb : ∀ f, r.act a (e (baseFunction f)) = e (baseFunction (rightShift a f)) :=
    hT.act_right_base a
  have hRf : ∀ η, r.act a (e (fibreFunction η)) =
      e (fibreFunction (PointDerivation.adjoint a η)) := hT.act_right_fibre a
  have hR : ∀ (g : G.Point) ν x, cotangentEval g ν (e.symm (r.act a (e x))) =
      cotangentEval (ofConv (toConv g * toConv a)) (ν ∘ₗ PointDerivation.adjoint a) x :=
    fun g ν x ↦ DFunLike.congr_fun (cotangentFunctions_algHom_ext
      (F := (cotangentEval g ν).comp (e.symm.toAlgHom.comp ((r.act a).comp e.toAlgHom)))
      (F' := cotangentEval (ofConv (toConv g * toConv a)) (ν ∘ₗ PointDerivation.adjoint a))
      (fun f ↦ by simp [hRb, cotangentEval, restrictFibre, apply_rightShift])
      fun η ↦ by simp [hRf, cotangentEval, restrictFibre]) x
  refine isSliceBundle_iff.2
    ⟨hK, T, e, π.comp (r.act a), hT, fun z ↦ ?_, fun x ↦ ?_, fun z ↦ ?_, fun u hu v ↦ ?_,
    fun g u ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hπ z
    exact ⟨r.act (pointInv a) u, by simp [hinv, hu]⟩
  · refine (Iff.of_eq (congrArg (π · = 0) (e.apply_symm_apply (r.act a (e x))).symm)).trans
      ((hker _).trans ⟨?_, fun h g ν hν ↦ ?_⟩)
    · rintro h g _ ⟨ν, hν, rfl⟩
      have h' := h (ofConv (toConv g * (toConv a)⁻¹)) ν hν
      rwa [hR, toConv_ofConv, inv_mul_cancel_right, ofConv_toConv] at h'
    · rw [hR]
      exact h _ _ ⟨ν, hν, rfl⟩
  · obtain ⟨u, hu, htan⟩ := hext z
    refine ⟨r.act (pointInv a) u, by simp [hinv, hu], fun v hv ↦ ?_⟩
    rw [AlgHom.comp_apply, r.act_bracket_apply, hinv]
    exact htan _ hv
  · rw [AlgHom.comp_apply, r.act_bracket_apply]
    refine hbr _ (fun w hw ↦ ?_) _
    have := hu (r.act (pointInv a) w) (by rw [AlgHom.comp_apply, hinv, hw])
    rwa [AlgHom.comp_apply, r.act_bracket_apply, hinv] at this
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hact]
    exact congrArg π (T.act_comm (.inr ()) (.inl ()) Sum.inr_ne_inl a g u)
  · rw [AlgHom.comp_apply]
    exact (congrArg π (T.act_comoment (.inr ()) (.inl ()) Sum.inr_ne_inl a ξ)).trans (hμ ξ)

end GarsideBaxter.MooreTachikawa
