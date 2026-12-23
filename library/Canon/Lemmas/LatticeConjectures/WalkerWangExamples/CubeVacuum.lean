import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesTorus
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.Circle
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.CurveSteps

/-!
# The vacuum on the three-torus made of one cube

For semions and for the toric code every square of the cubic lattice with one cube fixes the
vacuum, so the vacuum is a ground state.

## Main results

* `LatticeConjectures.CubeTorus.plaquetteOp_vacuum`: a square fixes the vacuum.
* `LatticeConjectures.CubeTorus.vacuum_mem_groundSpace`: the vacuum is a ground state.
-/

namespace LatticeConjectures.CubeTorus

set_option synthInstance.maxSize 2000

open CombinatorialMapB FusionTheory SignModel

/-- A branching of the resolved cube of the three-torus. -/
abbrev branching : {dir : Fin 6 → Fin 12 // CubeTorus.tree.IsBranching dir} :=
  ⟨![0, 1, 11, 3, 6, 4], by decide +kernel⟩

/-- On the cubic lattice with one cube a square runs along each of its two lattice edges forth
and back, so its strings fix the vacuum, for semions and for the toric code, and so does its
plaquette operator. -/
theorem plaquetteOp_vacuum (w : Bool) (p : Fin 3) :
    CubeTorus.squares.plaquetteOp (signTheory w) (signBraiding w) branching p
        (EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1) =
      EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1 := by
  have hl : CubeTorus.squares.loop p =
      List.iterate CubeTorus.squares.next (CubeTorus.squares.start p) 12 :=
    CubeTorus.squares.loop_eq_iterate p 12 (by decide) (by revert p; decide +kernel)
      (by revert p; decide +kernel)
  have h : ∀ s : ℤˣ, CubeTorus.squares.loopOp (signTheory w) (signBraiding w) branching p s
      (EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1) =
        EuclideanSpace.single (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) 1 := by
    intro s
    have hv : ∀ v, v ∈ CubeTorus.squares.plaquetteVertices p := by
      simp only [PlaquetteCurves.plaquetteVertices, hl]
      clear hl
      revert p
      decide +kernel
    rw [loopOp_single CubeTorus.squares branching w s p _
      (by rw [PlaquetteCurves.loopSteps, hl]) ![2, 5, 6, 11] (by decide +kernel)
      (fun _ _ => hv _)
      (by simp only [PlaquetteCurves.plaquetteVertices, hl]; clear hv hl
          revert p; decide +kernel)
      (fun _ => 1) (fun _ => 1) (by decide +kernel) (by decide +kernel) (fun _ _ => rfl)
      (G' := fun _ => (1, 1))
      (j := firstJunction s 1 !decide (branching.1
        (CubeTorus.tree.edge (CubeTorus.squares.start p).1) = (CubeTorus.squares.start p).1))
      (n := 0)
      (by simp only [PlaquetteCurves.plaquetteVertices, hl]; clear hv hl
          revert w p s; decide +kernel)]
    rw [iPow_values.1, one_smul]
  simp only [PlaquetteCurves.plaquetteOp, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, h, qdim_signTheory, Complex.ofReal_one, one_smul, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_units_int]
  module

/-- The vacuum of the cubic lattice with one cube is a ground state, for semions and for the
toric code: it is admissible and every square fixes it. -/
theorem vacuum_mem_groundSpace (w : Bool) :
    EuclideanSpace.single (signConfig (V := Fin 4) (Γ := CubeTorus.tree) w
        fun _ : Fin 6 => (1 : ℤˣ)) (1 : ℂ) ∈
      CubeTorus.squares.groundSpace (signTheory w) (signBraiding w) branching := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  refine ⟨fun v => ?_, plaquetteOp_vacuum w⟩
  have hv : (signTheory w).IsAdmissibleAt CubeTorus.tree branching.1
      (signConfig w fun _ : Fin 6 => (1 : ℤˣ)) v := by
    intro r _ h
    have hr : CubeTorus.tree.IsRoot branching.1 r := by
      rcases h with h | h
      · exact h
      · revert v r
        decide +kernel
    exact ⟨_, (isStateAt_signConfig branching w _ hr _).2 ⟨rfl, one_mul 1⟩⟩
  ext c
  by_cases hc : c = signConfig w fun _ : Fin 6 => (1 : ℤˣ)
  · subst hc
    simp [vertexProj, Matrix.mulVec_diagonal, hv]
  · simp [vertexProj, Matrix.mulVec_diagonal, hc]

end LatticeConjectures.CubeTorus
