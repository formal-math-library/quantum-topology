/-
The state space of the resolution of a standard strand is not zero.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurl
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquare
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstPigments
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution

/-!
# The state space of a strand is not zero

* `FoamCat.id_ne_zero_of_colourings`: a web with a splitting and a colouring has a nonzero space.
* `FoamCat.StandardCurl.colourings_strand`: the standard strand can be coloured.
-/

open GlFoam GlFoam.Witness

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A web with a splitting and a colouring has a state space whose identity is not zero. -/
theorem id_ne_zero_of_colourings (Γ : PlaneWeb) (N : ℕ) (hΓ : HasIntegralSplitting N Γ)
    (h : Γ.colourings N ≠ ∅) :
    (LinearMap.id : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) ≠ 0 := by
  classical
  intro h0
  obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.2 h
  let g : {γ // γ ∈ Γ.colourings N} := ⟨γ, hγ⟩
  have hx : ∀ x : colourLattice N Γ, x = 0 := fun x =>
    hΓ.covectorsSeparate.classOfVector_injective
      ((LinearMap.congr_fun h0 (classOfVector N Γ x)).trans (map_zero _).symm)
  obtain ⟨n, d, C, X, -, hX, hCX⟩ := hΓ
  have h1 := congrFun (congrFun hCX g) g
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_zero fun a _ => by
    obtain ⟨z, hz, e⟩ := exists_mem_colourLattice_of_mem_rowPart (hX a)
    have hz0 : z = 0 := congrArg Subtype.val (hx ⟨z, hz⟩)
    have hg : X a g = 0 := (congrFun e g).symm.trans (congrFun hz0 g.1)
    exact mul_eq_zero_of_right _ hg] at h1
  exact zero_ne_one h1

namespace StandardCurl

/-- The strand can be coloured, all of it with one pigment. -/
theorem colourings_strand (N : ℕ) (hN : 0 < N) (r : strand.State) :
    (strand.resolution r).colourings N ≠ ∅ := by
  classical
  have hκ : strand.IsPieceColouring (strand.pieceThickness r)
      (fun _ => ({⟨0, hN⟩} : Finset (Fin N))) := by
    refine ⟨fun x => ?_, fun p i => ?_⟩
    · rcases x with e | ⟨c, -⟩
      · rw [Finset.card_singleton]
        exact (if_pos fun c => c.elim0).symm
      · exact c.elim0
    · rw [Fintype.sum_sum_type, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin strand.numCrossings × Fin 8))) fun x _ => x.1.elim0, add_zero]
      by_cases hi : i ∈ ({⟨0, hN⟩} : Finset (Fin N))
      · simp only [if_pos hi, one_mul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5))
          fun e => if intPoint (strandPoints e) = p then (1 : ℤ) else 0
      · simp [hi]
  exact Finset.ne_empty_of_mem
    ((GlFoam.DrawnDiagram.colouringsEquiv strand N r).symm ⟨_, hκ⟩).2

end StandardCurl

end FoamCat
