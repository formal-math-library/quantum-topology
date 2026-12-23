import Canon.Bordism.Reverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.BoundaryFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.OrientedBoundary

/-!
# The oriented boundary of a bordism

## Main result

* `FurtherProofs.DInvariant.BordismB.isBoundary_sumElim_ends`: in positive dimension the incoming
  end with the opposite orientation together with the outgoing end is the boundary, outward normal
  first. -/

open scoped Manifold ContDiff

open Module

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

open _root_.BordismB

open FurtherProofs.DInvariant

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- A positive basis of the outgoing end gives, with an outward vector in front, a positive basis
of the bordism. -/
theorem exists_outward_basis (W : BordismB M N) (y : N.carrier)
    (h : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) y))
    (hb : b.orientation = N.orientation.toFun y) :
    ∃ C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
        (TangentSpace (𝓡∂ (n + 1)) (W.outEnd y)),
      C.orientation = W.orientation.toFun (W.outEnd y) ∧
        Manifold.IsOutwardPointing (𝓡∂ (n + 1)) (W.outEnd y) (C (Fin.cast h 0)) ∧
          ∀ i, C (Fin.cast h i.succ) = mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.outEnd y (b i) := by
  obtain ⟨C, hC, hC0, hCi⟩ := W.exists_basis_outCollarDeriv y h b hb
  refine ⟨C, hC, ?_, fun i => (hCi i).trans (W.mfderiv_outEnd_apply y (b i)).symm⟩
  rw [hC0, Manifold.isOutwardPointing_iff_apply_zero_neg]
  refine ⟨W.isBoundaryPoint_outEnd y, ?_⟩
  have h1 := W.outCollarDeriv_apply_zero_pos y
  have h2 : ((-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), 0) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) =
        -(EuclideanSpace.single 0 1, 0) := by simp
  rw [h2, map_neg, PiLp.neg_apply]
  exact neg_lt_zero.2 h1

/-- The incoming end with the opposite orientation together with the outgoing end is the oriented
boundary of a bordism. -/
theorem isBoundary_sumElim_ends [NeZero n] (W : BordismB M N) :
    ((-M.orientation).sum N.orientation).IsBoundary (Sum.elim W.inEnd W.outEnd)
      W.orientation := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by simp
  refine Manifold.Orientation.IsBoundary.of_forall_exists_basis
    (W.contMDiff_sumElim_ends.of_le (by simp)) W.isClosedEmbedding_sumElim_ends.isEmbedding
    W.range_sumElim_ends h (fun z b hb => ?_) (fun h0 => absurd h0 (by simp [NeZero.ne n]))
  rcases z with x | y
  · let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨0, by simpa using Nat.pos_of_ne_zero (NeZero.ne n)⟩
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) := b
    let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      b₀.unitsSMul (Function.update 1 i₀ (-1))
    have hb' : b'.orientation = M.orientation.toFun x :=
      (Basis.orientation_neg_single b₀ i₀).trans
        ((congrArg Neg.neg (hb : b₀.orientation = -(M.orientation.toFun x))).trans
          (Orientation.neg_neg_eq _))
    obtain ⟨C, hC, hC0, hCi⟩ := W.reverse.exists_outward_basis x h b' hb'
    let C₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) := C
    let C' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) :=
      C₀.unitsSMul (Function.update 1 (Fin.cast h i₀.succ) (-1))
    have hne : Fin.cast h 0 ≠ Fin.cast h i₀.succ := fun e =>
      (Fin.succ_ne_zero i₀).symm (Fin.cast_injective h e)
    refine ⟨C', ?_, ?_, fun i => ?_⟩
    · have hC₁ : C₀.orientation = -(W.orientation.toFun (W.inEnd x) :
          _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) _) := hC
      exact (Basis.orientation_neg_single C₀ (Fin.cast h i₀.succ)).trans
        ((congrArg Neg.neg hC₁).trans (Orientation.neg_neg_eq _))
    · have h0 : C' (Fin.cast h 0) = C₀ (Fin.cast h 0) := by
        simp only [C', Basis.unitsSMul_apply, Function.update_of_ne hne, Pi.one_apply, one_smul]
      exact (congrArg (Manifold.IsOutwardPointing (𝓡∂ (n + 1)) (W.inEnd x)) h0).mpr hC0
    · let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.inEnd x
      have hm : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.inEnd W.outEnd) (Sum.inl x) =
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.inEnd x :=
        (Manifold.mfderiv_comp_inl (Sum.elim W.inEnd W.outEnd) x).symm
      have hC' : ∀ j, C₀ (Fin.cast h j.succ) = L (b' j) := hCi
      have hi : C' (Fin.cast h i.succ) = L (b₀ i) := by
        simp only [C', b', Basis.unitsSMul_apply, hC', Units.smul_def]
        rcases eq_or_ne i i₀ with rfl | hi
        · simp
        · rw [Function.update_of_ne hi,
            Function.update_of_ne (fun e => hi (Fin.succ_injective _ (Fin.cast_injective h e)))]
          simp
      exact hi.trans (congrArg (fun D => D (b i)) hm).symm
  · obtain ⟨C, hC, hC0, hCi⟩ := W.exists_outward_basis y h b hb
    refine ⟨C, hC, hC0, fun i => (hCi i).trans ?_⟩
    have hm : mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Sum.elim W.inEnd W.outEnd) (Sum.inr y) =
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) W.outEnd y :=
      (Manifold.mfderiv_comp_inr (Sum.elim W.inEnd W.outEnd) y).symm
    rw [hm]
    rfl

end FurtherProofs.DInvariant.BordismB
