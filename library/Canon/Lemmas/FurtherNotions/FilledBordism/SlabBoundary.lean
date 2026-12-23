import Canon.Lemmas.FurtherNotions.FilledBordism.BoundaryFrame
import Canon.Lemmas.FurtherNotions.FilledBordism.Slab

/-!
# Frames at the coloured boundary of a slab

For a bordism `W` times an interval, the vector that points out of the half-space, the last
direction and a positive basis of the outgoing end of `W` are a frame: the coloured boundary is the
end times the interval, interval first.
-/

open Bundle Module Set Function BordismB HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {m : ℕ} [NeZero m] {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {M L : ClosedOrientedManifold m} {W : BordismB M L}
  {φ : Q → OrthonormalFrameB (m + 1 + 1) E}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (m + 1 + 1) 0)} {r : ℕ}
  {u : W.carrier → Fin r → ℝ} {a b : ℝ}

/-- At a point of the outgoing end of `W` times an interval, an outward vector of `W`, the last
direction and a positive basis of the end are a frame. -/
theorem IsSlab.exists_frame_outEnd (h : IsSlab φ G W.orientation u a b) {c : ℝ} (hc : c ∈ Ioo a b)
    (y : L.carrier) :
    ∃ (e : Basis (Fin m) ℝ (TangentSpace (𝓡 m) y)) (v : Fin r → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        L.orientation.toFun y ∧ extendZero r v 0 < 0 ∧
      ∃ q : Q, ∀ i, ((Total.toInf (u (W.outEnd y), Pi.single (Fin.last (m + 1)) c,
          ExtSimplex.vertex 0),
        Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ)) (extendZero r v, 0)
          (Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ))
            (0, Pi.single (Fin.last (m + 1)) 1)
            (fun k => (extendZero r (mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (u ∘ W.outEnd) y (e k)), 0)))
              i),
        (⟨(φ q).proj, (φ q).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)) ∈ G := by
  obtain ⟨e, B, he, hB, hBs, hB0, hBorth⟩ := exists_outEnd_frame W h.contMDiff h.injective_mfderiv
    h.nonneg (fun y => (h.isBoundaryPoint_iff _).1 (W.isBoundaryPoint_outEnd y))
    (fun y => h.exists_mfderiv_ne_zero _ (W.isBoundaryPoint_outEnd y)) (m + 1 + 1) y
  obtain ⟨C, hC, hC0, hCs⟩ := exists_basis_cons W.orientation (c, W.outEnd y) B hB
  have hCorth := orthonormal_slabMap (z := (c, W.outEnd y)) (b := B) h.contMDiff hBorth hC0 hCs
  obtain ⟨D, hD, hD0, hD1, hDs, hDorth⟩ := exists_basis_quarterTurn C
  obtain ⟨q, hq⟩ := h.exists_frame (c, W.outEnd y) hc D (by
    rw [Basis.orientation_reindex, hD, ← Basis.orientation_reindex]
    exact hC) (hDorth ((euclid r (m + 1 + 1)).toLinearEquiv.toLinearMap.comp
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1 + 1) → ℝ))
        (slabMap (m + 1) u) (c, W.outEnd y)).toLinearMap) hCorth)
  refine ⟨e, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y) (B 0), he, hB0, q, fun i =>
    (congrArg (fun v : (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ) =>
      ((Total.toInf (u (W.outEnd y), Pi.single (Fin.last (m + 1)) c, ExtSimplex.vertex 0), v),
        (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)) ∈ G)
      ?_).mp (hq i)⟩
  rw [mfderiv_slabMap h.contMDiff]
  let k : ℝ × EuclideanSpace ℝ (Fin (m + 1)) → (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ) := fun w =>
    extendZeroProd r (m + 1 + 1) (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u (W.outEnd y) w.2,
      Pi.single (Fin.last (m + 1)) w.1)
  induction i using Fin.cases with
  | zero =>
    exact (congrArg k (hD0.trans (hCs 0))).trans (Prod.ext rfl (Pi.single_zero _))
  | succ i =>
    induction i using Fin.cases with
    | zero =>
      refine (congrArg k (hD1.trans (congrArg Neg.neg hC0))).trans (Prod.ext ?_ ?_)
      · exact (congrArg (extendZero r) ((congrArg (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) u
          (W.outEnd y)) neg_zero).trans (map_zero _))).trans (extendZero_zero r)
      · exact congrArg (Pi.single (M := fun _ => ℝ) (Fin.last (m + 1))) (neg_neg 1)
    | succ i =>
      refine (congrArg k ((hDs i).trans (hCs i.succ))).trans
        (Prod.ext (congrArg (extendZero r) ?_) (Pi.single_zero _))
      exact (congrArg _ (hBs i)).trans (mfderiv_comp_apply y
        (h.contMDiff.mdifferentiableAt (by simp)) (W.contMDiff_outEnd.mdifferentiableAt (by simp))
          _).symm

end FurtherNotions
