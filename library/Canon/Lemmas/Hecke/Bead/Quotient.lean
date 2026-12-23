import Canon.Lemmas.Hecke.Bead.LabelsBlocks
import Canon.Lemmas.Hecke.Bead.Radical

/-!
# The levels modulo the radical as multi-matrix algebras

The blocks of the path representation give a surjection of each level onto a finite product of
full matrix algebras that turns the star into the adjoint and whose kernel is the radical of the
trace.

## Main results

* `HeckeAlgebraB.Bead.exists_star_blocks`: the surjection.
-/

open scoped Matrix

namespace HeckeAlgebraB

namespace Bead

open KazhdanWenzl

/-- The blocks send the star operation to the adjoint. -/
theorem blockRep_conjStar {k K n : ℕ} [NeZero (k + K)] (hl : 3 ≤ k + K) (μ : Alc k (k + K) n)
    (x : HeckeAlgebraB ℂ (root (k + K) - 1) (root (k + K)) n) :
    blockRep hl μ (conjStar hl n x) = (blockRep hl μ x)ᴴ := by
  ext g f
  rw [blockRep_apply, rep_starAnti]
  rfl

/-- **A level modulo the radical is a product of matrix algebras**, compatibly with the star. -/
theorem exists_star_blocks {l k : ℕ} [NeZero l] (hl : 3 ≤ l) (hk : 2 ≤ k) (hkl : k < l) (n : ℕ) :
    ∃ (m : ℕ) (d : Fin m → ℕ)
      (π : HeckeAlgebraB ℂ (root l - 1) (root l) n →ₐ[ℂ]
        ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ),
      Function.Surjective π ∧ (∀ x, π x = 0 ↔ rep hl k n x = 0) ∧
        ∀ x, π (conjStar hl n x) = star (π x) := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, l = k + K := ⟨l - k, by omega⟩
  let e := Fintype.equivFin (Alc k (k + K) n)
  let c : ∀ i, Fiber (e.symm i) ≃ Fin (Fintype.card (Fiber (e.symm i))) :=
    fun i => Fintype.equivFin _
  refine ⟨_, fun i => Fintype.card (Fiber (e.symm i)),
    AlgHom.pi fun i => (Matrix.reindexAlgEquiv ℂ ℂ (c i)).toAlgHom.comp (blockRep hl (e.symm i)),
    fun M => ?_, fun x => ?_, fun x => funext fun i => ?_⟩
  · obtain ⟨x, hx⟩ := blocks_surjective hl hk (by omega)
      fun μ => ((Matrix.reindexAlgEquiv ℂ ℂ (c (e μ))).symm (M (e μ))).submatrix
        (Equiv.cast (congrArg Fiber (e.symm_apply_apply μ).symm))
        (Equiv.cast (congrArg Fiber (e.symm_apply_apply μ).symm))
    refine ⟨x, funext fun i => ?_⟩
    show Matrix.reindexAlgEquiv ℂ ℂ (c i) (blockRep hl (e.symm i) x) = M i
    rw [hx, ← AlgEquiv.eq_symm_apply]
    have key : ∀ j (h : j = i) (h' : Fiber (e.symm i) = Fiber (e.symm j)),
        ((Matrix.reindexAlgEquiv ℂ ℂ (c j)).symm (M j)).submatrix (Equiv.cast h') (Equiv.cast h') =
          (Matrix.reindexAlgEquiv ℂ ℂ (c i)).symm (M i) := by
      rintro j rfl h'
      simp
    exact key _ (e.apply_symm_apply i) _
  · rw [rep_eq_zero_iff hl hk, funext_iff]
    refine ⟨fun h μ => ?_, fun h i => ?_⟩
    · obtain ⟨i, rfl⟩ := e.symm.surjective μ
      exact (map_eq_zero_iff _ (Matrix.reindexAlgEquiv ℂ ℂ (c i)).injective).1 (h i)
    · exact (map_eq_zero_iff _ (Matrix.reindexAlgEquiv ℂ ℂ (c i)).injective).2 (h _)
  · show Matrix.reindexAlgEquiv ℂ ℂ (c i) (blockRep hl (e.symm i) (conjStar hl n x)) = _
    rw [blockRep_conjStar]
    rfl

end Bead

end HeckeAlgebraB
