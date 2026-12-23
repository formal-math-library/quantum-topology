import Canon.Lemmas.KhovanovRozansky.Rasmussen.Markov
import Canon.Lemmas.FurtherTheorems.TriplyGraded.DifferenceReduction
import Canon.Lemmas.FurtherTheorems.TriplyGraded.TripleIterated
import Canon.Lemmas.Soergel.Cartan.Words
import Canon.Lemmas.Soergel.Trace
import Canon.FurtherTheorems.TriplyGraded

/-!
# Conjugation invariance of the triply graded homology

The models of the Rouquier complexes over the differences of the variables are free as right
modules, so that the triply graded homology of a product of two braid words does not depend on their
order.

## Main results

* `FurtherTheorems.TriplyGraded.rightFree_diffModel`
* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_append_comm`
-/

open Soergel Soergel.BimoduleComplex
open KhovanovRozansky.Rasmussen (writhe)

namespace FurtherTheorems.TriplyGraded

variable {k : Type} [Field k] {n : ℕ}

/-- The model of the tensor product of `B_s` with a complex that is free on the right is free on the
right. -/
theorem rightFree_CBfun (C : QuantumGroup.CartanDatum (Fin n)) (i : Fin n)
    {X : BimoduleComplex k n} (h : X.RightFree) : (CBfun C i X).RightFree := by
  obtain ⟨W, _, _, e, he⟩ := h
  refine ⟨W × W, inferInstance, inferInstance,
    (e.prodCongr e).trans (finsuppPairEquiv k (Fin n →₀ ℕ) W W), fun q x => ?_⟩
  obtain ⟨x₁, x₂⟩ := x
  show finsuppPairEquiv k (Fin n →₀ ℕ) W W (e (X.xr q x₁), e (X.xr q x₂)) =
    Finsupp.mapDomain _ (finsuppPairEquiv k (Fin n →₀ ℕ) W W (e x₁, e x₂))
  rw [he, he]
  exact finsuppPairEquiv_mapDomain _ _ _

/-- The model of the Rouquier complex of a word over the differences is free on the right. -/
theorem rightFree_diffModel (w : List (Fin (n - 1) × Bool)) : (diffModel k n w).RightFree := by
  induction w with
  | nil => exact RightFree.regular
  | cons l w ih =>
    obtain ⟨i, e⟩ := l
    cases e
    · exact (ih.shift 1 (-1)).twist (rightFree_CBfun _ i ih) (cfmMap _ i _)
    · exact (rightFree_CBfun _ i ih).twist (ih.shift (-1) 1) (cfpMap _ i _)

/-- The triply graded homology of the Rouquier complex of a product of two words does not depend on
their order. -/
theorem nonempty_tripleHomology_append_comm {m : ℕ} (σ τ : List (Fin (m - 1) × Bool)) (i q b : ℤ) :
    Nonempty (tripleHomology (rouquierComplex m (σ ++ τ)) i q b ≃ₗ[ℚ]
      tripleHomology (rouquierComplex m (τ ++ σ)) i q b) := by
  let f (l : Fin (m - 1) × Bool) : Fin (m - 1) × Bool := (l.1, !l.2)
  have key (σ τ : List (Fin (m - 1) × Bool)) :
      Nonempty (tripleHomology (rouquierComplex m (σ ++ τ)) i q b ≃ₗ[ℚ]
        tripleHomology ((diffModel ℚ m (σ.map f)).tensor (diffModel ℚ m (τ.map f))) i
          (q - (writhe σ + writhe τ)) b) := by
    have h : HtpyEquiv (rouquierComplex m (σ ++ τ))
        (((diffModel ℚ m (σ.map f)).tensor (diffModel ℚ m (τ.map f))).shift
          (writhe σ + writhe τ) 0) := by
      rw [rouquierComplex, List.map_append, KhovanovRozansky.Rasmussen.writhe_append]
      exact ((htpyEquiv_rouquierCartan_append ℚ (QuantumGroup.CartanDatum.typeA (m - 1)) _ _).trans
        ((htpyEquiv_rouquierCartan_diffModel ℚ _).tensor
          (htpyEquiv_rouquierCartan_diffModel ℚ _))).shift _ _
    obtain ⟨e⟩ := tripleHomology_equiv_of_homotopyEquivalent h.homotopyEquivalent i q b
    obtain ⟨e'⟩ := nonempty_tripleHomology_shift
      ((diffModel ℚ m (σ.map f)).tensor (diffModel ℚ m (τ.map f))) (writhe σ + writhe τ) i q b
    exact ⟨e.trans e'⟩
  obtain ⟨e⟩ := key σ τ
  obtain ⟨e'⟩ := key τ σ
  rw [add_comm (writhe τ)] at e'
  obtain ⟨e''⟩ := tripleHomology_tensor_comm (diffModel ℚ m (σ.map f)) (diffModel ℚ m (τ.map f))
    (rightFree_diffModel _) (rightFree_diffModel _) i (q - (writhe σ + writhe τ)) b
  exact ⟨(e.trans e'').trans e'.symm⟩

end FurtherTheorems.TriplyGraded
