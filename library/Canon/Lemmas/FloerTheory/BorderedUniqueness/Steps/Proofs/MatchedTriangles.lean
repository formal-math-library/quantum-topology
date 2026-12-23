/-
Triangle matrices with one triangle at each matched pair are homotopy equivalences.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TriangleMatrix

/-!
# Triangle matrices of small moves

When a bijection of the generators of the two outer pairs has one rigid triangle at each pair and
the non-negative triangle domains between different pairs have no cycle, as for small translates
and thin slides, the triangle matrix through a cycle is a homotopy equivalence of the hat
complexes modulo two within any idempotents that it respects.

## Main results

* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_triangleMatrix`: the equivalence.
-/

open Set Finsupp HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.HS (IsTriangleDomain)
open scoped Manifold ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **The equivalence.**  One triangle at each matched pair and no cycle of non-negative domains
between different pairs make the triangle matrix a homotopy equivalence. -/
theorem isMatrixEquivalence_triangleMatrix {n : ℕ} {N : MultiDiagram n} {i j l : Fin n}
    (Δ : MultiAnalyticData N) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {J : Fin n → Fin n → N.PathOn}
    (hJij : Δ.IsGoodPath p i j hij (J i j)) (hJjl : Δ.IsGoodPath p j l hjl (J j l))
    (hJil : Δ.IsGoodPath p i l hil (J i l)) {K : N.FamilyOn}
    (hK : Δ.IsRegularFamily p J i j l K) (hadm : N.IsAdmissible)
    [Fintype (N.Generator i j)] [DecidableEq (N.Generator i j)]
    [Fintype (N.Generator i l)] [DecidableEq (N.Generator i l)] {θ : N.Generator j l}
    (hθ : (N.pair j l hjl).hatDifferential (J j l) (single θ 1) = 0)
    {s : N.Generator i j → ZMod 2} {t : N.Generator i l → ZMod 2}
    (hs : IsIdemCompatible s s (hatMatrix (N.pair i j hij) (J i j)))
    (ht : IsIdemCompatible t t (hatMatrix (N.pair i l hil) (J i l)))
    (hst : IsIdemCompatible s t (triangleMatrix K θ))
    (hd : hatMatrix (N.pair i j hij) (J i j) * hatMatrix (N.pair i j hij) (J i j) = 0)
    (hd' : hatMatrix (N.pair i l hil) (J i l) * hatMatrix (N.pair i l hil) (J i l) = 0)
    (σ : N.Generator i j ≃ N.Generator i l)
    (hone : ∀ x, (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
      x.1 θ.1 (σ x).1).ncard = 1)
    (acyclic : ∀ x, ¬ Relation.TransGen (fun x x' => x ≠ x' ∧ ∃ f,
      IsTriangleDomain (N.curve i) (N.curve j) (N.curve l) x.1 θ.1 (σ x').1 f ∧
      (∀ u ∈ range N.w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l),
        0 ≤ f u) x x) :
    IsMatrixEquivalence s (hatMatrix (N.pair i j hij) (J i j)) t
      (hatMatrix (N.pair i l hil) (J i l)) (triangleMatrix K θ) := by
  refine isMatrixEquivalence_of_bijection hs ht hst hd hd'
    (hatMatrix_mul_triangleMatrix Δ hij hjl hil hp hp' hJij hJjl hJil hK hadm hθ) σ
    (fun x => by simp [triangleMatrix, hone x]) fun x hx =>
      acyclic x (Relation.TransGen.mono (fun a b hab => ⟨hab.1, ?_⟩) _ _ hx)
  obtain ⟨u, ψ, hψ, -, hu⟩ := nonempty_rigidTriangles_of_triangleMatrix_ne_zero hab.2
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
  exact ⟨f, hf, hfw, hnn⟩

end FloerTheory.BorderedUniqueness

end
