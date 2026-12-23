/-
Lemmas only: the mod-two triangle map through a cycle at the first vertex.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TriangleMap

/-!
# The triangle map through a cycle of the first pair

In a slide of lower circles the two families that are close to one another come first in each
triple, so the distinguished generator sits at the first vertex.  When it is a cycle, the counts of
the rigid triangles through it commute with the hat differentials of the two other pairs modulo
two.

## Main results

* `FloerTheory.BorderedUniqueness.hatMatrix_mul_firstVertexCount`: the chain map.
* `FloerTheory.BorderedUniqueness.exists_domain_of_firstVertexCount_ne_zero`: domains of entries.
-/

open Set Finsupp HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open scoped Manifold TensorProduct ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
  (Δ : FarFloer.Based.MultiAnalyticData N) {i j l : Fin n} {p : ℝ≥0∞}
  {J : Fin n → Fin n → N.PathOn} {K : N.FamilyOn}

/-- **The chain map through a cycle of the first pair.**  The counts of the rigid triangles
through a cycle `θ` of the first pair commute with the hat differentials of the second and of the
outer pair, as matrices modulo two. -/
theorem hatMatrix_mul_firstVertexCount (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJij : Δ.IsGoodPath p i j hij (J i j))
    (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
    (hK : Δ.IsRegularFamily p J i j l K) (hadm : N.IsAdmissible) [Fintype (N.Generator j l)]
    [Fintype (N.Generator i l)] {θ : N.Generator i j}
    (hθ : (N.pair i j hij).hatDifferential (J i j) (single θ 1) = 0) :
    hatMatrix (N.pair j l hjl) (J j l) *
      (Matrix.of fun (y : N.Generator j l) (v : N.Generator i l) =>
        ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
          θ.1 y.1 v.1).ncard : ZMod 2)) =
      (Matrix.of fun (y : N.Generator j l) (v : N.Generator i l) =>
        ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
          θ.1 y.1 v.1).ncard : ZMod 2)) * hatMatrix (N.pair i l hil) (J i l) := by
  obtain ⟨F, hF⟩ : ∃ F, F = (triangleMap (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) N.w K).comp
        (TensorProduct.mk (ZMod 2) _ _ (single θ (1 : ZMod 2))) := ⟨_, rfl⟩
  have hent : ∀ y v, F (single y 1) v = ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) N.w K θ.1 y.1 v.1).ncard : ZMod 2) := fun y v => by
    rw [hF]
    exact triangleMap_single_tmul_single_apply _ _ _ N.w K θ y v
  have hcomm : ∀ c, F ((N.pair j l hjl).hatDifferential (J j l) c) =
      (N.pair i l hil).hatDifferential (J i l) (F c) := fun c => by
    have h := LinearMap.congr_fun
      (hatDifferential_comp_triangleMap Δ hij hjl hil hp hp' hJij hJjl hJil hK hadm)
      (single θ 1 ⊗ₜ c)
    simpa [hF, tensorDifferential, hθ] using h.symm
  ext y v
  have hsum : ∀ {A B : Type} [Fintype A] (g : (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2))
      (c : A →₀ ZMod 2) (b : B), g c b = ∑ a, c a * g (single a 1) b := fun g c b => by
    conv_lhs => rw [← Finsupp.univ_sum_single c]
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_one (c a), ← smul_single', map_smul, Finsupp.smul_apply, smul_eq_mul, mul_one]
  simp only [Matrix.mul_apply, Matrix.of_apply, hatMatrix, ← hent]
  rw [← hsum F, hcomm, hsum]

/-- An entry that is not zero gives a domain of triangles from `θ` that is zero at the basepoints
and non-negative off the circles. -/
theorem exists_domain_of_firstVertexCount_ne_zero {T : ℝ}
    (hK : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l)
    (J i l) T K)
    {θ : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l}
    (h : ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
      θ.1 y.1 v.1).ncard : ZMod 2) ≠ 0) :
    ∃ f, HS.IsTriangleDomain (N.curve i) (N.curve j) (N.curve l) θ.1 y.1 v.1 f ∧
      (∀ u ∈ range N.w, f u = 0) ∧
      ∀ u ∈ (univ \ (circleSet (N.curve i) ∪ circleSet (N.curve j))) \ circleSet (N.curve l),
        0 ≤ f u := by
  obtain ⟨u, ψ, hψ, -, hu⟩ := nonempty_of_ncard_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])
  obtain ⟨f, hf, hfw, hnn, -⟩ :=
    FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ hK hψ hu
  exact ⟨f, hf, hfw, hnn⟩

end FloerTheory.BorderedUniqueness

end
