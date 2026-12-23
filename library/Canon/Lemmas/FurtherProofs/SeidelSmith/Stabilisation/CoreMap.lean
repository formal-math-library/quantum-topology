import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.RestrictedMap
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreChart

/-!
# The core as a submanifold

Where the two sphere bundles over three close points can meet, a fibre of the smaller slice is
embedded in the fibre of the larger one.

## Main results

* `SeidelSmith.exists_coreMap`: the embedding.
* `SeidelSmith.eq_of_clusterCore_eq`: the coordinates of its points are unique.
-/

open EmbeddedKahler Function HeegaardFloer Manifold Matrix Polynomial FurtherProofs.SeidelSmith
  Set SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {Q Q' : Slice n} {m : Matrix (Fin 2) (Fin 2) ℂ} {η : ℝ}
  {O : Set (Slice (n + 1))} {G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ}

/-- The core is smooth. -/
theorem contDiff_clusterCore (i : Fin n) (η : ℝ) : ContDiff ℂ ω (clusterCore i η) :=
  (contDiff_coreChart i).comp (contDiff_id.prodMk ((contDiff_coreProjection i).const_smul (-η ^ 2)))

/-- The core in coordinates, with a complex factor. -/
theorem clusterCore_eq (i : Fin n) (η : ℝ) (Q : Slice n) :
    clusterCore i η Q = coreChart i (Q, -(η : ℂ) ^ 2 • coreProjection i Q) := by
  rw [clusterCore, ← Complex.coe_smul]
  push_cast
  rfl

/-- The core lies in the fibre. -/
theorem clusterCore_mem_fibre (hi : Injective (withPoint i 0)) (η : ℝ)
    (hQ : Q ∈ fibre n (withPoint i 0)) :
    clusterCore i η Q ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) := by
  obtain ⟨h1, h2⟩ := coreProjection_spec hi hQ
  have h3 := mul_self_of_trace_eq_one h1 h2
  rw [clusterCore_eq, coreChart_mem_fibre_iff hi hQ]
  constructor
  · rw [Matrix.mul_smul, h3, Matrix.mul_smul, one_sub_mul_self h3, Matrix.trace_smul, h1]
    simp
  · rw [Matrix.det_smul, h2, mul_zero]

/-- **The core is a submanifold**: the fibre of the smaller slice is embedded in that of the larger
one, by a holomorphic map. -/
theorem exists_coreMap (hi : Injective (withPoint i 0)) (hη : η ≠ 0)
    (hη' : ∀ k, withPoint i 0 k ≠ η) {Z X : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin (2 * n) → ℂ) Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [TopologicalSpace X]
    [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X]
    {ι' : Z → Slice n} (hι' : IsKahlerEmbedding (d := 2 * n) ι')
    (hr' : range ι' = fibre n (withPoint i 0)) {ι : X → Slice (n + 1)}
    (hι : IsKahlerEmbedding (d := 2 * (n + 1)) ι)
    (hr : range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) :
    ∃ j : C(Z, X), (∀ ζ, ι (j ζ) = clusterCore i η (ι' ζ)) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ j ∧
      IntertwinesPaths j (complexStructurePath (d := 2 * n) Z)
        (complexStructurePath (d := 2 * (n + 1)) X) := by
  have hz : ∀ ζ, ι' ζ ∈ fibre n (withPoint i 0) := fun ζ => hr' ▸ mem_range_self ζ
  obtain ⟨O, g, hO, hg, h⟩ := exists_leftInverse_core (by have := i.2; omega) hi
    (withPoint_self i 0) (η := (η : ℂ)) (Complex.ofReal_ne_zero.2 hη) fun k _ => hη' k
  have hs := contDiff_clusterCore i η
  exact exists_isSmoothEmbedding_restriction hι' hι ((hs.restrict_scalars ℝ).of_le le_top)
    (hs.differentiable (by simp)) (fun ζ => hr ▸ clusterCore_mem_fibre hi η (hz ζ)) hO hg
    fun ζ => h _ (hz ζ) _ (clusterCore_eq i η _)

/-- **The core is a section**: its points have unique coordinates. -/
theorem eq_of_clusterCore_eq (hi : Injective (withPoint i 0)) (hη : η ≠ 0)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hQ : Q ∈ fibre n (withPoint i 0))
    (hQ' : Q' ∈ fibre n (withPoint i 0)) (h : clusterCore i η Q = coreChart i (Q', m)) :
    Q' = Q ∧ m = -η ^ 2 • coreProjection i Q := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h1 : ∀ {Q}, Q ∈ fibre n (withPoint i 0) → _ := fun {Q} hQ =>
    det_shifted_eq_mul hn hQ ⟨i.val, by omega⟩
  have h2 := rootWeight_mul_eval hi (k₀ := ⟨i.val, by omega⟩)
  have h3 : ∀ {Q}, Q ∈ fibre n (withPoint i 0) → ∀ m, _ := fun {Q} hQ m =>
    blockPolynomial_cubicChart hn hi hQ ⟨i.val, by omega⟩ m
  rw [withPoint_self, zero_add] at h2
  simp only [withPoint_self, zero_add] at h1 h3
  rw [clusterCore_eq] at h
  have h4 := congrArg blockPolynomial h
  have h5 : ∀ x : ℂ, (∀ k, withPoint i 0 k ≠ x) → (∏ k ∈ Finset.univ.erase
      (⟨i.val, by omega⟩ : Fin (2 * n)), (X - C (withPoint i 0 k + place (withPoint i 0)))).eval
        (place (withPoint i 0) + x) ≠ 0 :=
    fun x hx => by
      rw [eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
      rw [eval_sub, eval_X, eval_C, add_comm (place _), add_sub_add_right_eq_sub]
      exact sub_ne_zero.2 (hx k).symm
  obtain ⟨h6, h7⟩ := cubicModel_core_injective (h1 hQ) (h1 hQ') h2 (Complex.ofReal_ne_zero.2 hη)
    (h5 η fun k => (hη' k).1) (by
      rw [sub_eq_add_neg]
      exact h5 (-η) fun k => (hη' k).2) ((h3 hQ _).symm.trans (h4.trans (h3 hQ' _)))
  refine ⟨blockPolynomial_injective (Matrix.ext fun a b => taylor_injective _
    (congrFun (congrFun h6 a) b)), h7.trans ?_⟩
  rw [← Complex.coe_smul]
  push_cast
  rfl

/-- The coordinates of the core. -/
theorem IsClusterRegion.apply_clusterCore (h : IsClusterRegion i O G)
    (hi : Injective (withPoint i 0)) (hη : η ≠ 0)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hQ : Q ∈ fibre n (withPoint i 0))
    (hO : clusterCore i η Q ∈ O) :
    G (clusterCore i η Q) = (Q, -η ^ 2 • coreProjection i Q) := by
  obtain ⟨h1, h2⟩ := eq_of_clusterCore_eq hi hη hη' hQ
    (h.mem_fibre η _ ⟨hO, clusterCore_mem_fibre hi η hQ⟩) (h.coreChart_apply _ hO).symm
  exact Prod.ext h1 h2

end SeidelSmith
