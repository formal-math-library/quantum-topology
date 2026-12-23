/-
Weighted rings round discs of a surface do not lie in the radical.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.PuncturedSurface
import Canon.Lemmas.FurtherNotions.MarkedPoints.Rings

/-!
# Weighted rings round discs

Let `S` be a connected closed surface with marked points.  Put rings round discs of `S` into the
thickened punctured surface and weight their numbers by a polynomial which does not vanish at
`-A² - A⁻²`.  In `ℝ³` the rings become trivial loops, so this skein is not in the radical.

## Main results

* `FurtherNotions.ColouredCylinder.sum_rings_notMem_radical`
-/

open scoped Manifold ContDiff
open BordismB Function Metric Set Skein WRT FurtherNotions.MarkedPoints

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {g : ℕ}
  (hS : Surface.IsOfType S.carrier g 0 0) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {M : Set S.carrier} {e : κ → ℂ → S.carrier} (hec : ∀ i, ContinuousOn (e i) (closedBall 0 1))
  (hei : ∀ i, InjOn (e i) (closedBall 0 1))
  (hd : Pairwise fun i j => Disjoint (e i '' sphere 0 1) (e j '' sphere 0 1)) {r : ℝ} (hr : 0 < r)
  {A : ℂˣ} {q : Polynomial ℂ} (hq : q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠ 0)
  {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
  (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
  {L : (κ → ℕ) → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured M × ℝ)}
  (hL : ∀ k ∈ Fintype.piFinset fun _ : κ => Finset.range (q.natDegree + 1),
    QuantumRep.shadow (L k) = ⋃ i, (e i '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r))
include hS hec hei hd hr hq hTc hT hL

/-- **Rings round discs** of the surface do not lie in the radical, when their numbers are weighted
by a polynomial which does not vanish at the value of a trivial loop. -/
theorem sum_rings_notMem_radical :
    ∑ k ∈ Fintype.piFinset fun _ : κ => Finset.range (q.natDegree + 1),
      (∏ i, q.coeff (k i)) • SkeinModule.mk (puncturedOrientation S M) ℂ A (L k) ∉
        QuantumRep.radical (puncturedOrientation S M) A := fun h => by
  obtain ⟨f, hf, hfi, hfo⟩ := exists_thickened_embedding S.orientation
  have hv : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : QuantumRep.punctured M → S.carrier) :=
    contMDiff_subtype_val
  have hv' := contMDiff_prodMap_id hv
  have hvi : Injective (Prod.map (Subtype.val : QuantumRep.punctured M → S.carrier) (id : ℝ → ℝ)) :=
    Subtype.val_injective.prodMap injective_id
  have hvo := preserves_prodMap_id_of_contMDiff hv
    (S.orientation.restrictOpens_preserves (QuantumRep.punctured M))
  have hfv : (puncturedOrientation S M).Preserves (Manifold.Orientation.euclidean 3)
      (f ∘ Prod.map Subtype.val id) := fun x => (hfo _).comp (hvo x)
    (hf.mdifferentiable (by simp) _) (hv'.mdifferentiable (by simp) x)
  have hdisj : Disjoint (range (f ∘ Prod.map (Subtype.val : QuantumRep.punctured M → _) id))
      ((∅ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp
  have h0 := QuantumRep.mem_radical_iff.1 h _ ∅ (hf.comp hv') (hfi.comp hvi) hfv hdisj
  have hk : ∀ k ∈ Fintype.piFinset fun _ : κ => Finset.range (q.natDegree + 1),
      SkeinModule.unionRight (puncturedOrientation S M) (Manifold.Orientation.euclidean 3) ℂ A
        (f ∘ Prod.map Subtype.val id) ∅ (SkeinModule.mk _ ℂ A (L k)) =
      (∏ i, (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ k i) • SkeinModule.mk _ ℂ A ∅ := by
    intro k hk
    have hle : ∀ i, k i ≤ q.natDegree := fun i =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i))
    have hK := FramedLink.coe_map hv' hvi hvo (L k)
    rw [SkeinModule.unionRight_mk_of_coe_eq (hf.comp hv') (hfi.comp hvi) hfv hdisj
      (K := ((L k).map (Prod.map Subtype.val id) : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (S.carrier × ℝ)).map f) (by rw [FramedLink.coe_map hf hfi hfo, hK, image_comp]; simp),
      ← SkeinModule.map_mk hf hfi hfo, mk_rings_eq S.orientation A hS
        hec hei hd hr (T := fun i => T (k i))
        (fun i => hT _ (hle i)) (hK.trans (hL k hk)), map_smul, SkeinModule.map_mk hf hfi hfo,
      FramedLink.map_empty]
    exact congrArg (· • _) (Finset.prod_congr rfl fun i _ => by rw [hTc _ (hle i)])
  rw [map_sum, Finset.sum_congr rfl fun k h => by rw [map_smul, hk k h, smul_smul,
    ← Finset.prod_mul_distrib], ← Finset.sum_smul, ← Finset.prod_univ_sum
      (t := fun _ : κ => Finset.range (q.natDegree + 1)) (f := fun _ j => q.coeff j *
        (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ j), ← Polynomial.eval_eq_sum_range] at h0
  refine (smul_eq_zero.1 h0).elim (Finset.prod_ne_zero_iff.2 fun _ _ => hq) fun h1 => ?_
  simpa using congrArg (SkeinModule.bracketEquiv A) h1

end FurtherNotions.ColouredCylinder
