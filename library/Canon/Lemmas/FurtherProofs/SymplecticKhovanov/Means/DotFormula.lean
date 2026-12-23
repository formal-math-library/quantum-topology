/-
The sum formula for discs with a dot and further conditions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotPairs

/-!
# The sum formula with dots

The signs of the ends of the discs with a dot and further conditions over a class, with weights,
have a known sum.  Summed over the classes this is an identity for the commutator of the matrix of
the dotted discs with that of the discs with the further conditions and the time.

## Main results

* `SeidelSmith.finsum_dotPairSign_mul`: the sum over the ends at which the dot leaves.
* `SeidelSmith.sum_dotPairs`: from the sums over the classes to the matrices.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt IsEndSystem IsDirectedAt)

noncomputable section

namespace SeidelSmith

variable {d k l m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {D : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {G : C(closedBall (0 : ℂ) 1, X) → Fin l → ℝ}
  {G' : C(closedBall (0 : ℂ) 1, X) → Fin m → ℝ} {S S₀ S₁ : Set C(closedBall (0 : ℂ) 1, X)}
  {x z : ↥(Tα ∩ Tβ)}

/-- The sum over the ends at which the dot leaves, with weights of the other disc. -/
theorem finsum_dotPairSign_mul [Finite ↥(Tα ∩ Tβ)] (hS₀ : ∀ x y, Finite (SignedDiscs o J D S₀ x y))
    (hS₁ : ∀ x y, Finite (SignedDiscs o J G' S₁ x y)) {χ : WhitneyClass Tα Tβ (x : X) z}
    {ι : Type*} [Finite ι] (σ ν : ι → ℤ) (n₁ n₂ : C(closedBall (0 : ℂ) 1, X) → ℤ) :
    ∑ᶠ i, dotPairSign σ i * Sum.elim (fun t : CutPairs o J D S₀ G' S₁ χ => n₁ t.1.2.2.1.2)
      (Sum.elim (fun t : CutPairs o J G' S₁ D S₀ χ => n₂ t.1.2.1.1.2) ν) i =
    -∑ᶠ t : CutPairs o J D S₀ G' S₁ χ, cutSign o J t.1.2.1.1.1 D t.1.2.1.1.2 *
        (cutSign o J t.1.2.2.1.1 G' t.1.2.2.1.2 * n₁ t.1.2.2.1.2) +
      (-1) ^ (k * m) * ∑ᶠ t : CutPairs o J G' S₁ D S₀ χ, cutSign o J t.1.2.1.1.1 G' t.1.2.1.1.2 *
        n₂ t.1.2.1.1.2 * cutSign o J t.1.2.2.1.1 D t.1.2.2.1.2 + ∑ᶠ i, σ i * ν i := by
  have := Fintype.ofFinite (CutPairs o J D S₀ G' S₁ χ)
  have := Fintype.ofFinite (CutPairs o J G' S₁ D S₀ χ)
  have := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, dotPairSign, Sum.elim_inl,
    Sum.elim_inr, Finset.mul_sum, ← add_assoc, ← Finset.sum_neg_distrib]
  refine congrArg (· + _) (congrArg₂ _ ?_ ?_) <;> exact Finset.sum_congr rfl fun t _ => by ring

/-- **From the classes to the matrices.**  If the signs of the ends over each class `χ`, with
weights, have the sum `H χ`, then the matrices of the rigid discs, of the dotted discs and of the
discs with the other conditions satisfy an identity. -/
theorem sum_dotPairs [Fintype ↥(Tα ∩ Tβ)] (hO : ∀ x y, Finite (SignedOrbits o J P x y))
    (hS : ∀ x y, Finite (SignedDiscs o J G S x y)) (hS₀ : ∀ x y, Finite (SignedDiscs o J D S₀ x y))
    (hS₁ : ∀ x y, Finite (SignedDiscs o J G' S₁ x y)) (n n₁ n₂ : C(closedBall (0 : ℂ) 1, X) → ℤ)
    {ι : WhitneyClass Tα Tβ (x : X) z → Type*} [∀ χ, Finite (ι χ)] (σ ν : ∀ χ, ι χ → ℤ)
    {H : WhitneyClass Tα Tβ (x : X) z → ℤ} (hH : ∀ χ, ∑ᶠ i, pairSign (dotPairSign (σ χ)) i *
      Sum.elim (fun t : LatePairs o J P G S χ => n t.1.2.1.1.2)
        (Sum.elim (fun t : EarlyPairs o J P G S χ => n t.1.2.2.1.2)
          (Sum.elim (fun t : CutPairs o J D S₀ G' S₁ χ => n₁ t.1.2.2.1.2)
            (Sum.elim (fun t : CutPairs o J G' S₁ D S₀ χ => n₂ t.1.2.1.1.2) (ν χ)))) i = H χ) :
    (-1) ^ l * ∑ y, o.signedCount J x y (P x y) * weightedCount o J G S n y z -
        ∑ y, weightedCount o J G S n x y * o.signedCount J y z (P y z) -
        ∑ y, cutCount o J D S₀ x y * weightedCount o J G' S₁ n₁ y z +
      (-1) ^ (k * m) * ∑ y, weightedCount o J G' S₁ n₂ x y * cutCount o J D S₀ y z =
    ∑ᶠ χ, (H χ - ∑ᶠ i, σ χ i * ν χ i) := by
  obtain ⟨h1, h1'⟩ := sum_finsum_mul_finsum (fun y (t : SignedOrbits o J P x y) =>
    o.diskSign J t.1.1 t.1.2) (fun y (t : SignedDiscs o J G S y z) =>
      cutSign o J t.1.1 G t.1.2 * n t.1.2) fun t => juxtapose t.2.1.1.1 t.2.2.1.1
  obtain ⟨h2, h2'⟩ := sum_finsum_mul_finsum (fun y (t : SignedDiscs o J G S x y) =>
      cutSign o J t.1.1 G t.1.2 * n t.1.2) (fun y (t : SignedOrbits o J P y z) =>
    o.diskSign J t.1.1 t.1.2) fun t => juxtapose t.2.1.1.1 t.2.2.1.1
  obtain ⟨h3, h3'⟩ := sum_finsum_mul_finsum (fun y (t : SignedDiscs o J D S₀ x y) =>
      cutSign o J t.1.1 D t.1.2) (fun y (t : SignedDiscs o J G' S₁ y z) =>
    cutSign o J t.1.1 G' t.1.2 * n₁ t.1.2) fun t => juxtapose t.2.1.1.1 t.2.2.1.1
  obtain ⟨h4, h4'⟩ := sum_finsum_mul_finsum (fun y (t : SignedDiscs o J G' S₁ x y) =>
      cutSign o J t.1.1 G' t.1.2 * n₂ t.1.2) (fun y (t : SignedDiscs o J D S₀ y z) =>
    cutSign o J t.1.1 D t.1.2) fun t => juxtapose t.2.1.1.1 t.2.2.1.1
  simp only [cutCount_eq_weightedCount, signedCount_eq_finsum_signedOrbits,
    weightedCount_eq_finsum_signedDiscs, Pi.one_apply, mul_one]
  rw [h1', h2', h3', h4', mul_finsum, mul_finsum, ← finsum_sub_distrib (.fun_mul_right _ h1) h2,
    ← finsum_sub_distrib (.fun_sub (.fun_mul_right _ h1) h2) h3, ← finsum_add_distrib
      (.fun_sub (.fun_sub (.fun_mul_right _ h1) h2) h3) (.fun_mul_right _ h4)]
  refine finsum_congr fun χ => ?_
  rw [← hH χ, finsum_pairSign_mul hO hS, finsum_dotPairSign_mul hS₀ hS₁]
  ring

end SeidelSmith
