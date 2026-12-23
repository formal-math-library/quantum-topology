/-
From the ends of one-manifolds of discs to an identity of matrices.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Counts

/-!
# Matrices of signed numbers of discs

The ends of the one-manifolds of discs between two points that are cut out by conditions are pairs
of a rigid disc and a disc with the conditions, in either order.  If the signs of the pairs, with a
weight of the disc with the conditions, have a given sum over each class, then they give an identity
for the products of the two matrices of signed numbers.

## Main definitions

* `SeidelSmith.SignedOrbits`: the rigid discs up to translation.
* `SeidelSmith.SignedDiscs`, `SeidelSmith.weightedCount`: the isolated discs with the conditions and
  their signed number with weights.
* `SeidelSmith.EarlyPairs`, `SeidelSmith.LatePairs`: the pairs.

## Main results

* `SeidelSmith.sum_signedCount_mul_add_sum_mul_signedCount`: the identity.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The sum of the sums over the fibres of a map. -/
theorem finsum_finsum_fiber {α β M : Type*} [AddCommMonoid M] [Finite α] (c : α → β) (f : α → M) :
    ∑ᶠ b, ∑ᶠ a : {a // c a = b}, f a = ∑ᶠ a, f a := by
  classical
  have := Fintype.ofFinite α
  have h : ∀ b, ∑ᶠ a : {a // c a = b}, f a = ∑ a with c a = b, f a := fun b => by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype (Finset.univ.filter fun a => c a = b) (by simp) f).symm
  rw [finsum_congr h, finsum_eq_sum_of_support_subset (s := Finset.univ.image c) _ fun b hb => ?_,
    finsum_eq_sum_of_fintype]
  · exact Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem c ha) f
  · obtain ⟨a, ha, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact Finset.mem_coe.2 ((Finset.mem_filter.1 ha).2 ▸ Finset.mem_image_of_mem c
      (Finset.mem_univ a))

/-- A product of matrices of sums, sorted by the values of a map on the pairs of indices. -/
theorem sum_finsum_mul_finsum {ι β : Type*} [Fintype ι] {A B : ι → Type*} [∀ i, Finite (A i)]
    [∀ i, Finite (B i)] (f : ∀ i, A i → ℤ) (g : ∀ i, B i → ℤ) (c : (Σ i, A i × B i) → β) :
    (support fun b => ∑ᶠ t : {t // c t = b}, f t.1.1 t.1.2.1 * g t.1.1 t.1.2.2).Finite ∧
      ∑ i, (∑ᶠ a, f i a) * ∑ᶠ b, g i b =
        ∑ᶠ b, ∑ᶠ t : {t // c t = b}, f t.1.1 t.1.2.1 * g t.1.1 t.1.2.2 := by
  have := fun i => Fintype.ofFinite (A i)
  have := fun i => Fintype.ofFinite (B i)
  refine ⟨(finite_range c).subset fun b hb => by_contra fun h => hb ?_, ?_⟩
  · have : IsEmpty {t // c t = b} := ⟨fun t => h ⟨t.1, t.2⟩⟩
    exact finsum_of_isEmpty _
  · rw [finsum_finsum_fiber c fun t => f t.1 t.2.1 * g t.1 t.2.2]
    simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      Fintype.sum_sigma]

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The rigid discs from `x` to `y` up to translation, with their classes, which satisfy `P`. -/
abbrev SignedOrbits (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop) (x y : ↥(Tα ∩ Tβ)) : Type _ :=
  {t : WhitneyClass Tα Tβ (x : X) y × Set C(Metric.closedBall (0 : ℂ) 1, X) //
    P x y t.1 ∧ o.diskSign J t.1 t.2 ≠ 0}

/-- The discs of the set `S` from `x` to `y` that the conditions `G` isolate, with their classes. -/
abbrev SignedDiscs (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(Metric.closedBall (0 : ℂ) 1, X))
    (x y : ↥(Tα ∩ Tβ)) : Type _ :=
  {t : WhitneyClass Tα Tβ (x : X) y × C(Metric.closedBall (0 : ℂ) 1, X) //
    t.2 ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y t.1 ∧ cutSign o J t.1 G t.2 ≠ 0}

/-- The signed number of the discs from `x` to `y` in the set `S`, which the conditions `G` isolate,
each with the weight `n`. -/
def weightedCount (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(Metric.closedBall (0 : ℂ) 1, X))
    (n : C(Metric.closedBall (0 : ℂ) 1, X) → ℤ) (x y : ↥(Tα ∩ Tβ)) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y,
    ∑ᶠ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, cutSign o J φ G u * n u

variable {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(Metric.closedBall (0 : ℂ) 1, X)}
  {x y z : ↥(Tα ∩ Tβ)}

/-- The pairs of a rigid disc and an isolated disc with the conditions that follows it, over the
class `χ`. -/
abbrev EarlyPairs (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(Metric.closedBall (0 : ℂ) 1, X))
    (χ : WhitneyClass Tα Tβ (x : X) z) : Type _ :=
  {t : Σ y, SignedOrbits o J P x y × SignedDiscs o J G S y z // juxtapose t.2.1.1.1 t.2.2.1.1 = χ}

/-- The pairs of an isolated disc with the conditions and a rigid disc that follows it, over the
class `χ`. -/
abbrev LatePairs (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop)
    (G : C(Metric.closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (S : Set C(Metric.closedBall (0 : ℂ) 1, X))
    (χ : WhitneyClass Tα Tβ (x : X) z) : Type _ :=
  {t : Σ y, SignedDiscs o J G S x y × SignedOrbits o J P y z // juxtapose t.2.1.1.1 t.2.2.1.1 = χ}

/-- The signed number of the rigid discs as a sum over them. -/
theorem signedCount_eq_finsum_signedOrbits [h : Finite (SignedOrbits o J P x y)] :
    o.signedCount J x y (P x y) = ∑ᶠ t : SignedOrbits o J P x y, o.diskSign J t.1.1 t.1.2 := by
  classical
  let f : WhitneyClass Tα Tβ (x : X) y × Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ := fun t =>
    o.diskSign J t.1 t.2
  set A := {t : WhitneyClass Tα Tβ (x : X) y × Set C(Metric.closedBall (0 : ℂ) 1, X) |
    P x y t.1 ∧ f t ≠ 0}
  have h1 : ∑ᶠ t : SignedOrbits o J P x y, f t.1 = ∑ᶠ t, A.indicator f t :=
    (finsum_set_coe_eq_finsum_mem A).trans (finsum_mem_def _ _)
  refine Eq.trans ?_ h1.symm
  rw [finsum_curry _ (Finite.subset (s := A) h support_indicator_subset)]
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · rw [finsum_mem_def]
    refine finsum_congr fun O => ?_
    by_cases hO : f (φ, O) = 0
    · exact (indicator_apply_eq_zero (f := o.diskSign J φ).2 fun _ => hO).trans
        (indicator_apply_eq_zero (f := f).2 fun _ => hO).symm
    · exact (indicator_of_mem (mem_unparametrizedModuli_of_diskSign_ne_zero hO) _).trans
        (indicator_of_mem (show (φ, O) ∈ A from ⟨hφ, hO⟩) f).symm
  · exact (finsum_eq_zero_of_forall_eq_zero fun O => indicator_of_notMem
      (fun h : (φ, O) ∈ A => hφ h.1) _).symm

/-- The weighted number of the isolated discs as a sum over them. -/
theorem weightedCount_eq_finsum_signedDiscs [h : Finite (SignedDiscs o J G S x y)]
    (n : C(Metric.closedBall (0 : ℂ) 1, X) → ℤ) : weightedCount o J G S n x y =
      ∑ᶠ t : SignedDiscs o J G S x y, cutSign o J t.1.1 G t.1.2 * n t.1.2 := by
  set F : WhitneyClass Tα Tβ (x : X) y × C(Metric.closedBall (0 : ℂ) 1, X) → ℤ := fun t =>
    (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y t.1).indicator
      (fun u => cutSign o J t.1 G u * n u) t.2
  set A : Set (WhitneyClass Tα Tβ (x : X) y × C(Metric.closedBall (0 : ℂ) 1, X)) :=
    {t | t.2 ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y t.1 ∧ cutSign o J t.1 G t.2 ≠ 0}
  have hF : support F ⊆ A := fun t ht => by
    have h1 := mem_of_indicator_ne_zero ht
    refine ⟨h1, fun h0 => ht ?_⟩
    simp only [F, indicator_of_mem h1, h0, zero_mul]
  have h2 : ∑ᶠ t, F t = ∑ᶠ t ∈ A, F t := by
    rw [← finsum_mem_univ, ← finsum_mem_inter_support, univ_inter, ← finsum_mem_inter_support F A,
      inter_eq_right.2 hF]
  rw [weightedCount, finsum_congr fun φ => finsum_mem_def _ _]
  refine (finsum_curry F ((finite_coe_iff.1 h).subset hF)).symm.trans
    (h2.trans ((finsum_set_coe_eq_finsum_mem _).symm.trans (finsum_congr fun t => ?_)))
  exact indicator_of_mem t.2.1 _

/-- The signed number of isolated discs is the one with the weight one. -/
theorem cutCount_eq_weightedCount : cutCount o J G S x y = weightedCount o J G S 1 x y := by
  simp only [cutCount, weightedCount, Pi.one_apply, mul_one]

/-- **From the classes to the matrices.**  If the pairs of a rigid disc and a disc with the
conditions, with their signs and the weight `n`, have the sum `T χ` over each class `χ`, then so do
the products of the matrices. -/
theorem sum_signedCount_mul_add_sum_mul_signedCount [Fintype ↥(Tα ∩ Tβ)]
    (hO : ∀ x y, Finite (SignedOrbits o J P x y)) (hS : ∀ x y, Finite (SignedDiscs o J G S x y))
    (n : C(Metric.closedBall (0 : ℂ) 1, X) → ℤ) (s s' : ℤ) {T : WhitneyClass Tα Tβ (x : X) z → ℤ}
    (hT : ∀ χ : WhitneyClass Tα Tβ (x : X) z,
      s * ∑ᶠ t : EarlyPairs o J P G S χ, o.diskSign J t.1.2.1.1.1 t.1.2.1.1.2 *
          (cutSign o J t.1.2.2.1.1 G t.1.2.2.1.2 * n t.1.2.2.1.2) +
        s' * ∑ᶠ t : LatePairs o J P G S χ, cutSign o J t.1.2.1.1.1 G t.1.2.1.1.2 *
          n t.1.2.1.1.2 * o.diskSign J t.1.2.2.1.1 t.1.2.2.1.2 = T χ) :
    s * ∑ y, o.signedCount J x y (P x y) * weightedCount o J G S n y z +
      s' * ∑ y, weightedCount o J G S n x y * o.signedCount J y z (P y z) = ∑ᶠ χ, T χ := by
  obtain ⟨h1, h2⟩ := sum_finsum_mul_finsum (fun y (t : SignedOrbits o J P x y) =>
    o.diskSign J t.1.1 t.1.2) (fun y (t : SignedDiscs o J G S y z) =>
      cutSign o J t.1.1 G t.1.2 * n t.1.2) fun t => juxtapose t.2.1.1.1 t.2.2.1.1
  obtain ⟨h3, h4⟩ := sum_finsum_mul_finsum (fun y (t : SignedDiscs o J G S x y) =>
      cutSign o J t.1.1 G t.1.2 * n t.1.2) (fun y (t : SignedOrbits o J P y z) =>
    o.diskSign J t.1.1 t.1.2) fun t => juxtapose t.2.1.1.1 t.2.2.1.1
  simp only [signedCount_eq_finsum_signedOrbits, weightedCount_eq_finsum_signedDiscs]
  rw [h2, h4, ← smul_eq_mul s, ← smul_eq_mul s', smul_finsum, smul_finsum, ← finsum_add_distrib]
  · exact finsum_congr hT
  · exact h1.subset fun χ hχ h0 => hχ (smul_eq_zero_of_right s h0)
  · exact h3.subset fun χ hχ h0 => hχ (smul_eq_zero_of_right s' h0)

end SeidelSmith
