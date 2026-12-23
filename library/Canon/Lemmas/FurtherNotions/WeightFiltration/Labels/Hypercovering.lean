/-
Classes of weight at most `k` on hypercoverings of compact varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Augmentation
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Truncated
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Vanishing
import Canon.Lemmas.FurtherNotions.WeightFiltration.Neighbourhoods.Levels

/-!
# Weights on hypercoverings of compact varieties

A compactified hypercovering of a compact variety has no boundary.  A class has weight at most `k`
on it exactly when it vanishes on the realisation of the levels `p < i - k`.

## Main results

* `FurtherNotions.CompactifiedHypercovering.isWeightLE_iff_map_realisationMap_eq_zero`.
-/

open AlgebraicTopology CategoryTheory Finsupp Module Module.Grassmannian Set Simplicial Topology

noncomputable section

namespace FurtherNotions.CompactifiedHypercovering

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {X : ComplexVariety M} {i : ℕ}
  (H : CompactifiedHypercovering X (i + 1))

/-- The cycles above the weight `k` are labelled cycles of the levels. -/
theorem isCycleAbove_iff {k : ℕ} {N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points}
    {z : ∀ (p : Fin (i + 2)) (b q : ℕ), LabelledSimplex (H.levels.obj p).points b q →₀ ℤ} :
    H.IsCycleAbove k N z ↔ (∀ p b q, z p b q ≠ 0 → p + b + q = i ∧ k + p < i + q) ∧
      (∀ p b q, z p b q ∈ supported ℤ ℤ (near (N p) b q)) ∧
        IsTruncatedCycle (levelSpace H.levels) z := by
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  exact forall₃_congr fun p b q => forall₂_congr fun u _ =>
    ⟨fun h t j => (h t).2 j, fun h t => ⟨H.toBase_ne_infty _ _, h t⟩⟩

/-- **Weights on hypercoverings of compact varieties.**  A class has weight at most `k` if and only
if it vanishes on the realisation of the levels `p < i - k`. -/
theorem isWeightLE_iff_map_realisationMap_eq_zero {k : ℕ} (h : i - k ≤ i + 2)
    (c : singularCohomologyB ℚ M ℚ i) :
    H.IsWeightLE k c ↔ singularCohomologyB.map ℚ ℚ i (H.realisationMap h) c = 0 := by
  let ε := H.augmentation
  have hi : 0 < i + 2 := Nat.succ_pos _
  constructor
  · rintro ⟨a, N, rfl, hN, ha⟩
    rw [map_realisationMap_mk_eq_zero_iff]
    refine vanishesBelow_of_forall_isLabelledCycle ε.face_face (mem_singularCocycles_iff.1 a.2)
      (N := fun p x => ε.proj p x.1.down ⁻¹' N ⟨p, x.1.down⟩ x.2)
      (fun p x => (ε.proj p x.1.down).continuous.continuousAt (hN _ _)) fun z hz hzN hr => ?_
    refine (linearCombination_faceSum_snd ε hi a.1 (z 0 0 i)).trans (ha _ (H.isCycleAbove_iff.2
      ⟨fun p b q h => ?_, fun p b q => ?_, hz.restrict ε⟩)
        (fun u => singularSimplexMap i (H.baseMap 0) u.2) fun u _ t => H.coe_baseMap 0 _)
    · have := hr p b q fun h' => h ((congrArg _ h').trans (map_zero _))
      omega
    · exact labelledMap_mem_near (fun x y hy => hy) (hzN p b q)
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    intro ha
    rw [map_realisationMap_mk_eq_zero_iff] at ha
    obtain ⟨N, hN, hNa⟩ := exists_forall_isLabelledCycle ε.face_face
      (mem_singularCocycles_iff.1 a.2) (exists_contractibleNeighbourhoods_level _ ε) ha
    refine ⟨a, fun p x => ε.incl p p.2 ⁻¹' N p (ε.incl p p.2 x), rfl,
      fun p x => (ε.incl p p.2).continuous.continuousAt (hN _ _), fun z hz g hg => ?_⟩
    obtain ⟨hz₀, hzN, hz⟩ := H.isCycleAbove_iff.1 hz
    have h := (linearCombination_faceSum_snd ε hi a.1 _).symm.trans (hNa _ (hz.extend ε
      fun p b q hp => by_contra fun h => ?_) (extend_mem_near ε hzN) fun p b hp => ?_)
    · refine Eq.trans (Finset.sum_congr rfl fun u hu => ?_)
        ((congrArg _ (labelledMap_proj_extend ε z 0 0 i)).symm.trans h)
      refine congrArg (fun σ => (z 0 0 i) u • a.1 σ) (SingularSimplex.ext_toMap fun t => ?_)
      exact OnePoint.coe_injective ((hg u hu t).trans (H.coe_baseMap 0 _).symm)
    · have := hz₀ p b q h
      omega
    · by_cases h : p < i + 2
      · refine (dif_pos h).trans ((congrArg _ (by_contra fun h' => ?_)).trans (map_zero _))
        have := hz₀ ⟨p, h⟩ b 0 h'
        dsimp only at this
        omega
      · exact dif_neg h

end FurtherNotions.CompactifiedHypercovering
