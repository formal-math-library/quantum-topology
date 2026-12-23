/-
Nowhere zero sections of quaternionic line bundles over three-manifolds.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Baire.CompleteMetrizable
import Canon.Lemmas.Manifold.DenseComplImage

/-!
# Generic sections of quaternionic line bundles over three-manifolds

A cocycle of non-zero quaternions on a finite open cover of a compact three-manifold, with a
partition of unity, gives a bundle of real rank four.  The sections `s v i = ∑ k, ρ k • P i k * v k`
span it, and for generic constants `v` one of them vanishes nowhere: where `ρ j ≥ 1/N` a zero
determines `v j` by the point and the other constants, so these `v` form the image of a manifold
of dimension `4N - 1`.

## Main results

* `GaugeAnalysis.HomologySphereFrame.exists_nonvanishing_section`: such a section exists.
-/

open Set Module
open scoped Manifold ContDiff Topology Quaternion

namespace GaugeAnalysis.HomologySphereFrame

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {ι : Type}

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- A transition function cut off by a function supported in its second set is smooth on the
first. -/
theorem contMDiffOn_cutoff_transition {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) {r : M → ℝ}
    (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r) (hsub : tsupport r ⊆ V) {p : M → ℍ[ℝ]}
    (hp : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p (U ∩ V)) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => r x • p x) U := by
  intro x hx
  by_cases h : x ∈ tsupport r
  · have hUV := (hU.inter hV).mem_nhds ⟨hx, hsub h⟩
    exact ((hr x).smul (hp.contMDiffAt hUV)).contMDiffWithinAt
  · refine ((contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isClosed_tsupport r).isOpen_compl.mem_nhds h] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

variable [Fintype ι] {ρ : ι → M → ℝ} {O : ι → Set M} {P : ι → ι → M → ℍ[ℝ]}

/-- The constants for which the combination of the cut-off transition functions into the `j`-th
set vanishes somewhere that `ρ j` is at least `1/N` avoid an open dense set. -/
theorem dense_compl_zeroConstants (hρ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, tsupport (ρ i) ⊆ O i)
    (hP : ∀ i j, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P i j) (O i ∩ O j))
    {j : ι} (hPj : ∀ x ∈ O j, P j j x = 1) :
    ∃ G : Set (ι → ℍ[ℝ]), IsOpen G ∧ Dense G ∧ ∀ v ∈ G, ∀ x,
      1 ≤ (Fintype.card ι : ℝ) * ρ j x → (∑ k, (ρ k x • P j k x) * v k) ≠ 0 := by
  classical
  set T : ι → M → ℍ[ℝ] := fun k x => ρ k x • P j k x
  have hT : ∀ k, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (T k) (O j) := fun k =>
    contMDiffOn_cutoff_transition (hO j) (hO k) (hρ k) (hsub k) (hP j k)
  have hmem : ∀ x, ρ j x ≠ 0 → x ∈ O j := fun x hx => hsub j (subset_tsupport _ hx)
  set Z : Set (M × (ι → ℍ[ℝ])) :=
    {p | 1 ≤ (Fintype.card ι : ℝ) * ρ j p.1 ∧ ∑ k, T k p.1 * p.2 k = 0}
  have hZ : IsClosed Z := by
    have hK : IsClosed {p : M × (ι → ℍ[ℝ]) | 1 ≤ (Fintype.card ι : ℝ) * ρ j p.1} :=
      isClosed_le continuous_const (((hρ j).continuous.comp continuous_fst).const_mul _)
    have hc : ContinuousOn (fun p : M × (ι → ℍ[ℝ]) => ∑ k, T k p.1 * p.2 k)
        {p | 1 ≤ (Fintype.card ι : ℝ) * ρ j p.1} := by
      refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_ (by fun_prop)
      refine (hT k).continuousOn.comp continuousOn_fst fun p hp => hmem _ fun h => ?_
      simp only [mem_ofPred_eq, h, mul_zero] at hp
      linarith
    exact hc.preimage_isClosed_of_isClosed hK isClosed_singleton
  refine ⟨(Prod.snd '' Z)ᶜ, (isClosedMap_snd_of_compactSpace _ hZ).isOpen_compl, ?_,
    fun v hv x hx h0 => hv ⟨(x, v), ⟨hx, h0⟩, rfl⟩⟩
  -- a zero determines the `j`-th constant, so the others and the point parametrise it
  set g : M × ({k // k ≠ j} → ℍ[ℝ]) → ι → ℍ[ℝ] := fun p k =>
    if h : k = j then -((ρ j p.1)⁻¹ • ∑ l : {l // l ≠ j}, T l.1 p.1 * p.2 l) else p.2 ⟨k, h⟩
  set s : Set (M × ({k // k ≠ j} → ℍ[ℝ])) := {p | ρ j p.1 ≠ 0}
  have hs : IsOpen s := isOpen_ne_fun ((hρ j).continuous.comp continuous_fst) continuous_const
  have hfst : ContMDiff ((𝓡 3).prod 𝓘(ℝ, {k // k ≠ j} → ℍ[ℝ])) (𝓡 3) ∞
      (Prod.fst : M × ({k // k ≠ j} → ℍ[ℝ]) → M) := contMDiff_fst
  have hcoord : ∀ l : {k // k ≠ j}, ContMDiff ((𝓡 3).prod 𝓘(ℝ, {k // k ≠ j} → ℍ[ℝ]))
      𝓘(ℝ, ℍ[ℝ]) ∞ fun p : M × ({k // k ≠ j} → ℍ[ℝ]) => p.2 l :=
    fun l => contMDiff_pi_space.1 contMDiff_snd l
  have hg : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, {k // k ≠ j} → ℍ[ℝ])) 𝓘(ℝ, ι → ℍ[ℝ]) ∞ g s := by
    refine contMDiffOn_pi_space.2 fun k => ?_
    by_cases h : k = j
    · simp only [g, dif_pos h]
      have hinv : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, {k // k ≠ j} → ℍ[ℝ])) 𝓘(ℝ, ℝ) ∞
          (fun p : M × ({k // k ≠ j} → ℍ[ℝ]) => (ρ j p.1)⁻¹) s :=
        ContMDiffOn.inv₀ ((hρ j).comp hfst).contMDiffOn fun p hp => hp
      refine contDiff_neg.contMDiff.comp_contMDiffOn
        (hinv.smul (contMDiffOn_finsetSum fun l _ => ?_))
      exact contDiff_mul.contMDiff.comp_contMDiffOn
        (((hT l.1).comp hfst.contMDiffOn fun p hp => hmem _ hp).prodMk_space (hcoord l).contMDiffOn)
    · simp only [g, dif_neg h]
      exact (hcoord ⟨k, h⟩).contMDiffOn
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3) × ({k // k ≠ j} → ℍ[ℝ])) <
      finrank ℝ (ι → ℍ[ℝ]) := by
    have : Fintype.card {k // k ≠ j} < Fintype.card ι :=
      Fintype.card_subtype_lt (x := j) (by simp)
    rw [finrank_prod, finrank_pi_fintype, finrank_pi_fintype]
    simp [Quaternion.finrank_eq_four]
    omega
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  refine (Manifold.dense_compl_image_of_contMDiffOn hs (hg.of_le (by simp)) hdim).mono
    (compl_subset_compl.2 ?_)
  rintro v ⟨⟨x, v'⟩, ⟨hx, h0⟩, rfl⟩
  have hρx : ρ j x ≠ 0 := fun h => by simp [h] at hx; linarith
  refine ⟨(x, fun l => v' l.1), hρx, funext fun k => ?_⟩
  by_cases h : k = j
  · subst h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ k] at h0
    have hk : T k x = ρ k x • (1 : ℍ[ℝ]) := by simp only [T, hPj x (hmem x hρx)]
    rw [hk, smul_mul_assoc, one_mul] at h0
    simp only [g, dif_pos rfl, eq_neg_of_add_eq_zero_right h0, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ hρx, one_smul]
  · simp [g, h]

/-- **A nowhere zero section.**  A cocycle of non-zero quaternions on a finite open cover of a
compact three-manifold, with a partition of unity subordinate to it, has compatible continuous
functions on the sets of the cover, none of which vanishes. -/
theorem exists_nonvanishing_section (hρ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hsum : ∀ x, ∑ i, ρ i x = 1)
    (hO : ∀ i, IsOpen (O i)) (hsub : ∀ i, tsupport (ρ i) ⊆ O i)
    (hP : ∀ i j, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (P i j) (O i ∩ O j))
    (hne : ∀ i j, ∀ x ∈ O i ∩ O j, P i j x ≠ 0)
    (hcoc : ∀ i j k, ∀ x ∈ O i ∩ O j ∩ O k, P i j x * P j k x = P i k x) :
    ∃ s : ι → M → ℍ[ℝ], (∀ i, ContinuousOn (s i) (O i)) ∧ (∀ i, ∀ x ∈ O i, s i x ≠ 0) ∧
      ∀ i j, ∀ x ∈ O i ∩ O j, s i x = P i j x * s j x := by
  have hPjj : ∀ j, ∀ x ∈ O j, P j j x = 1 := fun j x hx =>
    mul_left_cancel₀ (hne j j x ⟨hx, hx⟩) (by simpa using hcoc j j j x ⟨⟨hx, hx⟩, hx⟩)
  choose G hGo hGd hG using fun j =>
    dense_compl_zeroConstants hρ hO hsub hP (j := j) (hPjj j)
  obtain ⟨v, hv⟩ := (dense_iInter_of_isOpen hGo hGd).nonempty
  rw [mem_iInter] at hv
  have htr : ∀ i j, ∀ x ∈ O i ∩ O j,
      ∑ k, (ρ k x • P i k x) * v k = P i j x * ∑ k, (ρ k x • P j k x) * v k := by
    intro i j x hx
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : x ∈ O k
    · rw [← hcoc i j k x ⟨hx, hk⟩, ← mul_assoc, mul_smul_comm]
    · simp [image_eq_zero_of_notMem_tsupport fun h => hk (hsub k h)]
  refine ⟨fun i x => ∑ k, (ρ k x • P i k x) * v k, fun i => ?_, fun i x hx h0 => ?_, htr⟩
  · exact continuousOn_finsetSum _ fun k _ => ((contMDiffOn_cutoff_transition (hO i) (hO k)
      (hρ k) (hsub k) (hP i k)).continuousOn.mul continuousOn_const)
  · obtain ⟨j, hj⟩ : ∃ j, 1 ≤ (Fintype.card ι : ℝ) * ρ j x := by
      by_contra h
      push Not at h
      have hne' : (Finset.univ : Finset ι).Nonempty :=
        Finset.nonempty_of_sum_ne_zero (f := fun i => ρ i x) (by rw [hsum]; exact one_ne_zero)
      have := Finset.sum_lt_sum_of_nonempty hne' fun k _ => h k
      simp [← Finset.mul_sum, hsum] at this
    refine hG j v (hv j) x hj ?_
    have hxj : x ∈ O j := hsub j (subset_tsupport _ fun h => by simp [h] at hj; linarith)
    exact (htr j i x ⟨hxj, hx⟩).trans (mul_eq_zero_of_right _ h0)

end GaugeAnalysis.HomologySphereFrame
