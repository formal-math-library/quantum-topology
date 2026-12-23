/-
Continuous families of structures of the torus as families for compactness.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusTarget

/-!
# Families of structures of the torus

In a continuous family of almost complex paths over a sequentially compact space every sequence has
a subsequence whose coefficients converge uniformly near each point.  On the torus every curve is
totally real, so such a family over a compact space is a family for the compactness of strips.

## Main results

* `FurtherProofs.FloerNaturality.exists_subseq_tendsto_chartCoeff`: convergent subsequences.
* `FurtherProofs.FloerNaturality.isStructureFamily_torus`: the family on the torus.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Convergent subsequences of a continuous family of paths.** -/
theorem exists_subseq_tendsto_chartCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {κ : Type*} [TopologicalSpace κ] [SeqCompactSpace κ]
    {P : κ → EndomorphismPath 𝓘(ℝ, E) X} (hP : Continuous P)
    (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, E) (P i)) (r : ℕ → κ) :
    ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (pathFamily P (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (pathFamily P i) (z, y))) := by
  obtain ⟨i, χ, hχ, hi⟩ := SeqCompactSpace.tendsto_subseq r
  refine ⟨χ, i, hχ, fun x z hz y hy => ?_⟩
  refine (continuousOn_chartCoeff_pathFamily hP hac (IsManifold.chart_mem_maximalAtlas x) z.2
    (i, (z.1, y)) ⟨mem_univ _, hz.1, hy⟩).tendsto.comp
      (f := fun p : ℕ × E => (r (χ p.1), (z.1, p.2))) (tendsto_nhdsWithin_iff.2
        ⟨(hi.comp tendsto_fst).prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_snd), ?_⟩)
  filter_upwards [(tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 y)).eventually
    ((chartAt E x).open_target.mem_nhds hy)] with p hp
  exact ⟨mem_univ _, hz.1, hp⟩

/-- A subspace of the plane that is not the plane holds no nonzero vector with its image under a
structure. -/
theorem eq_zero_of_mem_of_sq {A : ℂ →L[ℝ] ℂ} (hA : ∀ v, A (A v) = -v) {L : Submodule ℝ ℂ}
    (hL : L ≠ ⊤) {v : ℂ} (hv : v ∈ L) (hAv : A v ∈ L) : v = 0 := by
  by_contra h0
  have hli : LinearIndependent ℝ ![v, A v] := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h1 : s • A v - t • v = 0 := by
      have := congrArg A h
      rwa [map_add, map_smul, map_smul, hA, map_zero, smul_neg, ← sub_eq_add_neg] at this
    have h2 : (s * s + t * t) • v = 0 := by
      have : (s * s + t * t) • v = s • (s • v + t • A v) - t • (s • A v - t • v) := by module
      rw [this, h, h1, smul_zero, smul_zero, sub_zero]
    have h3 := (smul_eq_zero.1 h2).resolve_right h0
    constructor <;> nlinarith [mul_self_nonneg s, mul_self_nonneg t]
  refine hL (eq_top_iff.2 ((hli.span_eq_top_of_card_eq_finrank' (by simp)).symm.le.trans
    (Submodule.span_le.2 ?_)))
  simp [hv, hAv, insert_subset_iff]

/-- A set without inner points is not straightened to the whole plane. -/
theorem ne_top_of_isStraightened {T : Set AngleTorus} (hT : Dense Tᶜ)
    {φ : OpenPartialHomeomorph AngleTorus ℂ} {L : Submodule ℝ ℂ} (hφ : IsStraightened φ L T)
    (hne : φ.target.Nonempty) : L ≠ ⊤ := by
  rintro rfl
  obtain ⟨y, hy⟩ := hne
  obtain ⟨q, hq, hqT⟩ := hT.inter_open_nonempty _ φ.open_source ⟨_, φ.map_target hy⟩
  exact hqT ((hφ.2 q hq).2 trivial)

/-- The coordinate circles of the torus have no inner points. -/
theorem dense_compl_torusUpper : Dense (range torusUpper)ᶜ ∧ Dense (range torusLower)ᶜ := by
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h => by
    have h1 := congrArg (fun u : Circle => (u : ℂ)) h
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I, Complex.ext_iff] at h1⟩⟩
  have h : Dense ({1}ᶜ : Set Circle) := dense_compl_singleton 1
  constructor
  · refine (h.preimage (isOpenMap_fst (X := Circle) (Y := Circle))).mono ?_
    rintro q hq ⟨t, rfl⟩
    exact hq rfl
  · refine (h.preimage (isOpenMap_snd (X := Circle) (Y := Circle))).mono ?_
    rintro q hq ⟨t, rfl⟩
    exact hq rfl

/-- **Structures of the torus as a family for compactness.** -/
theorem isStructureFamily_torus {κ : Type*} [TopologicalSpace κ] [CompactSpace κ]
    {P : κ → EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus} (hP : Continuous P)
    (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P i)) :
    IsStructureFamily (range torusUpper) (range torusLower) (pathFamily P) := by
  have key : ∀ {T : Set AngleTorus}, Dense Tᶜ → ∀ (φ : OpenPartialHomeomorph AngleTorus ℂ)
      (L : Submodule ℝ ℂ), IsStraightened φ L T → ∀ s ∈ Icc (0 : ℝ) 1, ∀ (i : κ), ∀ y ∈ φ.target,
        y ∈ L → ∀ v ∈ L, chartCoeff φ (pathFamily P i) ((s, 0), y) v ∈ L → v = 0 :=
    fun hT φ L hφ s hs i y hy _ v hv hJ => eq_zero_of_mem_of_sq
      (chartCoeff_sq hφ.1 hy ((hac i).1 s hs _)) (ne_top_of_isStraightened hT hφ ⟨y, hy⟩) hv hJ
  exact isStructureFamily_pathFamily hP hac
    (fun φ L hφ => key dense_compl_torusUpper.1 φ L hφ 0 (left_mem_Icc.2 zero_le_one))
    (fun φ L hφ => key dense_compl_torusUpper.2 φ L hφ 1 (right_mem_Icc.2 zero_le_one))

end FurtherProofs.FloerNaturality
