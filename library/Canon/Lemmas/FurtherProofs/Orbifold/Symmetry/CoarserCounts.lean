/-
Numbers of solutions over orbifolds with more fields taken as equivalent.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# Numbers of solutions with more equivalent fields

The solutions of a problem may be counted modulo a coarser equivalence of the fields.  They may also
consist of several parts, and equivalent solutions in one part may be equivalent already in a finer
sense.  Then the number of solutions is a sum.

## Main results

* `FurtherProofs.Orbifold.Problem.IsCounted.coarsen`: coarser equivalences.
* `FurtherProofs.Orbifold.Problem.isCounted_and_count_eq_sum`: **the number of solutions in
  parts**.
-/

open Set MeasureTheory

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  {r r' : (M → V) → (M → V) → Prop} {P : Problem 𝒯 Λ Φ}

theorem solutions_coarsen [Zero Φ] (K : Set (Λ × (M → V))) :
    (P.coarsen r).solutions K = P.solutions K :=
  ext fun _ => and_congr_left' ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

variable [FiniteDimensional ℝ D] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {σ : Λ × (M → V) → ℤ}

/-- **More fields may be taken as equivalent** if this keeps regular solutions and their signs. -/
theorem IsCounted.coarsen {K : Set (Λ × (M → V))} (hf : P.IsCounted K σ)
    (hσ : ∀ z ∈ P.solutions K, ∀ w ∈ P.solutions K, z.1 = w.1 →
      (𝒯.coarsen r).IsGaugeEquivalent z.2 w.2 → P.IsRegular z → P.IsRegular w ∧ σ z = σ w) :
    (P.coarsen r).IsCounted K σ := by
  obtain ⟨R, hR, hR'⟩ := hf.exists_finset
  rw [← P.solutions_coarsen (r := r)] at hσ hR hR'
  refine isCounted_of_finite hσ ?_
  let q (z : R) : Quotient ((P.coarsen r).setoid K) := ⟦⟨z, (hR z z.2).1⟩⟧
  have h1 (z : R) : (q z).out.1.1 = z.1.1 ∧
      (𝒯.coarsen r).IsGaugeEquivalent (q z).out.1.2 z.1.2 :=
    Quotient.mk_out (s := (P.coarsen r).setoid K) _
  refine Finite.of_surjective (fun z : R => ⟨q z, (hσ _ (hR z z.2).1 _ (q z).out.2 (h1 z).1.symm
    (.symm _ _ (h1 z).2) (hR z z.2).2).1⟩) fun c => ?_
  obtain ⟨z, ⟨hz, h2, h3⟩, -⟩ := hR' _ c.1.out.2 c.2
  exact ⟨⟨z, hz⟩, Subtype.ext ((Quotient.sound (s := (P.coarsen r).setoid K)
    ⟨h2, .rel _ _ (.inl h3)⟩).trans c.1.out_eq)⟩

/-- **The number of solutions in parts** is a sum.  Solutions in one part which are equivalent in
the coarser sense have to be equivalent in the finer sense. -/
theorem isCounted_and_count_eq_sum {ι : Type*} [Fintype ι] {K : ι → Set (Λ × (M → V))}
    {K' : Set (Λ × (M → V))} (hσ : ∀ i, (P.coarsen r).IsCounted (K i) σ)
    (hσ' : ∀ z ∈ P.solutions K', ∀ w ∈ P.solutions K', z.1 = w.1 →
      (𝒯.coarsen r').IsGaugeEquivalent z.2 w.2 → P.IsRegular z → P.IsRegular w ∧ σ z = σ w)
    (hK : ∀ i, K i ⊆ K') (h : ∀ z ∈ P.solutions K', P.IsRegular z → ∃ i, ∃ w ∈ P.solutions (K i),
      z.1 = w.1 ∧ (𝒯.coarsen r').IsGaugeEquivalent z.2 w.2)
    (he : ∀ i, ∀ z ∈ P.solutions (K i), ∀ j, ∀ w ∈ P.solutions (K j), z.1 = w.1 →
      ((𝒯.coarsen r').IsGaugeEquivalent z.2 w.2 ↔
        i = j ∧ (𝒯.coarsen r).IsGaugeEquivalent z.2 w.2)) :
    (P.coarsen r').IsCounted K' σ ∧
      (P.coarsen r').count K' σ = ∑ i, (P.coarsen r).count (K i) σ := by
  classical
  choose R hR hR' using fun i => (hσ i).exists_finset
  have h1 (i : ι) := (P.coarsen r).count_eq_sum (hσ i).1 (hR i) (hR' i)
  simp only [P.solutions_coarsen] at hR hR'
  have h2 (i : ι) {z : Λ × (M → V)} (hz : z ∈ R i) (j : ι) (hz' : z ∈ R j) : i = j :=
    ((he i z (hR i z hz).1 j z (hR j z hz').1 rfl).1 (.refl _)).1
  -- the representatives
  have hS : ∀ z ∈ Finset.univ.biUnion R, z ∈ P.solutions K' ∧ P.IsRegular z := fun z hz => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hz
    exact ⟨⟨(hR i z hi).1.1, hK i (hR i z hi).1.2⟩, (hR i z hi).2⟩
  have hS' : ∀ z ∈ P.solutions K', P.IsRegular z → ∃! u, u ∈ Finset.univ.biUnion R ∧ u.1 = z.1 ∧
      (𝒯.coarsen r').IsGaugeEquivalent u.2 z.2 := fun z hz hr => by
    obtain ⟨i, w, hw, h3, h4⟩ := h z hz hr
    obtain ⟨v, ⟨hv, h5, h6⟩, h7⟩ := hR' i w hw (hσ' z hz w ⟨hw.1, hK i hw.2⟩ h3 h4 hr).1
    refine ⟨v, ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hv⟩, h5.trans h3.symm,
      .trans _ _ _ ((he i v (hR i v hv).1 i w hw h5).2 ⟨rfl, h6⟩) (.symm _ _ h4)⟩, ?_⟩
    rintro u ⟨hu, h8, h9⟩
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨rfl, h10⟩ := (he j u (hR j u hj).1 i w hw (h8.trans h3)).1 (.trans _ _ _ h9 h4)
    exact h7 u ⟨hj, h8.trans h3, h10⟩
  rw [← P.solutions_coarsen (r := r')] at hσ' hS hS'
  refine ⟨⟨hσ', _, hS, hS'⟩, ?_⟩
  rw [(P.coarsen r').count_eq_sum hσ' hS hS', Finset.sum_biUnion fun i _ j _ hij =>
    Finset.disjoint_left.2 fun z hz hz' => hij (h2 i hz j hz')]
  exact Finset.sum_congr rfl fun i _ => (h1 i).symm

end FurtherProofs.Orbifold.Problem
