/-
The section of a neck: a sum of transports with given values on the sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckCoordinates
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PieceSection

/-!
# The section of a neck

A partition of unity for the translates of the pieces of the two sheets gives one sum of transports
whose values on the slice are those on the sheets, up to the curvature of the connection.

## Main definitions

* `FurtherProofs.PropertyP.neckValue`: the values on the sheets for a connection.
* `FurtherProofs.PropertyP.translateValue`: the values on the translates.

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_section`: the section.
-/

open scoped ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Translate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ : M}

/-- Translations by powers. -/
theorem IsTransportFunction.translate_pow (ht : IsTwist e q) {s : (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]}
    (hs : IsTransportFunction e q x₀ s) (g : G) (n : ℕ) :
    IsTransportFunction e q x₀ fun A x => q g ^ n * s A ((g ^ n)⁻¹ • x) := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    have h := ih.translate ht g
    simpa only [← mul_assoc, ← pow_succ', smul_smul, ← mul_inv_rev] using h

end Translate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x}

/-- The holonomies and the transports of a connection on the neck as values on the sheets. -/
def neckValue (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (up low : ℝ × ℂ → N) (p : ℍ[ℝ])
    (A : Fin 3 → N → ℍ[ℝ]) : Fin 2 → ℝ × ℂ → ℍ[ℝ] :=
  sheetValue σ (baseTransport (formPullback he up A)) (baseTransport (formPullback he low A))
    (baseTransport (formPullback he up A) ((0, ringPoint) - (0, 1)))
    (baseTransport (formPullback he up A) ((0, ringPoint) - (0, Complex.I)))
    (baseTransport (formPullback he low A) ((0, ringPoint) - (0, 1)))
    (p⁻¹ * baseTransport (formPullback he low A) ((0, ringPoint) + (0, Complex.I)))

/-- The element of the group which belongs to a pair of indices. -/
def neckElement (d d' : Fin 3 → Fin 2 → ℤˣ) (r : Fin 2 × Fin 2) : Fin 2 → ℤˣ :=
  d 0 ^ (r.1 : ℕ) * d' 2 ^ (r.2 : ℕ)

/-- The values on the translates of the pieces. -/
def translateValue (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (up low : ℝ × ℂ → N)
    (d d' : Fin 3 → Fin 2 → ℤˣ) (A : Fin 3 → N → ℍ[ℝ]) (r : Fin 2 × Fin 2) (i : Fin 2)
    (x : ℝ × ℂ) : ℍ[ℝ] :=
  turnValue (pairTwist (d 0)) (pairTwist (d' 2)) ((pairTwist (d' 2))⁻¹ *
    baseTransport (formPullback he low A) ((0, ringPoint) + (0, Complex.I))) r
      (neckValue he σ up low (pairTwist (d' 2)) A i x)

variable [BoundarylessManifold I N] {he : IsLocalFrameOn I E ∞ e univ}

/-- The loops of a sheet on which the group acts trivially. -/
theorem IsSheet.isLoopWord_sub {p : ℝ × ℂ → N} (hp : IsSheet I d p)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e pairTwist) {W : Set (ℝ × ℂ)}
    (hW : IsCoreStrip W) {τ : ℝ × ℂ} (hτW : (0, ringPoint) - τ ∈ W)
    (hτ : ∀ x ∈ sheet, p (x + τ) = p x) : IsLoopWord e pairTwist (p (0, ringPoint)) fun A =>
      baseTransport (formPullback he p A) ((0, ringPoint) - τ) := by
  have h1 : pairTwist 1 = 1 := by simp [pairTwist]
  have hs := hW.subset.trans coreSheet_subset
  have h := hp.isLoopWord he ht (g := 1) ((hW.convex.segment_subset (hW.mem 0) hτW).trans hs)
    (by rw [one_smul, ← hτ _ (hs hτW), sub_add_cancel])
  simpa only [h1, inv_one, one_mul] using h

namespace IsFramedNeck

variable (hN : IsFramedNeck I e pairTwist d d' up low)
include hN

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [BoundarylessManifold I N] in
theorem low_ringPoint : low (0, ringPoint) = up (0, ringPoint) := by
  rw [hN.up_eq 0 _ ringPoint_mem_gluingRing, ringInversion_ringPoint]

/-- The holonomy `J` as a word. -/
theorem isLoopWord_low (he : IsLocalFrameOn I E ∞ e univ) :
    IsLoopWord e pairTwist (up (0, ringPoint)) fun A => (pairTwist (d' 2))⁻¹ *
      baseTransport (formPullback he low A) ((0, ringPoint) + (0, Complex.I)) := by
  rw [← hN.low_ringPoint]
  refine hN.isSheet_low.isLoopWord he hN.isTwist ?_ (hN.isSheet_low.add_I _ ?_)
  · exact (convex_coreVertical.segment_subset (ringPoint_mem_coreVertical 0)
      (by simpa [coreVertical] using ringPoint_mem_coreVertical 0)).trans
        (coreVertical_subset.trans coreSheet_subset)
  · exact coreSheet_subset (coreVertical_subset (ringPoint_mem_coreVertical 0))

/-- **The values of one piece of a sheet as a sum of transports.** -/
theorem exists_pieceSection (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (i a b : Fin 2) {ρ : N → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hρK : tsupport ρ ⊆ ![up, low] i '' sheetPiece a b) :
    ∃ s, IsTransportFunction e pairTwist (up (0, ringPoint)) s ∧ ∀ A, IsConnection I pairTwist A →
      (∀ x ∈ sheetPiece a b, s A (![up, low] i x) =
        ρ (![up, low] i x) • neckValue he σ up low (pairTwist (d' 2)) A i x) ∧
          ∀ y ∉ ![up, low] i '' sheetPiece a b, s A y = 0 := by
  obtain ⟨h1, h2, h1'⟩ := hN.toIsNeckTwist.eq_one
  have hJ := hN.isLoopWord_low he
  have e1 : (0, ringPoint) - (0, 1) ∈ coreHorizontal := by
    simpa [coreHorizontal] using ringPoint_mem_coreHorizontal 0
  have e2 : (0, ringPoint) - (0, Complex.I) ∈ coreVertical := by
    simpa [coreVertical] using ringPoint_mem_coreVertical 0
  fin_cases i
  · exact hN.isSheet_up.exists_isTransportFunction he hN.isTwist (.signWord
      (hN.isSheet_up.isLoopWord_sub he hN.isTwist isCoreStrip_coreHorizontal e1
        fun x hx => by rw [hN.isSheet_up.add_one x hx, h1, one_smul])
      (hN.isSheet_up.isLoopWord_sub he hN.isTwist isCoreStrip_coreVertical e2
        fun x hx => by rw [hN.isSheet_up.add_I x hx, h2, one_smul]) hJ σ) a b hρ hρK
  · rw [← hN.low_ringPoint] at hJ ⊢
    have hX := IsWordSum.stepWord (hN.isSheet_low.isLoopWord_sub he hN.isTwist
      isCoreStrip_coreHorizontal e1 fun x hx => by rw [hN.isSheet_low.add_one x hx, h1', one_smul])
        .one hJ 1
    simp only [one_smul] at hX
    exact hN.isSheet_low.exists_isTransportFunction he hN.isTwist hX a b hρ hρK

/-- **The values on a translate of a piece as a sum of transports.** -/
theorem exists_translateSection (he : IsLocalFrameOn I E ∞ e univ) (σ : ℤˣ) (r : Fin 2 × Fin 2)
    (i a b : Fin 2) {ρ : N → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρK : tsupport ρ ⊆ (neckElement d d' r • ·) '' (![up, low] i '' sheetPiece a b)) :
    ∃ s, IsTransportFunction e pairTwist (up (0, ringPoint)) s ∧ ∀ A, IsConnection I pairTwist A →
      (∀ x ∈ sheetPiece a b, s A (neckElement d d' r • ![up, low] i x) =
        ρ (neckElement d d' r • ![up, low] i x) • translateValue he σ up low d d' A r i x) ∧
          ∀ y ∉ (neckElement d d' r • ·) '' (![up, low] i '' sheetPiece a b), s A y = 0 := by
  have hg := hN.isTwist.contMDiff_smul (neckElement d d' r)
  obtain ⟨s, hs, hs'⟩ := hN.exists_pieceSection he σ i a b
    (ρ := fun y => ρ (neckElement d d' r • y)) (hρ.comp hg)
    ((tsupport_comp_subset_preimage ρ hg.continuous).trans fun y hy => by
      obtain ⟨z, hz, h⟩ := hρK hy
      rwa [← smul_left_cancel _ h])
  refine ⟨_, ((hN.isLoopWord_low he).pow r.2 _
    (hs.translate_pow hN.isTwist (d' 2) r.2)).translate_pow hN.isTwist (d 0) r.1,
    fun A hA => ⟨fun x hx => ?_, fun y hy => ?_⟩⟩
  · have h1 : (d' 2 ^ (r.2 : ℕ))⁻¹ • (d 0 ^ (r.1 : ℕ))⁻¹ • neckElement d d' r • ![up, low] i x =
        ![up, low] i x := by
      rw [neckElement, mul_smul, inv_smul_smul, inv_smul_smul]
    dsimp only
    rw [h1, (hs' A hA).1 x hx, translateValue, turnValue, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm]
  · have h1 : (d' 2 ^ (r.2 : ℕ))⁻¹ • (d 0 ^ (r.1 : ℕ))⁻¹ • y ∉ ![up, low] i '' sheetPiece a b :=
      fun h => hy ⟨_, h, by
        show neckElement d d' r • _ = _
        rw [neckElement, mul_smul, smul_inv_smul, smul_inv_smul]⟩
    dsimp only
    rw [(hs' A hA).2 _ h1, mul_zero, zero_mul, mul_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [BoundarylessManifold I N] in
/-- The elements of the group in terms of the pairs of indices. -/
theorem exists_neckElement_eq (g : Fin 2 → ℤˣ) : ∃ r, neckElement d d' r = g := by
  have hd := hN.time_eq fun g x => hN.isTwist.eq_one_of_smul_eq g x
  have hq := hN.anticommute
  rw [← hd] at hq
  rcases eq_of_pairTwist_mul hq g with rfl | rfl | rfl | rfl
  exacts [⟨(0, 0), by simp [neckElement]⟩, ⟨(1, 0), by simp [neckElement]⟩,
    ⟨(0, 1), by simp [neckElement]⟩, ⟨(1, 1), by simp [neckElement]⟩]

/-- **The section.**  Up to the curvature, the values on the translates of the pieces are the values
of one sum of transports. -/
theorem exists_section [T2Space N] [SigmaCompactSpace N] (he : IsLocalFrameOn I E ∞ e univ)
    (σ : ℤˣ) :
    ∃ s, IsTransportFunction e pairTwist (up (0, ringPoint)) s ∧ ∃ C, 0 ≤ C ∧ ∀ A δ,
      IsConnection I pairTwist A → 0 ≤ δ → (∀ i j y, ‖curvature he A i j y‖ ≤ δ) →
        ∀ r i z, (0, z) ∈ sheetCell → ‖s A (neckElement d d' r • ![up, low] i (0, z)) -
          translateValue he σ up low d d' A r i (0, z)‖ ≤ C * δ := by
  obtain ⟨C, hC, hpair⟩ := hN.exists_isNeckPair he
  let K := (Fin 2 × Fin 2) × Fin 2 × Fin 2 × Fin 2
  let O : K → Set N := fun k =>
    (neckElement d d' k.1 • ·) '' (![up, low] k.2.1 '' sheetPiece k.2.2.1 k.2.2.2)
  have hO : ∀ k, IsOpen (O k) := fun k => by
    have h1 : IsOpen (![up, low] k.2.1 '' sheetPiece k.2.2.1 k.2.2.2) := by
      refine isOpen_image_of_isLocalDiffeomorphAt (I := I) (n := ∞) (isOpen_sheetPiece _ _)
        fun x hx => ?_
      have hx' := coreSheet_subset (sheetCell_subset_coreSheet ⟨_, _, hx⟩)
      generalize k.2.1 = i
      fin_cases i
      exacts [hN.isSheet_up.isLocalDiffeomorphAt x hx', hN.isSheet_low.isLocalDiffeomorphAt x hx']
    have h2 : O k = (fun y => (neckElement d d' k.1)⁻¹ • y) ⁻¹'
        (![up, low] k.2.1 '' sheetPiece k.2.2.1 k.2.2.2) := by
      ext y
      exact ⟨fun ⟨z, hz, h⟩ => by rw [mem_preimage, ← h]; simpa using hz, fun h => ⟨_, h, by simp⟩⟩
    rw [h2]
    exact h1.preimage (hN.isTwist.contMDiff_smul _).continuous
  have hcl : IsClosed (neckSlice (Fin 2 → ℤˣ) up low) :=
    (hN.isCompact_neckSlice fun g => (hN.isTwist.contMDiff_smul g).continuous).isClosed
  have hcov : neckSlice (Fin 2 → ℤˣ) up low ⊆ ⋃ k, O k := fun y hy => by
    obtain ⟨g, i, z, hz, rfl⟩ := hN.exists_mem_sliceCore hy
    obtain ⟨r, rfl⟩ := hN.exists_neckElement_eq g
    obtain ⟨a, b, hab⟩ := exists_mem_sheetPiece hz
    exact mem_iUnion.2 ⟨(r, i, a, b), _, ⟨_, hab, rfl⟩, rfl⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hcl O hO hcov
  choose s hs hs' using fun k : K => hN.exists_translateSection he σ k.1 k.2.1 k.2.2.1 k.2.2.2
    (ρ k).contMDiff (hρ k)
  refine ⟨fun A y => ∑ k, s k A y, .sum _ fun k _ => hs k, 18 * (856 * C), by positivity,
    fun A δ hA hδ0 hδ r i z hz => ?_⟩
  have h := (hpair A δ hA hδ0 hδ).isNeckTransport
  set y := neckElement d d' r • ![up, low] i (0, z) with hy
  set V := translateValue he σ up low d d' A r i (0, z)
  have hyS : y ∈ neckSlice (Fin 2 → ℤˣ) up low :=
    ⟨_, i, z, coreSheet_subset (sheetCell_subset_coreSheet hz), rfl⟩
  have h1 : ∑ k, ρ k y = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hyS
  have key : ∀ k, ‖s k A y - ρ k y • V‖ ≤ ρ k y * (18 * (856 * C) * δ) := fun k => by
    by_cases hk : y ∈ O k
    · obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hk
      dsimp only at hxy
      have h2 := (hs' k A hA).1 x hx
      rw [hxy] at h2
      rw [h2, ← smul_sub, norm_smul, Real.norm_of_nonneg (ρ.nonneg k y)]
      refine mul_le_mul_of_nonneg_left ?_ (ρ.nonneg k y)
      rw [← dist_eq_norm]
      exact (hN.dist_turnValue_le h ⟨_, _, hx⟩ hz hxy).trans_eq (by ring)
    · have h2 : ρ k y = 0 := image_eq_zero_of_notMem_tsupport fun h => hk (hρ k h)
      rw [(hs' k A hA).2 y hk, h2]
      simp
  calc ‖∑ k, s k A y - V‖ = ‖∑ k, (s k A y - ρ k y • V)‖ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h1, one_smul]
    _ ≤ ∑ k, ρ k y * (18 * (856 * C) * δ) := norm_sum_le_of_le _ fun k _ => key k
    _ = 18 * (856 * C) * δ := by rw [← Finset.sum_mul, h1, one_mul]

end IsFramedNeck

end FurtherProofs.PropertyP
