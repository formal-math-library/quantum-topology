/-
Adjustments of insertions by loops with independent transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InvariantPartition
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Adjustment
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ThinRegions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights

/-!
# Adjustments by loops

If the regions of insertions contain enough loops, then there are further paths whose transports
take all values near the zeros of the places.

## Main results

* `FurtherProofs.PropertyP.exists_invariant_bump`: invariant cutoffs.
* `FurtherProofs.PropertyP.Insertions.exists_adjustment`: the further paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {G : Type*} [Group G] [Finite G] [MulAction G M]

/-- **Invariant cutoffs** which are equal to one near a compact set. -/
theorem exists_invariant_bump
    (hG : ∀ g : G, ContMDiff I I ∞ (g • · : M → M)) {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUG : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ (g : G) x, χ (g • x) = χ x) ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨D, hD, hKD, hDG, hDc, hDU⟩ := exists_invariant_nhds (I := I) hG hK hU hKU hUG
  obtain ⟨D', hD', hKD', hDG', hDc', hDD⟩ := exists_invariant_nhds (I := I) hG hK hD hKD hDG
  have hcl : ∀ (g : G), ∀ x ∈ closure D', g • x ∈ closure D' := fun g x hx =>
    map_mem_closure (hG g).continuous hx (hDG' g)
  obtain ⟨w, hw, hw1⟩ := exists_invariant_partition (I := I) hG isClosed_closure hcl
    (fun _ : Unit => hD) (fun _ => hDG) (hDD.trans (subset_iUnion (fun _ : Unit => D) ()))
  obtain ⟨h1, -, h2, h3⟩ := hw ()
  refine ⟨w (), h1, hDc.of_isClosed_subset (isClosed_tsupport _) (h3.trans subset_closure),
    h3.trans (subset_closure.trans hDU), h2, ?_⟩
  filter_upwards [hD'.mem_nhdsSet.2 hKD'] with x hx
  simpa using hw1 x (subset_closure hx)

variable [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {ι κ Φ : Type*} [Finite ι] {C : Insertions e G ι κ Φ}

/-- **Adjustments by loops.**  If the regions contain enough loops for the connections in the set
`𝒞`, then there are further paths whose transports take all values near the compact sets `L i`. -/
theorem Insertions.exists_adjustment (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {O L : ι → Set M} (hO : ∀ i, IsOpen (O i)) (hOc : ∀ i, IsPreconnected (O i))
    (hGO : ∀ i (g : G), ∀ x ∈ O i, g • x ∈ O i) (hOC : ∀ i, O i ⊆ C.region i)
    (hb : ∀ i, C.base i ∈ O i) (hD : ∀ i, IsOpen (C.domain i))
    (hGD : ∀ i (g : G), ∀ x ∈ C.domain i, g • x ∈ C.domain i) (hL : ∀ i, IsCompact (L i))
    (hLD : ∀ i, L i ⊆ C.domain i) (hLO : ∀ i, L i ⊆ O i) {𝒞 : Set (Fin 4 → M → ℍ[ℝ])}
    (h𝒞 : ∀ A ∈ 𝒞, IsConnection I q A) (h : ∀ i, HasLoops e q 𝒞 (O i)) :
    ∃ (n : ℕ) (A : Adjustment C (Fin n)), (∀ i k, HasCompactSupport (A.weight i k)) ∧
      (∀ i (g : G) x, A.cutoff i (g • x) = A.cutoff i x) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (L i), A.cutoff i x = 1) ∧ ∀ B ∈ 𝒞, ∀ i, ∀ x ∈ tsupport (A.cutoff i),
        Surjective fun v : Fin n → ℝ =>
          transportSum q (A.path i) (fun k => v k • A.weight i k) B x := by
  cases nonempty_fintype ι
  choose χ hχ hχc hχU hχG hχ1 using fun i => exists_invariant_bump (I := I) ht.contMDiff_smul
    (hL i) ((hD i).inter (hO i)) (subset_inter (hLD i) (hLO i))
    fun g x hx => ⟨hGD i g x hx.1, hGO i g x hx.2⟩
  choose m γ w hw hγ hs using fun i => (h i).exists_surjective_transportSum he ht (hO i) (hGO i)
    (hOc i) subset_rfl (fun x hx => ⟨1, by rwa [one_smul]⟩) (hb i) h𝒞 (hχc i)
    ((hχU i).trans inter_subset_right)
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := fun _ =>
    ⟨contMDiff_const, fun _ => rfl, fun _ _ => by simp⟩
  choose _ δ _ hδ _ using fun i => transportsIn_nonempty he ht (hO i) (hGO i) (hOc i) subset_rfl
    (fun x hx => ⟨1, by rwa [one_smul]⟩) h0 (hb i) (hb i)
  set σ : ∀ i, Fin (m i) ↪ Fin (∑ i, m i) := fun i =>
    Fin.castLEEmb (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hp : ∀ i {p : (k : Fin (∑ i, m i)) → PathSystem e G (C.base i) → (M → ℝ) → Prop},
      (∀ k, p (σ i k) (γ i k) (w i k)) → (∀ k, p k (δ i) 0) →
        ∀ k, p k (extend (σ i) (γ i) (fun _ => δ i) k) (extend (σ i) (w i) 0 k) :=
    fun i p h h' k => by
      by_cases hk : ∃ l, σ i l = k
      · obtain ⟨l, rfl⟩ := hk
        rw [(σ i).injective.extend_apply, (σ i).injective.extend_apply]
        exact h l
      · rw [extend_apply' _ _ _ hk, extend_apply' _ _ _ hk]
        exact h' k
  refine ⟨_, ⟨fun i => extend (σ i) (γ i) fun _ => δ i, fun i => extend (σ i) (w i) 0, χ,
    fun i => ⟨?_, ?_⟩, fun i => ?_, hχ, hχc, fun i => (hχU i).trans inter_subset_left⟩,
    fun i => ?_, hχG, hχ1, fun B hB i x hx y => ?_⟩
  · exact hp i (p := fun _ _ w => ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hw i).contMDiff fun _ => contMDiff_const
  · exact hp i (p := fun _ γ w => tsupport w ⊆ γ.source) (hw i).tsupport_subset fun _ => by simp
  · exact hp i (p := fun _ γ _ => γ.RunsIn (C.region i))
      (fun k y hy s => hOC i ((hγ i k).1 y hy s)) fun _ y hy s => hOC i (hδ i y hy s)
  · exact hp i (p := fun _ _ w => HasCompactSupport w) (fun k => (hγ i k).2) fun _ => .zero
  · obtain ⟨v, rfl⟩ := hs i B hB x hx y
    refine ⟨extend (σ i) v 0, (Fintype.sum_of_injective (σ i) (σ i).injective _ _ (fun k hk => ?_)
      fun k => ?_).symm⟩
    · have h1 : extend (σ i) v 0 k = 0 := extend_apply' _ _ _ hk
      simp [h1]
    · simp only [(σ i).injective.extend_apply]

end FurtherProofs.PropertyP
