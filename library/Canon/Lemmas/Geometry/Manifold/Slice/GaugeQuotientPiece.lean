/-
Pieces of constant dimension of the quotient by a gauge group.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeQuotient
import Canon.Lemmas.Geometry.Manifold.Slice.RetractionQuotientPiece

/-!
# Pieces of a gauge quotient

A closed and open subset of the orbit space of a gauge group over which the retractions have rank
`n` is a manifold of dimension `n`, and it is the gauge quotient of the open subset over it, by a
submersion.

## Main results

* `Manifold.IsGaugeQuotient.restrict`: the quotient over a closed and open subset.
* `Manifold.IsGaugeQuotient.exists_manifold_piece`: its manifold structure.
-/

open Set Filter Function Topology Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction L N]
  {M : Type*} [TopologicalSpace M] {Ψ : N → V} {q : N → M} {Φ : M → G}
  (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ)
  {O : Opens M} (hOc : IsClosed (O : Set M)) {O' : Opens N} (hO : ∀ z, z ∈ O' ↔ q z ∈ O)
  [MulAction L O'] (hval : ∀ (u : L) (z : O'), ((u • z : O') : N) = u • (z : N))
include hQ hOc hO hval

omit [TopologicalSpace G] in
/-- **The quotient over a closed and open subset.** -/
theorem IsGaugeQuotient.restrict :
    IsGaugeQuotient IL I Ω hol (fun z : O' => Ψ z) (fun z : O' => (⟨q z, (hO z).1 z.2⟩ : O))
      (fun m : O => Φ m) where
  contMDiff_smul := fun p => by
    refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
    have h1 : ContMDiffAt (IL.prod I) (IL.prod I) ∞ (fun y : L × O' => (y.1, (y.2 : N))) p :=
      contMDiffAt_fst.prodMk ((contMDiff_subtype_val p.2).comp p contMDiffAt_snd)
    refine (ContMDiffAt.comp p (hQ.contMDiff_smul.contMDiffAt (x := (p.1, (p.2 : N))))
      h1).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun y => hval y.1 y.2
  contMDiff := hQ.contMDiff.comp contMDiff_subtype_val
  isProperMap := by
    have hc : IsClosed (O' : Set N) := by
      have h := hOc.preimage hQ.isOpenQuotientMap.continuous
      rwa [show q ⁻¹' (O : Set M) = (O' : Set N) from Set.ext fun z => (hO z).symm] at h
    exact hQ.isProperMap.comp hc.isClosedEmbedding_subtypeVal.isProperMap
  map_smul u hu z := by
    show Ψ ((u • z : O') : N) = _
    rw [hval, hQ.map_smul u hu]
  isOpenQuotientMap := by
    refine ⟨fun m => ?_, (hQ.isOpenQuotientMap.continuous.comp
      continuous_subtype_val).subtype_mk _, fun s hs => ?_⟩
    · obtain ⟨z, hz⟩ := hQ.isOpenQuotientMap.surjective m
      exact ⟨⟨z, (hO z).2 (hz ▸ m.2)⟩, Subtype.ext hz⟩
    · refine isOpen_induced_iff.2 ⟨q '' (((↑) : O' → N) '' s),
        hQ.isOpenQuotientMap.isOpenMap _ (O'.2.isOpenMap_subtype_val s hs), Set.ext fun m => ?_⟩
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzm⟩
        exact ⟨z, hz, Subtype.ext hzm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z, hz, rfl⟩, rfl⟩
  apply_eq_iff z z' := by
    rw [Subtype.ext_iff]
    refine (hQ.apply_eq_iff z z').trans (exists_congr fun u => and_congr_right fun _ => ?_)
    rw [Subtype.ext_iff, hval]
  map_apply z := hQ.map_apply z

variable [LieGroup IL ∞ L] [I.Boundaryless] [IsManifold I ∞ N] [CompleteSpace E]
  (h : IsGaugeCover IL IG Ω hol U σ g)
include h

/-- **The manifold structure of a piece.** -/
theorem IsGaugeQuotient.exists_manifold_piece [T2Space N] {n : ℕ}
    (hdim : ∀ i p, q p ∈ Φ ⁻¹' U i → q p ∈ O → (g i (Ψ p))⁻¹ • p = p →
      FiniteDimensional ℝ (LinearMap.range
        (mfderiv I I (fun z => (g i (Ψ z))⁻¹ • z) p : E →L[ℝ] E).toLinearMap) ∧
      finrank ℝ (LinearMap.range
        (mfderiv I I (fun z => (g i (Ψ z))⁻¹ • z) p : E →L[ℝ] E).toLinearMap) = n) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) O) (_ : IsManifold (𝓡 n) ∞ O),
      ContMDiff I (𝓡 n) ∞ (fun z : O' => (⟨q z, (hO z).1 z.2⟩ : O)) ∧
      ∀ z, Surjective (mfderiv I (𝓡 n) (fun z : O' => (⟨q z, (hO z).1 z.2⟩ : O)) z) := by
  have hc := hQ.isRetractionCover h
  have hQ' := hQ.restrict hOc hO hval
  obtain ⟨cs, hM, hq, -, hfix, -⟩ := (hc.restrict hO).exists_manifold (n := n) fun i p hp hfix => by
    obtain ⟨hr, hrange⟩ := hc.rank_restrict hO hp hfix
    obtain ⟨hfd, hn⟩ := hdim i p hp ((hO p).1 p.2) hr
    rw [hrange]
    exact ⟨hfd, hn⟩
  refine ⟨cs, hM, hq, hQ'.surjective_mfderiv hq h fun i w hw hwf => hfix i w hw ?_⟩
  refine Subtype.ext ((hc.val_restrictRetraction hO hw).trans ?_)
  exact (hval _ w).symm.trans (congrArg Subtype.val hwf)

end Manifold
