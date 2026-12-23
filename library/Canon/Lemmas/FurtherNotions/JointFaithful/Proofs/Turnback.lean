/-
Skeins next to a 3-manifold with a turnback.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.FlatValue
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.PulledTurnback

/-!
# Skeins next to a 3-manifold with a turnback

Let a 3-manifold with a tangle have a turnback at a banded point.  The turnback can be pulled past
every skein of the thickened surface without the intervals of the banded points, so this skein is
paired with the 3-manifold as with one that has two strands less at this point.

## Main results

* `FurtherNotions.JointFaithful.pairing_eq_zero_of_hasTurnback`
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.JointFaithful

open PointAction
open PointFilling (Test)
open QuantumAction (collarChart collarHeight collarHeight_lt collarHeight_nonneg)
open Skein (SkeinModule FramedLink)

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : orderOf A = 2 * p)

/-- **Turnbacks can be pulled through.**  If all the pairings of a skein vanish when two strands are
taken away at any one of the banded points, then its pairings with the 3-manifolds with a turnback
vanish. -/
theorem pairing_eq_zero_of_hasTurnback {x : SkeinModule (offOrientation P) ℂ A} {F : PointFilling P}
    (hF : F.HasTurnback) (h : ∀ i, 2 ≤ P.colour i →
      ∀ (t : Test { P with colour := update P.colour i (P.colour i - 2) }) F',
        pairing hp hA t F' x = 0) (t : Test P) : pairing hp hA t F x = 0 := by
  classical
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have := F.1.2
  have := t.1.2
  obtain ⟨Z, j₁, j₂, hZ⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 t.2.1
  obtain ⟨J, hJ⟩ := F.2.2.2.exists_framedLink_union hZ.1 t.2.2.2
  obtain ⟨Φ, hΦ⟩ := exists_skeinValue hp hA' Z
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    ((SkeinModule.span_range_mk (offOrientation P) ℂ A).ge (Submodule.mem_top (x := x)))
  -- the part of the surface below the links of the skein
  let D : Set S.surface.carrier := ⋃ L ∈ a.support, (fun q => (q.1 : S.surface.carrier)) ''
    (L : Set (QuantumRep.punctured (intervalSet P) × ℝ))
  have hD : IsClosed D := isClosed_biUnion_finset fun L _ =>
    (L.isCompact_coe.image (continuous_subtype_val.comp continuous_fst)).isClosed
  have hDP : Disjoint D (intervalSet P) := by
    rw [disjoint_left]
    intro y hy hyP
    obtain ⟨L, -, q, -, rfl⟩ := mem_iUnion₂.1 hy
    exact q.1.2 (subset_closure hyP)
  obtain ⟨i, hi, T, J', hT, hmove, hrun⟩ :=
    exists_runsThrough_of_hasTurnback hF hZ.1 t.2.2.2 hJ hD hDP
  let F' : PointFilling { P with colour := update P.colour i (P.colour i - 2) } :=
    ⟨F.1, F.2.1, j₁ ⁻¹' J', hrun.isTangle_left hZ.1⟩
  let t' : Test { P with colour := update P.colour i (P.colour i - 2) } :=
    ⟨t.1, t.2.1, j₂ ⁻¹' J', hrun.isTangle_right hZ.1⟩
  have hJ' : (J' : Set Z.toBordismB.carrier) = j₁ '' F'.2.2.1 ∪ j₂ '' t'.2.2.1 := by
    change _ = j₁ '' (j₁ ⁻¹' J') ∪ j₂ '' (j₂ ⁻¹' J')
    rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
      hZ.1.2.2.1.1, inter_univ]
  -- a height up to which all tangles are straight
  obtain ⟨ε₁, hε₁, hJε⟩ := exists_bicollar_mem_iff hZ.1 F.2.2.2 t.2.2.2
  obtain ⟨ε₂, hε₂, hJε'⟩ := exists_bicollar_mem_iff hZ.1 F'.2.2.2 t'.2.2.2
  obtain ⟨ε₃, hε₃, ht⟩ := t.2.2.2.2
  obtain ⟨ε₄, hε₄, ht'⟩ := t'.2.2.2.2
  obtain ⟨ε, hε, hε₁, hε₂, hε₃, hε₄⟩ : ∃ ε, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have h1 := skeinValue_eq_pairing hp hA t F hZ hJ hε (fun q hq => ht q (hq.trans_le hε₃)) hβ hΦ x
  have h2 : Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A (fun q =>
      j₂ (t.2.1.toBordismB.inCollar (halfLineMk (collarHeight ε β q.2), q.1))) J' x) = 0 :=
    (skeinValue_eq_pairing hp hA t' F' hZ hJ' hε (fun q hq => ht' q (hq.trans_le hε₄)) hβ hΦ
      x).trans (h i hi t' F')
  rw [← h1, ← h2]
  -- the links of the skein stay where they are
  obtain ⟨k, hN, -⟩ := exists_isGluing_inCollar t.2.1 hε (fun q hq => ht q (hq.trans_le hε₃)) hβ
  obtain ⟨hκ, hκi, hκo⟩ := exists_framedLink_offSqueeze (P := P)
    (hZ.1.contMDiff_right.comp hN.1.contMDiff_left) (hZ.1.injective_right.comp hN.1.injective_left)
    fun w => (hZ.1.preserves_right _).comp (hN.1.preserves_left w)
      (hZ.1.contMDiff_right.mdifferentiable (by simp) _)
      (hN.1.contMDiff_left.mdifferentiable (by simp) w)
  have hκe : (j₂ ∘ collarChart t.2.1.toBordismB ε β) ∘ offSqueeze P = fun q =>
      bicollar F.2.1.toBordismB t.2.1.toBordismB j₁ j₂ (collarHeight ε β q.2, q.1) :=
    funext fun q => (congrArg j₂ (QuantumAction.collarChart_squeeze _ hβ _)).trans
      (hZ.1.bicollar_of_nonneg (collarHeight_nonneg hε hβ _) _).symm
  rw [hκe] at hκ hκi hκo
  have hκ' : (fun q : QuantumRep.punctured (intervalSet P) × ℝ => j₂ (t.2.1.toBordismB.inCollar
      (halfLineMk (collarHeight ε β q.2), q.1))) = fun q =>
      bicollar F.2.1.toBordismB t.2.1.toBordismB j₁ j₂ (collarHeight ε β q.2, q.1) :=
    funext fun q => (hZ.1.bicollar_of_nonneg (collarHeight_nonneg hε hβ _) _).symm
  have hd : ∀ {K : Set Z.toBordismB.carrier}, (∀ z y, |z| < ε →
      bicollar F.2.1.toBordismB t.2.1.toBordismB j₁ j₂ (z, y) ∈ K → y ∈ intervalSet P) →
      Disjoint (range fun q : QuantumRep.punctured (intervalSet P) × ℝ =>
        bicollar F.2.1.toBordismB t.2.1.toBordismB j₁ j₂ (collarHeight ε β q.2, q.1)) K := by
    intro K hK
    rw [disjoint_left]
    rintro _ ⟨q, rfl⟩ hq
    refine q.1.2 (subset_closure (hK _ _ ?_ hq))
    rw [abs_of_nonneg (collarHeight_nonneg hε hβ _)]
    exact collarHeight_lt hε _
  have hdJ := hd (K := J) fun z y hz hy => cableSet_subset_intervalSet P
    ((hJε z y (hz.trans_le hε₁)).1 (hJ ▸ hy))
  have hdJ' := hd (K := J') fun z y hz hy => cableSet_subset_intervalSet
    { P with colour := update P.colour i (P.colour i - 2) }
    ((hJε' z y (hz.trans_le hε₂)).1 (hJ' ▸ hy))
  simp only [hκ', ← ha, Finsupp.sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun L hL => congrArg (fun y => a L • Φ y) ?_
  rw [SkeinModule.unionRight_mk hκ hκi hκo hdJ, SkeinModule.unionRight_mk hκ hκi hκo hdJ']
  have hL' := FramedLink.coe_map hκ hκi hκo L
  refine SkeinModule.mk_eq_of_isotopic _ ℂ A (hmove.2 (L.map _) _ _ ?_
    ((FramedLink.coe_map_union hκ hκi hκo L hdJ).trans (congrArg (· ∪ _) hL'.symm))
    ((FramedLink.coe_map_union hκ hκi hκo L hdJ').trans (congrArg (· ∪ _) hL'.symm)))
  rw [hL', disjoint_union_right]
  refine ⟨hdJ.mono_left (image_subset_range _ _), ?_⟩
  rw [disjoint_left]
  rintro _ ⟨q, hq, rfl⟩
  exact hT _ _ (mem_iUnion₂.2 ⟨L, hL, q, hq, rfl⟩)

end FurtherNotions.JointFaithful
