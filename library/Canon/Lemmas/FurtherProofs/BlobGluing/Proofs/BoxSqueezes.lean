import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.Boxes
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.FreeLevels
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.SmallSqueezes
import Canon.Lemmas.FurtherProofs.BlobGluing.SmallImage
import Canon.Lemmas.FurtherProofs.PLTopology.PartFibres
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.UniformSqueeze

/-!
# Squeezing boxes in a blob

A box with a long side, in a chart of a blob, can be squeezed in the direction of this side.  The
blobs of the squeeze are small or boxes with a shorter side.

## Main results

* `FurtherProofs.BlobGluing.hasSqueezes`: blobs that are not small have squeezes.
-/

open Set PLBlob PLTopology Function BoxIntegral
open scoped Manifold

universe w

namespace PLBlob

variable {k : ℕ}

/-- A part of a blob between levels is a smaller blob if it misses a level. -/
theorem Blob.IsPreimage.lt {X : Manifold (k + 1)} {T E : Blob X} {f : T.ball → ℝ} {J : Set ℝ}
    (h : T.IsPreimage f J E) {y : T.ball} (hy : f y ∉ J) : E < T := by
  obtain ⟨i, hi, hip, h⟩ := h
  exact Blob.lt_of_not_surjective hip h fun hs => hy (hi.range_eq.subset (hs y))

end PLBlob

namespace FurtherProofs.BlobGluing

open BlobAction

variable {n : ℕ}

/-- The rank of a box: the sum of the integral parts of its sides, in units of `η`. -/
noncomputable def boxRank (η : ℝ) (I : Box (Fin (n + 1))) : ℕ :=
  ∑ i, ⌊(I.upper i - I.lower i) / η⌋₊

theorem boxRank_slab_lt {η : ℝ} (hη : 0 < η) {I : Box (Fin (n + 1))} {i : Fin (n + 1)} {l u : ℝ}
    (h : l < u) (hlu : u - l + η ≤ I.upper i - I.lower i) :
    boxRank η (slab I i h) < boxRank η I := by
  have h1 : ⌊(u - l) / η⌋₊ < ⌊(I.upper i - I.lower i) / η⌋₊ := by
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Nat.floor_add_one (by
      have := sub_pos.2 h
      positivity), div_add_one hη.ne']
    exact Nat.floor_mono (div_le_div_of_nonneg_right hlu hη.le)
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by simpa [slab] using h1⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa [slab] using h1.le
  · simp [slab, hj]

variable {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {X : Manifold (n + 1)} {γ : Type*} [LinearOrder γ] {ν : γ ≃ Blob X}

/-- **Blobs that are not small have squeezes.** -/
theorem hasSqueezes : HasSqueezes ν U := by
  intro δ hδ T e
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous ((ν T).isPart_map.isPL.continuous.comp
      (ν T).chart.symm.toHomeomorph.continuous)) δ hδ
  obtain ⟨η, hη₁⟩ : ∃ η, η = η₀ / 16 := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  refine ⟨{I : Box (Fin (n + 1)) // (Polytope.ofBox I).carrier ⊆ cube (n + 1)},
    fun I => ν.symm ((ν T).sub I.2), fun I => boxRank η I.1, ?_, fun ⟨I, h⟩ hI => ?_⟩
  · let I : Box (Fin (n + 1)) := ⟨0, 1, fun _ => zero_lt_one⟩
    have h : (Polytope.ofBox I).carrier = cube (n + 1) := rfl
    exact ⟨⟨I, h.subset⟩, ν.symm_apply_eq.2 ((ν T).sub_eq h)⟩
  generalize ν T = B at *
  have hsmall {q : γ} {b : Blob X} (hb : ν q = b) (h : ∀ y y', dist (b.map y) (b.map y') < δ) :
      q ∈ smallBlobs ν δ := by
    subst hb
    exact h
  -- a long side
  obtain ⟨i, hi⟩ : ∃ i, 8 * η ≤ I.upper i - I.lower i := by
    by_contra! hlt
    refine hI (hsmall (ν.apply_symm_apply _) fun y y' => ?_)
    rw [← B.map_ofChart h, ← B.map_ofChart h]
    have hy := (B.subHomeo h y).2
    have hy' := (B.subHomeo h y').2
    exact hη (((dist_pi_le_iff (r := 8 * η) (by linarith)).2 fun j => (Real.dist_le_of_mem_Icc
      ⟨hy.1 j, hy.2 j⟩ ⟨hy'.1 j, hy'.2 j⟩).trans (hlt j).le).trans_lt (by linarith))
  let b := B.sub h
  let ε := B.subHomeo h
  let f : b.ball → ℝ := fun y => (ε y).1 i
  have hp : IsPart (B.map ∘ B.ofChart h) := B.isPart_map.comp (B.isPart_ofChart h)
  have hpb (y) : (B.map ∘ B.ofChart h) (ε y) = b.map y := B.map_ofChart h y
  obtain ⟨ε₁, hε₁, hpε⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hp.isPL.continuous) δ hδ
  obtain ⟨δ₁, hδ₁, lo, hi', hlo, hlo', hH⟩ := exists_boxBicollar_uniform I.lower_lt_upper i hε₁
  obtain ⟨l, hl⟩ : ∃ l, l = I.upper i - I.lower i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, 2 * (e + 1) * w = 3 * l / 8 := ⟨3 * l / 8 / (2 * (e + 1)), by field_simp⟩
  have hw0 : 0 < w := by
    by_contra! hw0
    have : 2 * ((e : ℝ) + 1) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw0
    linarith
  obtain ⟨δ₂, hδ₂, hK⟩ := exists_dist_lt_of_finite_fibres hp.isPL.continuous hp.finite_preimage
    (lt_min hδ₁ hw0)
  refine ⟨min δ δ₂, lt_min hδ hδ₂, min_le_left _ _, fun x₀ hx₀ => ?_⟩
  -- a generic level
  obtain ⟨N, hN, hsq⟩ := HalfBicollar.exists_isMeagre_isSqueezed (Nat.lt_succ_self n)
    (B.isPLMap_coord h i) (S.bd (S.restrict b x₀))
  obtain ⟨β, hβ, hβN⟩ := hN.exists_mem_Ioo hlo
  obtain ⟨H, β', hβ', hH, hHδ⟩ := hH β hβ
  have hH' : (H.map ε.symm).IsAbove f β β' := hH.map ε.symm
  have hβup : β < I.upper i := by
    obtain ⟨x, hx⟩ := mem_range_coord B h (i := i) (l := I.lower i + l / 2) (by linarith)
      (by linarith)
    linarith [hH'.mem_range_push_iff.1 ⟨x, hH'.push_eq (hβ'.trans (hl ▸ hx.ge))⟩]
  refine hasSqueeze_of_isAbove U (ν.apply_symm_apply _) hx₀ (B.isPLMap_coord h i) hH' ?_
    (hsq β hβN _ _ hH') hw0 (c := I.lower i + l / 2) (by linarith) (fun t ht ht' => ?_)
    (fun q hq => ?_) fun q hq => ?_
  · obtain ⟨y, hy⟩ := mem_range_coord B h (i := i) le_rfl (I.lower_lt_upper i).le
    exact ⟨y, by linarith [hβ.1]⟩
  · -- the boxes below the levels
    have hlt : I.lower i < t := by linarith
    have htu : t < I.upper i := by linarith
    have h1 := isPreimage_slab B h hlt le_rfl htu.le (J := Iic t) fun x hx _ =>
      ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    obtain ⟨y, hy⟩ := mem_range_coord B h (I.lower_lt_upper i).le le_rfl
    have h' := (slab_subset hlt le_rfl htu.le).trans h
    exact ⟨mem_range_coord B h hlt.le htu.le, ν.symm (B.sub h'), by rwa [ν.apply_symm_apply],
      .inr ⟨⟨_, h'⟩, boxRank_slab_lt hη0 hlt (by linarith), rfl⟩,
      (ν.apply_symm_apply _).trans_lt (h1.lt (y := y) fun h => htu.not_ge (hy ▸ h))⟩
  · -- the squeezed box
    obtain ⟨t, e', ht, htb, hq⟩ := hq
    obtain rfl := b.isPart_map.eq_id ht.isPL.continuous htb
    have hp := (isPart_push (H.map ε.symm)).comp (isPart_homeo e')
    obtain ⟨h', hq'⟩ := isBoxIn_slab B h hβup (by linarith [hβ.1]) le_rfl (J := Ici β) (c := ν q)
      (fun x _ hx => ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩) ⟨_, ⟨hp.isPL,
        (H.map ε.symm).push_injective.comp (EquivLike.injective e'), by
          rw [(EquivLike.surjective e').range_comp]
          exact Set.ext fun _ => hH'.mem_range_push_iff⟩, hp, hq⟩
    exact .inr ⟨⟨_, h'⟩, boxRank_slab_lt hη0 hβup (by linarith [hβ.1]),
      ν.symm_apply_eq.2 hq'.symm⟩
  · -- small blobs
    have key (t : (ν q).ball → b.ball) (ht : IsPart t) (htq : b.map ∘ t = (ν q).map) (y y') :
        dist (ε (t y)) (ε (t y')) < min δ₁ w := by
      refine hK (range (ε ∘ t)) (isPreconnected_range (ε.isPL.continuous.comp ht.isPL.continuous))
        ?_ _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
      rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
      rw [comp_apply (f := ε), comp_apply (f := ε), hpb, hpb]
      exact (htq ▸ hq y y' : _ < _).trans_le (min_le_right _ _)
    refine ⟨.inl (smallBlobs_mono (min_le_left _ _) hq), fun q' ⟨t, e', ht, htb, hq'⟩ =>
      .inl fun y y' => ?_, fun t ht htq y y' => ?_⟩
    · have h1 (y) : (ν q').map y = (B.map ∘ B.ofChart h) (H.push (ε (t (e' y)))) := by
        have h2 : (H.map ε.symm).push (t (e' y)) = ε.symm (H.push (ε (t (e' y)))) :=
          (congrArg _ (ε.symm_apply_apply _).symm).trans (H.push_map ε.symm _)
        rw [← hq', comp_apply, comp_apply, comp_apply, h2, ← B.map_ofChart h]
        exact congrArg (B.map ∘ B.ofChart h) (ε.apply_symm_apply _)
      rw [h1, h1]
      exact hpε (hHδ _ _ ((key t ht htb _ _).trans_le (min_le_left _ _)))
    · exact (dist_le_pi_dist _ _ i).trans_lt ((key t ht htq y y').trans_le (min_le_right _ _))

end FurtherProofs.BlobGluing
