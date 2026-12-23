/-
Small blobs miss an interval of levels of a function.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCuts
import Canon.Lemmas.FurtherProofs.BlobGluing.SmallLabels

/-!
# Blobs that miss an interval of levels

Finitely many small blobs in a compact manifold miss an interval of levels of a given continuous
function.  So the labels of blobs can be moved to sets of blobs that miss such an interval.

## Main definitions

* `FurtherProofs.BlobGluing.smallBlobs`: the blobs whose image has small diameter.
* `FurtherProofs.BlobGluing.HasSqueezes`: blobs that are not small can be squeezed.
* `FurtherProofs.BlobGluing.MissesLevels`: the blobs miss an interval of levels.

## Main results

* `FurtherProofs.BlobGluing.exists_setDiff_of_squeezes`
-/

open PLBlob Set

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {X : Manifold (n + 1)} {γ : Type*} (ν : γ ≃ Blob X)

/-- The blobs whose image in `X` has diameter less than `δ`. -/
def smallBlobs (δ : ℝ) : Set γ := {b | ∀ y y', dist ((ν b).map y) ((ν b).map y') < δ}

/-- The blobs **miss an interval of levels** of the function `h` between `0` and `1`. -/
def MissesLevels (h : X → ℝ) (B : Finset γ) : Prop :=
  ∃ s t, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
    ∀ b ∈ B, (∀ y, h ((ν b).map y) ≤ s) ∨ ∀ y, t ≤ h ((ν b).map y)

variable {S : SystemOfFields (n + 1)} {K : Type*} [Field K] (U : LocalRelations S K)

/-- **Blobs that are not small have squeezes**, made of small blobs and blobs of smaller rank. -/
def HasSqueezes [LinearOrder γ] : Prop :=
  ∀ δ > 0, ∀ T e, ∃ (Δ : Type) (β : Δ → γ) (r : Δ → ℕ), T ∈ range β ∧
    ∀ i, β i ∉ smallBlobs ν δ → ∃ δ' > 0, δ' ≤ δ ∧ ∀ x₀, (blobCuts U ν).IsCut {β i} x₀ →
      (blobCuts U ν).HasSqueeze (β i) x₀ (smallBlobs ν δ')
        {q | q ∈ smallBlobs ν δ ∪ β '' {j | r j < r i} ∧ (blobCuts U ν).inside q (β i)} e

variable {U ν}

theorem smallBlobs_mono {δ δ' : ℝ} (h : δ' ≤ δ) : smallBlobs ν δ' ⊆ smallBlobs ν δ :=
  fun _ hb y y' => (hb y y').trans_le h

theorem MissesLevels.mono {h : X → ℝ} {B B' : Finset γ} (hB : MissesLevels ν h B) (h' : B' ⊆ B) :
    MissesLevels ν h B' := by
  obtain ⟨s, t, hs, hst, ht, h⟩ := hB
  exact ⟨s, t, hs, hst, ht, fun b hb => h b (h' hb)⟩

/-- **Small blobs miss an interval of levels.** -/
theorem exists_forall_missesLevels {h : X → ℝ} (hh : Continuous h) (m : ℕ) :
    ∃ δ > 0, ∀ B : Finset γ, B.card ≤ m → (B : Set γ) ⊆ smallBlobs ν δ → MissesLevels ν h B := by
  set L : ℝ := 1 / (2 * (m + 1)) with hL
  have hL0 : 0 < L := by positivity
  have hL1 : 2 * (m + 1) * L = 1 := by rw [hL]; field_simp
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hh) L hL0
  refine ⟨δ, hδ, fun B hB hsmall => ?_⟩
  -- each blob meets at most one of `m + 1` intervals at distance `L`
  have key : ∀ b ∈ B, ∃ i : Fin (m + 1), ∀ j ≠ i, (∀ y, h ((ν b).map y) ≤ 2 * (j : ℕ) * L) ∨
      ∀ y, (2 * (j : ℕ) + 1) * L ≤ h ((ν b).map y) := fun b hb => by
    by_cases hb' : ∃ i : Fin (m + 1), ¬((∀ y, h ((ν b).map y) ≤ 2 * (i : ℕ) * L) ∨
        ∀ y, (2 * (i : ℕ) + 1) * L ≤ h ((ν b).map y))
    · obtain ⟨i, hi⟩ := hb'
      push Not at hi
      obtain ⟨⟨y₁, hy₁⟩, y₂, hy₂⟩ := hi
      refine ⟨i, fun j hj => ?_⟩
      have hosc : ∀ y y', |h ((ν b).map y) - h ((ν b).map y')| < L := fun y y' =>
        hδh (hsmall hb y y')
      rcases lt_or_gt_of_ne fun h => hj (Fin.ext h) with h' | h'
      · refine .inr fun y => ?_
        have h1 := (abs_lt.1 (hosc y y₁)).1
        have h2 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h'
        nlinarith
      · refine .inl fun y => ?_
        have h1 := (abs_lt.1 (hosc y y₂)).2
        have h2 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h'
        nlinarith
    · push Not at hb'
      exact ⟨0, fun j _ => hb' j⟩
  choose! i hi using key
  obtain ⟨j, hj⟩ : ∃ j, j ∉ B.image i := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (s := Finset.univ) fun j _ => h j
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have := Finset.card_image_le (s := B) (f := i)
    omega
  refine ⟨2 * (j : ℕ) * L, (2 * (j : ℕ) + 1) * L, by positivity, by linarith, ?_, fun b hb =>
    hi b hb j fun h => hj (h ▸ Finset.mem_image_of_mem i hb)⟩
  have h2 : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  nlinarith

/-- **Labels can be moved to blobs that miss an interval of levels.** -/
theorem exists_setDiff_of_squeezes [LinearOrder γ] (hU : HasSqueezes ν U) {h : X → ℝ}
    (hh : Continuous h) {Λ : Set (S.Field X)} (hΛ : ∀ T, ∀ x ∈ Λ, ∀ x', (blobCuts U ν).IsCut {T} x →
      (blobCuts U ν).IsCut {T} x' → S.SameOutside (ν T).map x x' → x' ∈ Λ) (m : ℕ)
    {z : Finset γ →₀ (S.Field X →₀ K)}
    (hz : z ∈ chainsOn {B | B.card = m} ((blobCuts U ν).labels Λ))
    (hdz : ∀ B, ¬MissesLevels ν h B → setDiff K _ z B = 0) :
    ∃ w ∈ chainsOn {B | B.card = m + 1} ((blobCuts U ν).labels Λ),
      ∀ B, ¬MissesLevels ν h B → setDiff K _ w B = z B := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_forall_missesLevels (ν := ν) hh m
  refine Cuts.exists_setDiff_of_small (C := blobCuts U ν) (𝒲 := {W | ∃ δ > 0, W = smallBlobs ν δ})
    ?_ ⟨δ, hδ, rfl⟩ (fun T x hx x' hxT hxT' h => ?_) {B | MissesLevels ν h B} m
    (fun B hB c _ => MissesLevels.mono hB (Finset.erase_subset c B))
    (fun B hB _ hBW => hsmall B hB hBW) (fun Φ P T hT _ hP hΦ => ?_) hz hdz
  · rintro _ ⟨δ, hδ, rfl⟩ T e
    obtain ⟨Δ, β, r, hT, h⟩ := hU δ hδ T e
    refine ⟨Δ, β, r, hT, fun i hi => ?_⟩
    obtain ⟨δ', hδ', hδδ', h⟩ := h i hi
    exact ⟨_, ⟨δ', hδ', rfl⟩, smallBlobs_mono hδδ', h⟩
  · exact hΛ T x hx x' hxT hxT' ((outside_eq_iff hxT (mem_map_names
      (Finset.mem_singleton_self T))).1 h.symm)
  · obtain ⟨s, t, hs, hst, ht, h'⟩ := hΦ
    refine ⟨s, t, hs, hst, ht, fun b hb => ?_⟩
    rcases Finset.mem_union.1 hb with hb | hb
    · exact h' b hb
    · obtain ⟨u, -, hu⟩ := (hP b hb).le
      have hu' : ∀ y, (ν b).map y = (ν T).map (u y) := fun y => (congrFun hu y).symm
      refine (h' T hT).imp (fun h' y => ?_) fun h' y => ?_
      all_goals
        rw [hu']
        exact h' _

end FurtherProofs.BlobGluing

end
