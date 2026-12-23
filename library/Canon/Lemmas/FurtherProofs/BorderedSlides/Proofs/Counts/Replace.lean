/-
Generators with one point moved, and sites read from the other end.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Joins
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Labels
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Shells

/-!
# Generators with one point moved

A point of a generator may be replaced by another one on the same two curves.

## Main results

* `FurtherProofs.BorderedSlides.IsTuple.exists_replace`: the generator with the other point.
* `FurtherProofs.BorderedSlides.Differ.labels_eq`: it has the same labels.
* `FurtherProofs.BorderedSlides.IsNiceMap.finite_isDomain`: the domains are finitely many.
* `FurtherProofs.BorderedSlides.IsTipSite.symm`: a site read from the other end.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {x y t e : M.Dart} {ι κ : Type} {C : Curves M ι κ} {X Y : Set M.Dart}

/-- All quadrants have the same curves. -/
theorem labels_of_mem_crossing (C : Curves M ι κ) (h : y ∈ crossing x) :
    C.alpha y = C.alpha x ∧ C.beta y = C.beta x := by
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [C.alpha_fA, C.alpha_fB, C.beta_fA, C.beta_fB]

/-- **A point may be replaced** by another one on the same curves. -/
theorem IsTuple.exists_replace (hX : IsTuple C X) (hx : x ∈ X) (hy : y ∈ C.free)
    (hyx : y ∉ crossing x) (ha : C.alpha y = C.alpha x) (hb : C.beta y = C.beta x) :
    ∃ Y, IsTuple C Y ∧ Differ X Y [x] [y] := by
  classical
  have hXx := hX.crossing_subset hx
  have hyX : ∀ d ∈ crossing y, d ∉ X := fun d hd hdX => by
    have h1 := hX.alpha_unique x hx d hdX (by rw [(labels_of_mem_crossing C hd).1, ha])
    exact hyx (crossing_eq (x := x) (y := d) h1 ▸ mem_crossing_comm.1 hd)
  have hcl : ∀ z d : M.Dart, d ∈ crossing z → M.fA d ∈ crossing z ∧ M.fB d ∈ crossing z :=
    fun z d hd => crossing_eq hd ▸ ⟨.inr (.inl rfl), .inr (.inr (.inl rfl))⟩
  have huniq : ∀ {τ : Type} (f : M.Dart → τ), (∀ {z d : M.Dart}, d ∈ crossing z → f d = f z) →
      f y = f x → (∀ d ∈ X, ∀ d' ∈ X, f d = f d' → AtCrossing d d') →
      ∀ d ∈ X \ crossing x ∪ crossing y, ∀ d' ∈ X \ crossing x ∪ crossing y, f d = f d' →
        AtCrossing d d' := by
    rintro τ f hf hfy hu d (hd | hd) d' (hd' | hd') h
    · exact hu d hd.1 d' hd'.1 h
    · exact absurd (hu x hx d hd.1 (by rw [h, hf hd', hfy])) hd.2
    · exact absurd (hu x hx d' hd'.1 (by rw [← h, hf hd, hfy])) hd'.2
    · show d' ∈ crossing d
      rwa [crossing_eq hd]
  refine ⟨X \ crossing x ∪ crossing y, ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩,
    fun d => ?_⟩
  · rintro d (hd | hd)
    · exact hX.free hd.1
    · rcases hd with rfl | rfl | rfl | rfl <;> simpa [C.free_fA, C.free_fB] using hy
  · rintro d (hd | hd)
    · exact .inl ⟨hX.fA_mem d hd.1, fun h => hd.2 (by simpa using (hcl x _ h).1)⟩
    · exact .inr (hcl y d hd).1
  · rintro d (hd | hd)
    · exact .inl ⟨hX.fB_mem d hd.1, fun h => hd.2 (by simpa using (hcl x _ h).2)⟩
    · exact .inr (hcl y d hd).2
  · exact huniq C.alpha (fun h => (labels_of_mem_crossing C h).1) ha hX.alpha_unique
  · exact huniq C.beta (fun h => (labels_of_mem_crossing C h).2) hb hX.beta_unique
  · obtain ⟨z, hz, hzi⟩ := hX.alpha_exists i hi
    by_cases hzx : z ∈ crossing x
    · exact ⟨y, .inr (self_mem_crossing y), by rw [ha, ← (labels_of_mem_crossing C hzx).1, hzi]⟩
    · exact ⟨z, .inl ⟨hz, hzx⟩, hzi⟩
  · obtain ⟨z, hz, hzi⟩ := hX.beta_exists i hi
    by_cases hzx : z ∈ crossing x
    · exact ⟨y, .inr (self_mem_crossing y), by rw [hb, ← (labels_of_mem_crossing C hzx).2, hzi]⟩
    · exact ⟨z, .inl ⟨hz, hzx⟩, hzi⟩
  · simp only [pts_cons, pts_nil, add_zero]
    by_cases hdy : d ∈ crossing y
    · have hdX := hyX d hdy
      rw [Set.indicator_of_notMem hdX, Set.indicator_of_notMem fun h => hdX (hXx h),
        Set.indicator_of_mem hdy, Set.indicator_of_mem (.inr hdy), zero_add, add_zero]
    by_cases hdx : d ∈ crossing x
    · rw [Set.indicator_of_mem (hXx hdx), Set.indicator_of_notMem hdy, Set.indicator_of_mem hdx,
        Set.indicator_of_notMem fun h => h.elim (fun h => h.2 hdx) hdy, zero_add, add_zero]
    · rw [Set.indicator_of_notMem hdx, Set.indicator_of_notMem hdy]
      congr 1
      by_cases hdX : d ∈ X
      · rw [Set.indicator_of_mem hdX, Set.indicator_of_mem (.inl ⟨hdX, hdx⟩)]
      · rw [Set.indicator_of_notMem hdX, Set.indicator_of_notMem fun h => h.elim (fun h => hdX h.1)
          hdy]

/-- Generators with one point moved along the same curves have the same labels. -/
theorem Differ.labels_eq (h : Differ X Y [x] [y]) (hx : x ∈ X) (hy : y ∈ Y)
    (ha : C.alpha x = C.alpha y) (hb : C.beta x = C.beta y) : C.labels X = C.labels Y := by
  classical
  have key : ∀ {X Y : Set M.Dart} {x y : M.Dart} {τ : Type} (f : M.Dart → τ), Differ X Y [x] [y] →
      y ∈ Y → f x = f y → (∀ d ∈ crossing x, f d = f x) → f '' X ⊆ f '' Y := by
    rintro X Y x y τ f h hy hf hc _ ⟨d, hd, rfl⟩
    by_cases hdY : d ∈ Y
    · exact ⟨d, hdY, rfl⟩
    have h1 := h d
    have h2 := pts_nonneg [y] d
    rw [Set.indicator_of_mem hd, Set.indicator_of_notMem hdY, pts_cons x, pts_nil] at h1
    by_cases hdx : d ∈ crossing x
    · exact ⟨y, hy, by rw [hc d hdx, hf]⟩
    · rw [Set.indicator_of_notMem hdx, Pi.one_apply] at h1
      omega
  have hA := fun z d (hd : d ∈ crossing z) => (labels_of_mem_crossing C hd).1
  have hB := fun z d (hd : d ∈ crossing z) => (labels_of_mem_crossing C hd).2
  exact Prod.ext ((key _ h hy ha (hA x)).antisymm (key _ h.symm hx ha.symm (hA y)))
    ((key _ h hy hb (hB x)).antisymm (key _ h.symm hx hb.symm (hB y)))

/-- **The domains** between two generators are finitely many. -/
theorem IsNiceMap.finite_isDomain (hC : IsNiceMap C) (X Y : Set M.Dart) :
    {v | IsDomain C.free X Y v}.Finite := by
  have hinj : Set.InjOn (fun (v : M.Dart → ℤ) d => (v d).toNat) {v | IsDomain C.free X Y v} :=
    fun v hv w hw hvw => funext fun d => by
      have h1 := congrFun hvw d
      have h2 := hv.nonneg d
      have h3 := hw.nonneg d
      simp only at h1
      omega
  refine Set.Finite.of_finite_image ?_ hinj
  refine WellQuasiOrderedLE.finite_of_isAntichain ?_
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne hle
  have hwv : w = v := by
    refine hw.eq_of_le hC.eq_zero hv.sA hv.sB (fun d hd => ?_) hv.nonneg fun d => ?_
    · rw [hv.corner d hd, hw.corner d hd]
    · have h1 := hle d
      have h2 := hv.nonneg d
      have h3 := hw.nonneg d
      simp only at h1
      omega
  exact hne (by rw [hwv])

/-- **A site read from the other end.** -/
theorem IsTipSite.symm (hs : IsTipSite C t e) : IsTipSite C (M.sB t) (M.sB e) where
  nice := hs.nice
  eq_sA := by rw [M.sB_sB, hs.sA_eq]
  not_marked := hs.not_marked_sB
  marked_beyond := by simpa [← M.sB_fB] using hs.marked_beyond
  tip := by rw [← M.sB_fB, M.sB_sB, ← hs.tip, M.sA_sA]
  not_marked_tip := by simpa [← M.sB_fB] using hs.not_marked_tip
  marked_side := by
    obtain ⟨i, hi⟩ := hs.marked_side
    exact ⟨-i, by rwa [← sB_turn_zpow, M.marked_sB]⟩
  marked_side_tip := by
    obtain ⟨i, hi⟩ := hs.marked_side_tip
    exact ⟨-i, by rwa [← M.sB_fB, ← sB_turn_zpow, M.marked_sB]⟩
  beta_ne := by simpa [C.beta_sB] using hs.beta_ne
  circle x hx := by
    obtain ⟨i, hi⟩ := hs.circle x (hx.trans (C.beta_sB e))
    refine ⟨-(i + 1), ?_⟩
    rwa [← sB_turn_zpow, ← fA_turn_zpow, crossing_fA]
  free x hx := hs.free x (hx.trans (C.beta_sB e))
  free_sA x hx hx' := hs.free_sA x (hx.trans (C.beta_sB t)) (hx'.trans (C.beta_sB e))
  full := by rw [C.beta_sB]; exact hs.full

end FurtherProofs.BorderedSlides
