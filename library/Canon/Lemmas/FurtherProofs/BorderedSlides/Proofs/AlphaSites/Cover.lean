/-
The faces off a gate are joined to the marked ones.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Gate

/-!
# Gates do not separate

When the faces of a gate are marked and its beta edges fixed, every face can still be reached from
a marked one across free beta lines: the faces on the two sides of the square are joined along the
second alpha line.

## Main definitions

* `FurtherProofs.BorderedSlides.reached`: what can be reached from the marked faces.

## Main results

* `FurtherProofs.BorderedSlides.IsPocket.isCoveredAcross`: all faces are reached.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

/-- The darts of the faces that a path from a marked face reaches. -/
def reached (L : LineMap) : Set L.toMap.Dart := {x | ∃ k, L.ReachAcross k x}

section Reached

variable {L : LineMap} {x : L.toMap.Dart}

/-- What is reached is a union of faces. -/
theorem sA_mem_reached : L.toMap.sA x ∈ reached L ↔ x ∈ reached L := by
  suffices key : ∀ {x}, x ∈ reached L → L.toMap.sA x ∈ reached L from
    ⟨fun h => by simpa using key h, key⟩
  exact fun ⟨k, h⟩ => ⟨k, h.face (.single (.inl rfl))⟩

/-- What is reached is a union of faces. -/
theorem sB_mem_reached : L.toMap.sB x ∈ reached L ↔ x ∈ reached L := by
  suffices key : ∀ {x}, x ∈ reached L → L.toMap.sB x ∈ reached L from
    ⟨fun h => by simpa using key h, key⟩
  exact fun ⟨k, h⟩ => ⟨k, h.face (.single (.inr rfl))⟩

/-- Across a free beta edge both faces are reached. -/
theorem fB_mem_reached (h : ¬ L.fixedB x) (h' : ¬ L.fixedB (L.toMap.fB x)) :
    L.toMap.fB x ∈ reached L ↔ x ∈ reached L :=
  ⟨fun ⟨k, hk⟩ => ⟨k + 1, by simpa using hk.crossB h'⟩, fun ⟨k, hk⟩ => ⟨k + 1, hk.crossB h⟩⟩

/-- A set of faces that holds the marked ones and goes on across the free lines is everything. -/
theorem IsCoveredAcross.mem_of_closed (hcov : L.IsCoveredAcross) (hA : ∀ x, L.fixedA x)
    {X : Set L.toMap.Dart} (hm : ∀ x, L.toMap.marked x → x ∈ X)
    (hsA : ∀ x ∈ X, L.toMap.sA x ∈ X) (hsB : ∀ x ∈ X, L.toMap.sB x ∈ X)
    (hfB : ∀ x ∈ X, ¬ L.fixedB x → L.toMap.fB x ∈ X) (x : L.toMap.Dart) : x ∈ X := by
  obtain ⟨k, hk⟩ := hcov x
  induction hk with
  | marked h => exact hm _ h
  | face _ hs ih =>
    induction hs with
    | refl => exact ih
    | tail _ s ih =>
      rcases s with rfl | rfl
      exacts [hsA _ ih, hsB _ ih]
  | crossA _ h => exact absurd (hA _) h
  | crossB _ h ih => exact hfB _ ih h

end Reached

namespace IsPocket

variable {L : LineMap} {t : L.toMap.Dart} (hg : IsPocket L t)
include hg

/-- The faces next to the square are reached together, along the second alpha line. -/
theorem fB_mem_reached_iff :
    L.toMap.fB (L.toMap.sB t) ∈ reached hg.lines ↔
      L.toMap.fB (L.toMap.sA (L.toMap.sB t)) ∈ reached hg.lines := by
  obtain ⟨c, hc, huc, htc⟩ := hg.exists_line
  obtain ⟨v, hv⟩ : ∃ v, v = L.toMap.sA (L.toMap.sB t) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → L.toMap.Dart, a = fun i => (turn (swapMap L.toMap))^[i] v :=
    ⟨_, rfl⟩
  have h0 : a 0 = v := by simp [ha]
  have hstep : ∀ i, a (i + 1) = L.toMap.sA (L.toMap.fB (a i)) := fun i => by
    simp only [ha, iterate_succ_apply']
    rfl
  have hmem : ∀ i, a i ∈ c ∧ L.toMap.parity (a i) = L.toMap.parity t := by
    intro i
    induction i with
    | zero => simpa [h0, hv, hc.sA_mem] using huc
    | succ i ih => simpa [hstep, hc.sA_mem, hc.fB_mem] using ih
  have hoff : ∀ i, a i ≠ v → a i ∉ gate L.toMap t := by
    intro i hi h
    obtain ⟨h1, h2⟩ := hmem i
    rcases h with h | h | h | h | h | h
    · exact htc (h ▸ h1)
    · exact htc (hc.sA_mem.1 (h ▸ h1))
    · simp [h] at h2
    · exact hi (h.trans hv.symm)
    · refine turn_zpow_ne (M := swapMap L.toMap) i v ?_
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
      refine (congrFun ha i).symm.trans (h.trans ?_)
      show _ = L.toMap.sA (L.toMap.fA v)
      rw [hv, L.toMap.sA_fA, L.toMap.sA_sA]
    · simp [Set.mem_singleton_iff.1 h] at h2
  have hper := (turn (swapMap L.toMap)).injective.mem_periodicPts v
  obtain ⟨n, hn⟩ : ∃ n, minimalPeriod (turn (swapMap L.toMap)) v = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts hper).ne'
  have hne : ∀ i, i < n → a (i + 1) ≠ v := fun i hi h => by
    rw [ha] at h
    exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod i.succ_ne_zero (by omega) h
  have hlast : L.toMap.sA (L.toMap.fB (a n)) = v := by
    rw [← hstep, ha, ← hn]
    exact isPeriodicPt_minimalPeriod _ _
  have key : ∀ i, i < n → (a (i + 1) ∈ reached hg.lines ↔ L.toMap.fB v ∈ reached hg.lines) := by
    intro i
    induction i with
    | zero => exact fun _ => by rw [hstep, h0]; exact sA_mem_reached (L := hg.lines)
    | succ i ih =>
      intro hi
      have h1 := hoff _ (hne i (by omega))
      have h2 : L.toMap.fB (a (i + 1)) ∉ gate L.toMap t := fun h =>
        hoff _ (hne _ hi) (hstep (i + 1) ▸ sA_mem_gate.2 h)
      rw [← ih (by omega), hstep (i + 1)]
      refine (sA_mem_reached (L := hg.lines)).trans (fB_mem_reached (L := hg.lines) ?_ ?_)
      · exact not_or.2 ⟨hc.free (hmem _).1, not_or.2 ⟨h1, h2⟩⟩
      · refine not_or.2 ⟨hc.free (hc.fB_mem.2 (hmem _).1), not_or.2 ⟨h2, ?_⟩⟩
        rwa [L.toMap.fB_fB]
  have hu : L.toMap.fB (a n) = L.toMap.sB t := by
    rw [← L.toMap.sA_sA (L.toMap.fB (a n)), hlast, hv, L.toMap.sA_sA]
  rw [← hv, ← hu, L.toMap.fB_fB]
  rcases n with _ | n
  · refine absurd ?_ hg.fB_ne
    rw [← hu, L.toMap.fB_fB, hu, h0, hv]
  · exact key n n.lt_succ_self

/-- At both ends of an alpha edge of a gate the next faces are reached or not. -/
theorem fB_sA_mem_reached {x : L.toMap.Dart} (hx : x ∈ gate L.toMap t) :
    L.toMap.fB (L.toMap.sA x) ∈ reached hg.lines ↔ L.toMap.fB x ∈ reached hg.lines := by
  have hB : ∀ y, L.toMap.fB (L.toMap.sB y) ∈ reached hg.lines ↔
      L.toMap.fB y ∈ reached hg.lines := fun y => by
    rw [← L.toMap.sB_fB]
    exact sB_mem_reached (L := hg.lines)
  have h1 : L.toMap.fB (L.toMap.sA t) ∈ reached hg.lines ↔ L.toMap.fB t ∈ reached hg.lines := by
    rw [← hB, hg.square, ← hg.fB_mem_reached_iff, hB]
  have h2 := hB (L.toMap.fA (L.toMap.sB t))
  rw [hg.tip] at h2
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · rw [L.toMap.sA_sA, h1]
  · exact hg.fB_mem_reached_iff.symm
  · rw [L.toMap.sA_sA, hg.fB_mem_reached_iff]
  · exact h2
  · rw [L.toMap.sA_sA, h2]

/-- **Gates do not separate.** -/
theorem isCoveredAcross (hcov : L.IsCoveredAcross) (hA : ∀ x, L.fixedA x)
    (hB : ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x) : hg.lines.IsCoveredAcross := by
  suffices key : ∀ x, x ∈ reached hg.lines ∧
      (x ∈ gate L.toMap t → L.toMap.fB x ∈ reached hg.lines) from fun x => (key x).1
  have hgate : ∀ x ∈ gate L.toMap t, x ∈ reached hg.lines := fun x hx => ⟨0, .marked (.inr hx)⟩
  refine IsCoveredAcross.mem_of_closed (X := {x | _ ∧ _}) hcov hA (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => ?_) fun x hx hf => ?_
  · exact ⟨⟨0, .marked (.inl hx)⟩, fun h => absurd hx (hg.not_marked_of_mem h)⟩
  · have h : L.toMap.sA x ∈ gate L.toMap t ↔ x ∈ gate L.toMap t := sA_mem_gate
    exact ⟨sA_mem_reached.2 hx.1, fun h' => (hg.fB_sA_mem_reached (h.1 h')).2 (hx.2 (h.1 h'))⟩
  · refine ⟨sB_mem_reached.2 hx.1, fun h => ?_⟩
    rw [← L.toMap.sB_fB]
    exact sB_mem_reached.2 (hx.2 (hg.sB_mem_gate.1 h))
  · refine ⟨?_, fun _ => by simpa using hx.1⟩
    by_cases h1 : x ∈ gate L.toMap t
    · exact hx.2 h1
    by_cases h2 : L.toMap.fB x ∈ gate L.toMap t
    · exact hgate _ h2
    refine (fB_mem_reached (L := hg.lines) ?_ ?_).2 hx.1
    · exact not_or.2 ⟨hf, not_or.2 ⟨h1, h2⟩⟩
    · refine not_or.2 ⟨(hB x).not.2 hf, not_or.2 ⟨h2, ?_⟩⟩
      rwa [L.toMap.fB_fB]

end IsPocket

end FurtherProofs.BorderedSlides
