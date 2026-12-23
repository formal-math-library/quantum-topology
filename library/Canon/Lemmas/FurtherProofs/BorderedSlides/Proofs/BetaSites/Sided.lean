/-
Fingers that bring the first circle of a strip to a marked face.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.OpenStrip

/-!
# The first circle of a strip meets a marked face

A finger off a strip with open ends keeps it.  The edge of the first circle that is nearest to the
marked faces across alpha edges is pushed there, and neither this edge nor the faces on its way
belong to the strip.

## Main results

* `FurtherProofs.BorderedSlides.IsStrip.poke`: fingers off a strip.
* `FurtherProofs.BorderedSlides.IsStripClass.exists_marked`: the first circle meets a marked face.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

open Tracking (pokeSide pokeSide_sB pokeSide_fA)

section Finger

variable {M : SquareMap} {inside onI onJ : M.Dart → Prop} {u v t a : M.Dart}

/-- Whole faces are in a strip. -/
theorem IsStrip.inside_iff (hs : IsStrip M inside onI onJ u v) {x y : M.Dart}
    (h : M.SameFace x y) : inside x ↔ inside y := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rcases s with rfl | rfl
    exacts [ih.trans (hs.inside_sA _).symm, ih.trans (hs.inside_sB _).symm]

/-- The side of the first end is on the side of the first circle. -/
theorem IsStrip.onI_of_mem_side (hs : IsStrip M inside onI onJ u v) {x : M.Dart}
    (hx : x ∈ M.side u) : onI x := by
  induction hx with
  | refl => exact hs.onI_fst
  | tail _ h ih =>
    rcases h with rfl | rfl
    exacts [(hs.onI_sB _).2 ih, (hs.onI_fA _).2 ih]

/-- A finger off a strip does not change the crossed edge at the faces of the strip. -/
theorem IsStrip.push_sA_inl (hs : IsStrip M inside onI onJ u v)
    (h : M.CanPush t fun _ : Fin 1 => a) (hta : M.SameFace t a) (ht : ¬ inside t)
    (ha : ¬ inside (M.fA a)) {x : M.Dart} (hx : inside x) :
    (poked h).sA (.inl x) = .inl (M.sA x) := by
  refine SquareMap.push_sA_inl h ?_
  rintro ⟨⟨i, e, f⟩, rfl⟩
  obtain rfl := Fin.fin_one_eq_zero i
  cases f
  · exact ht ((hs.inside_iff (hta.trans (sameFace_near e))).2 hx)
  · exact ha ((hs.inside_iff (sameFace_beyond e)).2 hx)

/-- **A finger off a strip** keeps it. -/
theorem IsStrip.poke (hs : IsStrip M inside onI onJ u v)
    (h : M.CanPush t fun _ : Fin 1 => a) (hta : M.SameFace t a) (ht : ¬ inside t)
    (htB : ¬ inside (M.fB t)) (ha : ¬ inside (M.fA a)) :
    IsStrip (poked h) (pokeInside h inside) (pokeSide h onI) (pokeSide h onJ) (.inl u)
      (.inl v) := by
  have hnew : ∀ z, ¬ pokeInside h inside (.inr z) := by
    rintro ⟨i, e, _ | _, _ | _⟩
    exacts [ht, htB, ha, htB]
  have hB : ∀ {x q}, betaEnd t q = x → ¬ inside x := by
    rintro _ ⟨e, k⟩ rfl hx
    cases e <;> cases k <;> simp [betaEnd, hs.inside_sB, ← M.sB_fB, ht, htB] at hx
  have hsA : ∀ {x}, inside x → (poked h).sA (.inl x) = .inl (M.sA x) := hs.push_sA_inl h hta ht ha
  have hsA' : ∀ x, pokeInside h inside x → pokeInside h inside ((poked h).sA x) := by
    rintro (x | z) hx
    exacts [hsA hx ▸ (hs.inside_sA x).2 hx, absurd hx (hnew z)]
  have hsB' : ∀ x, pokeInside h inside x → pokeInside h inside ((poked h).sB x) := by
    rintro (x | z) hx
    exacts [push_sB_inl h (fun ⟨_, hq⟩ => hB hq hx) ▸ (hs.inside_sB x).2 hx, absurd hx (hnew z)]
  exact
    { onI_sB := pokeSide_sB h hs.onI_sB
      onI_fA := pokeSide_fA h hs.onI_fA
      onJ_sB := pokeSide_sB h hs.onJ_sB
      onJ_fA := pokeSide_fA h hs.onJ_fA
      not_onI_fB := by
        have h₁ : onI (M.fB t) → ¬ onI t ∧ ¬ onJ t := by simpa using hs.not_onI_fB (M.fB t)
        rintro (x | ⟨i, e, f, _ | _⟩) hx
        exacts [hs.not_onI_fB x hx, hs.not_onI_fB t hx, h₁ hx]
      not_onJ_fB := by
        have h₁ : onJ (M.fB t) → ¬ onI t ∧ ¬ onJ t := by simpa using hs.not_onJ_fB (M.fB t)
        rintro (x | ⟨i, e, f, _ | _⟩) hx
        exacts [hs.not_onJ_fB x hx, hs.not_onJ_fB t hx, h₁ hx]
      not_onJ := by
        rintro (x | ⟨i, e, f, _ | _⟩) hx
        exacts [hs.not_onJ x hx, hs.not_onJ t hx, hs.not_onJ _ hx]
      inside_sA := fun x => ⟨fun hx => (poked h).sA_sA x ▸ hsA' _ hx, hsA' x⟩
      inside_sB := fun x => ⟨fun hx => (poked h).sB_sB x ▸ hsB' _ hx, hsB' x⟩
      not_marked := by
        rintro (x | z) hx
        exacts [hs.not_marked x hx, absurd hx (hnew z)]
      onI_or_onJ := by
        rintro (x | z) hx
        exacts [hs.onI_or_onJ x hx, absurd hx (hnew z)]
      exists_side := by
        rintro (x | z) hx
        · obtain ⟨y, hy, hxy⟩ := hs.exists_side x hx
          exact ⟨.inl y, inl_mem_side h hy, sameFace_inl_of_not_sameFace h hta
            (fun hf => ht ((hs.inside_iff hf).2 hx)) hxy⟩
        · exact absurd hx (hnew z)
      beyond := by
        rintro (x | z) hx
        · rw [hsA hs.inside_fst, hsA hs.inside_snd]
          exact (hs.beyond x hx).imp id (Or.imp (congrArg _) (Or.imp (congrArg _)
            (Or.imp (congrArg _) (congrArg _))))
        · exact absurd hx (hnew z)
      inside_fst := hs.inside_fst
      onI_fst := hs.onI_fst
      onJ_fst := hsA hs.inside_fst ▸ hs.onJ_fst
      mem_side := inl_mem_side h hs.mem_side
      inside_snd := hs.inside_snd
      onI_snd := hs.onI_snd
      onJ_snd := hsA hs.inside_snd ▸ hs.onJ_snd }

/-- **A finger off a strip with two faces side by side** keeps it. -/
theorem IsOpenStrip.poke (hs : IsOpenStrip M inside onI onJ u v)
    (h : M.CanPush t fun _ : Fin 1 => a) (hta : M.SameFace t a) (ht : ¬ inside t)
    (htB : ¬ inside (M.fB t)) (ha : ¬ inside (M.fA a)) :
    IsOpenStrip (poked h) (pokeInside h inside) (pokeSide h onI) (pokeSide h onJ) (.inl u)
      (.inl v) where
  toIsStrip := hs.toIsStrip.poke h hta ht htB ha
  exists_core := by
    obtain ⟨x, hx, hx', hI, hJ⟩ := hs.exists_core
    exact ⟨.inl x, hx, hx', hI, hs.push_sA_inl h hta ht ha hx ▸ hJ⟩

end Finger

variable {P : ∀ L : LineMap, (L.toMap.Dart → Prop) → (L.toMap.Dart → Prop) →
  (L.toMap.Dart → Prop) → Prop}

/-- **Fingers bring the first circle of a strip to a marked face.** -/
theorem IsStripClass.exists_marked (hP : IsStripClass P) {L : LineMap}
    {inside onI onJ : L.toMap.Dart → Prop} {u v : L.toMap.Dart} (hL : P L inside onI onJ)
    (hs : IsOpenStrip L.toMap inside onI onJ u v) :
    ∃ (L' : LineMap) (inside' onI' onJ' : L'.toMap.Dart → Prop) (u' v' : L'.toMap.Dart),
      P L' inside' onI' onJ' ∧ IsOpenStrip L'.toMap inside' onI' onJ' u' v' ∧
        ∃ y ∈ L'.toMap.side u', L'.toMap.marked y := by
  suffices key : ∀ d, ∀ {L : LineMap} {inside onI onJ : L.toMap.Dart → Prop} {u v : L.toMap.Dart},
      P L inside onI onJ → IsOpenStrip L.toMap inside onI onJ u v → ∀ t ∈ L.toMap.side u,
      (swapMap L.toMap).dist t < d →
      ∃ (L' : LineMap) (inside' onI' onJ' : L'.toMap.Dart → Prop) (u' v' : L'.toMap.Dart),
        P L' inside' onI' onJ' ∧ IsOpenStrip L'.toMap inside' onI' onJ' u' v' ∧
          ∃ y ∈ L'.toMap.side u', L'.toMap.marked y from key _ hL hs u .refl (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun _ _ _ _ hd => absurd hd (Nat.not_lt_zero _)
  | succ d ih =>
    intro L inside onI onJ u v hL hs t₀ ht₀ hd₀
    -- the nearest edge of the first circle
    obtain ⟨t, ht, hmin⟩ := Set.exists_min_image (L.toMap.side u) (swapMap L.toMap).dist
      (Set.toFinite _) ⟨u, .refl⟩
    by_cases hm : L.toMap.marked t
    · exact ⟨L, _, _, _, u, v, hL, hs, t, ht, hm⟩
    obtain ⟨a, h, hta, hda, z, hz, hzd⟩ := exists_canPush (hP.isCovered_swap hL) hm
    have honI := hs.onI_of_mem_side ht
    have hnear : ∀ x, (swapMap L.toMap).dist x < (swapMap L.toMap).dist t → ¬ inside x :=
      fun x hx hin => by
        obtain ⟨y, hy, hxy⟩ := hs.exists_side x hin
        have := hmin y hy
        have := SameFace.dist_eq (M := swapMap L.toMap) (sameFace_swapMap.2 hxy)
        omega
    have ha := hnear _ hda
    have hend : ∀ y ∈ L.toMap.side u, a ≠ y ∧ a ≠ L.toMap.sA y := fun y hy => by
      have h₁ := hmin _ (Relation.ReflTransGen.trans hy (fA_mem_side y))
      refine ⟨fun e => by rw [e] at hda; omega, fun e => ?_⟩
      have h₂ := SameFace.dist_eq (M := swapMap L.toMap)
        (sameFace_swapMap.2 (sameFace_sA (L.toMap.fA y)))
      rw [e, ← L.toMap.sA_fA] at hda
      omega
    have htI : ¬ inside t := fun hx => by
      rcases hs.beyond a ((hs.inside_iff hta).1 hx) with h | h | h | h | h
      exacts [ha h, (hend u .refl).1 h, (hend u .refl).2 h, (hend v hs.mem_side).1 h,
        (hend v hs.mem_side).2 h]
    have htB : ¬ inside (L.toMap.fB t) := fun hx =>
      (hs.onI_or_onJ _ hx).elim (hs.not_onI_fB t honI).1 (hs.not_onI_fB t honI).2
    exact ih (hP.poke hL hs.toIsStrip h hta (hP.free hL t (.inl honI)) fun hx => absurd hx ha)
      (hs.poke h hta htI htB ha) (.inr z)
      (Relation.ReflTransGen.trans (inl_mem_side h ht) hz)
      (hzd.trans_le ((hmin t₀ ht₀).trans (Nat.le_of_lt_succ hd₀)))

end FurtherProofs.BorderedSlides
