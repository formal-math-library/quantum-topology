/-
Webs stretched sideways.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Webs stretched sideways

Stretching a web by a positive factor along the first coordinate divides the tilt of its sweeps
by that factor and keeps their events.

## Main definitions

* `GlFoam.PlaneWeb.stretch`: the stretched web.

## Main results

* `GlFoam.PlaneWeb.HasSweep.stretch`: its sweeps.
-/

namespace GlFoam

namespace PlaneWeb

/-- The map that multiplies the first coordinate. -/
def stretchMap (a : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (a • LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)

/-- The values of the map. -/
@[simp]
theorem stretchMap_apply (a : ℝ) (p : ℝ × ℝ) : stretchMap a p = (a * p.1, p.2) := rfl

/-- The map is injective for a factor other than zero. -/
theorem stretchMap_injective {a : ℝ} (ha : a ≠ 0) : Function.Injective (stretchMap a) :=
  fun p q h => by
    simp only [stretchMap_apply, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ ha h.1) h.2

variable (Γ : PlaneWeb)

open Classical in
/-- The web stretched along the first coordinate. -/
noncomputable def stretch {a : ℝ} (ha : a ≠ 0) : PlaneWeb where
  numEdges := Γ.numEdges
  tail e := stretchMap a (Γ.tail e)
  head e := stretchMap a (Γ.head e)
  thickness := Γ.thickness
  thickness_pos := Γ.thickness_pos
  tail_ne_head e := (stretchMap_injective ha).ne (Γ.tail_ne_head e)
  meet e e' hne := by
    have h := Set.image_mono (f := stretchMap a) (Γ.meet e e' hne)
    rw [Set.image_inter (stretchMap_injective ha), Set.image_inter (stretchMap_injective ha),
      Set.image_pair, Set.image_pair] at h
    refine fun z hz => h ?_
    have key : ∀ x y, stretchMap a '' segment ℝ x y = segment ℝ (stretchMap a x) (stretchMap a y) :=
      fun x y => image_segment ℝ (stretchMap a).toAffineMap x y
    rw [← key, ← key] at hz
    exact hz
  degree p hp := by
    obtain ⟨q, rfl, hq⟩ : ∃ q, stretchMap a q = p ∧ q ∈ Set.range Γ.tail ∪ Set.range Γ.head := by
      rcases hp with ⟨e, rfl⟩ | ⟨e, rfl⟩
      exacts [⟨_, rfl, Or.inl ⟨e, rfl⟩⟩, ⟨_, rfl, Or.inr ⟨e, rfl⟩⟩]
    have := Γ.degree q hq
    simpa only [(stretchMap_injective ha).eq_iff] using this
  flow p := by
    by_cases hp : ∃ q, stretchMap a q = p
    · obtain ⟨q, rfl⟩ := hp
      have := Γ.flow q
      simpa only [(stretchMap_injective ha).eq_iff] using this
    · simp only [not_exists] at hp
      simp [-stretchMap_apply, hp]

variable {Γ}

/-- The height of a stretched point. -/
theorem level_stretchMap (ε a : ℝ) (p : ℝ × ℝ) :
    level ε (stretchMap a p) = level (ε * a) p := by
  simp [level, mul_assoc]

/-- A sweep of a web gives one of the stretched web, with the same events. -/
theorem HasSweep.stretch {a ε : ℝ} {es : List SliceEvent} (ha : 0 < a)
    (h : Γ.HasSweep (ε * a) es) : (Γ.stretch ha.ne').HasSweep ε es := by
  classical
  obtain ⟨hs, pts, hmem, hpair, hev⟩ := h
  set S := stretchMap a with hS
  have hinj := stretchMap_injective ha.ne'
  have hl : ∀ p, level ε (S p) = level (ε * a) p := level_stretchMap ε a
  have hpts : ∀ p, p ∈ (Γ.stretch ha.ne').points ↔ ∃ q ∈ Γ.points, S q = p := by
    intro p
    simp only [mem_points_iff]
    constructor
    · rintro ⟨e, rfl | rfl⟩
      exacts [⟨_, ⟨e, Or.inl rfl⟩, rfl⟩, ⟨_, ⟨e, Or.inr rfl⟩, rfl⟩]
    · rintro ⟨q, ⟨e, rfl | rfl⟩, rfl⟩
      exacts [⟨e, Or.inl rfl⟩, ⟨e, Or.inr rfl⟩]
  have htail : ∀ e, (Γ.stretch ha.ne').tail e = S (Γ.tail e) := fun _ => rfl
  have hhead : ∀ e, (Γ.stretch ha.ne').head e = S (Γ.head e) := fun _ => rfl
  have hw : ∀ e, (Γ.stretch ha.ne').signedThickness ε e = Γ.signedThickness (ε * a) e := by
    intro e
    simp only [signedThickness, htail, hhead, hl]
    rfl
  have hslope : ∀ e, (Γ.stretch ha.ne').slope ε e = a * Γ.slope (ε * a) e := by
    intro e
    simp only [slope, htail, hhead, hl]
    simp only [hS, stretchMap_apply]
    ring
  have habs : ∀ c e, (Γ.stretch ha.ne').abscissa ε c e = a * Γ.abscissa (ε * a) c e := by
    intro c e
    simp only [abscissa, hslope, htail, hl]
    simp only [hS, stretchMap_apply]
    ring
  have hup : ∀ q, (Γ.stretch ha.ne').upperEnds ε (S q) = Γ.upperEnds (ε * a) q := by
    intro q
    ext e
    rw [mem_upperEnds, htail, hhead, hinj.eq_iff, hinj.eq_iff, hl, hl, hl]
    exact mem_upperEnds.symm
  have hlow : ∀ q, (Γ.stretch ha.ne').lowerEnds ε (S q) = Γ.lowerEnds (ε * a) q := by
    intro q
    ext e
    rw [mem_lowerEnds, htail, hhead, hinj.eq_iff, hinj.eq_iff, hl, hl, hl]
    exact mem_lowerEnds.symm
  have hbef : ∀ q, (Γ.stretch ha.ne').strandsBefore ε (S q) = Γ.strandsBefore (ε * a) q := by
    intro q
    ext e
    rw [strandsBefore, strandsBefore, Finset.mem_filter, mem_crossing, htail, hhead, hl, hl, hl,
      habs]
    refine Iff.trans ?_ (Finset.mem_filter.trans (and_congr_left' mem_crossing)).symm
    exact and_congr_right' (mul_lt_mul_iff_right₀ ha)
  have hev' : ∀ q, (Γ.stretch ha.ne').eventAt ε (S q) = Γ.eventAt (ε * a) q := by
    intro q
    have hbefore : (Γ.stretch ha.ne').heightBefore ε (S q) = Γ.heightBefore (ε * a) q := by
      simp only [heightBefore, hbef, hw]
      rfl
    have habove : (Γ.stretch ha.ne').heightAbove ε (S q) = Γ.heightAbove (ε * a) q := by
      rw [heightAbove, heightAbove, hbefore]
      refine congrArg _ (Finset.sum_congr (Finset.ext fun e => ?_) fun e _ => hw e)
      refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
      refine and_congr (by rw [hup]) ?_
      rw [hup]
      refine forall₂_congr fun e' _ => ?_
      rw [hslope, hslope]
      exact mul_le_mul_iff_right₀ ha
    simp only [eventAt, hup, hlow, hbef, habove]
    rfl
  refine ⟨⟨?_, fun p => ?_, fun p => ?_⟩, pts.map S, fun p => ?_, ?_, ?_⟩
  · intro p hp p' hp' he
    obtain ⟨q, hq, rfl⟩ := (hpts p).1 hp
    obtain ⟨q', hq', rfl⟩ := (hpts p').1 hp'
    rw [hl, hl] at he
    rw [hs.injOn hq hq' he]
  · by_cases hp : ∃ q, S q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [hup]
      exact hs.upper q
    · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e he => hp ?_)]
      · omega
      · rcases mem_upperEnds.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact ⟨_, h1⟩
  · by_cases hp : ∃ q, S q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [hlow]
      exact hs.lower q
    · rw [Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun e he => hp ?_)]
      · omega
      · rcases mem_lowerEnds.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact ⟨_, h1⟩
  · rw [List.mem_map, hpts]
    exact exists_congr fun q => and_congr_left fun _ => hmem q
  · exact List.pairwise_map.2 (hpair.imp fun hlt => by rwa [hl, hl])
  · rw [List.filterMap_map, ← hev]
    exact List.filterMap_congr fun q _ => hev' q

end PlaneWeb

end GlFoam
