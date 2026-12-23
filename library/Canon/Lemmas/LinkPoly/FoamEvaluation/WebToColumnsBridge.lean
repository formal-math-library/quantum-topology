/-
Webs with the same events.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsMatching
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsStretch

/-!
# Webs with the same events

A property of webs that is kept by subdivisions and by moves of the points that respect the levels
and their orders holds of a web exactly when it holds of any other web with the same sweep events.

## Main definitions

* `GlFoam.PlaneWeb.IsTraceInvariant`: a property kept by subdivisions and such moves.

## Main results

* `GlFoam.PlaneWeb.IsTraceInvariant.iff_of_hasSweep`: it depends on the events only.
-/

namespace GlFoam

namespace PlaneWeb

/-- The property is kept by subdivisions, and by maps of the end points of a web whose segments
join consecutive levels that keep segments, thicknesses, levels and the order on every level. -/
structure IsTraceInvariant (P : PlaneWeb → Prop) : Prop where
  /-- A subdivision keeps the property. -/
  subdivision : ∀ {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges},
    IsSubdivision Γ Γ' parent → (P Γ ↔ P Γ')
  /-- A move that respects levels keeps the property. -/
  move : ∀ {Γ Γ' : PlaneWeb} (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges) (f : ℝ × ℝ → ℝ × ℝ) (ε : ℝ),
    (∀ e, Γ'.tail (σ e) = f (Γ.tail e)) → (∀ e, Γ'.head (σ e) = f (Γ.head e)) →
    (∀ e, Γ'.thickness (σ e) = Γ.thickness e) →
    (∀ e, level ε (Γ.tail e) ≠ level ε (Γ.head e)) →
    (∀ e, ∀ p ∈ Γ.points, ¬(level ε (Γ.tail e) < level ε p ∧ level ε p < level ε (Γ.head e) ∨
      level ε (Γ.head e) < level ε p ∧ level ε p < level ε (Γ.tail e))) →
    (∀ p ∈ Γ.points, ∀ q ∈ Γ.points,
      (level ε p < level ε q ↔ level ε (f p) < level ε (f q)) ∧
        (level ε p = level ε q → (p.1 < q.1 ↔ (f p).1 < (f q).1))) →
    (P Γ ↔ P Γ')

namespace IsTraceInvariant

variable {P : PlaneWeb → Prop} {Γ Γ' : PlaneWeb} {es : List SliceEvent}

/-- Two webs that are swept by one height through the same events share the property. -/
theorem iff_of_hasSweep (hP : IsTraceInvariant P) {ε : ℝ} (h : Γ.HasSweep ε es)
    (h' : Γ'.HasSweep ε es) : P Γ ↔ P Γ' := by
  obtain ⟨Lev, Lev', K, hL, hL'⟩ := exists_common_leveling h h'
  obtain ⟨σ, f, ht, hh, hth, hord⟩ := exists_cut_matching h.1 h'.1 hL hL'
  refine (hP.subdivision (isSubdivision_cut h.1 hL.toIsCutting)).trans (Iff.trans ?_
    (hP.subdivision (isSubdivision_cut h'.1 hL'.toIsCutting)).symm)
  refine hP.move σ f ε ht hh hth (fun e => ?_)
    (fun e p hp => cut_consecutive h.1 hL.toIsCutting e hp) hord
  have hlt := hL.level_lt (Nat.lt_succ_self ((Γ.cutPiece ε Lev e).1.2 : ℕ))
    (by omega)
  show level ε (Γ.pieceStart ε _) ≠ level ε (Γ.pieceFinish ε _)
  unfold pieceStart pieceFinish
  split_ifs <;> simp only [level_pointAt]
  exacts [hlt.ne, hlt.ne']

/-- A web that is swept with a positive tilt and one that is swept with all small positive tilts
share the property if their events are the same. -/
theorem iff_of_hasSweep_small (hP : IsTraceInvariant P) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : Γ.HasSweep ε es) (h' : ∀ η, 0 < η → η < δ → Γ'.HasSweep η es) : P Γ ↔ P Γ' := by
  set a := δ / (2 * ε) with ha
  have ha0 : 0 < a := div_pos hδ (mul_pos zero_lt_two hε)
  have hεa : ε * a = δ / 2 := by
    rw [ha]
    field_simp
  set η := min (δ / 2) (δ / (2 * a)) with hη
  have hη0 : 0 < η := lt_min (div_pos hδ zero_lt_two) (div_pos hδ (mul_pos zero_lt_two ha0))
  have hηa : η * a < δ := by
    have h1 : η * a ≤ δ / (2 * a) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha0.le
    have h2 : δ / (2 * a) * a = δ / 2 := by field_simp
    linarith
  refine (hP.iff_of_hasSweep h ((h' _ (by rw [hεa]; linarith) (by rw [hεa]; linarith)).stretch
    ha0)).trans (hP.iff_of_hasSweep ((h' _ (mul_pos hη0 ha0) hηa).stretch ha0)
      (h' η hη0 ?_))
  linarith [min_le_left (δ / 2) (δ / (2 * a))]

end IsTraceInvariant

end PlaneWeb

end GlFoam
