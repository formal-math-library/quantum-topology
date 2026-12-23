/-
The parts of a dotted surface below and above a level.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Category

/-!
# Cutting a dotted surface at a level

Two dotted surfaces that agree near some level may be glued along this level: the lower part of the
first is continued by the upper part of the second.  So a dotted surface which near some level is
the cylinder over a curve has a part below this level, continued upwards by the cylinder, and a
part above, continued downwards, and is their composition.

## Main results

* `FurtherNotions.AnnularCobordism.DottedSurface.exists_glue`: gluing along a level.
* `FurtherNotions.AnnularCobordism.DottedSurface.exists_parts`: the two parts.
-/

open Set TopologicalSpace Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C C' D E E' : Curve M} {k : Type*} [CommRing k]

namespace DottedSurface

/-- **Gluing along a level.**  If two dotted surfaces agree near the level `c`, there is a dotted
surface that is the first one below this level and the second one above. -/
theorem exists_glue (X : DottedSurface C E') (Y : DottedSurface C' E) {c δ : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) (hδ : 0 < δ)
    (h : ∀ z t, c - δ < t → t < c + δ → ((z, t) ∈ X.carrier ↔ (z, t) ∈ Y.carrier)) :
    ∃ Z : DottedSurface C E,
      (∀ z t, t < c + δ → ((z, t) ∈ Z.carrier ↔ (z, t) ∈ X.carrier)) ∧
      (∀ z t, c - δ < t → ((z, t) ∈ Z.carrier ↔ (z, t) ∈ Y.carrier)) ∧
      Z.dots = {p ∈ X.dots | p.2 < c} ∪ {p ∈ Y.dots | c < p.2} := by
  set F : Set (ℂ × ℝ) := {p | p.2 ≤ c ∧ p ∈ X.carrier ∨ c ≤ p.2 ∧ p ∈ Y.carrier}
  have h1 : ∀ z t, t < c + δ → ((z, t) ∈ F ↔ (z, t) ∈ X.carrier) := fun z t ht => by
    rcases lt_trichotomy t c with hc | rfl | hc
    · simp [F, hc.le, hc.not_ge]
    · simp [F, h z t (by linarith) ht]
    · simp [F, hc.le, hc.not_ge, h z t (by linarith) ht]
  have h2 : ∀ z t, c - δ < t → ((z, t) ∈ F ↔ (z, t) ∈ Y.carrier) := fun z t ht => by
    rcases lt_or_ge c t with hc | hc
    · simp [F, hc.le, hc.not_ge]
    · rw [h1 z t (by linarith), h z t ht (by linarith)]
  refine ⟨{
    carrier := F
    dots := {p ∈ X.dots | p.2 < c} ∪ {p ∈ Y.dots | c < p.2}
    isClosed := ((isClosed_le continuous_snd continuous_const).inter X.isClosed).union
      ((isClosed_le continuous_const continuous_snd).inter Y.isClosed)
    isSurfaceAt := fun p hp => ?_
    exists_isCompact := ?_
    exists_collar := ?_
    finite_dots := (X.finite_dots.subset (sep_subset _ _)).union
      (Y.finite_dots.subset (sep_subset _ _))
    dots_subset := ?_ }, h1, h2, rfl⟩
  · rcases lt_or_ge p.2 (c + δ) with hp' | hp'
    · exact (X.isSurfaceAt p ((h1 p.1 p.2 hp').1 hp)).congr
        (isOpen_lt continuous_snd continuous_const) hp' fun q hq => h1 q.1 q.2 hq
    · have hp' : c - δ < p.2 := by linarith
      exact (Y.isSurfaceAt p ((h2 p.1 p.2 hp').1 hp)).congr
        (isOpen_lt continuous_const continuous_snd) hp' fun q hq => h2 q.1 q.2 hq
  · obtain ⟨K, hK, hKM, hX⟩ := X.exists_isCompact
    obtain ⟨L, hL, hLM, hY⟩ := Y.exists_isCompact
    refine ⟨K ∪ L, hK.union hL, union_subset hKM hLM, ?_⟩
    rintro p (⟨-, hp⟩ | ⟨-, hp⟩)
    exacts [⟨Or.inl (hX hp).1, mem_univ _⟩, ⟨Or.inr (hY hp).1, mem_univ _⟩]
  · obtain ⟨ε, hε, hX⟩ := X.exists_collar
    obtain ⟨ε', hε', hY⟩ := Y.exists_collar
    have h3 := (min_le_left (min ε ε') (min c (1 - c))).trans (min_le_left _ _)
    have h4 := (min_le_left (min ε ε') (min c (1 - c))).trans (min_le_right _ _)
    have h5 := (min_le_right (min ε ε') (min c (1 - c))).trans (min_le_left _ _)
    have h6 := (min_le_right (min ε ε') (min c (1 - c))).trans (min_le_right _ _)
    exact ⟨min (min ε ε') (min c (1 - c)), lt_min (lt_min hε hε') (lt_min hc0 (sub_pos.2 hc1)),
      fun z t => ⟨fun ht => (h1 z t (by linarith)).trans ((hX z t).1 (by linarith)),
        fun ht => (h2 z t (by linarith)).trans ((hY z t).2 (by linarith))⟩⟩
  · rintro p (⟨hp, hpc⟩ | ⟨hp, hpc⟩)
    exacts [⟨Or.inl ⟨hpc.le, (X.dots_subset hp).1⟩, (X.dots_subset hp).2⟩,
      ⟨Or.inr ⟨hpc.le, (Y.dots_subset hp).1⟩, (Y.dots_subset hp).2⟩]

/-- **Cutting at a level.**  A surface which near the level `c` is the cylinder over `D`, with no
dot on this level, is the composition of its parts below and above. -/
theorem exists_parts (X : DottedSurface C E) (D : Curve M) {c δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hδ : 0 < δ)
    (h : ∀ z t, c - δ < t → t < c + δ → ((z, t) ∈ X.carrier ↔ z ∈ D.carrier))
    (hP : ∀ p ∈ X.dots, p.2 ≠ c) :
    ∃ (W : DottedSurface C D) (V : DottedSurface D E),
      (∀ z t, t < c + δ → ((z, t) ∈ W.carrier ↔ (z, t) ∈ X.carrier)) ∧
      (∀ z t, c - δ < t → ((z, t) ∈ W.carrier ↔ z ∈ D.carrier)) ∧
      W.dots = {p ∈ X.dots | p.2 < c} ∧
      (∀ z t, c - δ < t → ((z, t) ∈ V.carrier ↔ (z, t) ∈ X.carrier)) ∧
      (∀ z t, t < c + δ → ((z, t) ∈ V.carrier ↔ z ∈ D.carrier)) ∧
      V.dots = {p ∈ X.dots | c < p.2} ∧ cls k (W.stack V) = cls k X := by
  have hD : ∀ z t, (z, t) ∈ (cylinder D).carrier ↔ z ∈ D.carrier := fun z t => by simp [cylinder]
  obtain ⟨W, hW, hW', hWP⟩ := X.exists_glue (cylinder D) hc0 hc1 hδ fun z t h1 h2 =>
    (h z t h1 h2).trans (hD z t).symm
  obtain ⟨V, hV, hV', hVP⟩ := (cylinder D).exists_glue X hc0 hc1 hδ fun z t h1 h2 =>
    (hD z t).trans (h z t h1 h2).symm
  have hWP : W.dots = {p ∈ X.dots | p.2 < c} := by simpa [cylinder] using hWP
  have hVP : V.dots = {p ∈ X.dots | c < p.2} := by simpa [cylinder] using hVP
  refine ⟨W, V, hW, fun z t ht => (hW' z t ht).trans (hD z t), hWP, hV',
    fun z t ht => (hV z t ht).trans (hD z t), hVP, cls_stack_eq hc0 hc1 hδ hW
      (fun z t ht => (hW' z t ht).trans (hD z t)) hV' (fun z t ht => (hV z t ht).trans (hD z t))
      ?_ ?_ ?_⟩
  · rw [hWP, hVP]
    ext p
    exact ⟨fun hp => (hP p hp).lt_or_gt.imp (⟨hp, ·⟩) (⟨hp, ·⟩), fun hp => hp.elim (·.1) (·.1)⟩
  · rw [hWP]
    exact fun p hp => hp.2
  · rw [hVP]
    exact fun p hp => hp.2

end DottedSurface

end FurtherNotions.AnnularCobordism
