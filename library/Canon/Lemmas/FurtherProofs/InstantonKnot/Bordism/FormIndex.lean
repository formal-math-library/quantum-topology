/-
The index of real one-forms on bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LongNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Shift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.JoinedIndex

/-!
# The index of real one-forms on bordisms

The operator `(d*, d⁺)` on the real one-forms of a bordism has an index for small weights.  It does
not depend on the metric.  If a bordism is cut in two, its index is the sum of those of its parts.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.exists_hasFormIndex`: the index exists.
* `FurtherProofs.InstantonKnot.Bordism.IsComposite.hasFormIndex_add`: composites.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

/-- **The index of real one-forms exists** and does not depend on the metric. -/
theorem exists_hasFormIndex {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} (X : Bordism N N') : ∃ k, X.HasFormIndex k := by
  let := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  obtain ⟨m₀⟩ := X.nonempty_model
  obtain ⟨k, hk⟩ := m₀.ends.isEndSystem.exists_hasFormIndex
  refine ⟨k, fun m => hk.congr m₀.ends.isEndSystem m.ends.isEndSystem ?_ ?_⟩
  · have h := (m.agreesAlong.symm.trans m₀.agreesAlong).isPositive
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h
  rintro (i | k)
  · obtain ⟨r, hr⟩ := m.exists_incoming i
    obtain ⟨r', hr'⟩ := m₀.exists_incoming i
    refine ⟨max (max r r') 0, _, (m₀.endAt (.inl i)).isIdentification,
      fun p (hp : _ < -1 * p.1) => ?_⟩
    simp only [max_lt_iff] at hp
    exact ⟨((m₀.endAt (.inl i)).mem_source_map p).2 hp.2,
      (hr' p (by linarith)).trans (hr p (by linarith)).symm⟩
  · obtain ⟨r, hr⟩ := m.exists_outgoing k
    obtain ⟨r', hr'⟩ := m₀.exists_outgoing k
    refine ⟨max (max r r') 0, _, (m₀.endAt (.inr k)).isIdentification,
      fun p (hp : _ < 1 * p.1) => ?_⟩
    simp only [max_lt_iff] at hp
    exact ⟨((m₀.endAt (.inr k)).mem_source_map p).2 hp.2,
      (hr' p (by linarith)).trans (hr p (by linarith)).symm⟩

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}

/-- **The index of a composite** is the sum of those of its parts. -/
theorem IsComposite.hasFormIndex_add [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
    [IsEmpty η'] [Nonempty L.Space] [Nonempty R.Space] {left right c c'}
    (h : X.IsComposite L R left right c c') {k k' : ℤ} (hL : L.HasFormIndex k)
    (hR : R.HasFormIndex k') : X.HasFormIndex (k + k') := by
  let := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  let := borel L.Space
  have : BorelSpace L.Space := ⟨rfl⟩
  let := borel R.Space
  have : BorelSpace R.Space := ⟨rfl⟩
  obtain ⟨m₁⟩ := L.nonempty_model
  obtain ⟨m₂⟩ := R.nonempty_model
  intro m
  have h1 {e} {f : ℝ × (Sum.elim (slice N₁ N₁') (slice N₂ N₂') e).Slice → X.Space} (r : ℝ)
      (hf : ∀ p, r < Sum.elim (endSign ι₁ κ₁) (endSign ι₂ κ₂) e * p.1 →
        0 < Sum.elim (endSign ι₁ κ₁) (endSign ι₂ κ₂) e * p.1 → (m.outerEnds.endAt e).map p = f p) :
      ∃ (r : ℝ) (j : OpenPartialHomeomorph (ℝ × _) X.Space),
        (Sum.elim (slice N₁ N₁') (slice N₂ N₂') e).frame.cylinder.IsIdentification m.frame j ∧
          ∀ p, r < Sum.elim (endSign ι₁ κ₁) (endSign ι₂ κ₂) e * p.1 → p ∈ j.source ∧ j p = f p :=
    ⟨max r 0, _, (m.outerEnds.endAt e).isIdentification.toIsIdentification, fun p hp =>
      ⟨((m.outerEnds.endAt e).mem_source_map p).2 (max_lt_iff.1 hp).2,
        hf p (max_lt_iff.1 hp).1 (max_lt_iff.1 hp).2⟩⟩
  refine (h.isJoin m₁ m₂).hasFormIndex_add
    ((hL m₁).of_isEndSystem m₁.ends.isEndSystem m₁.leftEnds.isEndSystem)
    ((hR m₂).of_isEndSystem m₂.ends.isEndSystem m₂.rightEnds.isEndSystem)
    m.agreesAlong.isPositive m.ends.isEndSystem ?_ ?_
  · rintro (i | k)
    · obtain ⟨r, hr⟩ := m.exists_incoming (.inl i)
      obtain ⟨r', hr'⟩ := m₁.exists_incoming (.inl i)
      exact h1 (e := .inl (.inl i)) (max r r') fun p (hp : _ < -1 * p.1) (hp0 : 0 < -1 * p.1) =>
        (hr p (by linarith [le_max_left r r'])).trans ((h.incoming_inl i p (by linarith)).trans
          (congrArg left (hr' p (by linarith [le_max_right r r'])).symm))
    · obtain ⟨r, hr⟩ := m.exists_outgoing (.inl k)
      obtain ⟨r', hr'⟩ := m₁.exists_outgoing (.inl k)
      exact h1 (e := .inl (.inr k)) (max r r') fun p (hp : _ < 1 * p.1) (hp0 : 0 < 1 * p.1) =>
        (hr p (by linarith [le_max_left r r'])).trans ((h.outgoing_inl k p (by linarith)).trans
          (congrArg left (hr' p (by linarith [le_max_right r r'])).symm))
  · rintro (i | k)
    · obtain ⟨r, hr⟩ := m.exists_incoming (.inr i)
      obtain ⟨r', hr'⟩ := m₂.exists_incoming (.inl i)
      exact h1 (e := .inr (.inl i)) (max r r') fun p (hp : _ < -1 * p.1) (hp0 : 0 < -1 * p.1) =>
        (hr p (by linarith [le_max_left r r'])).trans ((h.incoming_inr i p (by linarith)).trans
          (congrArg right (hr' p (by linarith [le_max_right r r'])).symm))
    · obtain ⟨r, hr⟩ := m.exists_outgoing (.inr k)
      obtain ⟨r', hr'⟩ := m₂.exists_outgoing (.inl k)
      exact h1 (e := .inr (.inr k)) (max r r') fun p (hp : _ < 1 * p.1) (hp0 : 0 < 1 * p.1) =>
        (hr p (by linarith [le_max_left r r'])).trans ((h.outgoing_inr k p (by linarith)).trans
          (congrArg right (hr' p (by linarith [le_max_right r r'])).symm))

end FurtherProofs.InstantonKnot.Bordism
