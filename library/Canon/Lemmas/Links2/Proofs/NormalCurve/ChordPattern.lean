/-
Chord patterns of an ideal triangulation: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Surface.NormalRealisation.Defs
import Canon.Published2.NormalCurve.Arcs

/-!
# Chord patterns

The proofs give a chord by its face, the two sides which it joins and the parameters of its ends,
and they record for every end the end to which it is glued.  The official notion gives a chord by
its face and the two end points.  Both describe the same finite families of straight chords.

## Main result

* `Published2.Links.NormalCurve.isChordPattern_iff`
-/

open Set Surface

namespace Published2.Links.NormalCurve

variable {S : Type*} [TopologicalSpace S] {F E P : Type*} {T : Surface.IdealTriangulation S F E}
  {f : P → F} {x : P → Fin 2 → idealTriangle}

/-- The number of an end of a chord. -/
def endIndex (β : Bool) : Fin 2 := bif β then 1 else 0

/-- Both ends of a chord have a number. -/
theorem surjective_endIndex : Function.Surjective endIndex := fun i => by
  fin_cases i
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]

/-- The two ends of a chord have different numbers. -/
theorem injective_endIndex : Function.Injective endIndex := fun β γ h => by
  cases β <;> cases γ <;> simp [endIndex] at h ⊢

/-- **Chord patterns.**  A family of chords, given by their faces and end points, is an official
chord pattern exactly when it is finite and a chord pattern of the proofs, for the sides on which
the ends lie, their parameters there, and some mating of the ends. -/
theorem isChordPattern_iff :
    Published2.NormalCurve.IsChordPattern T f x ↔ Finite P ∧ ∃ a b σ τ mate,
      T.IsChordPattern f a b σ τ mate ∧
        ∀ p, (x p 0 : Fin 3 → ℝ) = sideAt (a p) (σ p) ∧
          (x p 1 : Fin 3 → ℝ) = sideAt (b p) (τ p) := by
  constructor
  · intro h
    choose a b hab h0 h1 using h.exists_sides
    let e : P × Bool → (_ : F) × idealTriangle := fun q => ⟨f q.1, x q.1 (endIndex q.2)⟩
    have hz : ∀ q : P × Bool, (x q.1 (endIndex q.2) : Fin 3 → ℝ)
        ((IdealTriangulation.chordSide f a b q).2 + 2) = 0 := by
      rintro ⟨p, _ | _⟩
      exacts [h0 p, h1 p]
    have he : Function.Injective e := by
      rintro ⟨p, β⟩ ⟨p', β'⟩ hpp
      obtain ⟨hf, hx⟩ := Sigma.mk.inj_iff.1 hpp
      replace hx : x p (endIndex β) = x p' (endIndex β') := eq_of_heq hx
      obtain rfl : p = p' := by
        by_contra hne
        refine (h.disjoint_segment p p' hne hf).notMem_of_mem_left
          (a := (x p (endIndex β) : Fin 3 → ℝ)) ?_ (hx ▸ ?_)
        · cases β
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        · cases β'
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      have hs : ∀ {β β'}, x p (endIndex β) = x p (endIndex β') → β = false → β' ≠ true := by
        rintro _ _ hx rfl rfl
        exact hab p (side_unique (x p 0).2 (h0 p) (hx ▸ h1 p))
      cases β <;> cases β' <;>
        first | rfl | exact absurd rfl (hs hx rfl) | exact absurd rfl (hs hx.symm rfl)
    have hmate : ∀ q : P × Bool, ∃ q', q' ≠ q ∧
        T.faceMap (e q').1 (e q').2 = T.faceMap (e q).1 (e q).2 := by
      rintro ⟨p, β⟩
      obtain ⟨j, c, hne, hj⟩ := h.exists_mate p (endIndex β)
      obtain ⟨γ, rfl⟩ := surjective_endIndex c
      exact ⟨(j, γ), fun h => hne (congrArg (fun q : P × Bool => (q.1, endIndex q.2)) h), hj⟩
    choose mate hne hm using hmate
    let σ : P → ℝ := fun p => (x p 0 : Fin 3 → ℝ) (a p + 1)
    let τ : P → ℝ := fun p => (x p 1 : Fin 3 → ℝ) (b p + 1)
    have hpar : ∀ q, IdealTriangulation.chordParam σ τ q =
        ((e q).2 : Fin 3 → ℝ) ((IdealTriangulation.chordSide f a b q).2 + 1) := by
      rintro ⟨p, _ | _⟩ <;> rfl
    have hpt : ∀ q, ((e q).2 : Fin 3 → ℝ) = sideAt (IdealTriangulation.chordSide f a b q).2
        (IdealTriangulation.chordParam σ τ q) := fun q =>
      (eq_sideAt (e q).2.2 (hz q)).trans (by rw [hpar])
    have hglue : ∀ q, IdealTriangulation.chordSide f a b (mate q) ≠
          IdealTriangulation.chordSide f a b q ∧
        T.side (IdealTriangulation.chordSide f a b (mate q)).1
          (IdealTriangulation.chordSide f a b (mate q)).2 =
          T.side (IdealTriangulation.chordSide f a b q).1
            (IdealTriangulation.chordSide f a b q).2 ∧
        IdealTriangulation.chordParam σ τ (mate q) =
          1 - IdealTriangulation.chordParam σ τ q := by
      intro q
      rcases T.faceMap_eq_faceMap_iff.1 (hm q) with ⟨h1, h2⟩ | ⟨k, l, hkl, hs, hk, hl, h1, h2⟩
      · exact absurd (he (Sigma.ext h1 (heq_of_eq h2))) (hne q)
      · obtain rfl := side_unique (e (mate q)).2.2 (hz (mate q)) hk
        obtain rfl := side_unique (e q).2.2 (hz q) hl
        refine ⟨hkl, hs, ?_⟩
        rw [hpar, hpar]
        have := idealTriangle_sum (e q).2.2 (IdealTriangulation.chordSide f a b q).2
        rw [hz q] at this
        linarith
    refine ⟨h.finite, a, b, σ, τ, mate, ⟨hab, fun q => ?_, fun p p' hp hf => ?_, fun q => ?_,
      fun q => (hglue q).1, fun q => (hglue q).2.1, fun q => (hglue q).2.2, fun q q' hs hp => ?_⟩,
      fun p => ⟨hpt (p, false), hpt (p, true)⟩⟩
    · rw [hpar]
      exact ⟨(idealTriangle_pos_of_side (e q).2.2 (hz q)).2, idealTriangle_lt_one (e q).2.2 _⟩
    · have e0 : ∀ p, (x p 0 : Fin 3 → ℝ) = sideAt (a p) (σ p) := fun p => hpt (p, false)
      have e1 : ∀ p, (x p 1 : Fin 3 → ℝ) = sideAt (b p) (τ p) := fun p => hpt (p, true)
      have := h.disjoint_segment p p' hp hf
      rwa [e0, e1, e0, e1] at this
    · rcases T.preimage_le_two (hm q).symm (hm (mate q)).symm with h | h | h
      exacts [absurd (he h).symm (hne q), absurd (he h).symm (hne (mate q)), (he h).symm]
    · refine he (Sigma.ext (Prod.ext_iff.1 hs).1 (heq_of_eq (Subtype.ext ?_)))
      rw [hpt, hpt, hs, hp]
  · rintro ⟨hfin, a, b, σ, τ, mate, h, hx⟩
    have hpt : ∀ q : P × Bool, (x q.1 (endIndex q.2) : Fin 3 → ℝ) =
        sideAt (IdealTriangulation.chordSide f a b q).2 (IdealTriangulation.chordParam σ τ q) := by
      rintro ⟨p, _ | _⟩
      exacts [(hx p).1, (hx p).2]
    refine ⟨hfin, fun p => ⟨a p, b p, h.side_ne p, ?_, ?_⟩, fun p p' hne hf => ?_, fun p c => ?_⟩
    · rw [(hx p).1, sideAt_add_two]
    · rw [(hx p).2, sideAt_add_two]
    · rw [(hx p).1, (hx p).2, (hx p').1, (hx p').2]
      exact h.disjoint p p' hne hf
    · obtain ⟨β, rfl⟩ := surjective_endIndex c
      have hside : ∀ q : P × Bool, T.IsSidePoint (f q.1) (IdealTriangulation.chordSide f a b q).2
          (IdealTriangulation.chordParam σ τ q) (T.faceMap (f q.1) (x q.1 (endIndex q.2))) :=
        fun q => ⟨_, by rw [hpt, sideAt_add_two], by rw [hpt, sideAt_add_one], rfl⟩
      refine ⟨(mate (p, β)).1, endIndex (mate (p, β)).2, fun he => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        exact h.chordSide_mate_ne (p, β)
          (congrArg _ (Prod.ext h1 (injective_endIndex h2) : mate (p, β) = (p, β)))
      · have := (hside (p, β)).opposite (h.chordSide_mate_ne (p, β)).symm (h.side_mate (p, β)).symm
        rw [← h.chordParam_mate] at this
        exact (hside (mate (p, β))).eq this

end Published2.Links.NormalCurve
