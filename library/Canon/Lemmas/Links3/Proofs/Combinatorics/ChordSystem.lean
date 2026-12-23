import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Lemmas.NormalSurfaces.Knottedness.FaceWalk
import Mathlib.Data.Finset.Sort

/-!
# Chord systems and crossingless matchings

A system of non-crossing chords between positions on a line is a crossingless matching of its
points, placed at increasing positions.

## Main statement

* `Published3.Links.ChordSystem.exists_chordSystem_iff`
-/

namespace Published3.Links.ChordSystem

open TemperleyLiebB

/-- No two arcs of a crossingless matching interlace. -/
theorem not_interlaced {n : ℕ} (a : KhovanovArc.Matching n) {i j : Fin (2 * n)}
    (h₁ : a.partner j < a.partner i) (h₂ : a.partner i < j) (h₃ : j < i) : False := by
  have hpos : ∀ k l : Fin (2 * n), k < l →
      boundaryPos (.inr l : Fin 0 ⊕ Fin (2 * n)) < boundaryPos (.inr k : Fin 0 ⊕ Fin (2 * n)) :=
    fun k l h => by
      have := l.2
      rw [Fin.lt_def] at h
      simp only [boundaryPos]
      omega
  refine a.2.2.2 (.inr i) (.inr j) (hpos _ _ h₃) ?_ ?_
  · rw [a.apply_inr]
    exact hpos _ _ h₂
  · rw [a.apply_inr, a.apply_inr]
    exact hpos _ _ h₁

/-- **Chord systems.** Points and their mates form a system of chords without crossings inside the
interval up to `L` exactly when they are the points of a crossingless matching and their partners,
placed at increasing positions in the interval. -/
theorem exists_chordSystem_iff {L : ℕ} (p : ℕ → Bool) (m : ℕ → ℕ) :
    (∃ W : NormalSurfaces.ChordSystem L, W.isPoint = p ∧ W.mate = m) ↔
      ∃ (n : ℕ) (e : Fin (2 * n) ↪o ℕ) (a : KhovanovArc.Matching n),
        (∀ i, 0 < e i ∧ e i < L) ∧ (∀ x, p x = true ↔ x ∈ Set.range e) ∧
          ∀ i, m (e i) = e (a.partner i) := by
  constructor
  · rintro ⟨W, rfl, rfl⟩
    let P := (Finset.range L).filter fun x => W.isPoint x = true
    have hP : ∀ {x}, x ∈ P ↔ W.isPoint x = true := fun {x} => by
      simpa [P] using fun h => (W.bounds x h).2
    have heven : Even P.card := by
      rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_involution (fun x _ => W.mate x)
        (fun _ _ => by simpa using CharTwo.add_self_eq_zero _)
        (fun x hx _ => W.mate_ne x (hP.1 hx)) (fun x hx => hP.2 (W.isPoint_mate x (hP.1 hx)))
        fun x hx => W.mate_mate x (hP.1 hx)
    obtain ⟨n, hn⟩ := heven.two_dvd
    let e := P.orderIsoOfFin hn
    have he : ∀ i, W.isPoint (e i) = true := fun i => hP.1 (e i).2
    let g (i : Fin (2 * n)) : Fin (2 * n) :=
      e.symm ⟨W.mate (e i), hP.2 (W.isPoint_mate _ (he i))⟩
    have hg : ∀ i, (e (g i) : ℕ) = W.mate (e i) := fun i => by simp [g]
    have hgg : ∀ i, g (g i) = i := fun i =>
      e.injective (Subtype.ext (by rw [hg, hg, W.mate_mate _ (he i)]))
    have hlt : ∀ {i j}, (e i : ℕ) < e j ↔ i < j := e.lt_iff_lt
    let a : KhovanovArc.Matching n := ⟨fun x => .inr (g (x.elim Fin.elim0 id)), by
      refine ⟨?_, ?_, ?_⟩
      · rintro (x | x)
        · exact x.elim0
        · exact congrArg _ (hgg x)
      · rintro (x | x)
        · exact x.elim0
        · intro h
          exact W.mate_ne _ (he x)
            (by rw [← hg]; exact congrArg _ (congrArg e (Sum.inr_injective h)))
      · rintro (x | x) (y | y) h₁ h₂ h₃
        · exact x.elim0
        · exact x.elim0
        · exact y.elim0
        have h₁' : y < x := by simp [boundaryPos] at h₁; omega
        have h₂' : g x < y := by simp [boundaryPos] at h₂; omega
        have h₃' : g y < g x := by simp [boundaryPos] at h₃; omega
        have := W.noncrossing (e (g y)) (e (g x)) (he _) (he _) (hlt.2 h₃')
          (by rw [← hg, hgg]; exact hlt.2 h₂')
        rw [← hg, ← hg, hgg, hgg] at this
        exact lt_asymm (hlt.1 this.2) h₁'⟩
    refine ⟨n, P.orderEmbOfFin hn, a, fun i => W.bounds _ (he i), fun x => ?_, fun i => ?_⟩
    · rw [Finset.range_orderEmbOfFin]
      exact hP.symm
    · exact (hg i).symm
  · rintro ⟨n, e, a, hL, hp, hm⟩
    refine ⟨⟨p, m, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x y hx hy h₁ h₂ => ?_⟩, rfl, rfl⟩
    all_goals obtain ⟨i, rfl⟩ := (hp _).1 hx
    · exact hL i
    · exact (hp _).2 ⟨_, (hm i).symm⟩
    · rw [hm, hm, a.partner_partner]
    · rw [hm]
      exact fun h => a.partner_ne i (e.injective h)
    · obtain ⟨j, rfl⟩ := (hp _).1 hy
      rw [hm] at h₂ ⊢
      rw [hm]
      simp only [e.lt_iff_lt] at *
      constructor
      · refine lt_of_not_ge fun h => ?_
        rcases h.lt_or_eq with h | h
        · exact not_interlaced a (i := a.partner i) (j := j) (by rwa [a.partner_partner])
            (by rwa [a.partner_partner]) h₂
        · exact h₂.ne (by rw [← h, a.partner_partner])
      · refine lt_of_not_ge fun h => ?_
        rcases h.lt_or_eq with h | h
        · exact not_interlaced a (i := a.partner j) (j := a.partner i)
            (by rwa [a.partner_partner, a.partner_partner]) (by rwa [a.partner_partner]) h
        · exact h₁.ne (by rw [← a.partner_partner i, h, a.partner_partner])

end Published3.Links.ChordSystem
