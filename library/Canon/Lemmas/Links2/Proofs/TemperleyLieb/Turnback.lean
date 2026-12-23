/-
Turnbacks of Temperley–Lieb diagrams between neighbouring points.
-/
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.ProjectorWeight
import Canon.Published2.TemperleyLieb.Turnback

/-!
# Turnbacks between neighbouring points

The proofs about the Jones–Wenzl projectors use the pairs of neighbouring points on one edge of the
strip (`TemperleyLiebB.IsTurnback`).  These are the ends of the official turnbacks of the
generators, and each diagram with a turnback has one of this kind.
-/

namespace Published2.Links.TemperleyLieb

open TemperleyLiebB Sum

variable {N : ℕ}

/-- **The pairs of points of the proofs are the ends of the turnbacks of the generators.** -/
theorem isTurnback_iff (x y : Fin N ⊕ Fin N) :
    TemperleyLiebB.IsTurnback x y ↔
      ∃ (i : ℕ) (h : i + 1 < N), Published2.TemperleyLieb.IsTurnback (Diagram.cupCap i h) x y := by
  constructor
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, (rfl : j = i + 1) | (rfl : i = j + 1), ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, hj, cupCapPartner_inl_left i hj, rfl⟩
    · exact ⟨i, hj, cupCapPartner_inr_left i hj, rfl⟩
    · exact ⟨j, hi, cupCapPartner_inl_right j hi, rfl⟩
    · exact ⟨j, hi, cupCapPartner_inr_right j hi, rfl⟩
  · rintro ⟨i, h, rfl, h'⟩
    change x.isLeft = (cupCapPartner i h x).isLeft at h'
    change TemperleyLiebB.IsTurnback x (cupCapPartner i h x)
    have hx (a : Fin N) : a = ⟨i, by omega⟩ ∨ a = ⟨i + 1, h⟩ ∨ (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 := by
      simp only [Fin.ext_iff]
      omega
    rcases x with a | a
    · rcases hx a with rfl | rfl | ⟨h1, h2⟩
      · exact ⟨_, _, .inl rfl, .inl ⟨rfl, cupCapPartner_inl_left i h⟩⟩
      · exact ⟨_, _, .inr rfl, .inl ⟨rfl, cupCapPartner_inl_right i h⟩⟩
      · rw [cupCapPartner_inl_of_ne i h a h1 h2] at h'
        exact Bool.noConfusion h'
    · rcases hx a with rfl | rfl | ⟨h1, h2⟩
      · exact ⟨_, _, .inl rfl, .inr ⟨rfl, cupCapPartner_inr_left i h⟩⟩
      · exact ⟨_, _, .inr rfl, .inr ⟨rfl, cupCapPartner_inr_right i h⟩⟩
      · rw [cupCapPartner_inr_of_ne i h a h1 h2] at h'
        exact Bool.noConfusion h'

/-- A diagram has a turnback exactly when it joins a pair of points of the proofs. -/
theorem exists_isTurnback_iff (d : Diagram N N) :
    (∃ x y, Published2.TemperleyLieb.IsTurnback d x y) ↔
      ∃ x y, TemperleyLiebB.IsTurnback x y ∧ d.1 x = y := by
  constructor
  · rintro ⟨x, y, h, h'⟩
    obtain ⟨i, hi, hd⟩ := Diagram.exists_inr_succ_of_ne_id (a := d) <| by
      rintro rfl
      subst h
      rcases x with x | x <;> exact Bool.noConfusion h'
    exact ⟨_, _, ⟨_, _, .inl rfl, .inr ⟨rfl, rfl⟩⟩, hd⟩
  · rintro ⟨x, y, ⟨i, j, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, h⟩ <;> exact ⟨_, _, h, rfl⟩

end Published2.Links.TemperleyLieb
