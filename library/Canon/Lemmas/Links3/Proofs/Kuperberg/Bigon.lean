import Canon.Lemmas.Links3.Proofs.Kuperberg.HeegaardMove

/-!
# The data of a bigon on crossing codes

The proofs also have a record `Canon.CrossingCode.BigonData` of a bigon. Up to the base points of
the circles, two simple codes have such data exactly when they are related by the official isotopy
that creates a bigon.
-/

namespace Published3.Links.CrossingCodes

open HeegaardMoves

variable {g g' n n₁ : ℕ} {c : Canon.CrossingCode g g' n} {c₁ : Canon.CrossingCode g g' n₁}

/-- Two codes have the data of a bigon exactly when they are related by a bigon. -/
theorem nonempty_bigonData_iff_isBigon :
    Nonempty (Canon.CrossingCode.BigonData c c₁) ↔ c.IsBigon c₁ := by
  refine ⟨fun ⟨d⟩ => ?_, Canon.CrossingCode.IsBigon.nonempty_data⟩
  exact ⟨d.old, d.fst, d.snd, d.up, d.low, d.upBefore, d.upAfter, d.lowBefore, d.lowAfter,
    d.bijective, d.upper_eq, d.lower_eq, d.upper₁_eq, d.lower₁_eq, d.upper_of_ne, d.lower_of_ne,
    d.isPositive_old, d.isPositive_snd⟩

/-- The official isotopy that creates a bigon relates two simple codes exactly when they have the
data of a bigon for suitable base points. -/
theorem isBigon_iff_bigonData (h : c.IsSimple) (h₁ : c₁.IsSimple) :
    (ofSimple c h).IsBigon (ofSimple c₁ h₁) ↔ ∃ c' c₁', IsTurned c c' ∧ IsTurned c₁ c₁' ∧
      Nonempty (Canon.CrossingCode.BigonData c' c₁') := by
  simp only [isBigon_iff h h₁, nonempty_bigonData_iff_isBigon]

end Published3.Links.CrossingCodes
