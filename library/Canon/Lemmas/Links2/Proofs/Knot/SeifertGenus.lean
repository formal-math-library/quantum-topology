import Canon.Knot.LinkGenus
import Canon.Knot.SeifertGenus
import Canon.Lemmas.Links2.Proofs.Seifert.Surface
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Existence

/-!
# The Seifert genus of a link

The proofs read the genus of a Seifert surface off the rank of its first homology and call the least
one the Seifert genus of the link, `Canon.Link.HasSeifertGenus`.  For an oriented link of `ℝ³` with
at least one component this number is the genus `Knot.Link.genus`, and for a knot it is also the
Seifert genus `Knot.seifertGenus` of the knot of the 3-sphere.  The link without components has no
Seifert genus in the sense of the proofs.

## Main results

* `Published2.Links.SeifertGenus.hasGenus_iff`: the genus of a surface.
* `Published2.Links.SeifertGenus.hasSeifertGenus_iff`: the genus of a link.
* `Published2.Links.SeifertGenus.hasSeifertGenus_knot_iff`: the genus of a knot.
-/

open scoped Manifold

namespace Published2.Links.SeifertGenus

variable {n : ℕ}

/-- A Seifert surface of a link with `n` components has genus `g` in the sense of the proofs exactly
when it is homeomorphic to the closed surface of genus `g` with `n` open discs removed. -/
theorem hasGenus_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (S : Canon.SeifertSurface L.toPeriodOne) {g : ℕ} :
    S.HasGenus g ↔ Surface.IsOfType S.carrier g n 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show n ≠ 0 from S.numComponents_pos.ne')
  have key : ∀ {h : ℕ}, Surface.IsOfType S.carrier h (m + 1) 0 → S.HasGenus h := fun hh x =>
    hh.nonempty_addEquiv_abelianization x
  refine ⟨fun hg => ?_, key⟩
  obtain ⟨ν, ⟨⟨h, hh⟩, -⟩, -⟩ := Seifert.exists_isOrientedSurface S
  obtain ⟨x⟩ : Nonempty S.carrier := S.isConnected.nonempty.to_subtype
  obtain ⟨e⟩ := hg x
  obtain ⟨e'⟩ := key hh x
  have := (e.symm.trans e').toIntLinearEquiv.finrank_eq
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at this
  rwa [show g = h by omega]

/-- The number `g` is the Seifert genus of an oriented link in the sense of the proofs exactly when
the link has a component and `g` is its genus. -/
theorem hasSeifertGenus_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {g : ℕ} :
    L.toPeriodOne.HasSeifertGenus g ↔ 0 < n ∧ g = L.genus := by
  have hs : 0 < n → {k | ∃ S : Canon.SeifertSurface L.toPeriodOne, S.HasGenus k} =
      {g | ∃ F ν, Knot.IsSeifertMatrix.IsOrientedSurface L F ν ∧ Surface.IsOfType F g n 0} := by
    intro hn
    ext k
    constructor
    · rintro ⟨S, hS⟩
      obtain ⟨ν, h, -⟩ := Seifert.exists_isOrientedSurface S
      exact ⟨S.carrier, ν, h, (hasGenus_iff S).1 hS⟩
    · rintro ⟨F, ν, h, hg⟩
      exact ⟨Seifert.ofIsOrientedSurface hn h, (hasGenus_iff _).2 hg⟩
  have hL : 0 < n → L.toPeriodOne.HasSeifertGenus L.genus := by
    intro hn
    obtain ⟨S⟩ := L.toPeriodOne.nonempty_seifertSurface hn
    obtain ⟨ν, h, -⟩ := Seifert.exists_isOrientedSurface S
    obtain ⟨k, hk⟩ := h.1
    rw [Canon.Link.HasSeifertGenus, hs hn]
    exact ⟨Nat.sInf_mem ⟨k, S.carrier, ν, h, hk⟩, fun _ => Nat.sInf_le⟩
  constructor
  · intro hg
    obtain ⟨S, -⟩ := hg.1
    exact ⟨S.numComponents_pos, hg.unique (hL S.numComponents_pos)⟩
  · rintro ⟨hn, rfl⟩
    exact hL hn

/-- The Seifert genus of a knot of `ℝ³` in the sense of the proofs is the Seifert genus of the knot
of the 3-sphere. -/
theorem hasSeifertGenus_knot_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {g : ℕ} :
    K.toPeriodOne.HasSeifertGenus g ↔ g = Knot.seifertGenus K.toSphere := by
  rw [Knot.Link.hasSeifertGenus_toPeriodOne_iff, ← Knot.genus_toSphere]
  exact Iff.rfl

end Published2.Links.SeifertGenus
