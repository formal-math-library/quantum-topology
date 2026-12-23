import Canon.Bridge.Proofs.Knot.SeifertGenus
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Surface.Basic

/-!
# The genus of a Seifert surface

Some proofs read the genus `g` of a Seifert surface of a link with `n` components in its first
homology, which is free of rank `2g + n - 1`: `Canon.SeifertSurface.HasGenus`.  The official notion
is the topological type: the surface has genus `g` and `n` boundary circles.  The two agree.

## Main result

* `Published3.Links.SeifertSurfaceType.hasGenus_iff`
-/

open scoped Manifold

namespace Published3.Links.SeifertSurfaceType

/-- For a link of period `2π`: a Seifert surface of the same curves run with period one has genus
`g`, as read in its first homology, exactly when it is a surface of genus `g` with one boundary
circle for each component of the link. -/
theorem hasGenus_toPeriodOne_iff {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (F : Canon.SeifertSurface L.toPeriodOne) (g : ℕ) :
    F.HasGenus g ↔ Surface.IsOfType F.carrier g n 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos F.numComponents_pos).symm⟩
  obtain ⟨g', hg'⟩ := (Knot.isOrientedSpan_seifertSurface F).exists_isOfType_link
  have key : F.HasGenus g ↔ g = g' := by
    constructor
    · intro h
      obtain ⟨x⟩ : Nonempty F.carrier := F.isConnected.nonempty.to_subtype
      obtain ⟨e⟩ := h x
      obtain ⟨e'⟩ := hg'.nonempty_addEquiv_abelianization x
      have := (e.symm.trans e').toIntLinearEquiv.finrank_eq
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin,
        Knot.Link.toPeriodOne_numComponents] at this
      omega
    · rintro rfl x
      obtain ⟨e⟩ := hg'.nonempty_addEquiv_abelianization x
      exact ⟨e⟩
  rw [key]
  exact ⟨fun h => h ▸ hg', fun h => h.genus_unique hg'⟩

/-- **The genus of a Seifert surface.** A Seifert surface of a link has genus `g`, as read in its
first homology, exactly when it is a surface of genus `g` with one boundary circle for each
component of the link. -/
theorem hasGenus_iff {L : Canon.Link} (F : Canon.SeifertSurface L) (g : ℕ) :
    F.HasGenus g ↔ Surface.IsOfType F.carrier g L.numComponents 0 := by
  obtain ⟨L', hL⟩ : ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) L.numComponents,
      L'.toPeriodOne = L := ⟨_, Knot.Link.toPeriodOne_ofPeriodOne L⟩
  revert F
  generalize L.numComponents = n at L' hL
  subst hL
  exact fun F => hasGenus_toPeriodOne_iff F g

end Published3.Links.SeifertSurfaceType
