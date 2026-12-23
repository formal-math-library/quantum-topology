/-
What disconnected surfaces add to the stable equivalence of links in connected thickened surfaces.
-/
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Chains
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Proofs.Connected

/-!
# Turning a part of a surface upside down

Boden and Chrisman keep every surface of a chain of moves connected.  An oriented diffeomorphism of
connected thickened surfaces turns everything upside down or nothing, up to moves of product form.
If disconnected surfaces are allowed, a part of a surface can be turned once destabilisations have
split it off, and nothing else is new.

## Main results

* `connectedStablyDiffeomorphic_iff_or`: through connected surfaces, two links are stably
  equivalent if and only if moves of product form lead to the second from the first or from the
  first turned upside down.
* `orientedStablyDiffeomorphic_iff_exists_flipOn`: with disconnected surfaces allowed, moves of
  product form lead to a link, part of its surface is turned, and further such moves lead on.
* `orientedStablyDiffeomorphic_iff`: for links in connected thickened surfaces, the relation which
  allows disconnected surfaces is the one through connected surfaces, interrupted by one such turn.
-/

open Set Virtual Relation

namespace FurtherNotions.StableSurfaceLink

variable {P Q : SurfaceLink}

/-! ### Moves -/

/-- A chain of moves of product form is a chain of moves with all oriented diffeomorphisms. -/
theorem orientedStablyDiffeomorphic_of_orientedStablyEquivalent (h : P.OrientedStablyEquivalent Q) :
    P.OrientedStablyDiffeomorphic Q :=
  h.mono fun _ _ h => h.imp_right (.imp_left Export.SurfacePair.matches_of_isProductIsomorphic)

/-- The same for chains in which every surface is connected. -/
theorem ConnectedStablyEquivalent.connectedStablyDiffeomorphic (h : ConnectedStablyEquivalent P Q) :
    ConnectedStablyDiffeomorphic P Q :=
  h.mono fun _ _ h => ⟨h.1, h.2.1,
    h.2.2.imp_right (.imp_left Export.SurfacePair.matches_of_isProductIsomorphic)⟩

/-- A turned link is diffeomorphic to the given one. -/
theorem isOrientedDiffeomorphic_flipOn (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    P.IsOrientedDiffeomorphic (P.flipOn hU) :=
  Export.SurfacePair.matches_flipOn P hU

/-! ### Everything turned upside down -/

/-- Turning everything upside down reflects the height of every point of the link. -/
theorem link_flipOn_univ (P : SurfaceLink) (i : Fin P.n) (t : ℝ) :
    (P.flipOn isClopen_univ).link i t = ((P.link i t).1, unitInterval.symm (P.link i t).2) :=
  P.flipMap_of_mem (mem_univ _)

/-- Moves of product form can be turned upside down. -/
theorem orientedStablyEquivalent_flipOn_univ (h : P.OrientedStablyEquivalent Q) :
    (P.flipOn isClopen_univ).OrientedStablyEquivalent (Q.flipOn isClopen_univ) := by
  induction h with
  | rel A B h =>
    refine .rel _ _ ?_
    rcases h with ⟨L, h₁, h₂, ⟨σ, h⟩, rfl⟩ | ⟨f, hn, hf, hl⟩ | ⟨c, g, hn, ⟨hs, hd, hg⟩, hm, hl⟩
    · exact .inl ⟨_, _, _, ⟨σ, h.mapDiffeo (A.flipDiffeo isClopen_univ)⟩, rfl⟩
    · refine .inr (.inl ⟨f, hn, fun x => (hf x).negOn isClopen_univ isClopen_univ Iff.rfl,
        fun i t => ?_⟩)
      exact (link_flipOn_univ B (Fin.cast hn i) t).trans
        ((congrArg (fun p => (p.1, unitInterval.symm p.2)) (hl i t)).trans
          (congrArg (fun p => (f p.1, p.2)) (link_flipOn_univ A i t).symm))
    · refine .inr (.inr ⟨c, g, hn, ⟨hs, hd, fun x hx =>
        (hg x hx).negOn isClopen_univ isClopen_univ Iff.rfl⟩, fun i t => ?_, fun i t => ?_⟩)
      · exact (congrArg Prod.fst (link_flipOn_univ A i t)).symm ▸ hm i t
      · exact (link_flipOn_univ B (Fin.cast hn i) t).trans
          ((congrArg (fun p => (p.1, unitInterval.symm p.2)) (hl i t)).trans
            (congrArg (fun p => (g p.1, p.2)) (link_flipOn_univ A i t).symm))
  | refl A => exact .refl _
  | symm A B _ ih => exact .symm _ _ ih
  | trans A B C _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The turn can be moved to the other side of a chain of moves of product form. -/
theorem orientedStablyEquivalent_flipOn_univ_right
    (h : (P.flipOn isClopen_univ).OrientedStablyEquivalent Q) :
    P.OrientedStablyEquivalent (Q.flipOn isClopen_univ) := by
  have e : (P.flipOn isClopen_univ).flipOn isClopen_univ = P := P.flipOn_flipOn isClopen_univ
  exact e ▸ orientedStablyEquivalent_flipOn_univ h

/-- If nothing is turned, the link stays. -/
theorem isProductIsomorphic_flipOn_empty (P : SurfaceLink) :
    P.IsProductIsomorphic (P.flipOn isClopen_empty) :=
  ⟨.refl _ _ _, rfl, fun x => (P.orientation.preservesAt_id x).congr_toFun rfl
    (P.orientation.negOn_of_notMem isClopen_empty (notMem_empty x)).symm,
    fun _ _ => P.flipMap_of_notMem (notMem_empty _)⟩

/-- **Connected surfaces only.** Two links in connected thickened surfaces are stably equivalent
through connected surfaces if and only if moves of product form lead to the second from the first
or from the first turned upside down. -/
theorem connectedStablyDiffeomorphic_iff_or [hP : ConnectedSpace P.S] [hQ : ConnectedSpace Q.S] :
    ConnectedStablyDiffeomorphic P Q ↔
      P.OrientedStablyEquivalent Q ∨ (P.flipOn isClopen_univ).OrientedStablyEquivalent Q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · clear hP hQ
    induction h with
    | rel A B h =>
      obtain ⟨hA, -, h | h | h⟩ := h
      · exact .inl (.rel _ _ (.inl h))
      · obtain ⟨U, hU, h⟩ := Export.SurfacePair.Matches.exists_flipOn h
        rcases isClopen_iff.1 hU with rfl | rfl
        · exact .inl (.trans _ _ _ (.rel _ _ (.inr (.inl (isProductIsomorphic_flipOn_empty A)))) h)
        · exact .inr h
      · exact .inl (.rel _ _ (.inr (.inr h)))
    | refl A => exact .inl (.refl _)
    | symm A B _ ih =>
      exact ih.imp (.symm _ _) fun h => .symm _ _ (orientedStablyEquivalent_flipOn_univ_right h)
    | trans A B C _ _ ih ih' =>
      rcases ih with h | h <;> rcases ih' with h' | h'
      · exact .inl (.trans _ _ _ h h')
      · exact .inr (.trans _ _ _ (orientedStablyEquivalent_flipOn_univ h) h')
      · exact .inr (.trans _ _ _ h h')
      · exact .inl (.trans _ _ _ (orientedStablyEquivalent_flipOn_univ_right h) h')
  · rcases h with h | h
    · exact (connectedStablyEquivalent_iff.2 h).connectedStablyDiffeomorphic
    · have hP' : ConnectedSpace (P.flipOn isClopen_univ).S := hP
      exact .trans _ _ _ (.rel _ _ ⟨hP, hP', .inr (.inl (isOrientedDiffeomorphic_flipOn P _))⟩)
        (connectedStablyEquivalent_iff.2 h).connectedStablyDiffeomorphic

/-! ### A part turned upside down -/

/-- **Disconnected surfaces allowed.** Two links are stably diffeomorphic if and only if moves of
product form lead from the first to a link which, turned upside down over an open and closed part
of its surface, such moves take to the second. -/
theorem orientedStablyDiffeomorphic_iff_exists_flipOn :
    P.OrientedStablyDiffeomorphic Q ↔ ∃ (R : SurfaceLink) (U : Set R.S) (hU : IsClopen U),
      P.OrientedStablyEquivalent R ∧ (R.flipOn hU).OrientedStablyEquivalent Q := by
  refine ⟨fun h => ?_, fun ⟨R, U, hU, h, h'⟩ => ?_⟩
  · obtain ⟨P', hP', hd⟩ := Export.SurfacePair.exists_orientedDescent P
    obtain ⟨Q', hQ', hd'⟩ := Export.SurfacePair.exists_orientedDescent Q
    obtain ⟨U, hU, h⟩ := Export.SurfacePair.Matches.exists_flipOn
      (Export.kuperberg_irreducible_representative_proved.2.2 P' Q' hP' hQ'
        (.trans _ _ _ (.symm _ _ (orientedStablyDiffeomorphic_of_descent hd))
          (.trans _ _ _ h (orientedStablyDiffeomorphic_of_descent hd'))))
    exact ⟨P', U, hU, Export.SurfacePair.orientedStablyEquivalent_of_descent hd,
      .trans _ _ _ h (.symm _ _ (Export.SurfacePair.orientedStablyEquivalent_of_descent hd'))⟩
  · exact .trans _ _ _ (orientedStablyDiffeomorphic_of_orientedStablyEquivalent h)
      (.trans _ _ _ (.rel _ _ (.inr (.inl (isOrientedDiffeomorphic_flipOn R hU))))
        (orientedStablyDiffeomorphic_of_orientedStablyEquivalent h'))

/-- **Comparison.** Two links in connected thickened surfaces are stably diffeomorphic if and only
if chains through connected surfaces lead from the first to a link `P'` and from a link `Q'` to the
second such that destabilisations lead from `P'` to a link `R` and from `Q'` to `R` turned upside
down over an open and closed part of its surface. -/
theorem orientedStablyDiffeomorphic_iff [hP : ConnectedSpace P.S] [hQ : ConnectedSpace Q.S] :
    P.OrientedStablyDiffeomorphic Q ↔ ∃ (P' Q' R : SurfaceLink) (U : Set R.S) (hU : IsClopen U),
      ConnectedStablyDiffeomorphic P P' ∧ IsConnectedAbove P' R ∧
        IsConnectedAbove Q' (R.flipOn hU) ∧ ConnectedStablyDiffeomorphic Q' Q := by
  have key : ∀ {A B : SurfaceLink}, IsConnectedAbove A B → A.OrientedStablyEquivalent B :=
    fun h => Export.SurfacePair.orientedStablyEquivalent_of_descent
      (ReflTransGen.mono (fun _ _ => Or.inr) _ _ h.2)
  constructor
  · intro h
    obtain ⟨R, U, hU, h, h'⟩ := orientedStablyDiffeomorphic_iff_exists_flipOn.1 h
    have : Nonempty R.S := (isLinked_of_orientedStablyEquivalent h).1.1 inferInstance
    obtain ⟨P', hP'⟩ := exists_isConnectedAbove R
    have : Nonempty (R.flipOn hU).S := this
    obtain ⟨Q', hQ'⟩ := exists_isConnectedAbove (R.flipOn hU)
    have := hP'.1
    have := hQ'.1
    exact ⟨P', Q', R, U, hU, (connectedStablyEquivalent_iff.2
      (.trans _ _ _ h (.symm _ _ (key hP')))).connectedStablyDiffeomorphic, hP', hQ',
      (connectedStablyEquivalent_iff.2 (.trans _ _ _ (key hQ') h')).connectedStablyDiffeomorphic⟩
  · rintro ⟨P', Q', R, U, hU, h, hP', hQ', h'⟩
    exact .trans _ _ _ h.orientedStablyDiffeomorphic (.trans _ _ _
      (orientedStablyDiffeomorphic_iff_exists_flipOn.2 ⟨R, U, hU, key hP', .symm _ _ (key hQ')⟩)
      h'.orientedStablyDiffeomorphic)

end FurtherNotions.StableSurfaceLink
