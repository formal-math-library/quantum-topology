import Canon.Bridge.Proofs.Virtual.Irreducible

/-!
# Stable equivalence of links in thickened surfaces

`Canon.LinkInThickenedSurface` has the official version `Virtual.SurfaceLink`: each link of the one
kind is modelled by one of the other, `Virtual.SurfaceLink.IsModelledBy`, through an
orientation-preserving diffeomorphism of the surfaces that keeps heights, numbering and, up to the
period, parameters.  The links of the proofs are oriented, so the official version of their stable
equivalence is `Virtual.SurfaceLink.OrientedStablyEquivalent` and that of their destabilisations
`Virtual.SurfaceLink.IsVerticalDestabilisation`.

## Main results

* `Published2.Links.Virtual.existsUnique_equiv`: the stable classes of the two kinds of links
  correspond to each other.
* `Published2.Links.Virtual.isStablyEquivalent_iff`: stable equivalence agrees.
* `Published2.Links.Virtual.stablyEquivalent_iff`: the official stable equivalence of links as
  subsets, `Virtual.SurfaceLink.StablyEquivalent`, is that of the proofs after components are
  reversed.
* `Published2.Links.Virtual.exists_isDestabilisation_iff`: destabilisation agrees, the result being
  taken up to isotopy and diffeomorphism of the surface.
-/

open Virtual SurfaceLink

namespace Published2.Links.Virtual

variable {P Q : SurfaceLink} {L M : Canon.LinkInThickenedSurface}

/-- For links `P` and `Q` in thickened surfaces with models `L` and `M`: the models are stably
equivalent exactly when `P` and `Q` are so as oriented links, in the official sense. -/
theorem isStablyEquivalent_iff (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy M) :
    L.IsStablyEquivalent M ↔ P.OrientedStablyEquivalent Q :=
  (orientedStablyEquivalent_iff_isStablyEquivalent hP hQ).symm

/-- The stable classes of the links of the proofs are the official ones: there is exactly one
bijection between the two sets of classes that sends the class of a model of a link to the class of
the link. -/
theorem existsUnique_equiv : ∃! Φ : Quot Canon.LinkInThickenedSurface.IsStablyEquivalent ≃
    Quot SurfaceLink.OrientedStablyEquivalent,
      ∀ (P : SurfaceLink) L, P.IsModelledBy L → Φ (Quot.mk _ L) = Quot.mk _ P := by
  choose p hp using exists_models
  choose l hl using exists_isModelledBy
  refine ⟨⟨Quot.lift (fun L => Quot.mk _ (p L)) fun L M h => Quot.sound
      ((isStablyEquivalent_iff (hp L) (hp M)).1 h),
    Quot.lift (fun P => Quot.mk _ (l P)) fun P Q h => Quot.sound
      ((isStablyEquivalent_iff (hl P) (hl Q)).2 h), ?_, ?_⟩, fun P L h => ?_, fun Φ hΦ => ?_⟩
  · rintro ⟨L⟩
    exact Quot.sound ((isStablyEquivalent_iff (hl _) (hp L)).2 (.refl _))
  · rintro ⟨P⟩
    exact Quot.sound ((isStablyEquivalent_iff (hp _) (hl P)).1 (.refl _))
  · exact Quot.sound ((isStablyEquivalent_iff (hp L) h).1 (.refl _))
  · ext ⟨L⟩
    exact hΦ _ L (hp L)

/-- A link with some components reversed is modelled by the model with the same ones reversed. -/
theorem exists_isModelledBy_reverseComponents (hP : P.IsModelledBy L) :
    ∃ h : P.n = L.link.numComponents, ∀ r : Fin L.link.numComponents → Bool,
      (P.reorient fun i => r (Fin.cast h i)).IsModelledBy (L.reverseComponents r) := by
  obtain ⟨e, he, h, hc⟩ := hP
  refine ⟨h, fun r => ⟨e, he, h, fun i t => ?_⟩⟩
  have hP : (P.reorient fun i => r (Fin.cast h i)).link i (2 * Real.pi * t) =
      P.link i (2 * Real.pi * if r (Fin.cast h i) then -t else t) := by
    refine (Knot.Link.reorient_apply _ _ _ _).trans (congrArg _ ?_)
    cases r (Fin.cast h i) <;> simp [Knot.Link.flip]
  have hL : (L.reverseComponents r).link.curve (Fin.cast h i) t =
      L.link.curve (Fin.cast h i) (if r (Fin.cast h i) then -t else t) :=
    (apply_ite (L.link.curve (Fin.cast h i)) _ _ _).symm
  rw [hP]
  exact hL ▸ hc i _

/-- For links `P` and `Q` in thickened surfaces with models `L` and `M`: `P` and `Q` are stably
equivalent as subsets, in the official sense, exactly when `M` is stably equivalent to `L` with some
of its components reversed. -/
theorem stablyEquivalent_iff (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy M) :
    P.StablyEquivalent Q ↔ ∃ r, (L.reverseComponents r).IsStablyEquivalent M := by
  obtain ⟨h, hr⟩ := exists_isModelledBy_reverseComponents hP
  constructor
  · intro hPQ
    obtain ⟨ε, hε⟩ := hPQ.exists_orientedStablyEquivalent
    exact ⟨fun i => ε (Fin.cast h.symm i), (isStablyEquivalent_iff (hr _) hQ).2 (by simpa using hε)⟩
  · rintro ⟨r, hLM⟩
    exact .trans _ _ _ (.rel _ _ (.inl (isIsomorphic_reorient P _)))
      ((isStablyEquivalent_iff (hr r) hQ).1 hLM).stablyEquivalent

/-- For links `P` and `Q` in thickened surfaces with models `L` and `M`: up to isomorphism `M` is a
destabilisation of `L` exactly when, up to isotopy and a diffeomorphism of the surface, `Q` is an
official destabilisation of `P` along a vertical annulus. -/
theorem exists_isDestabilisation_iff (hP : P.IsModelledBy L) (hQ : Q.IsModelledBy M) :
    (∃ M', L.IsDestabilisation M' ∧ M'.IsIsomorphic M) ↔
      ∃ Q' Q'', P.IsVerticalDestabilisation Q' ∧ Q'.IsIsotopic Q'' ∧ Q''.IsProductIsomorphic Q := by
  constructor
  · rintro ⟨M', h, hM⟩
    obtain ⟨Q', M'', hPQ, hQ', hM'⟩ := exists_isVerticalDestabilisation_of_models hP h
    obtain ⟨Q'', h₁, h₂⟩ := hQ'.exists_isIsotopic_isProductIsomorphic hQ (hM'.trans hM)
    exact ⟨Q', Q'', hPQ, h₁, h₂⟩
  · rintro ⟨Q', Q'', h, h₁, h₂⟩
    obtain ⟨M', hM'⟩ := Q'.exists_isModelledBy
    exact ⟨M', h.isDestabilisation_models hP hM', h₁.isIsomorphic_models hM' (h₂.isModelledBy hQ)⟩

end Published2.Links.Virtual
