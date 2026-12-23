import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Lemmas.CGP.Union.Exists

/-!
# The two gluings and disjoint unions of decorated cobordisms

That a decorated cobordism is glued from two others, or is their disjoint union, is said by two
relations, one for each of two descriptions of decorated cobordisms. Both relations are between
representatives, and both determine the result up to diffeomorphism. Along the translation
`CGP.DecoratedCobordism.toOther` of one description into the other they relate the same
diffeomorphism classes. Up to the order of its marked points every decorated surface is a translated
one, by `SharedLemmasB.DecoratedSurface.toOther_ofOther`, and up to diffeomorphism so is every
decorated cobordism between translated surfaces.

## Main results

* `Published.Links.CobordismOperations.isGluing_iff`: gluings.
* `Published.Links.CobordismOperations.isDisjointUnion_iff`: disjoint unions.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published.Links.CobordismOperations

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- Every decorated cobordism is diffeomorphic to a translated one. -/
theorem exists_isDiffeomorphic_toOther {S T : CGP.DecoratedSurface r}
    (W : Canon.DecoratedCobordism S.toOther T.toOther) :
    ∃ M : CGP.DecoratedCobordism S T, W.IsDiffeomorphic M.toOther := by
  obtain ⟨W', M, J, h, hR⟩ := CGP.exists_isReading W
  exact ⟨M, h.trans (hR.isDiffeomorphic M.isReading_toOther)⟩

/-- **The two notions of gluing agree**, up to diffeomorphism. Both
`Canon.DecoratedCobordism.IsGluing` and `CGP.DecoratedCobordism.IsGluing` say that two decorated
cobordisms are glued to a third one along the surface between them; the first compares framing
vectors exactly, the second the figures drawn by the graphs, so representatives have to be chosen.
Three cobordisms between the images of decorated surfaces are diffeomorphic to a gluing in the first
sense exactly when they are diffeomorphic to the images of a gluing in the second. -/
theorem isGluing_iff {R S T : CGP.DecoratedSurface r}
    (W₁ : Canon.DecoratedCobordism R.toOther S.toOther)
    (W₂ : Canon.DecoratedCobordism S.toOther T.toOther)
    (W : Canon.DecoratedCobordism R.toOther T.toOther) :
    (∃ N₁ N₂ N, W₁.IsDiffeomorphic N₁ ∧ W₂.IsDiffeomorphic N₂ ∧ W.IsDiffeomorphic N ∧
      Canon.DecoratedCobordism.IsGluing N₁ N₂ N) ↔
    ∃ (M₁ : CGP.DecoratedCobordism R S) (M₂ : CGP.DecoratedCobordism S T)
      (X : CGP.DecoratedCobordism R T), W₁.IsDiffeomorphic M₁.toOther ∧
      W₂.IsDiffeomorphic M₂.toOther ∧ W.IsDiffeomorphic X.toOther ∧ M₁.IsGluing M₂ X := by
  constructor
  · rintro ⟨N₁, N₂, N, h₁, h₂, h, hg⟩
    obtain ⟨M₁, hM₁⟩ := exists_isDiffeomorphic_toOther W₁
    obtain ⟨M₂, hM₂⟩ := exists_isDiffeomorphic_toOther W₂
    obtain ⟨X, hX⟩ := M₁.exists_isGluing M₂
    obtain ⟨N₁', N₂', N', k₁, k₂, k, hg'⟩ := hX.isComposite_toOther
    refine ⟨M₁, M₂, X, hM₁, hM₂, ?_, hX⟩
    exact h.trans ((hg.isDiffeomorphic (h₁.symm.trans (hM₁.trans k₁))
      (h₂.symm.trans (hM₂.trans k₂)) hg').trans k.symm)
  · rintro ⟨M₁, M₂, X, h₁, h₂, h, hX⟩
    obtain ⟨N₁, N₂, N, k₁, k₂, k, hg⟩ := hX.isComposite_toOther
    exact ⟨N₁, N₂, N, h₁.trans k₁, h₂.trans k₂, h.trans k, hg⟩

/-- **The two notions of disjoint union agree**, up to diffeomorphism. Both
`Canon.DecoratedCobordism.IsDisjointUnion` and `CGP.DecoratedCobordism.IsDisjointUnion` say that a
decorated cobordism is the disjoint union of two others. Two cobordisms and one between the disjoint
unions of their surfaces are diffeomorphic to such a triple in the first sense exactly when they are
diffeomorphic to the images of one in the second, where the disjoint union of two images is the
image of the disjoint union with its marked points in another order, by
`CGP.DecoratedSurface.toOtherSum`. -/
theorem isDisjointUnion_iff {S T S' T' : CGP.DecoratedSurface r}
    (W₁ : Canon.DecoratedCobordism S.toOther S'.toOther)
    (W₂ : Canon.DecoratedCobordism T.toOther T'.toOther)
    (K : Canon.DecoratedCobordism (S.toOther.disjointUnion T.toOther)
      (S'.toOther.disjointUnion T'.toOther)) :
    (∃ N₁ N₂ N, W₁.IsDiffeomorphic N₁ ∧ W₂.IsDiffeomorphic N₂ ∧ K.IsDiffeomorphic N ∧
      Canon.DecoratedCobordism.IsDisjointUnion N₁ N₂ N) ↔
    ∃ (M₁ : CGP.DecoratedCobordism S S') (M₂ : CGP.DecoratedCobordism T T')
      (X : CGP.DecoratedCobordism (S.sum T) (S'.sum T')), W₁.IsDiffeomorphic M₁.toOther ∧
      W₂.IsDiffeomorphic M₂.toOther ∧
      (K.relabelIn (S.toOtherSum T)).IsDiffeomorphic (X.toOther.relabel (S'.toOtherSum T')) ∧
      M₁.IsDisjointUnion M₂ X := by
  constructor
  · rintro ⟨N₁, N₂, N, h₁, h₂, h, hN⟩
    obtain ⟨M₁, hM₁⟩ := exists_isDiffeomorphic_toOther W₁
    obtain ⟨M₂, hM₂⟩ := exists_isDiffeomorphic_toOther W₂
    obtain ⟨X, hX⟩ := M₁.exists_isDisjointUnion M₂
    refine ⟨M₁, M₂, X, hM₁, hM₂, ?_, hX⟩
    refine (Canon.DecoratedCobordism.IsDiffeomorphic.relabelIn ?_ _).trans
      (CGP.DecoratedCobordism.IsReading.isDiffeomorphic_union M₁.isReading_toOther
        M₂.isReading_toOther X.isReading_toOther hX).symm
    exact (h.trans hN.isDiffeomorphic_disjointSum).trans
      ((h₁.symm.trans hM₁).disjointSum (h₂.symm.trans hM₂))
  · rintro ⟨M₁, M₂, X, h₁, h₂, h, hX⟩
    refine ⟨M₁.toOther, M₂.toOther, _, h₁, h₂, ?_,
      M₁.toOther.isDisjointUnion_disjointSum M₂.toOther⟩
    have h' := h.trans (CGP.DecoratedCobordism.IsReading.isDiffeomorphic_union M₁.isReading_toOther
        M₂.isReading_toOther X.isReading_toOther hX)
    exact (K.isDiffeomorphic_relabelIn_symm _).trans ((h'.relabelIn _).trans
      (Canon.DecoratedCobordism.isDiffeomorphic_relabelIn_symm _ _).symm)

end Published.Links.CobordismOperations
