import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Lemmas.CGP.Union.Exists
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelComm
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionCongr

/-!
# Disjoint unions of decorated cobordisms: the two presentations agree

The proofs in `Canon.Other` build the disjoint union `Canon.DecoratedCobordism.disjointSum` of two
decorated cobordisms. `CGP.DecoratedCobordism.IsDisjointUnion` says of a decorated cobordism that it
is a disjoint union of two. Under the translation of decorated cobordisms between the two
presentations both are the same, up to diffeomorphism.
-/

noncomputable section

namespace Published2.Links.DecoratedCobordism

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' T T' : CGP.DecoratedSurface r}

/-- Every decorated cobordism of the proofs comes from one of the library, up to diffeomorphism. -/
theorem exists_isDiffeomorphic_toOther (V : Canon.DecoratedCobordism S.toOther S'.toOther) :
    ∃ M : CGP.DecoratedCobordism S S', V.IsDiffeomorphic M.toOther := by
  obtain ⟨V', M, J, h, hR⟩ := CGP.exists_isReading V
  exact ⟨M, h.trans (hR.isDiffeomorphic M.isReading_toOther)⟩

/-- **Disjoint unions.** For all decorated cobordisms `V` and `W` of the proofs, a decorated
cobordism `U` is diffeomorphic to the disjoint union `V.disjointSum W`, its two ends read through
the relabellings of unions of surfaces, exactly when it comes from a disjoint union of two decorated
cobordisms that `V` and `W` come from. -/
theorem isDiffeomorphic_disjointSum_iff
    (V : Canon.DecoratedCobordism S.toOther S'.toOther)
    (W : Canon.DecoratedCobordism T.toOther T'.toOther)
    (U : Canon.DecoratedCobordism (S.sum T).toOther (S'.sum T').toOther) :
    (U.relabel (S'.toOtherSum T')).IsDiffeomorphic
        ((V.disjointSum W).relabelIn (S.toOtherSum T)) ↔
      ∃ (M : CGP.DecoratedCobordism S S') (N : CGP.DecoratedCobordism T T')
        (X : CGP.DecoratedCobordism (S.sum T) (S'.sum T')),
        V.IsDiffeomorphic M.toOther ∧ W.IsDiffeomorphic N.toOther ∧ M.IsDisjointUnion N X ∧
          U.IsDiffeomorphic X.toOther := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := exists_isDiffeomorphic_toOther V
    obtain ⟨N, hN⟩ := exists_isDiffeomorphic_toOther W
    obtain ⟨X, hX⟩ := M.exists_isDisjointUnion N
    have hU := h.trans (((hM.disjointSum hN).relabelIn (S.toOtherSum T)).trans
      (M.isReading_toOther.isDiffeomorphic_union N.isReading_toOther X.isReading_toOther hX).symm)
    exact ⟨M, N, X, hM, hN, hX, (Canon.DecoratedCobordism.isDiffeomorphic_relabel_symm U _).trans
      ((hU.relabel (S'.toOtherSum T').symm).trans
        (Canon.DecoratedCobordism.isDiffeomorphic_relabel_symm X.toOther _).symm)⟩
  · rintro ⟨M, N, X, hM, hN, hX, hU⟩
    exact (hU.relabel _).trans ((M.isReading_toOther.isDiffeomorphic_union N.isReading_toOther
      X.isReading_toOther hX).trans ((hM.disjointSum hN).relabelIn _).symm)

end Published2.Links.DecoratedCobordism

end
