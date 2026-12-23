import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface

/-!
# The two state spaces of a decorated surface agree

The state space of a decorated surface with numbered marked points, in which the proofs of the
non-semisimple field theory are carried out, is the official vector space `V(S)`: the class of a
cobordism goes to the class of the same cobordism in the other presentation, and the maps of
decorated cobordisms correspond.
-/

open scoped Manifold ContDiff
open CGP SharedLemmasB.DecoratedSurface
open Canon.DecoratedSurface (Relabelling)

noncomputable section

namespace Published3.Links.DecoratedStateSpace

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {P : Canon.StatePairing r}

/-- Renumbering the marked points relabels the surface, by the identity. -/
def renumberRelabelling (T : Canon.DecoratedSurface r) {k : ℕ} (σ : Fin k ≃ Fin T.numPoints) :
    Relabelling (renumber T σ) T where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := (Relabelling.refl T).preserves
  pointEquiv := σ
  range_basePoint := (Relabelling.refl T).range_basePoint
  point_eq p := (Relabelling.refl T).point_eq (σ p)
  sign_eq _ := rfl
  colour_eq _ := rfl
  omega_eq g h hg := by
    refine (Canon.RelativeCohomologyOne.map_map _ h _ (mapsTo_renumberCompl T σ) _).trans ?_
    exact (Relabelling.refl T).omega_eq ((renumberCompl T σ).comp g) _ hg
  lagrangian_eq := (Relabelling.refl T).lagrangian_eq

omit [NeZero r] in
/-- A relabelling of a surface is one of every equal surface. -/
theorem exists_relabelling_of_eq {A B T : Canon.DecoratedSurface r} (h : A = B)
    (L : Relabelling B T) : ∃ L' : Relabelling A T, ∀ x, L'.toDiffeomorph x =
      L.toDiffeomorph (cast (congrArg (fun A => A.surface.carrier) h) x) := by
  subst h
  exact ⟨L, fun _ => rfl⟩

omit [NeZero r] in
/-- Every decorated surface with numbered points is the copy of an official one, up to the order
of its points. -/
theorem exists_relabelling_toOther (T : Canon.DecoratedSurface r) :
    ∃ L : Relabelling (ofOther T).toOther T, ∀ x : T.surface.carrier, L.toDiffeomorph x = x :=
  let ⟨L, hL⟩ := exists_relabelling_of_eq (toOther_ofOther T) (renumberRelabelling T (order T))
  ⟨L, fun x => (hL x).trans (cast_eq rfl x)⟩

/-- **The state space of the copy of an official decorated surface is the official one.** There is
exactly one linear isomorphism that takes the class of every cobordism `M` from the empty surface
to the class of its copy. -/
theorem existsUnique_equiv (h4 : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P) (S : DecoratedSurface r) :
    ∃! e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther,
      ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
        e (StateSpace.of M) =
          Canon.universalSpace.vector (P S.toOther) M.toOther.changeEmptyIn := by
  obtain ⟨e, he⟩ := (isMonoidalTranslation_toOther h4).toIsTranslation.exists_equiv hP h4 S
  refine ⟨e, he, fun e' he' => LinearEquiv.toLinearMap_injective ?_⟩
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W => LinearMap.ext_ring ?_)
  have := W.1.2
  exact (he' _ W.2).trans (he _ W.2).symm

/-- **The maps of decorated cobordisms correspond.** If `f` is the map of the copy of `M`, then it
is the official map of `M`, read through isomorphisms that respect the classes of cobordisms. -/
theorem isStateMap_of_isStateSpaceMap (h4 : ¬ 4 ∣ r) {S T : DecoratedSurface r}
    {e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther}
    (he : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
      e (StateSpace.of M) = Canon.universalSpace.vector (P S.toOther) M.toOther.changeEmptyIn)
    {e' : StateSpace r T ≃ₗ[ℂ] Canon.decoratedStateSpace P T.toOther}
    (he' : ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E T),
      e' (StateSpace.of M) = Canon.universalSpace.vector (P T.toOther) M.toOther.changeEmptyIn)
    {M : DecoratedCobordism S T}
    {f : Canon.decoratedStateSpace P S.toOther →ₗ[ℂ] Canon.decoratedStateSpace P T.toOther}
    (hf : Canon.IsStateSpaceMap P M.toOther f) :
    IsStateMap M (e'.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap) :=
  (isMonoidalTranslation_toOther h4).toIsTranslation.isStateMap_conj he he' hf

/-- **The state space of every decorated surface with numbered points is the official one** of the
same surface with the set of its marked points: the class of a cobordism from the empty surface
goes to the class of its copy, with the points in the given order. -/
theorem exists_equiv_ofOther (h4 : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P)
    (T : Canon.DecoratedSurface r) :
    ∃ (L : Relabelling (ofOther T).toOther T)
      (e : StateSpace r (ofOther T) ≃ₗ[ℂ] Canon.decoratedStateSpace P T),
      (∀ x : T.surface.carrier, L.toDiffeomorph x = x) ∧
        ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier]
          (M : DecoratedCobordism E (ofOther T)), e (StateSpace.of M) =
            Canon.universalSpace.vector (P T) (M.toOther.changeEmptyIn.relabel L) := by
  obtain ⟨L, hL⟩ := exists_relabelling_toOther T
  obtain ⟨e, he, -⟩ := existsUnique_equiv h4 hP (ofOther T)
  obtain ⟨g, -, hg⟩ := hP.exists_isStateSpaceMap_relabel_equiv h4 L
  exact ⟨L, e.trans g, hL, fun E _ M => (congrArg g (he E M)).trans (hg _)⟩

end Published3.Links.DecoratedStateSpace
