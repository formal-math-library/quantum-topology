/-
The graded vector spaces of decorated surfaces and the maps that decorated cobordisms induce.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Graded
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor
import Canon.Bridge.Proofs.CGP.State.Translation
import Canon.CGP.TqftMap

/-!
# Graded vector spaces of decorated surfaces and their maps

The part of degree `m` of the graded vector space of a decorated surface is the vector space of its
disjoint union with a decorated sphere.  The sphere that belongs to a degree in the proofs belongs
officially to the opposite degree, so the graded vector space of the proofs is the official one with
the degrees reversed.  A decorated cobordism induces the same map of both.

The level `r` is at least `2` and not divisible by `4`, as in the source.

## Main definitions

* `Published2.Links.GradedStateMap.gradedStateSpaceEquiv`: the isomorphism of the graded vector
  spaces.
* `Published2.Links.GradedStateMap.totalMap`: a morphism of official graded vector spaces as a map
  of the direct sums of their parts.

## Main results

* `Published2.Links.GradedStateMap.isGradedStateMap_iff`: the induced maps agree.
* `Published2.Links.GradedStateMap.exists_isGradedStateMap`: every induced map of the proofs arises
  in this way.
-/

open CategoryTheory CGP
open scoped DirectSum Manifold ContDiff

noncomputable section

namespace Published2.Links.GradedStateMap

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {P : Canon.StatePairing r}
  (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r) {S T : DecoratedSurface r}

/-- The direct sum of the parts of the official graded vector space of a decorated surface is the
graded vector space of the proofs. -/
def gradedStateSpaceEquiv (S : DecoratedSurface r) :
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther :=
  (isMonoidalTranslation_toOther hr).totalEquiv hP hr (exists_linearEquiv_sphereAdaptor hr hP) S

/-- A morphism of official graded vector spaces as a linear map of the direct sums of their
parts. -/
def totalMap (f : GradedStateSpace S ⟶ GradedStateSpace T) :
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) →ₗ[ℂ]
      ⨁ m : ℤ, StateSpace r (T.sum (sphere r (-m))) :=
  DFinsupp.mapRange.linearMap fun m =>
    { toFun := (f m).hom
      map_add' := map_add (f m).hom
      map_smul' := fun a => map_smul (f m).hom (ULift.up a) }

omit [r.AtLeastTwo] in
/-- The sum of a morphism over the degrees takes the part of a degree by the morphism in this
degree. -/
theorem totalMap_lof (f : GradedStateSpace S ⟶ GradedStateSpace T) (m : ℤ)
    (x : StateSpace r (S.sum (sphere r (-m)))) :
    totalMap f (DirectSum.lof ℂ ℤ _ m x) = DirectSum.lof ℂ ℤ _ m ((f m).hom x) :=
  DFinsupp.mapRange_single (hf := fun i => map_zero (f i).hom)

/-- The isomorphism takes the class of a decorated cobordism `W`, in the degree `m`, to the class of
a composite of the same cobordism with the identity of `S` and the cobordism between the spheres of
the two theories, in the degree `-m`. -/
theorem gradedStateSpaceEquiv_of {E : DecoratedSurface r} [IsEmpty E.surface.carrier] {m : ℤ}
    (W : DecoratedCobordism E (S.sum (sphere r (-m)))) {X}
    (hX : (W.toOther.changeEmptyIn.relabel (S.toOtherSum (sphere r (-m)))).IsComposite
      (S.toOther.identityCylinder.disjointSum (sphereAdaptor r (-m))) X) :
    gradedStateSpaceEquiv hP hr S (DirectSum.lof ℂ ℤ _ m (StateSpace.of W)) =
      DirectSum.lof ℂ ℤ _ (-m) (Canon.universalSpace.vector (P _) X) := by
  rw [gradedStateSpaceEquiv, IsMonoidalTranslation.totalEquiv_lof]
  exact congrArg _ (IsMonoidalTranslation.degreeEquiv_mk _ hP hr _ W hX)

/-- **Every map of the proofs arises.**  The map of graded vector spaces that a decorated cobordism
induces in the proofs comes from the map of official graded vector spaces that it induces. -/
theorem exists_isGradedStateMap {M : DecoratedCobordism S T}
    {Φ : Canon.gradedStateSpace P S.toOther →ₗ[ℂ] Canon.gradedStateSpace P T.toOther}
    (hΦ : Canon.IsGradedStateSpaceMap P M.toOther Φ) :
    ∃ f : GradedStateSpace S ⟶ GradedStateSpace T, IsGradedStateMap M f ∧
      Φ = (gradedStateSpaceEquiv hP hr T).toLinearMap ∘ₗ totalMap f ∘ₗ
        (gradedStateSpaceEquiv hP hr S).symm.toLinearMap := by
  have hF := isMonoidalTranslation_toOther (r := r) hr
  have hJ := exists_linearEquiv_sphereAdaptor hr hP
  refine ⟨hF.gradedMap hP hr hJ M, hF.isGradedStateMap_gradedMap hP hr hJ M, ?_⟩
  have h : totalMap (hF.gradedMap hP hr hJ M) =
      (gradedStateSpaceEquiv hP hr T).symm.toLinearMap ∘ₗ Φ ∘ₗ
        (gradedStateSpaceEquiv hP hr S).toLinearMap := DirectSum.linearMap_ext ℂ fun m =>
    LinearMap.ext fun x =>
      (totalMap_lof _ m x).trans (hF.isTotal_gradedMap hP hr hJ M hΦ m x)
  rw [h]
  ext x
  simp

omit [r.AtLeastTwo] in
/-- A decorated cobordism induces at most one map of official graded vector spaces. -/
theorem eq_of_isGradedStateMap {M : DecoratedCobordism S T}
    {f g : GradedStateSpace S ⟶ GradedStateSpace T} (hf : IsGradedStateMap M f)
    (hg : IsGradedStateMap M g) : f = g := funext fun m => by
  obtain ⟨I, X, hI, hX⟩ := (hf m).1
  obtain ⟨f', hf', hfx⟩ := (hf m).2 I X hI hX
  obtain ⟨g', hg', hgx⟩ := (hg m).2 I X hI hX
  obtain rfl : f' = g' := hf'.eq_tqftMap.trans hg'.eq_tqftMap.symm
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (hfx x).trans (hgx x).symm)

/-- **Induced maps.**  A morphism is the map of official graded vector spaces that a decorated
cobordism induces exactly when it is the map of graded vector spaces that the same cobordism induces
in the proofs. -/
theorem isGradedStateMap_iff {M : DecoratedCobordism S T}
    {f : GradedStateSpace S ⟶ GradedStateSpace T} :
    IsGradedStateMap M f ↔ Canon.IsGradedStateSpaceMap P M.toOther
      ((gradedStateSpaceEquiv hP hr T).toLinearMap ∘ₗ totalMap f ∘ₗ
        (gradedStateSpaceEquiv hP hr S).symm.toLinearMap) := by
  constructor
  · intro hf
    obtain ⟨Φ, hΦ⟩ := hP.exists_isGradedStateSpaceMap
      (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
      (fun _ _ _ _ h h' => h.isDiffeomorphic h') (fun _ _ _ _ _ _ _ =>
        Canon.DecoratedCobordism.IsComposite.isDiffeomorphic_assoc
          fun h h' => h.isDiffeomorphic h') M.toOther
    obtain ⟨g, hg, rfl⟩ := exists_isGradedStateMap hP hr hΦ
    rwa [eq_of_isGradedStateMap hf hg]
  · intro hf
    have hF := isMonoidalTranslation_toOther (r := r) hr
    have hJ := exists_linearEquiv_sphereAdaptor hr hP
    obtain rfl : f = hF.gradedMap hP hr hJ M :=
      funext fun m => ModuleCat.hom_ext (LinearMap.ext fun x => by
        refine DirectSum.of_injective m (((totalMap_lof f m x).symm.trans ?_).trans
          (hF.isTotal_gradedMap hP hr hJ M hf m x).symm)
        simp [gradedStateSpaceEquiv])
    exact hF.isGradedStateMap_gradedMap hP hr hJ M

end Published2.Links.GradedStateMap

end
