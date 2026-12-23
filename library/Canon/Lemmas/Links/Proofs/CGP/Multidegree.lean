import Canon.Bridge.Proofs.CGP.State.GradedRelabel
import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface
import Canon.Lemmas.SharedLemmasB.Proofs.Multidegree

/-!
# The parts of a multidegree

The degree cylinders of a decorated surface split its vector space into the parts `V_k` of the
multidegrees `k`. A decorated surface `CGP.DecoratedSurface` is the same as a surface
`Canon.DecoratedSurface` up to the order of its marked points and the sign of its cohomology class.
The vector spaces of the two are isomorphic, and because of the sign the part
`CGP.multidegreePart` of the multidegree `k` corresponds to the part `Canon.multidegreePart` of the
multidegree `-k`.

## Main results

* `Published.Links.Multidegree.exists_equiv_map_multidegreePart`: the two parts agree.
* `Published.Links.Multidegree.exists_equiv_map_multidegreePart_ofOther`: the same, starting from a
  surface `Canon.DecoratedSurface`.
-/

open SharedLemmasB.DecoratedSurface CGP
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.Multidegree

variable {r : ℕ} [r.AtLeastTwo] {P : Canon.StatePairing r}

/-- **The parts of a multidegree.** Let `S` be a decorated surface and let `4` not divide the level.
An isomorphism of the two vector spaces of `S`, which carries the vector of each cobordism to the
vector of the same cobordism, carries the part `CGP.multidegreePart S k` onto the part
`Canon.multidegreePart` of the opposite multidegree `-k`, for all `k`. -/
theorem exists_equiv_map_multidegreePart [NeZero r] (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
    (S : DecoratedSurface r) :
    ∃ e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S.toOther,
      (∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (M : DecoratedCobordism E S),
        e (StateSpace.of M) = Canon.universalSpace.vector (P _) M.toOther.changeEmptyIn) ∧
      ∀ k, (multidegreePart S k).map e.toLinearMap =
        Canon.multidegreePart P S.toOther fun i => -k i :=
  ⟨(isMonoidalTranslation_toOther hr).toIsTranslation.equiv hP hr S,
    fun _ _ => (isMonoidalTranslation_toOther hr).toIsTranslation.equiv_mk hP hr,
    SharedLemmasB.Multidegree.map_multidegreePart_equiv hP hr S⟩

/-- The decorated surface `ofOther T` with a set of marked points, which belongs to the surface `T`
with a list of marked points, becomes `T` again when its marked points are numbered as in `T`. -/
def relabelling (T : Canon.DecoratedSurface r) : (ofOther T).toOther.Relabelling T where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) T.surface.carrier ∞
  preserves := by
    change Canon.IsOrientationPreserving
      (Manifold.Orientation.ofOther T.surface.orientation).toOther T.surface.orientation id
    rw [Manifold.Orientation.toOther_ofOther]
    exact Canon.isOrientationPreserving_id _
  pointEquiv := order T
  range_basePoint := Set.image_id _
  point_eq p := by
    rw [← point_toOther_ofOther]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        L ((ofOther T).toOther.point p).2)
      (mfderiv_id (I := 𝓡 2) (x := ((ofOther T).toOther.point p).proj))).symm)
  sign_eq p := by
    change _ = !((ofOther T).mark p).positive
    rw [mark_ofOther]
    exact (Bool.not_not _).symm
  colour_eq p := by
    change _ = Bridge.toOtherObj ((ofOther T).mark p).colour
    rw [mark_ofOther]
    exact (Bridge.toOtherObj_ofOtherObj _).symm
  omega_eq g h hg := by
    have e : (ofOther T).toOther.omega = Canon.RelativeCohomologyOne.map
        ((complOf T).comp (ofOther T).markCompl)
        ((mapsTo_complOf T).comp (ofOther T).mapsTo_markCompl) T.omega :=
      (congrArg (fun u => -Canon.RelativeCohomologyOne.map (ofOther T).markCompl
        (ofOther T).mapsTo_markCompl u) (AddEquiv.apply_symm_apply _ (classOf T))).trans
        (neg_map_neg_map _ (ofOther T).mapsTo_markCompl _ (mapsTo_complOf T) T.omega)
    rw [e]
    refine (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans
      (Eq.trans ?_ (Canon.RelativeCohomologyOne.map_id T.omega))
    exact Canon.RelativeCohomologyOne.map_congr
      (ContinuousMap.ext fun y => Subtype.ext (hg y)) _ _ _
  lagrangian_eq := by
    refine (Submodule.map_comap_eq_of_surjective
      (AlgebraicTopology.otherRealCohomologyEquiv T.surface.carrier).surjective
      T.lagrangian).symm.trans ?_
    exact Submodule.ext fun u => Iff.of_eq (congrArg (· ∈ (ofOther T).toOther.lagrangian)
      (Canon.RealFirstCohomology.map_id_apply u).symm)

/-- The order of the marked points does not matter for the parts of the multidegrees. -/
theorem map_multidegreePart_relabelling (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
    (T : Canon.DecoratedSurface r)
    {e : Canon.decoratedStateSpace P (ofOther T).toOther ≃ₗ[ℂ] Canon.decoratedStateSpace P T}
    (he : ∀ W, e (Canon.universalSpace.vector (P _) W) =
      Canon.universalSpace.vector (P T) (W.relabel (relabelling T)))
    (k : Fin T.numComponents → ℤ) :
    (Canon.multidegreePart P (ofOther T).toOther k).map e.toLinearMap =
      Canon.multidegreePart P T k := by
  have he' : ∀ W, e.symm (Canon.universalSpace.vector (P T) W) =
      Canon.universalSpace.vector (P _) (W.relabel (relabelling T).symm) := fun W => by
    rw [LinearEquiv.symm_apply_eq, he]
    exact hP.vector_eq_of_isDiffeomorphic
      (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
      ((Canon.DecoratedCobordism.isDiffeomorphic_relabel_relabel W _ _).trans
        (Canon.DecoratedCobordism.isDiffeomorphic_relabel_of_eq W _ fun _ => rfl)).symm
  refine le_antisymm (hP.map_multidegreePart_relabel_le hr (relabelling T) (Equiv.refl _)
    (fun _ => rfl) he k) fun y hy => ?_
  exact (Submodule.mem_map_equiv _).2 (hP.map_multidegreePart_relabel_le hr (relabelling T).symm
    (Equiv.refl _) (fun _ => rfl) he' k ⟨y, hy, rfl⟩)

/-- **The parts of a multidegree**, starting from a surface `T` of the type
`Canon.DecoratedSurface`: an isomorphism of the vector spaces, which carries the vector of each
cobordism to the vector of the same cobordism, carries the part of the multidegree `k` in
`CGP.multidegreePart` onto the part of the multidegree `-k` in `Canon.multidegreePart`. -/
theorem exists_equiv_map_multidegreePart_ofOther [NeZero r] (hP : Canon.IsStatePairing P)
    (hr : ¬ 4 ∣ r) (T : Canon.DecoratedSurface r) :
    ∃ e : StateSpace r (ofOther T) ≃ₗ[ℂ] Canon.decoratedStateSpace P T,
      (∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier]
        (M : DecoratedCobordism E (ofOther T)), e (StateSpace.of M) =
          Canon.universalSpace.vector (P T) (M.toOther.changeEmptyIn.relabel (relabelling T))) ∧
      ∀ k, (multidegreePart (ofOther T) k).map e.toLinearMap =
        Canon.multidegreePart P T fun i => -k i := by
  obtain ⟨e, he, hk⟩ := exists_equiv_map_multidegreePart hP hr (ofOther T)
  obtain ⟨e', he'⟩ := hP.exists_linearEquiv_relabel
    (fun _ _ _ _ h h' => h.isDiffeomorphic h')
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr) (relabelling T)
  exact ⟨e.trans e', fun E _ M => (congrArg e' (he E M)).trans (he' _), fun k =>
    (Submodule.map_comp _ _ _).trans ((congrArg _ (hk k)).trans
      (map_multidegreePart_relabelling hP hr T he' _))⟩

end Published.Links.Multidegree
