import Canon.Lemmas.Links.Proofs.CGP.Multidegree
import Canon.Lemmas.Links.Proofs.CGP.UnitMap

/-!
# The parts of a multidegree of the graded vector spaces

The graded vector space of a decorated surface is the sum over all integers `m` of the vector spaces
of the disjoint unions of the surface and a sphere of degree `-m`. The multidegrees `k`, one integer
for each component of the surface, refine the degree: the part of the multidegree `k` lies in the
part of the degree `∑ kᵢ`.

The library has two presentations of these parts, `CGP.gradedMultidegreePart` over the surfaces
`CGP.DecoratedSurface`, and `Canon.gradedMultidegreePart` over the surfaces
`Canon.DecoratedSurface`. The second type of surfaces carries the opposite cohomology classes, so
the part of the multidegree `k` in the one presentation is that of `-k` in the other.

## Main results

* `Published.Links.GradedMultidegree.exists_equiv_map_gradedMultidegreePart`: the two parts agree,
  along isomorphisms that keep the maps of cobordisms.
* `Published.Links.GradedMultidegree.exists_equiv_map_gradedMultidegreePart_ofOther`: the same,
  starting from a surface `Canon.DecoratedSurface`.
-/

open SharedLemmasB SharedLemmasB.DecoratedSurface CGP
open scoped DirectSum

noncomputable section

namespace Published.Links.GradedMultidegree

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] (h4 : ¬ 4 ∣ r) {P : Canon.StatePairing r}
  (hP : Canon.IsStatePairing P)

/-- The isomorphism of the graded vector spaces of a decorated surface carries the part of the
multidegree `k` onto the part of the multidegree `-k`. -/
theorem map_gradedMultidegreePart_gradedStateSpaceEquiv (S : DecoratedSurface r)
    (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m) :
    (gradedMultidegreePart S k m hm).map ((gradedStateSpaceEquiv h4 hP S).toLinearMap ∘ₗ
        DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m) =
      Canon.gradedMultidegreePart P S.toOther fun i => -k i :=
  (isMonoidalTranslation_toOther h4).map_gradedMultidegreePart_totalEquiv hP h4
    (fun k B => exists_linearEquiv_sphereAdaptor h4 hP k B)
    (isDiffeomorphic_state_toOther_degreeShift (isMonoidalTranslation_toOther h4)) k m hm

include h4 hP in
/-- **The parts of a multidegree of the graded vector spaces.** Let `4` not divide the level. There
are isomorphisms `Θ S` from the graded vector spaces of the decorated surfaces `S` to those of the
same surfaces `S.toOther` in the other presentation, which carry

* the map of each decorated cobordism to the map of the same cobordism;
* the part `CGP.gradedMultidegreePart S k` onto the part `Canon.gradedMultidegreePart` of the
  opposite multidegree `-k`, for all `k`. -/
theorem exists_equiv_map_gradedMultidegreePart :
    ∃ Θ : ∀ S : DecoratedSurface r,
        (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther,
      (∀ {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
        {f : GradedStateSpace S ⟶ GradedStateSpace T} {F},
        IsGradedStateMap M f → Canon.IsGradedStateSpaceMap P M.toOther F →
          ∀ (m : ℤ) (x : StateSpace r (S.sum (sphere r (-m)))),
            Θ T (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (T.sum (sphere r (-m)))) m
              ((f m).hom x)) = F (Θ S (DirectSum.lof ℂ ℤ _ m x))) ∧
      ∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m),
        (gradedMultidegreePart S k m hm).map ((Θ S).toLinearMap ∘ₗ
            DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m) =
          Canon.gradedMultidegreePart P S.toOther fun i => -k i :=
  ⟨gradedStateSpaceEquiv h4 hP, fun hf hF => GradedTheory.gradedStateSpaceEquiv_map h4 hP hf hF,
    map_gradedMultidegreePart_gradedStateSpaceEquiv h4 hP⟩

/-- **The parts of a multidegree of the graded vector spaces**, starting from a surface `T` of the
type `Canon.DecoratedSurface`. The graded vector space of `T` is isomorphic to that of the same
surface `ofOther T` in the other presentation: the isomorphism is that of
`exists_equiv_map_gradedMultidegreePart`, followed by the map `R` that puts the marked points back
into the order of `T`. It carries the part `CGP.gradedMultidegreePart` of the multidegree `k` onto
the part `Canon.gradedMultidegreePart` of the multidegree `-k`. -/
theorem exists_equiv_map_gradedMultidegreePart_ofOther (T : Canon.DecoratedSurface r) :
    ∃ e : (⨁ m : ℤ, StateSpace r ((ofOther T).sum (sphere r (-m)))) ≃ₗ[ℂ]
        Canon.gradedStateSpace P T,
      (∃ R, Canon.IsGradedStateSpaceMap P ((ofOther T).toOther.identityCylinder.relabel
          (Multidegree.relabelling T)) R ∧
        ∀ x, e x = R (gradedStateSpaceEquiv h4 hP (ofOther T) x)) ∧
      ∀ (k : Fin T.numComponents → ℤ) (m : ℤ) (hm : ∑ i, k i = m),
        (gradedMultidegreePart (ofOther T) k m hm).map (e.toLinearMap ∘ₗ
            DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r ((ofOther T).sum (sphere r (-m)))) m) =
          Canon.gradedMultidegreePart P T fun i => -k i := by
  obtain ⟨_, _, -, -, _, hmon⟩ := hP.exists_isMonoidalFunctor_of_not_dvd h4
  let L := Multidegree.relabelling T
  let R := LinearEquiv.ofBijective _ (RelabelProduct.bijective_relabelMap hmon L)
  refine ⟨(gradedStateSpaceEquiv h4 hP (ofOther T)).trans R,
    ⟨R, RelabelProduct.isMap_relabelMap hmon L, fun _ => rfl⟩, fun k m hm => ?_⟩
  have h := hP.map_gradedMultidegreePart_relabel h4 L (Equiv.refl _) (fun _ => rfl)
    (RelabelProduct.isMap_relabelMap hmon L) (RelabelProduct.isMap_relabelMap hmon L.symm)
    (fun y => LinearMap.congr_fun ((RelabelProduct.relabelMap_trans hmon L.symm L).symm.trans
      (RelabelProduct.relabelMap_self hmon fun y => L.toDiffeomorph.apply_symm_apply y)) y)
    fun i => -k i
  rw [← map_gradedMultidegreePart_gradedStateSpaceEquiv h4 hP (ofOther T) k m hm,
    ← Submodule.map_comp] at h
  exact h

end Published.Links.GradedMultidegree
