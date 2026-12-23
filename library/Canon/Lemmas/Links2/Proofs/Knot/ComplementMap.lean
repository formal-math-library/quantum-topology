import Canon.Bridge.Proofs.Knot.SphereOrientation
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Topology.Knot.Sphere.Orientation

/-!
# Homeomorphisms of knot complements that preserve orientation

The proofs read a homeomorphism between the complements of two closed subsets of the 3-sphere in the
stereographic chart and ask for local degree one there.  The official notion asks it of the radial
extension in `ℝ⁴`.  They agree.

The step from the official notion to the chart is
`Bridge.isOrientationPreservingEmbedding_of_sphere`.  For the other direction, an open embedding
whose radial extension does not have local degree one at some point gives, after a reflection of the
sphere, an embedding that has it near that point.  Then the embedding and its reflection both have
local degree one in the chart, which is impossible.

## Main results

* `isOrientationPreservingEmbedding_iff`: for open embeddings of open subsets of the sphere.
* `isOrientationPreservingComplementMap_iff`: for homeomorphisms of complements of closed subsets.
* `isOrientationPreservingComplementMap_iff_isClosed`: for homeomorphisms of arbitrary complements.
-/

open Set Metric Filter Topology Canon SphereThree

namespace Published2.Links.ComplementMap

/-- The reflection of `ℝ⁴` in the hyperplane orthogonal to the third coordinate axis. -/
noncomputable def mirror : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ℝ ∙ (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection

/-- On the unit sphere the reflection changes the sign of the third coordinate. -/
theorem mirror_coe (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : mirror q = sphereFlip q := by
  have h : inner ℝ (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) (q : EuclideanSpace ℝ (Fin 4)) =
      (q : EuclideanSpace ℝ (Fin 4)) 2 := by
    simp [EuclideanSpace.inner_single_left]
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, h]
  ext i
  fin_cases i <;> simp [sphereFlip, SphereThree.mk']
  ring

/-- The reflection of `ℝ⁴` has determinant `-1`. -/
theorem det_mirror :
    LinearMap.det (mirror.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) = -1 :=
  SphereDegree.det_reflection_orthogonal_singleton (by simp)

/-- The reflection of `ℝ³` in a horizontal plane has negative determinant. -/
theorem det_zReflectionEquiv_neg :
    LinearMap.det (zReflectionEquiv.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, zReflectionEquiv, Link.zReflection]

/-- Every nonempty open subset of the 3-sphere contains a point outside a given finite set. -/
theorem exists_mem_notMem {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : IsOpen W)
    (hne : W.Nonempty) {T : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hT : T.Finite) :
    ∃ q ∈ W, q ∉ T := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
  have : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨northPole, toSphereThree 0, (toSphereThree_ne_northPole 0).symm⟩
  obtain ⟨q, hqW, hq⟩ := (dense_univ.sdiff_finite hT).exists_mem_open hW hne
  exact ⟨q, hq, hqW.2⟩

/-- An open embedding of an open subset of the sphere that has local degree one in the stereographic
chart has a radial extension of local degree one. -/
theorem isOrientationPreserving_of_embedding
    {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {f : U → V}
    (h : IsOrientationPreservingEmbedding fun q => (f q : SphereThree)) :
    Sphere.IsOrientationPreserving f := by
  obtain ⟨hU, hf, hdeg⟩ := h
  rw [Sphere.isOrientationPreserving_iff_forall_coneExtension hU]
  intro x
  by_contra hx
  set g := Sphere.coneExtension f with hg
  have hfc : Continuous f := continuous_induced_rng.2 hf.continuous
  -- a neighbourhood of `x` in `ℝ⁴` where the radial extension is continuous and injective
  obtain ⟨C, hCo, hxC, hC⟩ : ∃ C : Set (EuclideanSpace ℝ (Fin 4)), IsOpen C ∧
      ((x : SphereThree) : EuclideanSpace ℝ (Fin 4)) ∈ C ∧ ∀ y ∈ C, ContinuousAt g y ∧
        ∃ q ∈ U, ∃ s : ℝ, 0 < s ∧ y = s • (q : EuclideanSpace ℝ (Fin 4)) := by
    obtain ⟨C, hC, hCo, hxC⟩ := _root_.eventually_nhds_iff.1
      ((Sphere.eventually_continuousAt_coneExtension hU hfc x).and
        (Sphere.eventually_exists_smul hU x.2))
    exact ⟨C, hCo, hxC, hC⟩
  have hgc : ContinuousOn g C := fun y hy => (hC y hy).1.continuousWithinAt
  have hgi : InjOn g C := by
    intro y hy z hz e
    obtain ⟨-, q, hq, s, hs, rfl⟩ := hC y hy
    obtain ⟨-, r, hr, t, ht, rfl⟩ := hC z hz
    rw [hg, Sphere.coneExtension_smul f ⟨q, hq⟩ hs, Sphere.coneExtension_smul f ⟨r, hr⟩ ht] at e
    have hst : s = t := by
      simpa [norm_smul, abs_of_pos hs, abs_of_pos ht] using congrArg norm e
    subst hst
    have := hf.injective (Subtype.ext (smul_right_injective _ hs.ne' e))
    rw [Subtype.mk.injEq] at this
    rw [this]
  -- there the reflected extension has local degree one
  have h2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hm := (LocalDegree.isOrientationPreservingAt_or_comp h2 hCo hgc hgi hxC mirror
    det_mirror).resolve_left hx
  have hev := LocalDegree.eventually_isOrientationPreservingAt hCo
    (mirror.continuous.comp_continuousOn hgc) (fun a ha b hb e => hgi ha hb (mirror.injective e))
    hxC hm
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.eventually_nhds_iff.1
    ((continuous_subtype_val.continuousAt.eventually hev).and (hU.mem_nhds x.2))
  -- a point near `x` that is no pole and is not mapped to the pole
  obtain ⟨a, haW, haT⟩ := exists_mem_notMem hWo ⟨_, hxW⟩
    (T := {northPole} ∪ Subtype.val '' {q : U | (f q : SphereThree) = northPole})
    ((finite_singleton _).union (Finite.image _ (Set.Subsingleton.finite fun p hp q hq =>
      hf.injective (hp.trans hq.symm))))
  have haU : a ∈ U := (hW a haW).2
  have haN : a ≠ northPole := fun h => haT (Or.inl h)
  have hfN : (f ⟨a, haU⟩ : SphereThree) ≠ northPole := fun h => haT (Or.inr ⟨⟨a, haU⟩, h, rfl⟩)
  obtain ⟨p, rfl⟩ : ∃ p, toSphereThree p = a := ⟨_, toSphereThree_ofSphereThree haN⟩
  -- the reflected embedding near that point
  let f' : W → (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun q =>
    ⟨sphereFlip (f ⟨q, (hW q q.2).2⟩), mem_univ _⟩
  have hf' : IsOpenEmbedding fun q => (f' q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    have hi : IsOpenEmbedding fun q : W => (⟨q, (hW q q.2).2⟩ : U) :=
      IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal hWo.isOpenEmbedding_subtypeVal
    exact sphereFlip.isOpenEmbedding.comp (hf.comp hi)
  have ho' : Sphere.IsOrientationPreserving f' := by
    rw [Sphere.isOrientationPreserving_iff_of_radial (F := mirror ∘ g) fun q s hs => by
      rw [Function.comp_apply, hg, Sphere.coneExtension_smul f ⟨q, (hW q q.2).2⟩ hs, map_smul,
        mirror_coe]]
    exact fun q hq => (hW q (interior_subset hq)).1
  have h1 := Bridge.isOrientationPreservingAt_chartExpression hWo hf' ho' haW fun h =>
    hfN ((sphereFlip_eq_northPole_iff _).1 h)
  have h0 := hdeg p haU hfN
  -- the two expressions in the chart differ by a reflection, so they cannot both preserve
  set φ := chartExpression fun q => (f q : SphereThree) with hφ
  have hval : ∀ y (h : toSphereThree y ∈ U), φ y = ofSphereThree (f ⟨toSphereThree y, h⟩) :=
    fun y h => dif_pos h
  set Q : Set U := {q | (f q : SphereThree) ≠ northPole} with hQ
  have hQo : IsOpen (Subtype.val '' Q) := hU.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_ne_fun hf.continuous continuous_const)
  have hOo : IsOpen (toSphereThree ⁻¹' (Subtype.val '' Q)) := hQo.preimage continuous_toSphereThree
  have hφc : ContinuousOn φ (toSphereThree ⁻¹' (Subtype.val '' Q)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hl : Continuous fun y : toSphereThree ⁻¹' (Subtype.val '' Q) =>
        (⟨toSphereThree y, y.2.choose_spec.2 ▸ y.2.choose.2⟩ : U) :=
      (continuous_toSphereThree.comp continuous_subtype_val).subtype_mk _
    refine (continuousOn_ofSphereThree.comp_continuous (hf.continuous.comp hl) fun y => ?_).congr
      fun y => (hval _ _).symm
    obtain ⟨y, q, hq, e⟩ := y
    simp only [mem_compl_iff, mem_singleton_iff, Function.comp_apply]
    have : (⟨toSphereThree y, e ▸ q.2⟩ : U) = q := Subtype.ext e.symm
    rw [this]
    exact hq
  have hφi : InjOn φ (toSphereThree ⁻¹' (Subtype.val '' Q)) := by
    rintro y ⟨q, hq, e⟩ z ⟨r, hr, e'⟩ h
    have hy : (⟨toSphereThree y, e ▸ q.2⟩ : U) = q := Subtype.ext e.symm
    have hz : (⟨toSphereThree z, e' ▸ r.2⟩ : U) = r := Subtype.ext e'.symm
    rw [hval y (e ▸ q.2), hval z (e' ▸ r.2), hy, hz] at h
    have := hf.injective ((toSphereThree_ofSphereThree hq).symm.trans
      ((congrArg toSphereThree h).trans (toSphereThree_ofSphereThree hr)))
    exact toSphereThree_injective (e.symm.trans ((congrArg Subtype.val this).trans e'))
  have hpO : p ∈ toSphereThree ⁻¹' (Subtype.val '' Q) := ⟨⟨_, haU⟩, hfN, rfl⟩
  have hc : ∀ᶠ y in 𝓝 p, ContinuousAt φ y :=
    eventually_of_mem (hOo.mem_nhds hpO) fun y hy => hφc.continuousAt (hOo.mem_nhds hy)
  have he : chartExpression (fun q => (f' q : SphereThree)) =ᶠ[𝓝 p] zReflectionEquiv ∘ φ := by
    refine eventually_of_mem ((hWo.preimage continuous_toSphereThree).mem_nhds haW) fun y hy => ?_
    rw [Function.comp_apply, hval y (hW _ hy).2]
    exact (dif_pos hy).trans (ofSphereThree_sphereFlip _)
  have hc' : ∀ᶠ y in 𝓝 p, ContinuousAt (chartExpression fun q => (f' q : SphereThree)) y := by
    filter_upwards [hc, he.eventuallyEq_nhds] with y hy hey
    exact (zReflectionEquiv.continuous.continuousAt.comp hy).congr hey.symm
  exact LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hOo hφc hφi hpO zReflectionEquiv
    det_zReflectionEquiv_neg (Bridge.preservingAt_of_otherPreservingAt hc h0)
    ((Bridge.preservingAt_of_otherPreservingAt hc' h1).congr he)

/-- An open embedding of an open subset of the sphere preserves orientation in the sense of the
proofs exactly when it does so in the official sense. -/
theorem isOrientationPreservingEmbedding_iff
    {U V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) {f : U → V}
    (hf : IsOpenEmbedding fun q => (f q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (IsOrientationPreservingEmbedding fun q => (f q : SphereThree)) ↔
      Sphere.IsOrientationPreserving f :=
  ⟨isOrientationPreserving_of_embedding, Bridge.isOrientationPreservingEmbedding_of_sphere hU hf⟩

/-- A homeomorphism between the complements of two closed subsets of the 3-sphere, for instance of
two knots, preserves orientation in the sense of the proofs exactly when it does so in the official
sense. -/
theorem isOrientationPreservingComplementMap_iff
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hA : IsClosed A) (hB : IsClosed B)
    (e : ↥Aᶜ ≃ₜ ↥Bᶜ) :
    IsOrientationPreservingComplementMap e ↔ SphereKnot.ComplementPreserves e :=
  isOrientationPreservingEmbedding_iff hA.isOpen_compl
    (hB.isOpen_compl.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)

/-- For subsets of the 3-sphere that need not be closed the notion of the proofs is the official one
together with the requirement that both subsets are closed. -/
theorem isOrientationPreservingComplementMap_iff_isClosed
    {A B : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (e : ↥Aᶜ ≃ₜ ↥Bᶜ) :
    IsOrientationPreservingComplementMap e ↔
      IsClosed A ∧ IsClosed B ∧ SphereKnot.ComplementPreserves e := by
  refine ⟨fun h => ?_, fun h => (isOrientationPreservingComplementMap_iff h.1 h.2.1 e).2 h.2.2⟩
  have hB : IsOpen Bᶜ := by
    have := h.2.1.isOpen_range
    rwa [range_comp' Subtype.val, e.range_coe, image_univ, Subtype.range_val] at this
  exact ⟨isOpen_compl_iff.1 h.1, isOpen_compl_iff.1 hB, isOrientationPreserving_of_embedding h⟩

end Published2.Links.ComplementMap
