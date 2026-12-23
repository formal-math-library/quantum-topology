/-
Orientability of complete hyperbolic 3-manifolds.
-/
import Canon.Lemmas.Hyperbolic.Orientation.Isometry
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Manifold3.BoundaryPlaneManifold
import Canon.Lemmas.Manifold3.GeometricPieces

/-!
# Orientable hyperbolic 3-manifolds

A complete hyperbolic 3-manifold `H³/Γ` is orientable exactly when the isometries in `Γ` preserve
the orientation of hyperbolic space, that is, come from Möbius transformations.

## Main results

* `Hyperbolic.CompleteStructure.isOriented_iff_nonempty_orientation`
-/

noncomputable section

open Set Topology Filter TopManifold FiniteTypeFoundations.LocalDegree

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type} [TopologicalSpace X] (S : CompleteStructure X)

/-- The covering by hyperbolic space read in the coordinates of `ℝ³`. -/
def coordProj : E3 → X :=
  Function.extend UpperHalfSpace.coordinates S.proj
    fun _ => S.proj (UpperHalfSpace.mk 0 1 one_pos)

/-- The covering at the coordinates of a point. -/
theorem coordProj_apply (p : UpperHalfSpace) : S.coordProj p.coordinates = S.proj p :=
  coordinates_injective.extend_apply _ _ _

/-- An isometry of the group does not change the covering. -/
theorem coordProj_coordMap {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (p : UpperHalfSpace) : S.coordProj ∘ coordMap γ =ᶠ[𝓝 p.coordinates] S.coordProj := by
  filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨p, rfl⟩]
  rintro _ ⟨q, rfl⟩
  rw [Function.comp_apply, coordMap_apply, coordProj_apply, coordProj_apply,
    S.proj_apply_of_mem hγ]

/-- The covering is an open embedding of a small connected neighbourhood of each point. -/
theorem exists_isOpenEmbedding_coordProj (p : UpperHalfSpace) :
    ∃ U : Set E3, IsOpen U ∧ IsPreconnected U ∧ p.coordinates ∈ U ∧
      U ⊆ range UpperHalfSpace.coordinates ∧ IsOpenEmbedding (U.domRestrict S.coordProj) := by
  obtain ⟨e, hp, he⟩ := S.proj_isCoveringMap.isLocalHomeomorph p
  let φ := (isOpenEmbedding_coordinates.toOpenPartialHomeomorph _).symm.trans e
  have hinv : ∀ q : UpperHalfSpace,
      (isOpenEmbedding_coordinates.toOpenPartialHomeomorph _).symm q.coordinates = q := fun q =>
    isOpenEmbedding_coordinates.toOpenPartialHomeomorph_left_inv _
  have hsource : φ.source = UpperHalfSpace.coordinates '' e.source := by
    ext v
    simp only [φ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      rw [mem_preimage, hinv] at hq
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, rfl⟩, by rwa [mem_preimage, hinv]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_source p.coordinates
    (hsource ▸ mem_image_of_mem _ hp)
  refine ⟨Metric.ball p.coordinates r, Metric.isOpen_ball,
    (convex_ball _ _).isPreconnected, Metric.mem_ball_self hr,
    hball.trans (hsource ▸ image_subset_range _ _), ?_⟩
  convert φ.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.of_comp (inclusion hball) φ.open_source.isOpenEmbedding_subtypeVal
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal) using 1
  funext v
  have hv := hball v.2
  rw [hsource] at hv
  obtain ⟨q, hq, hqv⟩ := hv
  simp only [Set.domRestrict_apply, Function.comp_apply, ← hqv, coordProj_apply]
  rw [show φ q.coordinates = e ((isOpenEmbedding_coordinates.toOpenPartialHomeomorph _).symm
    q.coordinates) from rfl, hinv, he]

/-- The standard classes at the points over one point of an oriented manifold have one image. -/
theorem exists_carries_coordProj (hS : S.IsOriented) :
    ∃ ν : ClassFamily 3 X, ∀ p : UpperHalfSpace,
      Carries stdClass ν S.coordProj p.coordinates := by
  choose U hU _ hpU _ hemb using S.exists_isOpenEmbedding_coordProj
  choose ν hν using fun p => exists_carries (hU p) (hemb p) stdClass
  refine ⟨fun x => ν (S.proj_surj x).choose x, fun p => ?_⟩
  set q := (S.proj_surj (S.coordProj p.coordinates)).choose with hq
  have hqp : S.proj q = S.proj p :=
    (S.proj_surj (S.coordProj p.coordinates)).choose_spec.trans (S.coordProj_apply p)
  obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  obtain ⟨A, rfl⟩ := hS hγ
  have h := (carries_moebius A p).comp (g := S.coordProj) (κ := ν q)
    (by rw [coordMap_apply, hγp]; exact hν q _ (hpU q))
  exact (h.congr (S.coordProj_coordMap hγ p)).congr_target (ν' := fun x =>
    ν (S.proj_surj x).choose x) rfl

/-- The covering carries the standard classes to one orientation of the manifold or its
opposite. -/
theorem carries_or_carries_neg_coordProj {ν : ClassFamily 3 X} (hν : IsFamilyOn ν univ) :
    (∀ p : UpperHalfSpace, Carries stdClass ν S.coordProj p.coordinates) ∨
      ∀ p : UpperHalfSpace, Carries stdClass (-ν) S.coordProj p.coordinates := by
  have := S.t2Space_and_secondCountableTopology.1
  have := regularSpace_of_manifold S.isTopologicalManifold
  have hloc : ∀ p : UpperHalfSpace, ∃ U : Set E3, IsOpen U ∧ p.coordinates ∈ U ∧
      ((∀ v ∈ U, Carries stdClass ν S.coordProj v) ∨
        ∀ v ∈ U, Carries stdClass (-ν) S.coordProj v) := fun p => by
    obtain ⟨U, hU, hUc, hpU, -, hemb⟩ := S.exists_isOpenEmbedding_coordProj p
    exact ⟨U, hU, hpU, carries_or_carries_neg (isFamilyOn_stdClass.mono hU (subset_univ U)) hν hUc
      hemb (mapsTo_univ _ _)⟩
  let P : Set UpperHalfSpace := {p | Carries stdClass ν S.coordProj p.coordinates}
  have hP : IsClopen P := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
      obtain ⟨U, hU, hpU, h | h⟩ := hloc p
      · exact absurd (h _ hpU) hp
      · filter_upwards [(hU.preimage continuous_coordinates).mem_nhds hpU] with q hq hq'
        exact hν.ne_neg (mem_univ _) (hq'.unique (h _ hq))
    · refine isOpen_iff_mem_nhds.2 fun p hp => ?_
      obtain ⟨U, hU, hpU, h | h⟩ := hloc p
      · filter_upwards [(hU.preimage continuous_coordinates).mem_nhds hpU] with q hq
        exact h _ hq
      · exact absurd (Carries.unique hp (h _ hpU)) (hν.ne_neg (mem_univ _))
  rcases isClopen_iff.1 hP with h | h
  · refine .inr fun p => ?_
    obtain ⟨U, -, hpU, h' | h'⟩ := hloc p
    · exact absurd (show p ∈ P from h' _ hpU) (h ▸ notMem_empty p)
    · exact h' _ hpU
  · exact .inl fun p => show p ∈ P from h ▸ mem_univ p

/-- **A complete hyperbolic 3-manifold is orientable exactly when its group consists of isometries
of Möbius transformations.** -/
theorem isOriented_iff_nonempty_orientation :
    S.IsOriented ↔ Nonempty (TopManifold.Orientation 3 X) := by
  have := S.t2Space_and_secondCountableTopology.1
  have hX := S.isTopologicalManifold
  have := regularSpace_of_manifold hX
  have hint : manifoldInterior 3 X = univ := eq_univ_of_forall fun x {_} hx => by
    rw [S.boundary_eq_empty] at hx
    exact hx
  constructor
  · intro hS
    obtain ⟨ν, hν⟩ := S.exists_carries_coordProj hS
    refine ⟨(exists_orientation hX (μ := ν) ?_).choose⟩
    rw [hint]
    refine IsFamilyOn.of_local fun x _ => ?_
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨U, hU, -, hpU, hUr, hemb⟩ := S.exists_isOpenEmbedding_coordProj p
    refine ⟨S.coordProj '' U, ⟨_, hpU, S.coordProj_apply p⟩, subset_univ _,
      (isFamilyOn_stdClass.mono hU (subset_univ U)).image hemb fun v hv => ?_⟩
    obtain ⟨q, rfl⟩ := hUr hv
    exact hν q
  · rintro ⟨o⟩ γ hγ
    have hν : IsFamilyOn (localClass o) univ := hint ▸ isFamilyOn_localClass o hX
    obtain ⟨hc, hi⟩ := continuousOn_injOn_coordMap γ.continuous γ.injective
    obtain ⟨d, rfl | rfl, hd⟩ := exists_mapDegree isOpenEmbedding_coordinates.isOpen_range
      isPreconnected_range_coordinates hc hi
    · exact (preservesStandardOrientation_isometry_iff γ).1
        ((preservesStandardOrientation_iff isOpenEmbedding_coordinates.isOpen_range hc hi).2
          fun v hv => by simpa using hd v hv)
    exfalso
    have key : ∀ μ : ClassFamily 3 X, IsFamilyOn μ univ →
        ¬ ∀ p : UpperHalfSpace, Carries stdClass μ S.coordProj p.coordinates := fun μ hμ h => by
      let p := UpperHalfSpace.mk 0 1 one_pos
      have h₁ := (hd _ ⟨p, rfl⟩).comp (Carries.zsmul (h (γ p)) (-1) |> fun h' => by
        rwa [coordMap_apply])
      rw [neg_one_smul] at h₁
      exact hμ.ne_neg (mem_univ _) ((h p).unique (h₁.congr (S.coordProj_coordMap hγ p)))
    exact (S.carries_or_carries_neg_coordProj hν).elim (key _ hν) (key _ hν.neg)

end CompleteStructure

end Hyperbolic

end
