/-
Horizontal discs in the solid cylinder.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.EssentialDisc

/-!
# Horizontal discs in the solid cylinder

The solid cylinder `D² × ℝ` is a 3-manifold whose boundary is the side `S¹ × ℝ`.  Its horizontal
discs are properly embedded, and so is the middle level of every open set homeomorphic to it.

## Main results

* `Published2.DiscSystem.isProperDisc_range`: the middle level of an open solid cylinder is a
  properly embedded disc.
* `Published2.DiscSystem.connectedComponentIn_levels`: the components of a union of horizontal
  discs.
* `Published2.DiscSystem.isProperDisc_punctured`,
  `Published2.DiscSystem.not_isOpenEmbedding_punctured`: a properly embedded disc without a product
  neighbourhood.
-/

open Set Topology Metric TopManifold
open scoped Manifold

namespace Published2.DiscSystem

/-- A connected set has no more than one component. -/
theorem locallyFinite_components {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) : LocallyFinite fun D : connectedComponentIn A '' A => (D : Set X) := by
  have : Subsingleton (connectedComponentIn A '' A) := by
    refine subsingleton_coe _ |>.2 ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hA.connectedComponentIn hx, hA.connectedComponentIn hy]
  exact locallyFinite_of_finite _

/-- The components of a subset of a subspace are components in the whole space. -/
theorem image_connectedComponentIn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {A : Set X} {x : X} (hx : x ∈ A) :
    f '' connectedComponentIn A x = connectedComponentIn (f '' A) (f x) := by
  refine (hf.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm fun y hy => ?_
  have hr : f '' (f ⁻¹' connectedComponentIn (f '' A) (f x)) =
      connectedComponentIn (f '' A) (f x) :=
    image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans (image_subset_range f A))
  have hsub : f ⁻¹' connectedComponentIn (f '' A) (f x) ⊆ connectedComponentIn A x :=
    (hf.isInducing.isPreconnected_image.1
      (hr.symm ▸ isPreconnected_connectedComponentIn)).subset_connectedComponentIn
        (mem_connectedComponentIn (mem_image_of_mem f hx)) fun z hz =>
          hf.injective.mem_set_image.1 (connectedComponentIn_subset _ _ hz)
  exact image_mono hsub (hr.symm ▸ hy)

/-- The boundary of the solid cylinder `D² × ℝ` is its side. -/
theorem boundary_cylinder :
    boundary 3 (closedBall (0 : ℂ) 1 × ℝ) = {p | ‖(p.1 : ℂ)‖ = 1} := by
  ext ⟨z, t⟩
  have h := mem_boundary_prod_iff (k := 2) (m := 1) (y := z) (x := t)
    (Manifold3.exists_complexClosedBall_chart z)
    ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ t⟩
  change (z, t) ∈ boundary 3 (closedBall (0 : ℂ) 1 × ℝ) ↔ _ at h
  rw [h, boundary_complexClosedBall]
  rfl

/-- The level `0` of an open set homeomorphic to the solid cylinder is a properly embedded disc. -/
theorem isProperDisc_range {X : Type*} [TopologicalSpace X] {h : closedBall (0 : ℂ) 1 × ℝ → X}
    (hh : IsOpenEmbedding h) : Manifold3.IsProperDisc (range fun z => h (z, 0)) := by
  refine ⟨fun z => h (z, 0), hh.isEmbedding.comp (isEmbedding_prodMkLeft 0), rfl, ?_⟩
  ext z
  refine (mem_boundary_iff_of_isOpenEmbedding hh (z, (0 : ℝ))).trans ?_
  rw [boundary_cylinder]
  rfl

/-- A parametrised product neighbourhood of a disc gives a product neighbourhood of the subset. -/
theorem exists_neighbourhood_of_isOpenEmbedding {X : Type*} [TopologicalSpace X]
    {g : closedBall (0 : ℂ) 1 × ℝ → X} (hg : IsOpenEmbedding g) {D : Set X}
    (hD : range (fun z => g (z, 0)) = D) :
    ∃ h : D × ℝ → X, IsOpenEmbedding h ∧ ∀ y, h (y, 0) = y := by
  let e : closedBall (0 : ℂ) 1 ≃ₜ D :=
    (hg.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans (.setCongr hD)
  exact ⟨fun p => g (e.symm p.1, p.2), hg.comp (e.symm.prodCongr (.refl ℝ)).isOpenEmbedding,
    fun y => congrArg Subtype.val (e.apply_symm_apply y)⟩

/-! ### Horizontal discs -/

/-- The solid cylinder moved up by `t`. -/
theorem isOpenEmbedding_moveUp (t : ℝ) : IsOpenEmbedding
    fun p : closedBall (0 : ℂ) 1 × ℝ => (p.1, p.2 + t) :=
  ((Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr (Homeomorph.addRight t)).isOpenEmbedding

/-- The horizontal disc at the height `t`. -/
theorem range_moveUp (t : ℝ) : (range fun z : closedBall (0 : ℂ) 1 => (z, (0 : ℝ) + t)) =
    Prod.snd ⁻¹' {t} := by
  ext ⟨z, s⟩
  simp [eq_comm]

/-- The disc at one height is connected. -/
theorem isPreconnected_level (t : ℝ) :
    IsPreconnected (Prod.snd ⁻¹' {t} : Set (closedBall (0 : ℂ) 1 × ℝ)) := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  rw [← range_moveUp]
  exact isPreconnected_range (by fun_prop)

/-- The components of a union of horizontal discs at separated heights are the discs. -/
theorem connectedComponentIn_levels {V : Set ℝ} (hV : IsTotallyDisconnected V)
    {x : closedBall (0 : ℂ) 1 × ℝ} (hx : x.2 ∈ V) :
    connectedComponentIn (Prod.snd ⁻¹' V) x = Prod.snd ⁻¹' {x.2} :=
  Subset.antisymm (fun _ hp => hV _ (image_subset_iff.2 (connectedComponentIn_subset _ _))
      (isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn)
      (mem_image_of_mem _ hp) (mem_image_of_mem _ (mem_connectedComponentIn hx)))
    ((isPreconnected_level x.2).subset_connectedComponentIn rfl
      (preimage_mono (singleton_subset_iff.2 hx)))

/-! ### A disc without product neighbourhood -/

/-- The solid cylinder without its axis, except for the point of the axis at the height `0`. -/
def punctured : Set (closedBall (0 : ℂ) 1 × ℝ) := {p | p.1 = ⟨0, by simp⟩ → p.2 = 0}

/-- The point of the punctured cylinder on the axis. -/
def centre : punctured := ⟨(⟨0, by simp⟩, 0), fun _ => rfl⟩

/-- The punctured cylinder is not locally compact at the point on the axis. -/
theorem not_isCompact_of_mem_nhds_centre {K : Set punctured} (hK : K ∈ 𝓝 centre) :
    ¬ IsCompact K := fun hc => by
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  have : Nontrivial (closedBall (0 : ℂ) 1) := ⟨⟨0, by simp⟩, ⟨1, by simp⟩, by simp⟩
  obtain ⟨U, hU, hUK⟩ := (mem_nhds_subtype _ _ _).1 hK
  obtain ⟨V, hVU, hV, hV0⟩ := _root_.mem_nhds_iff.1 hU
  have hc0 : Continuous fun t : ℝ => ((⟨0, by simp⟩, t) : closedBall (0 : ℂ) 1 × ℝ) := by fun_prop
  obtain ⟨t, ht, ht0⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (nhdsWithin_le_nhds (hc0.continuousAt.preimage_mem_nhds (hV.mem_nhds hV0)))
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)))
  have hd : Dense (Prod.fst ⁻¹' {⟨0, by simp⟩}ᶜ : Set (closedBall (0 : ℂ) 1 × ℝ)) :=
    (dense_compl_singleton _).preimage isOpenMap_fst
  have h1 : ((⟨0, by simp⟩, t) : closedBall (0 : ℂ) 1 × ℝ) ∈ Subtype.val '' K := by
    rw [← (hc.image continuous_subtype_val).isClosed.closure_eq]
    refine closure_mono ?_ (hd.open_subset_closure_inter hV ht)
    rintro p ⟨hpV, hp⟩
    exact ⟨⟨p, fun h => absurd h hp⟩, hUK (hVU hpV), rfl⟩
  obtain ⟨p, -, hp⟩ := h1
  exact ht0 ((congrArg Prod.snd hp).symm.trans (p.2 (congrArg Prod.fst hp)))

/-- The level `0` of the punctured cylinder is a properly embedded disc. -/
theorem isProperDisc_punctured : Manifold3.IsProperDisc {x : punctured | x.1.2 = 0} := by
  have hf : IsEmbedding fun z : closedBall (0 : ℂ) 1 => (⟨(z, 0), fun _ => rfl⟩ : punctured) :=
    (isEmbedding_prodMkLeft (0 : ℝ)).codRestrict punctured fun _ _ => rfl
  refine ⟨_, hf, ?_, ?_⟩
  · ext x
    exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hx => ⟨x.1.1, Subtype.ext (Prod.ext rfl hx.symm)⟩⟩
  ext z
  by_cases hz : z = ⟨0, by simp⟩
  · subst hz
    refine iff_of_false (fun ⟨Φ, hΦ, _⟩ => ?_) (by simp)
    have : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
    obtain ⟨K, hK, hKt, hKc⟩ := local_compact_nhds (Φ.open_target.mem_nhds (Φ.map_source hΦ))
    refine not_isCompact_of_mem_nhds_centre (K := Φ.symm '' K) ?_
      (hKc.image_of_continuousOn (Φ.continuousOn_symm.mono hKt))
    have h := Φ.symm.image_mem_nhds (Φ.map_source hΦ) hK
    rwa [Φ.left_inv hΦ] at h
  · let V : Set (closedBall (0 : ℂ) 1 × ℝ) := Prod.fst ⁻¹' {⟨0, by simp⟩}ᶜ
    have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_fst
    have hVP : V ⊆ punctured := fun p hp h => absurd h hp
    have hi : IsOpenEmbedding (inclusion hVP) := ⟨.inclusion hVP, by
      rw [range_inclusion]
      exact hV.preimage continuous_subtype_val⟩
    have h1 := mem_boundary_iff_of_isOpenEmbedding (n := 3) hi ⟨(z, 0), hz⟩
    have h2 := mem_boundary_iff_of_isOpenEmbedding (n := 3) hV.isOpenEmbedding_subtypeVal
      ⟨(z, 0), hz⟩
    rw [boundary_cylinder] at h2
    exact h1.trans h2.symm

/-- The level `0` of the punctured cylinder is connected. -/
theorem isPreconnected_punctured : IsPreconnected {x : punctured | x.1.2 = 0} := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  obtain ⟨f, hf, hr, -⟩ := isProperDisc_punctured
  exact hr ▸ isPreconnected_range hf.continuous

/-- The level `0` of the punctured cylinder has no product neighbourhood. -/
theorem not_isOpenEmbedding_punctured (h : {x : punctured | x.1.2 = 0} × ℝ → punctured)
    (h0 : ∀ y, h (y, 0) = y) : ¬ IsOpenEmbedding h := fun hh => by
  have : CompactSpace {x : punctured | x.1.2 = 0} := by
    obtain ⟨f, hf, hr, -⟩ := isProperDisc_punctured
    exact isCompact_iff_compactSpace.1 (hr ▸ isCompact_range hf.continuous)
  refine not_isCompact_of_mem_nhds_centre (K := h '' (univ ×ˢ Icc (-1) 1)) ?_
    ((isCompact_univ.prod isCompact_Icc).image hh.continuous)
  have h1 := hh.isOpenMap.image_mem_nhds (x := (⟨centre, rfl⟩, 0))
    (prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos))
  rwa [h0] at h1

end Published2.DiscSystem
