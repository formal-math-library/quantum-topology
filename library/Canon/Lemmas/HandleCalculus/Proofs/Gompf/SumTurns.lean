/-
Turns which bound and connected sums with spin manifolds.
-/
import Canon.Lemmas.FundamentalGroup.UnionFactor
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.NullFrames
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Turns in connected sums

No turn bounds in the connected sum of a connected closed four-manifold in which none does and a
simply connected spin one.  So the universal coverings of all sums with products of two spheres are
spin if that of the manifold is.

## Main results

* `HandleCalculus.Wall.not_turnBounds_interiorSum`: the sum with a simply connected spin manifold.
* `HandleCalculus.Wall.not_turnBounds_sphereProductSum`: the sum with a product of two spheres.
-/

open Set Function Filter Topology Canon FundamentalGroup
open BordismB (IsSphereProductSum)
open FurtherTheorems.StableTheory (turnBounds_univ)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z S W : ClosedFour}

private theorem hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- A bounding turn at a point of a set, among the frames over it. -/
theorem exists_isPlaneTurn_of_turnBounds {O : Set Z.carrier} {z : Z.carrier} (hz : z ∈ O)
    (h : TurnBounds univ z) : ∃ γ : C(Circle, ↥(framesOn Z.orientation O)),
      IsPlaneTurn ((frameIncl Z.orientation O).comp γ) ∧
        ((frameIncl Z.orientation O).comp γ).Nullhomotopic := by
  obtain ⟨q, rfl, K, -⟩ := h
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := Z.orientation) hE
  let r := q.rotationLoop ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp [Fin.ext_iff])
  have hm : ∀ θ, e (r θ) ∈ framesOn Z.orientation O := fun θ => by
    show Canon.PositiveFrames.foot Z.orientation.toOther 4 (e (r θ)) ∈ O
    rw [← proj_otherHomeomorph_symm hE]
    show Manifold.OrientedFrameBundle.proj (e.symm (e _)) ∈ O
    rw [e.symm_apply_apply]
    exact hz
  refine ⟨⟨fun θ => ⟨e (r θ), hm θ⟩, (e.continuous.comp r.continuous).subtype_mk hm⟩,
    (Manifold.SpinStructureB.isPlaneTurn_iff hE (by norm_num) _).2 ⟨q, rfl⟩, e q, ?_⟩
  exact (ContinuousMap.Homotopic.refl (⟨e, e.continuous⟩ : C(_, _))).comp ⟨K⟩

/-- **Curves contractible in a union.**  A map of one part of a union makes the closed curves
contractible which are so in the union, if on the overlap it does so for those of class zero, for a
class modulo two of the other part. -/
theorem nullhomotopic_comp_of_union {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V))
    (f : C(↥U, Y)) (v : singularHomology 1 ↥V →+ ZMod 2)
    (hv : ∃ δ : C(Circle, ↥(U ∩ V)), v (closedCurveClass
      ((ContinuousMap.inclusion inter_subset_right).comp δ)) = 1)
    (hf : ∀ δ : C(Circle, ↥(U ∩ V)), v (closedCurveClass
      ((ContinuousMap.inclusion inter_subset_right).comp δ)) = 0 →
        (f.comp ((ContinuousMap.inclusion inter_subset_left).comp δ)).Nullhomotopic)
    {γ : C(Circle, ↥U)} (hγ : ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)).comp
      γ).Nullhomotopic) : (f.comp γ).Nullhomotopic := by
  obtain ⟨x₀, hx₀⟩ := hUVc.nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have := isPathConnected_iff_pathConnectedSpace.1 hUVc
  obtain ⟨g, hg⟩ := exists_representsLoop (⟨x₀, hx₀.1⟩ : ↥U) γ
  have hsv : ∀ {c : FundamentalGroup ↥(U ∩ V) ⟨x₀, hx₀⟩} {δ : C(Circle, ↥(U ∩ V))},
      RepresentsLoop c δ → Additive.ofMul (Canon.signHom (⟨x₀, hx₀.2⟩ : ↥V) v
        (map (ContinuousMap.inclusion inter_subset_right) _ c)) =
          signEquiv.symm (v (closedCurveClass
            ((ContinuousMap.inclusion inter_subset_right).comp δ))) :=
    fun {c δ} hc => by
      rw [closedCurveClass_eq_loopClassHom (hc.map _)]
      rfl
  refine (hg.map f).eq_one_iff_nullhomotopic.1 (eq_one_of_map_eq_one_union hU hV hUV hUc hVc hUVc
    hx₀ (map f ⟨x₀, hx₀.1⟩) (Canon.signHom ⟨x₀, hx₀.2⟩ v) (fun s => ?_) (fun c hc => ?_)
      ((hg.map _).eq_one_iff_nullhomotopic.2 hγ))
  · obtain ⟨δ, hδ⟩ := hv
    obtain ⟨c, hc⟩ := exists_representsLoop (⟨x₀, hx₀⟩ : ↥(U ∩ V)) δ
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨c, Additive.ofMul.injective ((hsv hc).trans (by rw [hδ, signEquiv_symm_one]))⟩
  · obtain ⟨δ, hδ⟩ : ∃ δ : C(Circle, ↥(U ∩ V)), RepresentsLoop c δ := by
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (toPath c)
      obtain ⟨δ, hδ⟩ := exists_circleMap p
      exact ⟨δ, (congrArg (fun q => RepresentsLoop (fromPath q) δ) hp).mp
        (representsLoop_fromPath p δ hδ)⟩
    refine ((hδ.map _).map f).eq_one_iff_nullhomotopic.2 (hf δ (signEquiv.symm.injective ?_))
    rw [← hsv hδ, hc, map_zero]
    rfl

/-- **Turns do not bound in a union** of a part of a manifold where they do not and a spin part,
with simply connected overlap. -/
theorem not_turnBounds_of_union [ConnectedSpace Z.carrier] {A B : Set W.carrier}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = univ) (hAc : IsPathConnected A)
    (hBc : IsPathConnected B) (hABc : IsSimplyConnected (A ∩ B)) {k : W.carrier → Z.carrier}
    (hk : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k x ∧
      W.orientation.PreservesAt Z.orientation k x)
    (hs : IsSpinOn W.orientation B) (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) (w : W.carrier) :
    ¬TurnBounds univ w := fun hw => by
  obtain ⟨v, hv⟩ := hs
  have hABp := hABc.isPathConnected
  have : ConnectedSpace W.carrier := connectedSpace_iff_univ.2
    (hAB ▸ (hAc.union hBc hABp.nonempty).isConnected)
  obtain ⟨y, hy⟩ := hABp.nonempty
  obtain ⟨τ, hτ, hτn⟩ := exists_isPlaneTurn_of_turnBounds hy
    (turnBounds_univ hw y)
  let f := pushOn (o := W.orientation) (o' := Z.orientation) k hA
    (fun x hx => ((hk x hx).1.contMDiffAt.of_le (by simp)).contMDiffWithinAt)
    (fun x hx => (hk x hx).2) (mapsTo_univ k A)
  have hfoot := (Canon.PositiveFrames.foot W.orientation.toOther 4).continuous
  have hpc : ∀ {O : Set W.carrier}, IsPathConnected O → A ∩ B ⊆ O →
      IsPathConnected (framesOn W.orientation O) := fun {O} hO hs => by
    have := isPathConnected_iff_pathConnectedSpace.1 hO
    exact isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_framesOn hE
      (ContinuousMap.inclusion (preimage_mono hs) (τ 1)))
  have hn := nullhomotopic_comp_of_union (hA.preimage hfoot) (hB.preimage hfoot)
    (by rw [← preimage_union, hAB, preimage_univ]) (hpc hAc inter_subset_left)
    (hpc hBc inter_subset_right) (hpc hABp subset_rfl) f v ⟨τ, hv _ hτ⟩ (fun δ hδ => ?_)
    (γ := (ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp τ) hτn
  · exact not_nullhomotopic_of_isPlaneTurn (hZ (k y)) (isPlaneTurn_pushOn hA _ _ _
      (γ := (ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp τ) hτ)
      (hn.comp_right (frameIncl Z.orientation univ))
  · have : SimplyConnectedSpace ↥(A ∩ B) := hABc
    rcases nullhomotopic_or_isPlaneTurn hE (γ := δ)
      ⟨_, homotopic_of_simplyConnected _ (.const _ ⟨y, hy⟩)⟩ with h | ⟨ε, hε, h⟩
    · exact (h.comp_right _).comp_right _
    · let j : C(↥(framesOn W.orientation (A ∩ B)), ↥(framesOn W.orientation B)) :=
        ContinuousMap.inclusion (preimage_mono inter_subset_right)
      have h1 := congrArg v
        (closedCurveClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl j).comp h))
      exact absurd ((hv (j.comp ε) hε).symm.trans (h1.symm.trans hδ)) one_ne_zero

/-- The inverse of a positive diffeomorphism of an open set onto its image. -/
theorem exists_inverse_of_injOn {j : Z.carrier → W.carrier} {O : Set Z.carrier} (hO : IsOpen O)
    (hne : O.Nonempty) (hj : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x ∧
      Z.orientation.PreservesAt W.orientation j x) (hi : InjOn j O) :
    ∃ k : W.carrier → Z.carrier, (∀ x ∈ O, k (j x) = x) ∧ ∀ y ∈ j '' O,
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ k y ∧ W.orientation.PreservesAt Z.orientation k y := by
  have : Nonempty Z.carrier := ⟨hne.some⟩
  have hk : ∀ x ∈ O, invFunOn j O (j x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  refine ⟨invFunOn j O, hk, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hd, ho⟩ := hj x hx
  have h1 : invFunOn j O ∘ j =ᶠ[𝓝 x] id := eventually_of_mem (hO.mem_nhds hx) hk
  have h2 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFunOn j O) (j x) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hd
      ((Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph x) h1
  exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right ho
    ((Z.orientation.preservesAt_id x).congr_of_eventuallyEq h1.symm)
    (h2.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩

/-- **Turns do not bound in a sum** with a simply connected spin manifold. -/
theorem not_turnBounds_interiorSum [ConnectedSpace Z.carrier] [SimplyConnectedSpace S.carrier]
    (hs : BordismB.IsInteriorSum S Z W) (hS : IsSpinOn S.orientation univ)
    (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) (w : W.carrier) : ¬TurnBounds univ w := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  have hi₁ := IsOpenEmbedding.of_continuous_injective_isOpenMap hd.left.contMDiff.continuous
    hd.left_inj hd.left.isOpenMap
  have hi₂ := IsOpenEmbedding.of_continuous_injective_isOpenMap hd.right.contMDiff.continuous
    hd.right_inj hd.right.isOpenMap
  have e₁ := isOpenEmbedding_domRestrict isOpen_compl_singleton hd.smooth₁ hd.injOn₁
  have e₂ := isOpenEmbedding_domRestrict isOpen_compl_singleton hd.smooth₂ hd.injOn₂
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have c₁ : IsPathConnected ({i₁ 0}ᶜ : Set Z.carrier) := by
    have h := hi₁.isPathConnected_compl_image_closedBall hrank le_rfl
    rwa [Metric.closedBall_zero, image_singleton] at h
  have c₂ : IsPathConnected ({i₂ 0}ᶜ : Set S.carrier) :=
    (isSimplyConnected_compl_centre hi₂).isPathConnected
  obtain ⟨k₁, -, hk₁⟩ := exists_inverse_of_injOn isOpen_compl_singleton c₁.nonempty
    (fun x hx => ⟨hd.smooth₁ ⟨x, hx⟩, hd.preserves₁ x hx⟩) hd.injOn₁
  obtain ⟨k₂, -, hk₂⟩ := exists_inverse_of_injOn isOpen_compl_singleton c₂.nonempty
    (fun x hx => ⟨hd.smooth₂ ⟨x, hx⟩, hd.preserves₂ x hx⟩) hd.injOn₂
  have o₁ : IsOpen (j₁ '' {i₁ 0}ᶜ) := range_domRestrict j₁ _ ▸ e₁.isOpen_range
  have o₂ : IsOpen (j₂ '' {i₂ 0}ᶜ) := range_domRestrict j₂ _ ▸ e₂.isOpen_range
  refine not_turnBounds_of_union o₁ o₂ hd.cover ?_ ?_ ?_ hk₁
    (hS.pull o₂ (fun y hy => ((hk₂ y hy).1.contMDiffAt.of_le (by simp)).contMDiffWithinAt)
      (fun y hy => (hk₂ y hy).2) (mapsTo_univ _ _)) hZ w
  · exact c₁.image' (continuousOn_iff_continuous_domRestrict.2 e₁.continuous)
  · exact c₂.image' (continuousOn_iff_continuous_domRestrict.2 e₂.continuous)
  · have h : IsSimplyConnected (i₁ '' {0}ᶜ) := by
      rw [hi₁.isEmbedding.isSimplyConnected_image, compl_eq_univ_sdiff]
      exact convex_univ.isSimplyConnected_diff_singleton
        (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)
    have hsub : i₁ '' {0}ᶜ ⊆ ({i₁ 0}ᶜ : Set Z.carrier) := by
      rintro _ ⟨v, hv, rfl⟩ h0
      exact hv (hd.left_inj h0)
    have h' : IsSimplyConnected
        (Subtype.val ⁻¹' (i₁ '' {0}ᶜ) : Set ↥({i₁ 0}ᶜ : Set Z.carrier)) := by
      rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsub]
    rw [← e₁.isEmbedding.isSimplyConnected_image] at h'
    convert h' using 1
    rw [hd.inter, domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub]

/-- No turn bounds in the sum with a product of two spheres. -/
theorem not_turnBounds_sphereProductSum [ConnectedSpace Z.carrier] (hs : IsSphereProductSum Z W)
    (hZ : ∀ z : Z.carrier, ¬TurnBounds univ z) (w : W.carrier) : ¬TurnBounds univ w := by
  obtain ⟨S, ψ, hψ, hs⟩ := hs
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace S.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨P, e, f, hP, hee, hff, hef, hgen⟩ := exists_hyperbolicBasis ψ hψ
  refine not_turnBounds_interiorSum hs (isSpinOn_univ_of_hasEvenForm fun R hR x => ?_) hZ w
  obtain rfl := (existsUnique_form S.orientation).unique hR hP
  obtain ⟨m, n, rfl⟩ := hgen x
  have hfe : R f e = 1 := by rw [form_symm hP, hef]
  simp [hee, hff, hef, hfe]
  exact ⟨m * n, by ring⟩

end HandleCalculus.Wall
