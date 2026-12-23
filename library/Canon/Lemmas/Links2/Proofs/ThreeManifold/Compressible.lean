/-
Compressible smooth surfaces in the proofs and compressible surfaces in the official sense.
-/
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Lemmas.Links2.Proofs.Manifold3.LevelDiscChart
import Canon.Lemmas.Links2.Proofs.ThreeManifold.Pi1Incompressible
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.LevelSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.SideDisc
import Canon.Published2.ThreeManifold.Compressible

/-!
# Compressible surfaces

`Canon.IsCompressibleSurface S` asks for a disc whose boundary circle bounds no disc in `S` and that
either lies in the boundary of the 3-manifold or is smooth, lies in the interior and has a product
neighbourhood in which `S` is the circle times an interval.  The official
`Published2.ThreeManifold.IsCompressible` takes any topologically embedded disc, and a connected
surface.  For two-sided smooth surfaces in compact smooth 3-manifolds the two notions agree.

## Main results

* `Published2.Links.ThreeManifold.isCompressibleSurface_iff`: for connected surfaces.
* `Published2.Links.ThreeManifold.isCompressibleSurface_iff_exists`: in general the surface is
  compressible when one of its components is.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] {S : Set M}

/-- A surface is compressible in the official sense when it is connected and properly embedded and
does not satisfy the loop condition. -/
theorem isCompressible_iff : Published2.ThreeManifold.IsCompressible S ↔
    TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
      IsConnected S ∧ ¬ Manifold3.IsLoopIncompressible S := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold Manifold3.IsLoopIncompressible
  push Not
  refine exists_congr fun d => and_congr_right fun _ => and_congr_right fun hd => ?_
  have h : (Subtype.val ⁻¹' range d : Set S) =
      Subtype.val ⁻¹' (d '' {z | ‖(z : ℂ)‖ = 1}) := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, hd.subset (show d z ∈ S from hz ▸ x.2), hz⟩
    · rintro ⟨z, -, hz⟩
      exact ⟨z, hz⟩
  rw [h]

/-- A properly embedded surface that does not satisfy the loop condition has a component that is
compressible in the official sense. -/
theorem exists_isCompressible (hM : TopManifold.IsTopologicalManifold 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (h : ¬ Manifold3.IsLoopIncompressible S) :
    ∃ x ∈ S, Published2.ThreeManifold.IsCompressible (connectedComponentIn S x) := by
  unfold Manifold3.IsLoopIncompressible at h
  push Not at h
  obtain ⟨d, hd, hdS, hno⟩ := h
  have hrim : d '' {z | ‖(z : ℂ)‖ = 1} ⊆ S := image_subset_iff.2 hdS.superset
  set u : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  have hu : u ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by simp [u]
  have hpre : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert (isPreconnected_sphere (E := ℂ) (by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 0 1) using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_sphere_zero_iff_norm.2 hw
    · exact fun hz => ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  have hsub : d '' {z | ‖(z : ℂ)‖ = 1} ⊆ connectedComponentIn S (d u) :=
    (hpre.image d hd.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem d hu) hrim
  have hx : d u ∈ S := hrim (mem_image_of_mem d hu)
  refine ⟨d u, hx, isCompressible_iff.2 ⟨hM, hS.connectedComponentIn _,
    ⟨⟨d u, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩, fun hl => hno ?_⟩⟩
  have h1 := hl d hd (Subset.antisymm
    (fun z hz => hdS.subset (connectedComponentIn_subset S _ hz)) (image_subset_iff.1 hsub))
  rw [Manifold3.boundsDisk_preimage_iff hsub] at h1
  obtain ⟨f, hf, hfS, hfd⟩ := h1
  exact (Manifold3.boundsDisk_preimage_iff hrim).2
    ⟨f, hf, hfS.trans (connectedComponentIn_subset S _), hfd⟩

/-- A surface with a component that is compressible in the official sense is not injective on
fundamental groups. -/
theorem not_isPi1Injective {x : M}
    (h : Published2.ThreeManifold.IsCompressible (connectedComponentIn S x)) :
    ¬ Canon.IsPi1Injective S := by
  obtain ⟨hM, hC, -, hl⟩ := isCompressible_iff.1 h
  rw [Manifold3.isLoopIncompressible_iff_forall_not_isCompressingDisc] at hl
  push Not at hl
  obtain ⟨f, hf⟩ := hl
  exact fun hinj => (hinj.connectedComponentIn x).not_isCompressingDisc
    ((isProperlyEmbeddedSurface_iff hM).2 hC).isSurface f hf

variable [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A surface that is compressible in the sense of the proofs does not satisfy the loop
condition. -/
theorem not_isLoopIncompressible (h : Canon.IsCompressibleSurface S) :
    ¬ Manifold3.IsLoopIncompressible S := by
  rw [Manifold3.isLoopIncompressible_iff_forall_not_isCompressingDisc]
  push Not
  rcases h with ⟨e, hs, -, -, -, hmem, hno⟩ | ⟨f, hf, -, hfS, hno⟩
  · have hsrc : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((v : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) ∈ e.source := fun v => by
      rw [hs]
      exact ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 v.2).trans_lt one_lt_two), by simp⟩
    refine ⟨fun v => e (v, 0), ((e.continuousOn.comp_continuous (by fun_prop)
      hsrc).isClosedEmbedding fun v w hvw => ?_).isEmbedding, ?_, ?_⟩
    · exact Subtype.ext (congrArg Prod.fst (e.injOn (hsrc v) (hsrc w) hvw))
    · ext v
      exact hmem _ (hsrc v)
    · convert hno using 2
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(v, 0), ⟨mem_sphere_zero_iff_norm.2 hv, rfl⟩, rfl⟩
      · rintro ⟨⟨v, t⟩, ⟨hv, rfl : t = 0⟩, rfl⟩
        exact ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv, rfl⟩
  · exact ⟨f, hf, hfS, hno⟩

variable [CompactSpace M]

/-- A two-sided smooth surface that is not injective on fundamental groups has a smooth compressing
disc in the interior with a product neighbourhood. -/
theorem isCompressibleSurface_of_not_isPi1Injective (hS : Canon.IsSmoothTwoSidedSurface S)
    (hinj : ¬ Canon.IsPi1Injective S) : Canon.IsCompressibleSurface S := by
  obtain ⟨N, _, _, _, _, ι, W, H, F, hι, he, hrange, hW, hH, hzero, hreg, hF, hFW, γ, hγ, hγn⟩ :=
    hS.exists_sideDisc_boundaryless hinj
  obtain ⟨O, G, φ, δ, hO, hOW, hG, hφ, hφi, hφr, hrim, hdG, hind, hδ, hδn⟩ :=
    Canon.exists_smooth_levelDisc hW hH hreg hF hFW γ hγ hγn
  obtain ⟨e, hes, hes', hK, heO, hcyl, hcirc⟩ := Manifold3.exists_cylinderChart hO hG (hH.mono hOW)
    hφ hφi hφr hrim hdG hind fun y hy => hreg y (hOW (hφr.subset hy).1)
  obtain ⟨Θ, hΘs, hΘe, hΘ, hΘ', hΘn, hΘc⟩ := Manifold3.exists_boxCoordinates e.open_source hK
  have : Nonempty N := ⟨φ ⟨0, by simp⟩⟩
  set κ := he.toOpenPartialHomeomorph ι
  have hκ : ∀ y, κ.symm (ι y) = y := fun y => κ.left_inv (mem_univ y)
  set E := (Θ.trans e).trans κ
  have hsrc : E.source = ball 0 2 ×ˢ Ioo (-1) 1 := hΘs ▸ Subset.antisymm (fun p hp => hp.1.1)
    fun p hp => ⟨⟨hp, hΘe (Θ.map_source hp)⟩, mem_univ _⟩
  have hE : ∀ y ∈ E.target, ι (e (Θ (E.symm y))) = y := fun y hy => E.right_inv hy
  refine .inl ⟨E, hsrc, fun y hy => ?_, ?_, fun y hy => ?_, fun p hp => ?_, ?_⟩
  · rw [← hrange, ← hE y hy]
    exact mem_range_self _
  · exact hι.contMDiff.comp_contMDiffOn (hes.comp (hΘ.contMDiffOn.mono fun p hp => hp.1.1)
      fun p hp => hp.1.2)
  · rw [← hE y hy]
    refine ((hι _).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
    have h1 : E.symm ∘ ι = Θ.symm ∘ e.symm := funext fun z => congrArg (Θ.symm ∘ e.symm) (hκ z)
    have h2 : κ.symm y ∈ e.target ∧ e.symm (κ.symm y) ∈ Θ.target := hy.2
    have h3 : e (Θ (E.symm y)) = κ.symm y :=
      (congrArg e (Θ.right_inv h2.2)).trans (e.right_inv h2.1)
    rw [h1, h3]
    exact (hΘ'.contDiffAt (Θ.open_target.mem_nhds h2.2)).contMDiffAt.comp _
      (hes'.contMDiffAt (e.open_target.mem_nhds h2.1))
  · have h1 := Set.ext_iff.1 hzero (e (Θ p))
    have h2 : H (e (Θ p)) = 0 ↔ ‖(Θ p).1‖ = 1 := hcyl _ hp.1.2
    exact (h1.symm.trans (and_iff_right (hOW (heO (e.map_source hp.1.2))))).trans
      (h2.trans (hΘn p))
  -- the boundary circle is essential in the inside part of the surface
  have hx : ∀ x : ↥(S ∩ (𝓡∂ 3).interior M), (x : M) ∈ range ι := fun x =>
    hrange.superset x.2.2
  have hκx : ∀ x : ↥(S ∩ (𝓡∂ 3).interior M), ι (κ.symm x) = x := fun x =>
    he.toOpenPartialHomeomorph_right_inv ι (hx x)
  let k : C(↥(S ∩ (𝓡∂ 3).interior M), {y // y ∈ W ∧ H y = 0}) :=
    ⟨fun x => ⟨κ.symm x, hzero.superset (show ι (κ.symm x) ∈ S by rw [hκx]; exact x.2.1)⟩,
      (κ.continuousOn_symm.comp_continuous continuous_subtype_val fun x =>
        (he.toOpenPartialHomeomorph_target ι).superset (hx x)).subtype_mk _⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(S ∩ (𝓡∂ 3).interior M)) :=
    ⟨fun z => ⟨ι (δ z).1, hzero.subset (δ z).2, hrange ▸ mem_range_self _⟩,
      (he.continuous.comp (continuous_subtype_val.comp δ.continuous)).subtype_mk _⟩
  have hR : ¬ R.Nullhomotopic := fun hn => hδn (by
    rw [show δ = k.comp R from ContinuousMap.ext fun z => Subtype.ext (hκ _).symm]
    exact hn.comp_right k)
  convert hS.not_boundsDiscIn_of_not_nullhomotopic R hR using 2
  have h1 : E '' (sphere 0 1 ×ˢ {0}) = ι '' ((fun z => e (z, 0)) '' sphere 0 1) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨v, t⟩, ⟨hv, rfl : t = 0⟩, rfl⟩
      refine ⟨Complex.orthonormalBasisOneI.repr.symm v, mem_sphere_zero_iff_norm.2
        ((LinearIsometryEquiv.norm_map _ v).trans (mem_sphere_zero_iff_norm.1 hv)), ?_⟩
      exact congrArg (ι ∘ e) (hΘc v hv).symm
    · rintro _ ⟨z, hz, rfl⟩
      have hv : Complex.orthonormalBasisOneI.repr z ∈
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simpa using hz
      refine ⟨(_, 0), ⟨hv, rfl⟩, (congrArg (ι ∘ e) (hΘc _ hv)).trans ?_⟩
      simp
  rw [h1, hcirc]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, congrArg ι (hδ _)⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, ⟨⟨z, sphere_subset_closedBall z.2⟩, mem_sphere_zero_iff_norm.1 z.2, rfl⟩,
      congrArg ι (hδ z).symm⟩

/-- **Compressible surfaces.**  A two-sided smooth surface in a compact smooth 3-manifold is
compressible in the sense of the proofs exactly when one of its components is compressible in the
official sense. -/
theorem isCompressibleSurface_iff_exists (hS : Canon.IsSmoothTwoSidedSurface S) :
    Canon.IsCompressibleSurface S ↔
      ∃ x ∈ S, Published2.ThreeManifold.IsCompressible (connectedComponentIn S x) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : TopManifold.IsTopologicalManifold 3 M := .of_chartedSpace
  exact ⟨fun h => exists_isCompressible hM
    ((isProperlyEmbeddedSurface_iff hM).1 hS.isProperlyEmbeddedSurface)
    (not_isLoopIncompressible h), fun ⟨_, _, h⟩ =>
      isCompressibleSurface_of_not_isPi1Injective hS (not_isPi1Injective h)⟩

/-- A connected two-sided smooth surface in a compact smooth 3-manifold is compressible in the sense
of the proofs exactly when it is in the official sense. -/
theorem isCompressibleSurface_iff (hS : Canon.IsSmoothTwoSidedSurface S) (hc : IsConnected S) :
    Canon.IsCompressibleSurface S ↔ Published2.ThreeManifold.IsCompressible S := by
  have h : ∀ x ∈ S, connectedComponentIn S x = S := fun x hx =>
    (connectedComponentIn_subset S x).antisymm (hc.isPreconnected.subset_connectedComponentIn hx
      subset_rfl)
  rw [isCompressibleSurface_iff_exists hS]
  exact ⟨fun ⟨x, hx, hC⟩ => h x hx ▸ hC, fun hC => hc.nonempty.imp fun x hx =>
    ⟨hx, (h x hx).symm ▸ hC⟩⟩

omit [T2Space M] [CompactSpace M] in
/-- `Port.IsCompressibleSurface` is the same notion as `Canon.IsCompressibleSurface`. -/
theorem portIsCompressibleSurface_iff :
    Port.IsCompressibleSurface S ↔ Canon.IsCompressibleSurface S :=
  Iff.rfl

end Published2.Links.ThreeManifold
