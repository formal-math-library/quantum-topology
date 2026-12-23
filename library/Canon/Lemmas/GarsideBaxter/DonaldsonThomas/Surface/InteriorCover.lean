/-
The part of a cover of a punctured surface over the interior of the surface.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Covering.Basic

/-!
# A cover over the interior of a surface

Let `p : E → M ∖ P` be a local homeomorphism, `M` a surface with boundary and `P` finite.  The
points of `E` over the interior of `M` have planar parametrisations; every continuous injective
planar parametrisation stays over the interior, when `E` embeds in the plane; and these points
form a connected set when `E` is connected, since near a point over the boundary they are the
image of half a disc.

## Main results

* `GarsideBaxter.DonaldsonThomas.exists_parametrisation`.
* `GarsideBaxter.DonaldsonThomas.apply_mem_manifoldInterior`.
* `GarsideBaxter.DonaldsonThomas.isPreconnected_over_interior`.
-/

open Set Metric Filter Topology TopManifold

namespace GarsideBaxter.DonaldsonThomas

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {P : Finset M}
  {p : E → ↥((P : Set M)ᶜ)}

/-- Every point over the interior has a planar parametrisation by points over the interior. -/
theorem exists_parametrisation [T1Space M] (hM : IsTopologicalManifold 2 M)
    (hp : IsLocalHomeomorph p) {e : E} (he : (p e : M) ∈ manifoldInterior 2 M) :
    ∃ σ : OpenPartialHomeomorph ℂ E, e ∈ σ.target ∧
      ∀ x ∈ σ.target, (p x : M) ∈ manifoldInterior 2 M := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)),
      (p e : M) ∈ Φ.source := by
    rcases hM.2.2 (p e : M) with h | ⟨_, Φ, h, h0⟩
    · exact h
    · exact absurd ⟨Φ, h, h0⟩ he
  obtain ⟨Q, hQ, hQp⟩ := hp e
  have : Nonempty ↥((P : Set M)ᶜ) := ⟨p e⟩
  have hj : IsOpenEmbedding (Subtype.val : ↥((P : Set M)ᶜ) → M) :=
    P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  set C : OpenPartialHomeomorph E ℂ := (Q.trans (hj.toOpenPartialHomeomorph Subtype.val)).trans
    (Φ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph) with hC
  have hmem : ∀ x ∈ C.source, (p x : M) ∈ Φ.source := fun x hx => by
    rw [hC] at hx
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hx
    rw [congrFun hQp x]
    simpa using hx.2.1
  refine ⟨C.symm, ?_, fun x hx => ?_⟩
  · simp only [OpenPartialHomeomorph.symm_target, hC, OpenPartialHomeomorph.trans_source,
      mem_inter_iff, mem_preimage]
    rw [congrFun hQp e] at hΦ
    simpa using And.intro hQ hΦ
  · exact fun {_} => notMem_boundary_of_mem_source Φ (hmem x hx)

/-- A continuous injective map of an open planar set into a space which embeds continuously in
the plane is open. -/
theorem isOpen_image_parametrisation {d : E → ℂ} (hd : Continuous d) (hdi : Function.Injective d)
    {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U) (hgi : InjOn g U) :
    IsOpen (g '' U) := by
  have h := Complex.isOpen_image_of_continuousOn_of_injOn hU (hd.comp_continuousOn hg)
    fun u hu v hv huv => hgi hu hv (hdi huv)
  have e : g '' U = d ⁻¹' (d '' (g '' U)) := (hdi.preimage_image _).symm
  rw [e, ← image_comp]
  exact h.preimage hd

/-- A continuous injective planar parametrisation of a cover that embeds continuously in the
plane stays over the interior. -/
theorem apply_mem_manifoldInterior [T1Space M] (hp : IsLocalHomeomorph p) {d : E → ℂ}
    (hd : Continuous d) (hdi : Function.Injective d) {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContinuousOn g U) (hgi : InjOn g U) {w : ℂ} (hw : w ∈ U) :
    (p (g w) : M) ∈ manifoldInterior 2 M := by
  obtain ⟨Q, hQ, hQp⟩ := hp (g w)
  set U' := U ∩ g ⁻¹' Q.source with hU'
  have hU'o : IsOpen U' := hg.isOpen_inter_preimage hU Q.open_source
  have hj : IsOpenEmbedding (Subtype.val : ↥((P : Set M)ᶜ) → M) :=
    P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  let f : U' → M := fun z => (p (g z) : M)
  have hgc : Continuous fun z : U' => g z :=
    (hg.mono inter_subset_left).comp_continuous continuous_subtype_val fun z => z.2
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap (continuous_subtype_val.comp (hp.continuous.comp hgc))
      (fun a b hab => Subtype.ext (hgi a.2.1 b.2.1 ?_)) fun O hO => ?_
    · refine Q.injOn a.2.2 b.2.2 ?_
      rw [← congrFun hQp, ← congrFun hQp]
      exact Subtype.ext hab
    · have hO' : IsOpen (Subtype.val '' O : Set ℂ) := hU'o.isOpenEmbedding_subtypeVal.isOpenMap O hO
      have hsub : (Subtype.val '' O : Set ℂ) ⊆ U := by
        rintro _ ⟨z, -, rfl⟩
        exact z.2.1
      have e : f '' O = Subtype.val '' (p '' (g '' (Subtype.val '' O))) := by
        simp only [← image_comp]
        rfl
      rw [e]
      exact hj.isOpenMap _ (hp.isOpenMap _
        (isOpen_image_parametrisation hd hdi hO' (hg.mono hsub) (hgi.mono hsub)))
  intro _ hb
  have hb' := (mem_boundary_iff_of_isOpenEmbedding (n := 2) hf ⟨w, hw, hQ⟩).1 hb
  rw [boundary_subtype_of_isOpen hU'o] at hb'
  exact notMem_boundary_of_mem_source
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph (x := w) trivial hb'

/-- Near a point over the boundary, the points over the interior are a connected set with the
point in its closure. -/
theorem exists_nhds_isPreconnected_over_interior (hp : IsLocalHomeomorph p) [T1Space M] {e : E}
    (he : (p e : M) ∈ boundary 2 M) :
    ∃ N ∈ 𝓝 e, IsPreconnected (N ∩ {x | (p x : M) ∈ manifoldInterior 2 M}) ∧
      e ∈ closure {x | (p x : M) ∈ manifoldInterior 2 M} := by
  obtain ⟨Φ, hΦ, h0⟩ := he
  obtain ⟨Q, hQ, hQp⟩ := hp e
  have : Nonempty ↥((P : Set M)ᶜ) := ⟨p e⟩
  have hj : IsOpenEmbedding (Subtype.val : ↥((P : Set M)ᶜ) → M) :=
    P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  set C : OpenPartialHomeomorph E (EuclideanHalfSpace 2) :=
    (Q.trans (hj.toOpenPartialHomeomorph Subtype.val)).trans Φ with hC
  have hCe : e ∈ C.source := by
    simp only [hC, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    rw [congrFun hQp e] at hΦ
    simpa using And.intro hQ hΦ
  have hCp : ∀ x ∈ C.source, ((p x : M) ∈ manifoldInterior 2 M ↔ 0 < (C x).1 0) := by
    intro x hx
    simp only [hC, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hx
    have hxΦ : (p x : M) ∈ Φ.source := by
      rw [congrFun hQp x]
      simpa using hx.2
    have hCx : (C x).1 0 = (Φ (p x : M)).1 0 := by
      rw [congrFun hQp x]
      simp [hC]
    rw [hCx]
    exact ⟨fun h => lt_of_le_of_ne (Φ (p x : M)).2 fun h0' =>
        (h : (p x : M) ∉ boundary 2 M) ((mem_boundary_iff_of_mem_source Φ hxΦ).2 h0'.symm),
      fun h {_} hb => h.ne' ((mem_boundary_iff_of_mem_source Φ hxΦ).1 hb)⟩
  have hCe0 : (C e).1 0 = 0 := by
    rw [congrFun hQp e] at h0
    simpa [hC] using h0
  -- a small half-disc around the image of `e`
  have hct : C.target ∈ 𝓝 (C e) := C.open_target.mem_nhds (C.map_source hCe)
  obtain ⟨T, hT, hTC⟩ := (mem_nhds_subtype _ (C e) _).1 hct
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  set B : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' ball (C e).1 r
  have hBt : B ⊆ C.target := fun y hy => hTC (hrT hy)
  refine ⟨C.source ∩ C ⁻¹' B, inter_mem (C.open_source.mem_nhds hCe) (C.continuousAt hCe
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))), ?_, ?_⟩
  · have e' : (C.source ∩ C ⁻¹' B) ∩ {x | (p x : M) ∈ manifoldInterior 2 M} =
        C.symm '' (B ∩ {y | 0 < y.1 0}) := by
      ext x
      constructor
      · rintro ⟨⟨hx, hxB⟩, hxi⟩
        exact ⟨C x, ⟨hxB, (hCp x hx).1 hxi⟩, C.left_inv hx⟩
      · rintro ⟨y, ⟨hyB, hy0⟩, rfl⟩
        have hy := C.map_target (hBt hyB)
        refine ⟨⟨hy, ?_⟩, (hCp _ hy).2 ?_⟩
        · rw [mem_preimage, C.right_inv (hBt hyB)]
          exact hyB
        · rw [C.right_inv (hBt hyB)]
          exact hy0
    rw [e']
    refine IsPreconnected.image ?_ _ (C.symm.continuousOn.mono fun y hy => hBt hy.1)
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e'' : (Subtype.val '' (B ∩ {y | 0 < y.1 0}) : Set (EuclideanSpace ℝ (Fin 2))) =
        ball (C e).1 r ∩ {y | 0 < y 0} := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ => hzy ▸ hz, fun hy => ⟨⟨y, hy.2.le⟩, hy, rfl⟩⟩
    refine Eq.mpr (congrArg IsPreconnected e'') ?_
    refine ((convex_ball _ _).inter ?_).isPreconnected
    exact convex_halfSpace_gt (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).toLinearMap.isLinear 0
  · rw [mem_closure_iff_nhds]
    intro N hN
    have hN' : C.symm ⁻¹' N ∈ 𝓝 (C e) :=
      (C.continuousAt_symm (C.map_source hCe)).preimage_mem_nhds (by rwa [C.left_inv hCe])
    obtain ⟨T', hT', hT'N⟩ := (mem_nhds_subtype _ (C e) _).1 hN'
    obtain ⟨s, hs, hsT⟩ := Metric.mem_nhds_iff.1 (inter_mem hT' (ball_mem_nhds _ hr))
    set y : EuclideanSpace ℝ (Fin 2) := (C e).1 + (s / 2) • EuclideanSpace.single 0 1 with hy
    have hy0 : 0 < y 0 := by simp [hy, hCe0, hs]
    have hys : y ∈ ball (C e).1 s := by
      simp [hy, mem_ball, dist_eq_norm, norm_smul, abs_of_pos hs, hs]
    have hyt : (⟨y, hy0.le⟩ : EuclideanHalfSpace 2) ∈ C.target := hBt (hsT hys).2
    refine ⟨C.symm ⟨y, hy0.le⟩, hT'N (hsT hys).1, (hCp _ (C.map_target hyt)).2 ?_⟩
    rw [C.right_inv hyt]
    exact hy0

/-- The points over the interior are dense and form a connected set, if the cover is connected. -/
theorem isPreconnected_over_interior [T1Space M] [PreconnectedSpace E]
    (hM : IsTopologicalManifold 2 M) (hp : IsLocalHomeomorph p) :
    IsPreconnected {x | (p x : M) ∈ manifoldInterior 2 M} := by
  set I := {x | (p x : M) ∈ manifoldInterior 2 M}
  have hI : ∀ x, x ∈ I ∨ (p x : M) ∈ boundary 2 M := fun x =>
    (em ((p x : M) ∈ boundary 2 M)).symm.imp (fun h {_} => h) id
  have hIo : IsOpen I := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨σ, hxσ, hσ⟩ := exists_parametrisation hM hp hx
    exact mem_of_superset (σ.open_target.mem_nhds hxσ) hσ
  have hdense : ∀ x, x ∈ closure I := fun x =>
    (hI x).elim (fun h => subset_closure h) fun h => by
      obtain ⟨N, -, -, h'⟩ := exists_nhds_isPreconnected_over_interior hp h
      exact h'
  intro u v hu hv hsub ⟨a, ha⟩ ⟨b, hb⟩
  by_contra hne
  -- the points near which every point over the interior lies in `u`, and those for `v`
  set A := {x | ∀ᶠ z in 𝓝 x, z ∈ I → z ∈ u}
  set B := {x | ∀ᶠ z in 𝓝 x, z ∈ I → z ∈ v}
  have hcov : ∀ x, x ∈ A ∪ B := by
    intro x
    rcases hI x with h | h
    · exact (hsub h).imp (fun h' => mem_of_superset (hu.mem_nhds h') fun _ hz _ => hz)
        fun h' => mem_of_superset (hv.mem_nhds h') fun _ hz _ => hz
    · obtain ⟨N, hN, hNc, -⟩ := exists_nhds_isPreconnected_over_interior hp h
      by_cases hNu : ((N ∩ I) ∩ u).Nonempty
      · refine Or.inl (mem_of_superset hN fun z hz hzI => ?_)
        by_contra hzu
        obtain ⟨c, hc⟩ := hNc u v hu hv (inter_subset_right.trans hsub) hNu
          ⟨z, ⟨hz, hzI⟩, (hsub hzI).resolve_left hzu⟩
        exact hne ⟨c, hc.1.2, hc.2⟩
      · exact Or.inr (mem_of_superset hN fun z hz hzI =>
          (hsub hzI).resolve_left fun hzu => hNu ⟨z, ⟨hz, hzI⟩, hzu⟩)
  obtain ⟨x, -, hxA, hxB⟩ := PreconnectedSpace.isPreconnected_univ (α := E) A B
    (isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx)
    (isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx) (fun x _ => hcov x)
    ⟨a, mem_univ a, mem_of_superset (hu.mem_nhds ha.2) fun _ hz _ => hz⟩
    ⟨b, mem_univ b, mem_of_superset (hv.mem_nhds hb.2) fun _ hz _ => hz⟩
  obtain ⟨z, ⟨hzA, hzB⟩, hzI⟩ := mem_closure_iff_nhds.1 (hdense x) _ (inter_mem hxA hxB)
  exact hne ⟨z, hzI, hzA hzI, hzB hzI⟩

end GarsideBaxter.DonaldsonThomas
