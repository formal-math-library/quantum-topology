/-
Every filling is isotopic to a standard one.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Shrink
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Value
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Segment
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Every filling is isotopic to a standard one

The balls of a filling are shrunk by an isotopy off the discs over a small closed set of
positions in each handle.  By Sard's theorem almost every position in this set is a regular value
of the first coordinate on the surface.  With the cocores moved to such positions the filling is
transverse, so it is isotopic to a standard one, and standard fillings do not see the move.

## Main results

* `Lasagna.HandleChart.volume_setOf_not_transversePoint`: Sard's theorem for the discs over the
  positions in a handle.
* `Lasagna.HandleChart.exists_isIsotopyTo_isStandard`: the isotopic standard filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter MeasureTheory

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

namespace HandleChart

variable {H : HandleChart o g η T} {i : Fin m}

/-- The critical values of the first coordinate of a patch are null. -/
theorem IsPatch.volume_critical_eq_zero {S : Surface (𝓡∂ 4) W} {O : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℂ × ℂ} (h : H.IsPatch i S O f) :
    volume ((fun p => (f p).1) '' {p ∈ O | ¬Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1}) =
      0 := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let G : ℂ → ℂ := fun z => (f (e z)).1
  set s : Set ℂ := e ⁻¹' {p ∈ O | ¬Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1}
  refine measure_mono_null (t := G '' s) ?_
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (s := s)
      (f' := fun z => ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f (e z))).comp
        (e : ℂ →L[ℝ] ℝ × ℝ)) (fun z hz => ?_) fun z hz => ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨e.symm p, by simpa [s] using hp, by simp [G]⟩
  · exact (((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp (e z)
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt
        (by simp)).hasFDerivAt).comp z e.hasFDerivAt).hasFDerivWithinAt
  · by_contra hd
    refine hz.2 fun w => ?_
    obtain ⟨u, hu⟩ := (LinearMap.equivOfDetNeZero _ hd).surjective w
    exact ⟨e u, hu⟩

/-- **Sard's theorem for the discs over the positions.**  Almost no position in a closed part of
the unit disc over which the filling has no ball has a disc not transverse to the surface. -/
theorem volume_setOf_not_transversePoint
    (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) {D : Set ℂ} (hD : IsClosed D)
    (hD1 : D ⊆ closedBall 0 1)
    (hball : ∀ j, ∀ q ∈ D ×ˢ ball (0 : ℂ) 1, H i q ∉ (F.ball j).image) :
    volume {w ∈ D | ∃ z : ℂ, ‖z‖ < 1 ∧ ¬H.TransversePoint i (w, z) F.surface.frames} = 0 := by
  classical
  set K : Set (ℂ × ℂ) := D ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier
  have hK : IsCompact K := isCompact_prod_handlePart hg i F.surface.isCompact_carrier'
    (fun _ => isInteriorPoint_of_mem_carrier F) hD hD1
  choose O f hf hx using fun x : K =>
    H.exists_isPatch F x.2.2.1 x.2.2.2 fun j => hball j x x.2.1
  choose p hp hfp using hx
  obtain ⟨t, r, N, -, hKN, hr, hcov⟩ :=
    exists_patch_cover hK hf hp hfp (N := fun _ => univ) fun _ => univ_mem
  refine measure_mono_null ?_ ((measure_biUnion_null_iff t.finite_toSet.countable).2
    fun x _ => (hf x).volume_critical_eq_zero)
  rintro w ⟨hw, z, hz, hn⟩
  obtain ⟨Q, hQ, hQp⟩ : ∃ Q ∈ F.surface.frames, Q.1.proj = H i (w, z) := by
    by_contra h
    exact hn fun Q hQ hQp => absurd ⟨Q, hQ, hQp⟩ h
  have hxK : (w, z) ∈ K :=
    ⟨⟨hw, mem_ball_zero_iff.2 hz⟩,
      ⟨closedBall_subset_ball one_lt_two (hD1 hw), mem_ball_zero_iff.2 hz⟩,
      hQp ▸ (F.surface.proj_mem_carrier_of_mem_frames hQ).1⟩
  obtain ⟨x, hxt, q, hq, e⟩ := mem_iUnion₂.1 (hcov ⟨hKN hxK, hxK.2⟩)
  have hqO : q ∈ O x := (hr x).2.1 (ball_subset_closedBall hq)
  refine mem_iUnion₂.2 ⟨x, hxt, q, ⟨hqO, fun hs => hn ?_⟩, congrArg Prod.fst e⟩
  rw [← e]
  exact ((hf x).transversePoint_iff hqO).2 hs

variable (H)

/-- **Every filling is isotopic to a standard one.** -/
theorem exists_isIsotopyTo_isStandard (hm : IsHandleMaps o T g η)
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) :
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ) (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (D : Diagram Ls (cable T k)),
      F.IsIsotopyTo ψ G ∧ H.IsStandard r D G := by
  classical
  have hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
      hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)
  -- a compact neighbourhood of the balls in the interior
  obtain ⟨K, hK, hKi, -, hBK⟩ := F.exists_compact_interior
  have : LocallyCompactSpace (EuclideanHalfSpace 4) := (𝓡∂ 4).locallyCompactSpace
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) W
  obtain ⟨X, hX, hKX, hXi⟩ :=
    exists_compact_between hK ((𝓡∂ 4).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)) hKi
  -- closed discs of positions missing the centres
  have hdisc : ∀ i, ∃ a δ, 0 < δ ∧ closedBall a δ ⊆ ball (0 : ℂ) 1 ∧
      ∀ j, ∀ q ∈ closedBall a δ ×ˢ ball (0 : ℂ) 1, H i q ≠ (F.ball j).centre := fun i => by
    set E : Set ℂ :=
      ⋃ j, {w | ∃ z, ((w, z) : ℂ × ℂ) ∈ handleDomain ∧ H i (w, z) = (F.ball j).centre}
    have hE : E.Finite := finite_iUnion fun j => Subsingleton.finite
      fun w ⟨z, hz, e⟩ w' ⟨z', hz', e'⟩ =>
        congrArg Prod.fst (H.injOn_apply i hz hz' (e.trans e'.symm))
    obtain ⟨a, ha, haE⟩ := (infinite_of_mem_nhds (0 : ℂ)
      (ball_mem_nhds _ one_pos)).exists_notMem_finite hE
    obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_ball.sdiff hE.isClosed).mem_nhds ⟨ha, haE⟩)
    exact ⟨a, δ, hδ, fun w hw => (hsub hw).1, fun j q hq e => (hsub hq.1).2
      (mem_iUnion.2 ⟨j, q.2, ⟨ball_subset_ball one_le_two (hsub hq.1).1, hq.2⟩, e⟩)⟩
  choose a δ hδ hsub hctr using hdisc
  have hD1 : ∀ i, closedBall (a i) (δ i) ⊆ closedBall 0 1 := fun i =>
    (hsub i).trans ball_subset_closedBall
  -- the balls are shrunk off the discs over them
  set C : Set W :=
    ⋃ i, H i '' (closedBall (a i) (δ i) ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i X)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_prod_handlePart hg i hX hXi isClosed_closedBall (hD1 i)).image_of_continuousOn
      ((H.contMDiffOn_apply i).continuousOn.mono fun q hq => hq.2.1)).isClosed
  obtain ⟨ψ, hψ, hψX, hψC⟩ := exists_isFixingIsotopy_balls_disjoint F.ball F.disjoint'
    hC (fun j hj => by
      obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hj
      exact hctr i j q hq.1 e)
    isOpen_interior fun j => (hBK j).trans hKX
  obtain ⟨F₁, hF₁, -, -⟩ := F.exists_isIsotopyTo hψ.contMDiff hψ.apply_zero hψ.apply_boundary
  have hoff : ∀ i j, ∀ q ∈ closedBall (a i) (δ i) ×ˢ ball (0 : ℂ) 1,
      H i q ∉ (F₁.ball j).image := fun i j q hq hb => by
    rw [← image_image_ball hF₁ j] at hb
    have hqX : H i q ∈ interior X := by
      obtain ⟨y, hy, e⟩ := hb
      by_contra hne
      exact hne (EquivLike.injective (ψ 1) (e.trans (hψX 1 _ hne).symm) ▸ hKX (hBK j hy))
    exact Set.disjoint_left.1 (hψC j) hb (mem_iUnion.2 ⟨i, q,
      ⟨hq, ⟨closedBall_subset_ball one_lt_two (hD1 i hq.1), hq.2⟩, interior_subset hqX⟩, rfl⟩)
  -- regular positions
  have hreg : ∀ i, ∃ c ∈ ball (a i) (δ i),
      ∀ z : ℂ, ‖z‖ < 1 → H.TransversePoint i (c, z) F₁.surface.frames := fun i => by
    by_contra hne
    push Not at hne
    refine (measure_ball_pos volume (a i) (hδ i)).ne' (measure_mono_null ?_
      (volume_setOf_not_transversePoint hg F₁ isClosed_closedBall (hD1 i) (hoff i)))
    exact fun c hc => ⟨ball_subset_closedBall hc, hne c hc⟩
  choose c hc hct using hreg
  choose A hA hA0 using fun i => exists_diffeomorph_apply_zero
    (mem_ball_zero_iff.1 (hsub i (ball_subset_closedBall (hc i))))
  have hT : (H.shift A hA).IsTransverse (fun j => (F₁.ball j).image) F₁.surface.frames := by
    refine (H.isTransverse_shift_iff A hA).2 ⟨fun j i z hz => ?_, fun i => ?_⟩
    · rw [hA0]
      exact hoff i j (c i, z) ⟨ball_subset_closedBall (hc i), mem_ball_zero_iff.2 hz⟩
    · rw [hA0]
      exact transverseAt_iff_transversePoint.2 (hct i)
  obtain ⟨k, r, D, G, ⟨φ, hφ, -, -⟩, hD⟩ :=
    (H.shift A hA).exists_isStandard_supportedIsotopic hm F₁ hT
  exact ⟨k, r, _, G, D, hF₁.trans hφ, (H.isStandard_shift_iff A hA).1 hD⟩

end HandleChart

end Lasagna

end
