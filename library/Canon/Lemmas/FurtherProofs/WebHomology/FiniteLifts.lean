/-
The lifts of a bundle over the marked ball off link and arc are finitely many.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.CurveComplement
import Canon.Lemmas.FurtherProofs.BifoldPart.Compatible
import Canon.Lemmas.FurtherProofs.WebHomology.HopfCover
import Canon.Lemmas.FurtherProofs.WebHomology.SharpBall

/-!
# Lifts over the marked ball

The marked ball less the link and the arc is covered by three simply connected open sets, which
meet in finitely many connected sets.  So a bundle has finitely many lifts to `SU(2)` there, up to
isomorphism.

## Main results

* `FurtherProofs.finitelyManyClasses_of_cover`: lifts over an open set with such a cover.
* `FurtherProofs.exists_finite_lifts`: lifts over the marked ball.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace InstantonWeb
open GaugeAnalysis.Marking

noncomputable section

namespace FurtherProofs

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {κ η : Type*} [Finite κ] [Finite η] {O : κ → Set F}

/-- A bundle over a manifold has finitely many lifts over a set in a chart which finitely many
simply connected open sets cover, if these meet in finitely many connected sets. -/
theorem finitelyManyClasses_of_cover {A : BifoldAtlas n I M (∅ : Set M)} (P : BifoldBundle A)
    {R : Set M} (φ : OpenPartialHomeomorph M F) (hφ : ⋃ j, O j ⊆ φ.target)
    (hR : R = φ.symm '' ⋃ j, O j) (hO : ∀ j, IsOpen (O j) ∧ SimplyConnectedSpace (O j))
    (hC : ∀ i j, i ≠ j → ∃ C : η → Set F, (∀ k, IsPreconnected (C k)) ∧ O i ∩ O j = ⋃ k, C k) :
    FinitelyManyClasses P R R := by
  choose C hC hOC using hC
  have h1 (j : κ) : O j ⊆ φ.target := (subset_iUnion O j).trans hφ
  have h2 (j : κ) : φ.symm '' O j ⊆ R := hR ▸ image_mono (subset_iUnion O j)
  have h3 (j : κ) : IsOpen (φ.symm '' O j) := φ.symm.isOpen_image_of_subset_source (hO j).1 (h1 j)
  refine finitelyManyClasses_glue (O := fun j => φ.symm '' O j) (V := fun j => φ.symm '' O j)
    (C := fun k : { p : κ × κ // p.1 ≠ p.2 } × η => φ.symm '' C k.1.1.1 k.1.1.2 k.1.2 k.2)
    Subset.rfl (fun j => ?_) id h3 (fun _ => inter_subset_right) ?_ (fun k => ?_)
    fun i j h z hz => ?_
  · have h4 := (hO j).2
    have h5 := (hO j).1.locallyPathConnectedSpace
    let e : O j ≃ₜ φ.symm '' O j := φ.symm.homeomorphOfImageSubsetSource (h1 j) rfl
    have h6 := e.symm.toHomotopyEquiv.simplyConnectedSpace
    have h7 := e.symm.isOpenEmbedding.locallyPathConnectedSpace
    exact (finitelyManyClasses_of_subsingleton fun L L' =>
      exists_isComparison_of_simplyConnected L L' (h3 j) (h2 j) (h2 j)).mono inter_subset_right
  · rw [hR, image_iUnion]
  · refine (hC _ _ _ _).image _ (φ.continuousOn_symm.mono ?_)
    exact (subset_iUnion _ _).trans ((hOC _ _ _).symm.subset.trans (inter_subset_left.trans (h1 _)))
  · obtain ⟨⟨hzR, x, hx, rfl⟩, y, hy, e⟩ := hz
    obtain rfl := φ.symm.injOn (h1 j hy) (h1 i hx) e
    obtain ⟨k, hk⟩ := mem_iUnion.1 ((hOC i j h).subset ⟨hx, hy⟩)
    refine ⟨(⟨(i, j), h⟩, k), mem_image_of_mem _ hk, ?_⟩
    have h4 : C i j h k ⊆ O i ∩ O j := (subset_iUnion _ _).trans (hOC _ _ _).symm.subset
    exact fun w hw => ⟨⟨h2 i (image_mono (h4.trans inter_subset_left) hw),
      image_mono (h4.trans inter_subset_left) hw⟩, image_mono (h4.trans inter_subset_right) hw⟩

/-- A bundle over a bifold has finitely many lifts over a set without singular points with such a
cover. -/
theorem exists_finite_lifts_of_cover [Nonempty κ] {S : Set M} {A : BifoldAtlas n I M S}
    (P : BifoldBundle A) {R : Set M} (hRS : Disjoint R S) (φ : OpenPartialHomeomorph M F)
    (hφ : ⋃ j, O j ⊆ φ.target) (hR : R = φ.symm '' ⋃ j, O j)
    (hO : ∀ j, IsOpen (O j) ∧ SimplyConnectedSpace (O j))
    (hC : ∀ i j, i ≠ j → ∃ C : η → Set F, (∀ k, IsPreconnected (C k)) ∧ O i ∩ O j = ⋃ k, C k) :
    ∃ s : Set (SpinLift P R), s.Finite ∧
      ∀ L : SpinLift P R, ∃ L₀ ∈ s, L.IsCompatible L₀ R fun _ _ => 1 := by
  have h1 (x : F) (hx : x ∈ ⋃ j, O j) : φ.symm x ∈ R := hR ▸ mem_image_of_mem _ hx
  let Ω : Opens M := ⟨R, hR ▸ φ.symm.isOpen_image_of_subset_source
    (isOpen_iUnion fun j => (hO j).1) hφ⟩
  have hΩ : Nonempty Ω := by
    obtain ⟨j⟩ := ‹Nonempty κ›
    have h2 := (hO j).2
    obtain ⟨x⟩ := (inferInstance : Nonempty (O j))
    exact ⟨_, h1 x (mem_iUnion_of_mem j x.2)⟩
  have h2 : ⋃ j, O j ⊆ (φ.subtypeRestr hΩ).target := fun x hx => by
    have h3 := φ.map_subtype_source hΩ (x := ⟨_, h1 x hx⟩) (φ.map_target (hφ hx))
    rwa [φ.right_inv (hφ hx)] at h3
  have h3 : (Subtype.val ⁻¹' R : Set Ω) = (φ.subtypeRestr hΩ).symm '' ⋃ j, O j := by
    refine Subset.antisymm (fun z hz => ?_) fun z _ => z.2
    obtain ⟨x, hx, h⟩ := hR.subset hz
    refine ⟨x, hx, Subtype.ext ?_⟩
    rw [← h]
    exact (φ.subtypeRestr_symm_eqOn hΩ (h2 hx)).symm
  obtain ⟨s, hs, h4⟩ := finitelyManyClasses_of_cover (BifoldPart.bundle (O := Ω) hRS P)
    (φ.subtypeRestr hΩ) h2 h3 hO hC
  choose f hf h5 using fun L : SpinLift P R => h4 (BifoldPart.spinLift (O := Ω) hRS L rfl)
  obtain ⟨t, -, ht⟩ := exists_subset_bijOn univ f
  refine ⟨t, ht.finite_iff_finite.2 (hs.subset ?_), fun L => ?_⟩
  · rintro _ ⟨L, -, rfl⟩
    exact hf L
  obtain ⟨L₀, hL₀, h6⟩ := ht.surjOn (mem_image_of_mem f (mem_univ L))
  obtain ⟨u, hu⟩ := h5 L
  obtain ⟨v, hv⟩ := h5 L₀
  obtain ⟨w, hw, -⟩ := hu.exists_comp (h6 ▸ hv.symm) Subset.rfl
  exact ⟨L₀, hL₀, BifoldPart.isCompatible_of_spinLift (O := Ω) hRS Subset.rfl rfl
    (isCompatible_one_iff.2 ⟨w, hw⟩)⟩

/-- **Lifts over the marked ball.**  A bundle has finitely many lifts over the marked ball off link
and arc, up to isomorphism. -/
theorem exists_finite_lifts {K : Web} {r : ℝ} (hr : IsBallRadius K r)
    {A : BifoldAtlas 3 (𝓡 3) ThreeSphere (sharpSet K r)} (P : BifoldBundle A) :
    ∃ s : Set (SpinLift P (markedBall r \ (sharpSet K r ∪ hopfArc r))), s.Finite ∧
      ∀ L : SpinLift P (markedBall r \ (sharpSet K r ∪ hopfArc r)), ∃ L₀ ∈ s,
        L.IsCompatible L₀ (markedBall r \ (sharpSet K r ∪ hopfArc r)) fun _ _ => 1 := by
  obtain ⟨φ, hφ, ht, -, h1, h2, h3⟩ := WebHomology.exists_isHopfBall hr
  obtain ⟨O, hO, h4, hC⟩ := exists_hopfCover one_pos
  have hi : Function.Injective φ.symm := by
    rw [← injOn_univ, ← ht]
    exact φ.symm.injOn
  have h5 : Disjoint (φ.symm '' Metric.ball 0 1) (toSphere '' K.carrier) :=
    hφ.disjoint.mono_left (image_mono Metric.ball_subset_closedBall)
  refine exists_finite_lifts_of_cover P (disjoint_left.2 fun _ h h' => h.2 (.inl h')) φ
    (ht ▸ subset_univ _) ?_ hO hC
  rw [← h4, image_sdiff hi, image_union, ← h2, ← h3, h1, h2, union_assoc, ← Set.sdiff_sdiff,
    h5.sdiff_eq_left]

end FurtherProofs
