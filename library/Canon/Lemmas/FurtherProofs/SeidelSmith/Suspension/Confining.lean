/-
Subsets that confine the discs between the members of a motion.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Confinement
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.RestingDiscs

/-!
# Confined motions

The discs between two closed subsets that are not compact can escape to infinity.  They do not if
some compact subset confines the discs with their boundary in the subsets.  When one of the subsets
moves, discs of the suspension are confined in the same way, as their part in the fibre solves the
equation of some member of the family of structures wherever these are not sheared.

## Main definitions

* `SeidelSmith.IsConfining J T W`: the subset `W` confines the discs with the boundary in `T`.
* `SeidelSmith.IsConfinedMotion J F L₀ L₁ W W'`: the subsets `W` and `W'` confine the discs between
  `L₀` and the members of the motion of `L₁`.

## Main results

* `SeidelSmith.IsTamedFamily.isConfining`: balls confine discs.
* `SeidelSmith.exists_isConfinedMotion`: the motions of compact subsets are confined.
* `SeidelSmith.IsSuspension.fibre_mem`: the discs of the suspension are confined.
-/

open Set Metric HeegaardFloer EmbeddedKahler
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {F F' : ℝ → M → M} {L₀ L₁ K W W' : Set M}

/-- A disc with the boundary in `T` that meets `W`, and solves the equation of one of the structures
wherever it is outside `W`, stays in `W`. -/
def IsConfining (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (T W : Set M) : Prop :=
  ∀ v : C(closedBall (0 : ℂ) 1, M),
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension v) (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, diskExtension v z ∉ W → ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension v) z Complex.I =
        J r s (diskExtension v z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension v) z (1 : ℂ))) →
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → v z ∈ T) → (∃ z, v z ∈ W) → ∀ z, v z ∈ W

/-- The subset `W`, and the compact subset `W'` around it, confine the discs between `L₀` and the
members of the motion `F` of `L₁`. -/
structure IsConfinedMotion (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (F : ℝ → M → M)
    (L₀ L₁ W W' : Set M) : Prop where
  isClosed_resting : IsClosed L₀
  isClosed_moving : IsClosed L₁
  isCompact : IsCompact W'
  subset_interior : W ⊆ interior W'
  isConfining : IsConfining J (L₀ ∪ ⋃ r ∈ Icc (0 : ℝ) 1, F r '' L₁) W
  isConfining_outer : IsConfining J (L₀ ∪ ⋃ r ∈ Icc (0 : ℝ) 1, F r '' L₁) W'
  inter_subset : ∀ r ∈ ({0, 1} : Set ℝ), L₀ ∩ F r '' L₁ ⊆ W

/-- The motion backwards is confined too. -/
theorem IsConfinedMotion.reverse (h : IsConfinedMotion J F L₀ L₁ W W') :
    IsConfinedMotion (fun r => J (1 - r)) (fun r => F (1 - r)) L₀ L₁ W W' := by
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, 1 - r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩
  have key : ∀ {W : Set M}, IsConfining J (L₀ ∪ ⋃ r ∈ Icc (0 : ℝ) 1, F r '' L₁) W →
      IsConfining (fun r => J (1 - r)) (L₀ ∪ ⋃ r ∈ Icc (0 : ℝ) 1, F (1 - r) '' L₁) W :=
    fun hW v hv hJ hb => hW v hv (fun z hz hzW => let ⟨r, hr, h⟩ := hJ z hz hzW; ⟨_, h1 r hr, h⟩)
      fun z hz => (hb z hz).imp_right fun h =>
        let ⟨r, hr, h⟩ := mem_iUnion₂.1 h; mem_iUnion₂.2 ⟨_, h1 r hr, h⟩
  exact ⟨h.1, h.2, h.3, h.4, key h.5, key h.6, fun r hr => h.7 _ (by
    obtain rfl | rfl := hr <;> simp)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E}

/-- Balls confine discs, if the structures are the complex one outside the ball. -/
theorem IsTamedFamily.isConfining (hJ : IsTamedFamily ι K J) (hι : IsKahlerEmbedding (d := d) ι)
    {R : ℝ} {T : Set M} (hK : ∀ m ∈ K, ‖ι m‖ ≤ R) (hT : ∀ m ∈ T, ‖ι m‖ ≤ R) :
    IsConfining J T (ι ⁻¹' closedBall 0 R) := by
  intro v hv hol hb _ z
  rw [mem_preimage, mem_closedBall_zero_iff]
  refine FurtherTheory.SymplecticKhovanov.norm_disc_le
    (fun p => (hι.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt) hι.2.2 hv
    (fun z hz hR => ?_) (fun z hz => hT _ (hb z hz)) z
  obtain ⟨r, -, s, hs, h⟩ := hol z hz fun h => hR.not_ge (mem_closedBall_zero_iff.1 h)
  rw [h, (hJ.isTamedStructure r).eq_complexStructure s hs _ fun h => hR.not_ge (hK _ h)]

/-- **Motions of compact subsets are confined.** -/
theorem exists_isConfinedMotion [FiniteDimensional ℂ E] (hι : IsKahlerEmbedding (d := d) ι)
    (hF : IsExactMotion (d := d) ι F F' L₁) (hJ : IsTamedFamily ι K J) (hK : IsCompact K)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) : ∃ W W', IsConfinedMotion J F L₀ L₁ W W' := by
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : T2Space M := hιc.isEmbedding.t2Space
  obtain ⟨R, hR⟩ := (((hK.union hc₀).union (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    hc₁).image hF.contMDiff.continuous)).image hιc.continuous).isBounded.exists_norm_le
  have hK' : ∀ m ∈ K, ‖ι m‖ ≤ R := fun m hm => hR _ ⟨m, .inl (.inl hm), rfl⟩
  have hT : ∀ m ∈ L₀ ∪ ⋃ r ∈ Icc (0 : ℝ) 1, F r '' L₁, ‖ι m‖ ≤ R := by
    rintro m (hm | hm)
    · exact hR _ ⟨m, .inl (.inr hm), rfl⟩
    · obtain ⟨r, hr, l, hl, rfl⟩ := mem_iUnion₂.1 hm
      exact hR _ ⟨_, .inr ⟨(r, l), ⟨hr, hl⟩, rfl⟩, rfl⟩
  have hle : R ≤ R + 1 := (lt_add_one R).le
  refine ⟨ι ⁻¹' closedBall 0 R, ι ⁻¹' closedBall 0 (R + 1), hc₀.isClosed, hc₁.isClosed,
    hιc.isCompact_preimage (ProperSpace.isCompact_closedBall 0 (R + 1)),
    (preimage_mono ((closedBall_subset_ball (lt_add_one R)).trans
      ball_subset_interior_closedBall)).trans
        (preimage_interior_subset_interior_preimage hιc.continuous),
    hJ.isConfining hι hK' hT,
    hJ.isConfining hι (fun m hm => (hK' m hm).trans hle) (fun m hm => (hT m hm).trans hle),
    fun r _ m hm => mem_closedBall_zero_iff.2 (hT m (.inl hm.1))⟩

end

variable {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {x y : M × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, M × PlanePair)}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] in
/-- The common points of the subsets of the suspension are common points at the two ends. -/
theorem fst_mem_of_mem_inter (hi : ∀ r ∈ ({0, 1} : Set ℝ), L₀ ∩ F r '' L₁ ⊆ W)
    (hx : x ∈ restingSet L₀ ∩ movingSet F L₁) : x.1 ∈ W := by
  obtain ⟨b, -, hx⟩ := restingSet_inter_movingSet.subset hx
  refine hi (bend (corners b)) ?_ hx
  rw [bend_corners]
  split_ifs <;> simp

/-- **The discs of the suspension are confined**, if the structures are sheared over the subset
only. -/
theorem IsSuspension.fibre_mem (hA : IsSuspension J O A)
    (hW : IsConfining J (L₀ ∪ ⋃ r ∈ Icc (0 : ℝ) 1, F r '' L₁) W)
    (hi : ∀ r ∈ ({0, 1} : Set ℝ), L₀ ∩ F r '' L₁ ⊆ W)
    (hu : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y u)
    (hO : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z ∈ O → (diskExtension u z).1 ∈ W)
    (z : closedBall (0 : ℂ) 1) : (u z).1 ∈ W := by
  have he : diskExtension (fibrePart u) = fun z => (diskExtension u z).1 :=
    funext fun z => MaslovTransport.diskExtension_comp _ u z
  have h := hW (fibrePart u)
  rw [he] at h
  refine h (fun z hz => (contMDiffAt_joined (hu.isHolomorphicDisk.1.contMDiffAt
    (isOpen_ball.mem_nhds hz))).1.contMDiffWithinAt) (fun z hz hzW => ⟨_, bend_mem _, _,
      MultiplicityPositive.stripCoordinate_mem_Icc hz,
      hA.mfderiv_fibre_I hu.isHolomorphicDisk hz fun h => hzW (hO z hz h)⟩) (fun w hw => ?_) ?_ z
  · rcases le_total 0 (w : ℂ).re with h | h
    · exact .inl (hu.isWhitneyDisk.2.2.1 w hw h).1
    · exact .inr (mem_iUnion₂.2 ⟨_, bend_mem _, (hu.isWhitneyDisk.2.2.2 w hw h).2.2⟩)
  · refine ⟨⟨-Complex.I, by simp⟩, ?_⟩
    show (u _).1 ∈ W
    rw [hu.isWhitneyDisk.1 _ rfl]
    exact fst_mem_of_mem_inter hi hu.left_mem

end SeidelSmith
