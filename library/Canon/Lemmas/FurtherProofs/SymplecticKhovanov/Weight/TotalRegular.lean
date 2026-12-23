/-
Regular structures on the total space of the discs with poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalStructure

/-!
# Regular structures on the total space

The product of the structures of a family that is multiplication by `i` halfway is a structure on
the total space.  Shears at the beginning of the motion change any such structure to one with
regular discs, and may be taken small.

## Main results

* `SymplecticKhovanov.isTotalStructure_shearedPath`: the structure without shears.
* `SymplecticKhovanov.IsPoleTarget.exists_isGδ_dense_isTotalStructure`: regular structures are
  dense.
-/

open Set HeegaardFloer EmbeddedKahler Function FloerAnalysis SeidelSmith Metric
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- Structures that agree with a sheared one off `U` are sheared over the union. -/
theorem isSheared_union_of_mem_shearedOff {d n : ℕ} {M B : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B]
    [ChartedSpace (Fin n → ℂ) B] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]
    {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O O' U : Set (M × B)}
    {A A₀ : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} (hA₀ : IsSheared J O A₀)
    (hA : A ∈ shearedOff J O' U A₀) : IsSheared J (O ∪ U) A :=
  ⟨hA.1.1, hA.1.2, fun s hs p hp => (hA.2 s hs p fun h => hp (.inr h)).trans
    (hA₀.3 s hs p fun h => hp (.inl h))⟩

variable {d N : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M] {j : M → X} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {s R ρ : ℝ}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}

theorem isOpen_stillPlane : IsOpen (stillPlane ρ) :=
  isOpen_ball.union (isOpen_lt continuous_const continuous_norm)

/-- Near the middle line of the bigon the motion is halfway. -/
theorem bend_mem_of_mem_middleRegion {q : ℝ × PlanePair} (hq : q ∈ middleRegion) :
    bend q.2 ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
  mem_Icc_of_abs_stripTime_le hq.1.1 (by simpa using hq.2.1.1.le)

omit [Nonempty M] in
/-- The part of the extension over a ball of the manifold is closed. -/
theorem isClosed_prodMap_image [T2Space X] [FiniteDimensional ℂ E] (hj : Continuous j)
    (hι : Topology.IsClosedEmbedding ι) :
    IsClosed (Prod.map j id '' ({x | ‖ι x‖ ≤ R} ×ˢ (univ : Set (Fin N → ℂ)))) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  rw [prodMap_image_prod, image_id]
  have h1 : {x | ‖ι x‖ ≤ R} = ι ⁻¹' closedBall 0 R := by
    ext
    simp
  exact (h1 ▸ (hι.isCompact_preimage (isCompact_closedBall 0 R)).image hj).isClosed.prod
    isClosed_univ

/-- **The structure without shears.** -/
theorem isTotalStructure_shearedPath [T2Space X] (hj : IsChartExtension (Fin d → ℂ) j)
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hι : Topology.IsClosedEmbedding ι) [FiniteDimensional ℂ E]
    (hJ : IsTamedFamily (planesEmbedding s N ι) ({x | ‖ι x‖ ≤ R} ×ˢ univ) J)
    (hJp : ∀ t, CoversPlanes univ (J t))
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := d + N) _) :
    IsTotalStructure hj ι s R ρ J ∅ (shearedPath (n := 1 + 1) fun ζ : PlanePair =>
      (isChartExtension_prodMap (B := Fin N → ℂ) hj).extendPath (J (bend ζ))) := by
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj
  have h3 : IsSuspension (fun t => hj'.extendPath (J t)) ∅ _ :=
    isSheared_shearedPath <| hJ.isAlmostComplexPath_extendPath hj' (by
      rw [complexStructurePath_prod]
      exact isAlmostComplexPath_prodPath hX ComplexStructurePath.isAlmostComplexPath_smul_I)
        (isClosed_prodMap_image hj.isOpenEmbedding.continuous hι)
  have h4 (t : ℝ) : CoversPlanes (stillPlane ρ) (J t) := fun t' ht' p k _ =>
    hJp t t' ht' p k (mem_univ _)
  refine ⟨hJ, h4, h3, fun _ h => h.elim, fun _ h => h.elim, fun k => ?_, fun t ht p hp => ?_⟩
  · exact h3.isHolomorphicFunction_plane isOpen_stillPlane (fun ζ => (h4 (bend ζ)).extendPath hj)
      fun _ h => h.elim
  · have h5 := bend_mem_of_mem_middleRegion hp
    exact h3.eq_complexStructurePath hj' ht (notMem_empty p) (hJi _ h5)

variable {O O' : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A B : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}

/-- Structures that are changed over the start region. -/
theorem IsTotalStructure.of_mem_shearedOff {hj : IsChartExtension (Fin d → ℂ) j}
    (hA : IsTotalStructure hj ι s R ρ J O A) {R₁ : ℝ} (hR₁ : R₁ ≤ R)
    (hB : B ∈ shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ) hj).extendPath
      (J (bend ζ))) O' (startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) A) :
    IsTotalStructure hj ι s R (ρ + 1) J
      (O ∪ startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) B := by
  set U := startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4) with hU
  have h1 : stillPlane (ρ + 1) ⊆ stillPlane ρ :=
    union_subset_union_right _ fun ζ hζ => (lt_add_one ρ).trans hζ
  have h2 {p} (hp : p ∈ U) (k : Fin N) : p.1.2 k ∉ stillPlane (ρ + 1) := by
    rintro (h | h)
    · have h3 := (hp.2.1 k).2
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at h
      exact h.not_gt (by simpa using h3)
    · exact h.not_gt (hp.2.1 k).1
  have h3 {p} (hp : p ∈ U) : bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun h => hp.2.2.2.not_ge h.1
  refine ⟨hA.isTamedFamily, fun t t' ht' p k hp => hA.coversPlanes t t' ht' p k (h1 hp),
    isSheared_union_of_mem_shearedOff hA.isSuspension hB, ?_, ?_, fun k => ?_, fun t ht p hp => ?_⟩
  · rintro p (hp | hp)
    · have h4 : planeBox N ι R ρ ⊆ planeBox N ι R (ρ + 1) := fun q hq =>
        ⟨hq.1, fun k => (hq.2 k).trans (lt_add_one ρ).le⟩
      exact image_mono h4 (hA.mem_planeBox p hp)
    · obtain ⟨m, hm, hmp⟩ := hp.1
      exact ⟨(m, p.1.2), ⟨hm.le.trans hR₁, fun k => (hp.2.1 k).1.le⟩, Prod.ext hmp rfl⟩
  · rintro p (hp | hp)
    · exact hA.notMem_restRegion p hp
    · intro h
      rcases bend_of_mem_restRegion h with h4 | h4
      · exact hp.2.2.1.ne' h4
      · linarith [hp.2.2.2]
  · have h4 := hA.isHolomorphicFunction_of_subset isOpen_stillPlane h1 k
    refine ⟨h4.isOpen, h4.contMDiffOn, fun t ht p hp v => ?_⟩
    rw [show B t p = A t p from hB.2 t ht p fun h => h2 h k hp]
    exact h4.holomorphic t ht p hp v
  · have h4 := bend_mem_of_mem_middleRegion hp
    exact (hB.2 t ht p fun h => h3 h h4).trans (hA.eq_complexStructurePath t ht p hp)

/-- **Regular structures are dense** among those that are changed over the start region. -/
theorem IsPoleTarget.exists_isGδ_dense_isTotalStructure {n : ℕ} {M P X : Type} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P]
    [ChartedSpace (Fin (2 * n) → ℂ) P] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X]
    [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [T2Space X]
    [SecondCountableTopology X] [Nonempty M] {ι : M → Slice n} {κ : P → Slice n} {j : M → X}
    {i : P → X} (h : IsPoleTarget ι κ j i) {hι : IsKahlerEmbedding (d := 2 * n) ι}
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {hs : 0 < s}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {O O' : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsTotalStructure h.isChartExtension ι s R ρ J O A)
    {η : Slice n → Slice n [⋀^Fin (2 * n)]→ₗ[ℂ] ℂ} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
    {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι η L₀ V deg) (hρ : 5 ≤ ρ) {R₁ : ℝ}
    (hR₁ : R₁ ≤ R) (hL₀ : ∀ m ∈ L₀, ‖ι m‖ < R₁)
    (hO' : startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4) ⊆ O') :
    ∃ G : Set (shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
        h.isChartExtension).extendPath (J (bend ζ))) O'
          (startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) A),
      IsGδ G ∧ Dense G ∧ ∀ B ∈ G, IsTotalStructure h.isChartExtension ι s R (ρ + 1) J
        (O ∪ startRegion N ι j R₁ (ρ + 1) (1 / 4) (1 / 8) (1 / 4)) B.1 ∧ ∀ x y u,
          IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
            (movingSet (fun _ => id) (Prod.map j id '' V)) B.1 x y u → (∃ z, (u z).2 ∉ restRegion) →
              IsRegularDisc 4 B.1 (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
                (movingSet (fun _ => id) (Prod.map j id '' V)) x y u := by
  obtain ⟨G, hG, hGd, hGr⟩ := h.exists_isGδ_dense_isRegularDisc hι hκ hP.isStraightPair hP.isCompact
    hP.isClosed hP.exists_isCompact hP.finite_inter (J := fun ζ => J (bend ζ))
    (fun ζ => hA.isTamedPath_family hP _) (A₀ := A) hO' hL₀ (fun x y u hu t k => by
      rw [← StripPath.stripArc_eq_stripForm u t ⟨1, right_mem_Icc.2 zero_le_one⟩]
      exact (hA.norm_plane_le hP hρ hu _ k).trans_lt (lt_add_one ρ)) (by norm_num) (by norm_num)
  exact ⟨G, hG, hGd, fun B hB => ⟨hA.of_mem_shearedOff hR₁ B.2, hGr B hB⟩⟩

end SymplecticKhovanov
