/-
The support of a domain of index one over a nice picture.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.DomainBijection

/-!
# The support of a domain of index one over a nice picture

The closed polygon of a domain of index one of a pair over a nice picture is connected, lies over
the closed polygon of its sum over the fibres, hence over the reach of one sheet, and has a corner
on that sheet.  The sheet being open and closed in what lies over its reach, the polygon lies on it,
so the projection is injective on the polygon and, with the finitely many points of the two ends,
which are alone in their fibres, on a compact set that carries the domain.

## Main results

* `FarFloer.Sutured.exists_subset_sheet`: the closed polygon lies on a sheet.
* `FarFloer.Sutured.exists_compact_injOn`: the domain and its ends lie in a compact set on which
  the projection is injective.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open FloerAnalysis.NICE (DiscChart BigonModel SquareModel circlePoint norm_circlePoint)
open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- A preconnected set over the reach of a section of a map into a Hausdorff space that meets the
image of the section lies in it. -/
theorem subset_source_of_isPreconnected {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {π : X → Y} (hπ : Continuous π) (e : OpenPartialHomeomorph X Y)
    (he : EqOn π e e.source) {A : Set X} (hA : IsPreconnected A) (hAe : A ⊆ π ⁻¹' e.target)
    (hne : (A ∩ e.source).Nonempty) : A ⊆ e.source := by
  set v := π ⁻¹' e.target ∩ (fun w => (e.symm (π w), w)) ⁻¹' (diagonal X)ᶜ
  have hv : IsOpen v := ((e.symm.continuousOn.comp hπ.continuousOn fun _ hw => hw).prodMk
    continuousOn_id).isOpen_inter_preimage (e.open_target.preimage hπ)
    isClosed_diagonal.isOpen_compl
  refine hA.subset_left_of_subset_union e.open_source hv (Set.disjoint_left.2 fun w hw hwv =>
    hwv.2 (show e.symm (π w) = w by rw [he hw, e.left_inv hw])) (fun w hw => ?_) hne
  by_cases h : e.symm (π w) = w
  · exact Or.inl (h ▸ e.map_target (hAe hw))
  · exact Or.inr ⟨hAe hw, h⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {N : NicePicture D C} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  [Nonempty T] {L : N.LiftedPair T} {x y : SymmetricProductSpace T D.size} {f : T → ℤ}
  (hx : x ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
  (hy : y ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
  (hout : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
    L.proj p ∉ closure (N.inclusion '' C.region))
  (hedge : ∀ b, C.freeEdge b ⊆ frontier C.region)
  (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C.region,
    L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
  (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C.freeEdge b)
include hx hy hout hedge hsep hfree

/-- **The polygon is on one sheet.**  A domain of index one vanishes off the closed disc of a
chart that lies in the source of a sheet. -/
theorem exists_subset_sheet (hf : L.IsCountedDomain x y 1 f) :
    ∃ (b : Bool) (B : DiscChart T), B.param '' closedBall 0 1 ⊆ (L.sheet b).source ∧
      ∀ z ∈ L.pair.off, f z ≠ 0 → z ∈ B.param '' closedBall 0 1 := by
  classical
  have : Nonempty N.Closed := ⟨L.proj (Classical.arbitrary T)⟩
  obtain ⟨hg, hi⟩ := hf.fibreSum hx hy hout
  have hmap : ∀ z : SymmetricProductSpace T D.size,
      (∀ p ∈ SymmetricProductSpace.points z, L.proj p ∉ closure (N.inclusion '' C.region)) →
      ∀ q ∈ SymmetricProductSpace.points (SymmetricProductSpace.map L.proj z),
        q ∉ closure (N.inclusion '' C.region) := fun z hz q hq => by
    rw [SymmetricProductSpace.points_map, Multiset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hz p hp
  obtain ⟨b, C', hsub, -, h0, -, -⟩ := exists_model hedge hfree
    ⟨L.map_mem_torus hx.1, L.map_mem_torus hx.2⟩ ⟨L.map_mem_torus hy.1, L.map_mem_torus hy.2⟩
    (hmap x fun p hp => hout p (Or.inl hp)) (hmap y fun p hp => hout p (Or.inr hp)) hg hi
  obtain ⟨B, h1B, h0B, p₀, hp₀, hp₀x⟩ : ∃ B : DiscChart T,
      (∀ q ∈ L.pair.off, q ∈ B.param '' ball 0 1 → f q = 1) ∧
      (∀ q ∈ L.pair.off, q ∉ B.param '' closedBall 0 1 → f q = 0) ∧
      ∃ p₀ ∈ B.param '' closedBall 0 1, p₀ ∈ SymmetricProductSpace.points x := by
    rcases L.hasModel_of_isCountedDomain hx hy hout hedge hsep hfree hf with
      ⟨B, h1, h0⟩ | ⟨B, h1, h0⟩ <;>
    exact ⟨B.chart, h1, h0, _, ⟨_, mem_closedBall_zero_iff.2 (norm_circlePoint _).le, rfl⟩,
      B.points_eq ▸ Multiset.mem_cons_self _ _⟩
  refine ⟨b, B, ?_, fun z hz hne => by_contra fun h => hne (h0B z hz h)⟩
  have hcont := L.isLocalDiffeomorph.isLocalHomeomorph.continuous
  -- the closed disc lies over that of the sum
  have hover : B.param '' closedBall 0 1 ⊆ L.proj ⁻¹' (C'.param '' closedBall 0 1) := by
    refine Subset.trans ?_ (closure_minimal (s := B.param '' ball 0 1 ∩ L.proj ⁻¹' N.coarse.off)
      (fun z ⟨hz, hzo⟩ => ?_)
      (((isCompact_closedBall _ _).image C'.continuous_param).isClosed.preimage hcont))
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact (image_closure_subset_closure_image B.continuous_param).trans (closure_minimal
        ((Dense.preimage N.coarse.dense_off
          L.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap).open_subset_closure_inter
            B.isOpen_image) isClosed_closure)
    · by_contra h
      have hg0 := h0 _ hzo h
      rw [Sheet.fibreSum_eq_sum (L.finite_fibre _)] at hg0
      have hle := Finset.single_le_sum (f := f)
        (fun v hv => hf.nonneg v (Sheet.mem_off_of_mem_off L.curve_eq (by
          rwa [show L.proj v = L.proj z from (L.finite_fibre _).mem_toFinset.1 hv])))
        ((L.finite_fibre (L.proj z)).mem_toFinset.2 rfl)
      rw [h1B z (Sheet.mem_off_of_mem_off L.curve_eq hzo) hz, hg0] at hle
      exact absurd hle (by norm_num)
  have htarget : B.param '' closedBall 0 1 ⊆ L.proj ⁻¹' (L.sheet b).target := fun w hw => by
    obtain ⟨p, hp, hpw⟩ := hsub (hover hw)
    rw [mem_preimage, ← hpw]
    exact L.mem_target b p hp
  refine subset_source_of_isPreconnected hcont (L.sheet b) (L.sheet_eqOn b)
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ B.continuous_param.continuousOn) htarget
    ⟨p₀, hp₀, ?_⟩
  obtain ⟨p, hp, rfl⟩ : x ∈ torus (L.pair.circles b) := by
    cases b
    exacts [hx.1, hx.2]
  rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hp₀x
  obtain ⟨k, rfl⟩ := hp₀x
  obtain ⟨t, ht⟩ := hp k
  have hq : L.proj (p k) = N.coarse.curve b k t := by
    rw [← ht, ← L.curve_eq b k]
    rfl
  have htq : N.coarse.curve b k t ∈ (L.sheet b).target := hq ▸
    (show L.proj (p k) ∈ (L.sheet b).target from htarget hp₀)
  rw [← ht, ← L.sheet_curve b k t htq]
  exact (L.sheet b).map_target htq

/-- **A compact support with an injective projection.**  A domain of index one and its two ends
lie in a compact set on which the projection is injective. -/
theorem exists_compact_injOn (hf : L.IsCountedDomain x y 1 f) :
    ∃ K : Set T, IsCompact K ∧
      (∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y → p ∈ K) ∧
      (∀ z ∈ L.pair.off, f z ≠ 0 → z ∈ K) ∧ InjOn L.proj K := by
  classical
  obtain ⟨b, B, hB, hsupp⟩ := exists_subset_sheet hx hy hout hedge hsep hfree hf
  set F := {p | p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y}
  have hF : F.Finite := (Multiset.finite_toSet _).union (Multiset.finite_toSet _)
  have hsingle : ∀ p ∈ F, ∀ w, L.proj w = L.proj p → w = p := fun p hp w hw =>
    (Set.ext_iff.1 (L.eventually_singleton (hout p hp)).self_of_nhds w).1 hw
  refine ⟨B.param '' closedBall 0 1 ∪ F,
    ((isCompact_closedBall _ _).image B.continuous_param).union hF.isCompact,
    fun p hp => Or.inr hp, fun z hz hne => Or.inl (hsupp z hz hne), fun z hz w hw h => ?_⟩
  by_cases hzF : z ∈ F
  · exact (hsingle z hzF w h.symm).symm
  by_cases hwF : w ∈ F
  · exact hsingle w hwF z h
  have hzs := hB (hz.resolve_right hzF)
  have hws := hB (hw.resolve_right hwF)
  rw [← L.symm_proj hzs, h, L.symm_proj hws]

end FarFloer.Sutured
