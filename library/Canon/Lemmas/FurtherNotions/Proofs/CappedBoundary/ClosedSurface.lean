/-
Coloured boundary circles are coloured points of a closed surface.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals
import Canon.Lemmas.FurtherNotions.PointAction.WideIntervals
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.Representation
import Canon.Lemmas.Surface.ComplFinset

/-!
# Coloured boundary circles are coloured points of a closed surface

A compact oriented surface with coloured boundary circles and coloured marked points lies in a
closed oriented surface of the same genus, with a further point of the colour of the circle in a
disc glued along every boundary circle.  The operator spaces of the two surfaces are isomorphic, and
the quantum representations of their mapping classes agree.

## Main results

* `FurtherNotions.CappedBoundary.exists_capping`: the closed surface.
* `FurtherNotions.CappedBoundary.exists_bandedPoints`: the extended surface with banded points.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open QuantumRep StableMappingClass

noncomputable section

namespace FurtherNotions.CappedBoundary

section Discs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X] {n : ℕ}
  (κ : Capping S X n)

/-- The centre of a disc is the centre of a closed disc whose boundary is the boundary circle of the
disc, and which meets the bordered surface in this circle alone. -/
theorem exists_isPointDisc_disc [CompactSpace S] {C : Set S}
    (hC : ∀ x ∈ closure C, ∀ i, κ.map x ∉ range (κ.disc i)) (i : Fin n) : ∃ e : ℂ → X,
    MarkedPoints.IsPointDisc (cappedPoints κ C) (κ.disc i 0) e ∧
      e '' sphere 0 1 = κ.disc i '' sphere 0 1 ∧
      e '' closedBall 0 1 ∩ range κ.map = e '' sphere 0 1 := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hs : (κ.disc i ∘ ι) '' sphere 0 1 = κ.disc i '' sphere 0 1 := by
    rw [image_comp, ι.image_sphere, map_zero]
  have hb : (κ.disc i ∘ ι) '' closedBall 0 1 = κ.disc i '' closedBall 0 1 := by
    rw [image_comp, ι.image_closedBall, map_zero]
  refine ⟨κ.disc i ∘ ι, ⟨((κ.contMDiff_disc i).continuous.comp ι.continuous).continuousOn,
    ((κ.injective_disc i).comp ι.injective).injOn, by simp, ?_⟩, hs, ?_⟩
  · rw [closure_cappedPoints, hb]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp, rfl⟩, Or.inl ⟨i, rfl⟩⟩)
    rintro _ ⟨⟨w, -, rfl⟩, ⟨j, hj⟩ | ⟨x, hx, hj⟩⟩
    · obtain ⟨rfl, rfl⟩ := κ.eq_of_disc_eq hj
      rfl
    · exact (hC x hx i ⟨w, hj.symm⟩).elim
  · rw [hb, hs]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, x, hx⟩
      exact ⟨w, mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hw) (κ.one_le_norm_of_eq hx)), rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, sphere_subset_closedBall hw, rfl⟩,
        exists_map_eq_disc κ i (mem_sphere_zero_iff_norm.1 hw).ge⟩

omit [T2Space X] in
/-- The planes about the discs of a capping can be taken off a closed set which misses the discs. -/
theorem exists_disjoint_planes [IsManifold (𝓡 2) ∞ X] {K : Set X} (hK : IsClosed K)
    (hKd : ∀ i, Disjoint (κ.disc i '' closedBall 0 1) K) :
    ∃ κ' : Capping S X n, κ'.map = κ.map ∧ ∀ i, Disjoint (range (κ'.disc i)) K := by
  have hU : IsOpen (⋂ i, κ.disc i ⁻¹' Kᶜ) := isOpen_iInter_of_finite fun i =>
    hK.isOpen_compl.preimage (κ.contMDiff_disc i).continuous
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open hU
    fun w hw => mem_iInter.2 fun i => disjoint_left.1 (hKd i) (mem_image_of_mem _ hw)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  obtain ⟨ψ, τ, hψ, hτ, hψb, hτψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := EuclideanSpace ℝ (Fin 2)) zero_le_one
      (lt_add_of_pos_left 1 hδ)
  have hψi : Injective ψ := LeftInverse.injective hτψ
  have hψd : ∀ w, Bijective (mfderiv (𝓡 2) (𝓡 2) ψ w) := fun w => by
    rw [mfderiv_eq_fderiv]
    have h0 : ContDiffAt ℝ ∞ τ (ψ w) :=
      hτ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))
    have h1 := (h0.differentiableAt (by simp)).hasFDerivAt.comp w
      (hψ.differentiable (by simp) w).hasFDerivAt
    rw [show τ ∘ ψ = id from funext hτψ] at h1
    have h2 : Injective (fderiv ℝ ψ w) := LeftInverse.injective (g := fderiv ℝ τ (ψ w)) fun v =>
      DFunLike.congr_fun (h1.unique (hasFDerivAt_id w)) v
    exact ⟨h2, (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ w).toLinearMap)).1 h2⟩
  have h1 : ∀ i, ∀ s ⊆ closedBall 0 1, (κ.disc i ∘ ψ) '' s = κ.disc i '' s := fun i s hs =>
    image_congr fun w hw => congrArg (κ.disc i) (hψ1 w (mem_closedBall_zero_iff.1 (hs hw)))
  refine ⟨{ κ with
    disc := fun i => κ.disc i ∘ ψ
    contMDiff_disc := fun i => (κ.contMDiff_disc i).comp hψ.contMDiff
    injective_disc := fun i => (κ.injective_disc i).comp hψi
    bijective_mfderiv_disc := fun i z => ?_
    disjoint := fun i j hij => (κ.disjoint hij).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _)
    range_map := ?_
    image_boundary := ?_ }, rfl, fun i => ?_⟩
  · rw [mfderiv_comp z ((κ.contMDiff_disc i).mdifferentiableAt (by simp))
      (hψ.contMDiff.mdifferentiableAt (by simp))]
    exact (κ.bijective_mfderiv_disc i _).comp (hψd z)
  · rw [κ.range_map, iUnion_congr fun i => h1 i _ ball_subset_closedBall]
  · rw [κ.image_boundary, iUnion_congr fun i => h1 i _ sphere_subset_closedBall]
  · rw [disjoint_left]
    rintro _ ⟨w, rfl⟩
    exact mem_iInter.1 (hδU (mem_closedBall_zero_iff.2 (hψb w).le)) i

end Discs

/-- **The closed surface.**  A compact oriented surface with boundary is capped in a closed oriented
surface of its genus, and the planes about the discs miss given points of its interior. -/
theorem exists_capping {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g n : ℕ}
    (hS : Surface.IsOfType S g n 0) {C : Set S} (hCf : C.Finite) (hCi : C ⊆ (𝓡∂ 2).interior S) :
    ∃ (Y : BordismB.ExtendedSurface) (κ : Capping S Y.surface.carrier n),
      Surface.IsOfType Y.surface.carrier g 0 0 ∧ o.Preserves Y.surface.orientation κ.map ∧
        ∀ x ∈ C, ∀ i, κ.map x ∉ range (κ.disc i) := by
  have := (isOfType_closedModel g).infinite
  obtain ⟨ι, D, hιs, hιi, hιb, hιo, hD, hdisj, hrange, hbd⟩ :=
    exists_capping_closedModel o hS (fun i : Fin n => Infinite.natEmbedding _ (i : ℕ))
      ((Infinite.natEmbedding _).injective.comp Fin.val_injective) (fun _ => univ)
      fun _ => ⟨isOpen_univ, trivial⟩
  let M : BordismB.ClosedOrientedManifold 2 :=
    { carrier := Canon.HandlebodyProfile.Surface g, orientation := closedModelOrientation g }
  obtain ⟨L, hL⟩ := M.exists_isLagrangianB
  let κ : Capping S M.carrier n := ⟨ι, D, hιs, hιi, hιb, fun i => (hD i).1, fun i => (hD i).2.1,
    fun i => (hD i).2.2.1, hdisj, hrange, hbd⟩
  obtain ⟨κ', hκ', hC⟩ := exists_disjoint_planes κ (hCf.image κ.map).isClosed fun i => by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
    have h1 : κ.disc i z ∈ κ.map '' (𝓡∂ 2).boundary S := by
      rw [κ.image_boundary]
      exact mem_iUnion.2 ⟨i, z, mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hz) (κ.one_le_norm_of_eq hxz)), rfl⟩
    obtain ⟨y, hy, hyz⟩ := h1
    obtain rfl := κ.injective_map (hyz.trans hxz.symm)
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint y).1 hy (hCi hx)
  refine ⟨⟨M, L, hL⟩, κ', isOfType_closedModel g, hκ' ▸ hιo, fun x hx i h => ?_⟩
  exact disjoint_left.1 (hC i) h ⟨x, hx, by rw [hκ']⟩

/-- **Coloured boundary circles are coloured banded points.**  Let `S` be a compact oriented surface
with boundary circles of colours `c` and finitely many marked points `C` of colours `d₀` in its
interior.  There is an extended surface `Y` of the same genus with an embedding `ι` of `S`.  It has
a banded point of the colour of `b` for every boundary circle `b`, in a disc which is glued to `S`
along `b`, and a banded point of the colour of `x` with the centre `ι(x)` for every `x ∈ C`.  The
map `[L] ↦ [ι(L)]` is an isomorphism of operator spaces, and it carries the quantum representation
of every mapping class of `S` which preserves the colours to that of its extension by the identity
of the discs. -/
theorem exists_bandedPoints {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g n : ℕ} (hS : Surface.IsOfType S g n 0) {C : Set S}
    (hCf : C.Finite) (hCi : C ⊆ (𝓡∂ 2).interior S) (A : ℂˣ)
    (c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ) (d₀ : S → ℕ) :
    ∃ (Y : BordismB.ExtendedSurface) (P : WRT.BandedPoints Y) (ι : S → Y.surface.carrier)
      (σ : ConnectedComponents ((𝓡∂ 2).boundary S) ⊕ C ≃ Fin P.count) (d : Y.surface.carrier → ℕ)
      (E : OperatorSpace o C A c d₀ ≃ₗ[ℂ]
        OperatorSpace Y.surface.orientation (PointAction.markedPoints P) A 0 d),
      Surface.IsOfType Y.surface.carrier g 0 0 ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι ∧ Injective ι ∧
      o.Preserves Y.surface.orientation ι ∧ (∀ i, d (P.interval i 0) = P.colour i) ∧
      (∀ b, P.colour (σ (.inl b)) = c b ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, P.interval (σ (.inl b)) t ∉ range ι) ∧
        ∃ e : ℂ → Y.surface.carrier, MarkedPoints.IsPointDisc (PointAction.markedPoints P)
          (P.interval (σ (.inl b)) 0) e ∧
        e '' sphere 0 1 = ι '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) ∧
        e '' closedBall 0 1 ∩ range ι = e '' sphere 0 1) ∧
      (∀ x, P.colour (σ (.inr x)) = d₀ x ∧ P.interval (σ (.inr x)) 0 = ι x) ∧
      (∀ L L', shadow L' = Prod.map ι id '' shadow L → E (OperatorSpace.mk o C A c d₀ L) =
        OperatorSpace.mk Y.surface.orientation (PointAction.markedPoints P) A 0 d L') ∧
      ∀ (φ : Surface.Mod o C) (hφ : PreservesColours d₀ φ), ∃ (f : Surface.diffeoGroup o C)
        (F : Surface.diffeoGroup Y.surface.orientation (PointAction.markedPoints P))
        (hF : PreservesColours d (QuotientGroup.mk F :
          Surface.Mod Y.surface.orientation (PointAction.markedPoints P))),
        QuotientGroup.mk f = φ ∧
        (∀ x, (F : Y.surface.carrier ≃ₜ Y.surface.carrier) (ι x) = ι ((f : S ≃ₜ S) x)) ∧
        (∀ y ∉ range ι, (F : Y.surface.carrier ≃ₜ Y.surface.carrier) y = y) ∧
        ∀ x, E (rep o C A c d₀ φ hφ x) =
          rep Y.surface.orientation (PointAction.markedPoints P) A 0 d (QuotientGroup.mk F) hF
            (E x) := by
  have := hS.compactSpace
  obtain ⟨Y, κ, hY, hκ, hC⟩ := exists_capping o hS hCf hCi
  have hC' : ∀ x ∈ closure C, ∀ i, κ.map x ∉ range (κ.disc i) := by
    rwa [hCf.isClosed.closure_eq]
  obtain ⟨σ₀, hσ₀⟩ := exists_circleEquiv κ
  have := hCf.to_subtype
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin C
  let σ : ConnectedComponents ((𝓡∂ 2).boundary S) ⊕ C ≃ Fin (n + m) :=
    (σ₀.sumCongr e₀).trans finSumFinEquiv
  -- the marked points and planes around them
  let q : ConnectedComponents ((𝓡∂ 2).boundary S) ⊕ C → Y.surface.carrier :=
    Sum.elim (fun b => κ.disc (σ₀ b) 0) fun x => κ.map x
  have hq : Injective q := by
    rintro (b | x) (b' | x') h
    · exact congrArg _ (σ₀.injective (κ.eq_of_disc_eq h).1)
    · exact (map_notMem_centres κ x' ⟨σ₀ b, h⟩).elim
    · exact (map_notMem_centres κ x ⟨σ₀ b', h.symm⟩).elim
    · exact congrArg _ (Subtype.ext (κ.injective_map h))
  have hqr : range q = cappedPoints κ C := by
    rw [Sum.elim_range, cappedPoints, Capping.centres, image_eq_range]
    exact congrArg (· ∪ _) (σ₀.surjective.range_comp fun i => κ.disc i 0)
  obtain ⟨Φ, hΦ, hΦd⟩ := Manifold.exists_smallDiscs (hq.comp σ.symm.injective)
    (U := fun j => Sum.elim (fun b => κ.disc (σ₀ b) '' ball 0 1) (fun _ => univ) (σ.symm j))
    fun j => by
      obtain ⟨b | x, rfl⟩ := σ.surjective j
      · simp only [Equiv.symm_apply_apply, comp_apply, Sum.elim_inl]
        exact ⟨Manifold.isOpenMap_of_bijective_mfderiv ((κ.contMDiff_disc _).of_le (by simp))
          (κ.bijective_mfderiv_disc _) _ isOpen_ball, 0, by simp, rfl⟩
      · simp
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by simp [v]
  let c₁ : ConnectedComponents ((𝓡∂ 2).boundary S) ⊕ C → ℕ := Sum.elim c fun x => d₀ x
  let P := PointAction.segmentPoints (S := Y) (E := fun j => Φ j)
    (fun j z => ⟨Φ j, by simp [(hΦ j).1], fun _ _ => rfl⟩)
    (fun j => (Manifold.isOpenEmbedding_of_source_eq_univ (hΦ j).1).injective) hΦd 0 hv
    (c₁ ∘ σ.symm)
  have h0 : ∀ i, P.interval i 0 = q (σ.symm i) := fun i => by
    show Φ i (0 + (0 : ℝ) • v) = _
    rw [zero_smul, add_zero]
    exact (hΦ i).2.1
  have hP : PointAction.markedPoints P = cappedPoints κ C := by
    rw [← hqr, ← σ.symm.surjective.range_comp q]
    exact congrArg range (funext h0)
  obtain ⟨E, hE⟩ := exists_operatorEquiv κ hκ hCf hC hY A 0 hσ₀ (d := extend q c₁ 0) (c := c)
    (d₀ := d₀) (fun b => hq.extend_apply c₁ 0 (.inl b)) fun x hx =>
      hq.extend_apply c₁ 0 (.inr ⟨x, hx⟩)
  refine ⟨Y, P, κ.map, σ, extend q c₁ 0, ?_⟩
  simp only [h0]
  rw [hP]
  refine ⟨E, hY, κ.contMDiff_map, κ.injective_map, hκ, fun i => hq.extend_apply _ _ _,
    fun b => ⟨?_, fun t ht => ?_, ?_⟩, fun x => ⟨?_, ?_⟩, hE, fun φ hφ => ?_⟩
  · exact congrArg c₁ (σ.symm_apply_apply (.inl b))
  · rintro ⟨x, hx⟩
    have h1 := (hΦ (σ (.inl b))).2.2 (mem_range_self (0 + t • v))
    rw [σ.symm_apply_apply] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    exact absurd (κ.one_le_norm_of_eq (hx.trans hwe.symm)) (not_le.2 (mem_ball_zero_iff.1 hw))
  · obtain ⟨e, he, hes, heb⟩ := exists_isPointDisc_disc κ hC' (σ₀ b)
    exact ⟨e, (congrArg (fun x => MarkedPoints.IsPointDisc (cappedPoints κ C) (q x) e)
      (σ.symm_apply_apply (.inl b))).mpr he, hes.trans (hσ₀ b).symm, heb⟩
  · exact congrArg c₁ (σ.symm_apply_apply (.inr x))
  · exact congrArg q (σ.symm_apply_apply (.inr x))
  · exact exists_extension_apply_rep_eq κ hκ hCf (fun b hb hbC =>
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint b).1 hb (hCi hbC))
      (fun x hx => hq.extend_apply c₁ 0 (.inr ⟨x, hx⟩)) hE hφ

end FurtherNotions.CappedBoundary
