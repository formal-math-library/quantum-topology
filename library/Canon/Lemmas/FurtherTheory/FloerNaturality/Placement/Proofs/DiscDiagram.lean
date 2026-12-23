/-
Diagrams with a holomorphic disc and rigid generators.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.MarkedData
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GenericDisc
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SumRigid
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.PlanarDisc
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.Proofs.MarkedRecord
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex

/-!
# Diagrams with a holomorphic disc

A chart of the manifold in which the surface of a diagram is a plane meets the surface in a disc.
When the disc misses the circles and the basepoint the diagram has analytic data for which the disc
is holomorphic, the tuples that meet it lie in the open set of the data and the points of every
generator are rigid.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_discDiagram`: the data.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {X : BasedThreeManifold}

/-- **Analytic data for a holomorphic disc** in which a ball meets the surface. -/
theorem exists_discDiagram (D : AnalyticDiagram X.orientation) (hd : 0 < D.genus + 1 - 1)
    {c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) {R : ℝ} (hR : 1 < R)
    (hRt : ball 0 R ⊆ c.target) (hsurf : ∀ x ∈ c.source, x ∈ range D.inclusion ↔ c x 2 = 0)
    (hoff : ∀ x, D.inclusion x ∈ c.symm '' ball 0 R →
      x ∉ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}) :
    ∃ (D₁ : AnalyticDiagram X.orientation) (z : OpenPartialHomeomorph D₁.Surface ℂ),
      (∀ A : MOV.Stage X.toClosed, A.IsOver D → A.IsOver D₁) ∧
      z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D₁.Surface ∧ closedBall 0 1 ⊆ z.target ∧
      (∀ r ≤ 1, ∀ x, x ∈ z.symm '' closedBall 0 r ↔ D₁.inclusion x ∈ c.symm '' closedBall 0 r) ∧
      Disjoint (z.symm '' closedBall 0 1)
        ((⋃ i, range (D₁.lower i)) ∪ (⋃ i, range (D₁.upper i)) ∪ {D₁.basepoint}) ∧
      (∀ p : Fin (D₁.genus + 1 - 1) → D₁.Surface, (∃ k, p k ∈ z.symm '' closedBall 0 1) →
        SymmetricProductSpace.mk p ∈ D₁.nearDiagonal) ∧
      ∀ q ∈ crossingTuples D₁, IsRigid q := by
  have hS := FloerTheory.GradingDefect.isOfType_surface D
  have := hS.compactSpace
  have hcs := D.isDiagram.complexStructure
  obtain ⟨ζ, hζ, hζ', hor, htgt, hsrc, hnorm⟩ := exists_planarDisc (M := X.toClosed)
    ((Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hcs.contMDiff, hcs.isEmbedding.injective, hcs.injective_mfderiv⟩) hc (one_pos.trans hR) hRt
    hsurf
  -- the points of the generators
  set P : Set D.Surface := ⋃ q ∈ crossingTuples D, range q
  have hP : P.Finite := (finite_crossingTuples D).biUnion fun q _ => finite_range q
  have hcirc : ∀ q ∈ crossingTuples D, ∀ i, q i ∈
      (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint} := fun q hq i => by
    obtain ⟨⟨p, hp, hpq⟩, -⟩ := hq
    obtain ⟨τ, hτ⟩ := (mk_eq_mk_iff q p).1 hpq.symm
    have hi := hp (τ.symm i)
    rw [hτ, comp_apply, comp_apply, τ.apply_symm_apply] at hi
    exact Or.inl (Or.inl (mem_iUnion.2 ⟨_, hi⟩))
  have hin : ∀ v ∈ ball (0 : ℂ) R, ζ.symm v ∈ ζ.source := fun v hv => ζ.map_target (htgt ▸ hv)
  have hdis : Disjoint (ζ.symm '' ball 0 R) P := by
    refine disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ hx
    obtain ⟨q, hq, i, hi⟩ := mem_iUnion₂.1 hx
    exact hoff _ ((hsrc _).1 (hin v hv)) (hi ▸ hcirc q hq i)
  obtain ⟨r, hr1, hrR⟩ := exists_between hR
  obtain ⟨T, _, _, _, _, φ, hφ, hrig, z, hzm, hzt, hz⟩ := exists_diffeomorph_isRigid_disc
    (g := D.genus + 1 - 1) hS hP hζ hζ' hor (one_pos.trans hr1) hrR htgt.ge hdis
  let Y : MarkedSurface D.Surface := ⟨T, φ, fun x _ => hφ x⟩
  have hT := (hS.of_homeomorph φ.toHomeomorph)
  have := hT.compactSpace
  have := hT.connectedSpace
  have hqr : ∀ q ∈ crossingTuples D, IsRigid (φ ∘ q) := fun q hq =>
    hrig q (injective_of_mem_crossingTuples D hq) fun i => mem_iUnion₂.2 ⟨q, hq, i, rfl⟩
  have hY : Y.IsSphereFree (crossingTuples D) := fun q hq u v hu hv huv h0 =>
    (hqr q hq).sphere_eq (φ.injective.comp (injective_of_mem_crossingTuples D hq)) hu hv huv h0
  -- the disc
  have hmem : ∀ s ≤ 1, ∀ x, x ∈ z.symm '' closedBall 0 s ↔
      D.inclusion (φ.symm x) ∈ c.symm '' closedBall 0 s := fun s hs x => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvR : v ∈ ball (0 : ℂ) R := closedBall_subset_ball (hs.trans_lt hR) hv
      rw [hz v (closedBall_subset_ball (hs.trans_lt hr1) hv), φ.symm_apply_apply]
      obtain ⟨w, hw, he⟩ := (hsrc _).1 (hin v hvR)
      have hn := hnorm _ (hin v hvR)
      rw [ζ.right_inv (htgt ▸ hvR), ← he, c.right_inv (hRt hw)] at hn
      refine ⟨w, ?_, he⟩
      rw [mem_closedBall_zero_iff] at hv ⊢
      exact hn.symm.trans_le hv
    · rintro ⟨w, hw, he⟩
      have hwR : w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R :=
        closedBall_subset_ball (hs.trans_lt hR) hw
      have hy : φ.symm x ∈ ζ.source := (hsrc _).2 ⟨w, hwR, he⟩
      have hn := hnorm _ hy
      rw [← he, c.right_inv (hRt hwR)] at hn
      have hv : ζ (φ.symm x) ∈ closedBall (0 : ℂ) s := by
        rw [mem_closedBall_zero_iff] at hw ⊢
        exact hn.trans_le hw
      refine ⟨_, hv, ?_⟩
      rw [hz _ (closedBall_subset_ball (hs.trans_lt hr1) hv), ζ.left_inv hy, φ.apply_symm_apply]
  have hzc : closedBall (0 : ℂ) 1 ⊆ z.target := hzt ▸ closedBall_subset_ball hr1
  set K : Set T := z.symm '' closedBall 0 1
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (z.continuousOn_symm.mono hzc)).isClosed
  have hKoff : ∀ x ∈ K, φ.symm x ∉
      (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint} := fun x hx =>
    hoff _ (image_mono (closedBall_subset_ball hR) ((hmem 1 le_rfl x).1 hx))
  -- the data
  let A₀ := recordData D hd Y
  obtain ⟨hBf, hBoff, -, -, -, -, -⟩ := A₀.isData
  set C := ⋃ k, (range ∘ (recordDiagram D hd Y).lower) k ∪ (range ∘ (recordDiagram D hd Y).upper) k
  have hC : IsClosed C := isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((recordDiagram D hd Y).lower_isSmoothEmbedding k).contMDiff.continuous
      |>.isClosed).union (isCompact_range
        ((recordDiagram D hd Y).upper_isSmoothEmbedding k).contMDiff.continuous).isClosed
  have hKC : Disjoint K C := disjoint_left.2 fun x hx hxC => by
    refine hKoff x hx (Or.inl ?_)
    obtain ⟨k, ⟨t, ht⟩ | ⟨t, ht⟩⟩ := mem_iUnion.1 hxC
    · exact Or.inl (mem_iUnion.2 ⟨k, t, by rw [← ht]; exact (φ.symm_apply_apply _).symm⟩)
    · exact Or.inr (mem_iUnion.2 ⟨k, t, by rw [← ht]; exact (φ.symm_apply_apply _).symm⟩)
  obtain ⟨U, hU, hKU, hUC⟩ := normal_exists_closure_subset (hK.union hBf.isClosed) hC.isOpen_compl
    (union_subset hKC.subset_compl_right hBoff.subset_compl_right)
  obtain ⟨A', -, hA'⟩ := exists_analyticData A₀ hU isClosed_closure subset_closure
    (disjoint_left.2 fun x hx => hUC hx) hBf (subset_union_right.trans hKU) A₀.w_mem
    A₀.meetsEveryRegion (K := ∅) isClosed_empty (by simp) (by simp)
  let D₁ : AnalyticDiagram X.orientation :=
    { record D hd Y hY with
      marked := A'.marked
      nearDiagonal := A'.nearDiagonal
      metric := A'.metric
      exists_isNearlySymmetric := A'.exists_isNearlySymmetric
      meetsEveryRegion := A'.meetsEveryRegion
      basepoint_mem_marked := A'.w_mem 0
      disjoint_closure := A'.disjoint_closure }
  refine ⟨D₁, z, fun A hA => ?_, hzm, hzc, hmem, ?_, fun p hp => ?_, fun q hq => ?_⟩
  · have he : ∀ a : Circle → D.Surface, (D.inclusion ∘ φ.symm) ∘ (φ ∘ a) = D.inclusion ∘ a :=
      fun a => funext fun t => congrArg D.inclusion (φ.symm_apply_apply _)
    exact ⟨hA.lowerBody_eq, hA.upperBody_eq,
      (congrArg range (funext fun i => congrArg range (he _))).trans hA.lower_eq,
      (congrArg range (funext fun i => congrArg range (he _))).trans hA.upper_eq,
      hA.basepoint_eq.trans (congrArg (fun x => {D.inclusion x}) (φ.symm_apply_apply _).symm)⟩
  · refine disjoint_left.2 fun x hx hxC => ?_
    rcases hxC with (hxC | hxC) | hxC
    · obtain ⟨k, t, ht⟩ := mem_iUnion.1 hxC
      exact hKoff x hx (Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, by
        rw [← ht]; exact (φ.symm_apply_apply _).symm⟩)))
    · obtain ⟨k, t, ht⟩ := mem_iUnion.1 hxC
      exact hKoff x hx (Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, by
        rw [← ht]; exact (φ.symm_apply_apply _).symm⟩)))
    · refine hKoff x hx (Or.inr ?_)
      rw [mem_singleton_iff.1 hxC]
      exact φ.symm_apply_apply _
  · obtain ⟨k, hk⟩ := hp
    show SymmetricProductSpace.mk p ∈ A'.nearDiagonal
    rw [hA', sdiff_empty]
    exact Or.inr ⟨p k, mem_points_mk.2 ⟨k, rfl⟩, hKU (Or.inl hk)⟩
  · obtain ⟨a, ha, he⟩ := (mem_torus_inter_torus_iff D Y).1 hq
    obtain ⟨τ, rfl⟩ := (mk_eq_mk_iff _ _).1 he
    exact (hqr a ha).comp_surjective τ.surjective

end FurtherTheory.FloerNaturality.Placement

end
