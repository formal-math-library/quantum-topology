/-
Straight strands run through the cylinder, and so do tangles beside each other.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickPictures
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointMap
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle
import Canon.Lemmas.FurtherNotions.PointAction.WideTangle
import Canon.Lemmas.Skein.Relative.CocorePush.Transport

/-!
# Tangles beside each other run through a bordism

A tangle that ends at one end of a bordism runs through it, without banded points at the other end.
Two disjoint tangles that run through are one, between the joint banded points.  The straight
strands of banded points run through the cylinder over the surface.  With a framed link beside them
they act on the vector space of the surface with these points as the class of this link.

## Main results

* `FurtherNotions.PointAction.isThrough_empty_left`, `FurtherNotions.PointAction.isThrough_empty_right`:
  tangles that end at one end.
* `FurtherNotions.PointAction.IsJoin.isThrough_union`: two disjoint tangles are one.
* `FurtherNotions.PointAction.isThrough_strands`: the straight strands.
* `FurtherNotions.PointAction.toState_comp_throughMap`: the action of a framed link beside them.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumAction (cylinder)
open Skein (SkeinModule FramedLink)

variable {R S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- A relative framed link avoids a thin collar of a part of the boundary without framed points. -/
theorem exists_collar_avoid {M : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
    {c : EuclideanHalfSpace 1 × M.carrier → X} (hc : Continuous c)
    (hb : ∀ y, c (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary X) {k : ℕ} {ξ : Fin k → ℝ → X}
    (hξ : ∀ i t y, c (halfLineMk 0, y) ≠ ξ i t) {V : Set X}
    (hV : Skein.Directed.IsRelLink (𝓡∂ (2 + 1)) univ ξ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q, halfLineCoord q.1 < ε → c q ∉ V := by
  refine GilmerMasbaum.exists_height_avoid hc hV.isCompact_of_isRelLink.isClosed fun y hy => ?_
  obtain ⟨n, m, b, a, hp, rfl⟩ := hV
  rcases hy with ⟨i, s, t, ht, he⟩ | ⟨j, s, t, h0, h1, ht, he⟩
  · exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hp.1.2.2.2.2 i s t ht)
      (he ▸ hb y)
  · obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
    have ht' := abs_le.1 ht
    rcases (hp.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h1⟩, ht'⟩).2.1
      (by rw [Skein.regionBoundary_univ_eq_boundary, he]; exact hb y) with rfl | rfl
    · exact hξ _ _ y (he.symm.trans (hi t ht').1)
    · exact hξ _ _ y (he.symm.trans (hi t ht').2)

/-- A tangle of the outgoing end of a bordism runs through, without points at the incoming end. -/
theorem isThrough_empty_left {Q : BandedPoints S} {M : BordismB R.surface S.surface}
    {V : Set M.carrier} :
    IsThrough (BandedPoints.empty R) Q M V ↔ Q.IsTangle M.outCollar V := by
  have h0 : (BandedPoints.empty R).strandCount = 0 := rfl
  constructor
  · exact fun h => h.isTangle_outCollar h0
  · intro h
    obtain ⟨ε, hε, hε'⟩ := exists_collar_avoid (c := M.inCollar)
      M.isLocalDiffeomorph_inCollar.contMDiff.continuous
      (fun y => M.boundary_eq ▸ Or.inl ⟨_, by simp [halfLineMk], rfl⟩)
      (fun i t y he => disjoint_left.1 M.disjoint_range (mem_range_self _) ⟨_, he.symm⟩) h.isRelLink
    refine ⟨h.isRelLink.reindex (finCongr (by rw [h0, add_zero])) fun i t _ => ?_,
      ⟨ε, hε, fun q hq => iff_of_false (hε' q hq) (by simp [BandedPoints.cableSet_empty])⟩, h.2⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      rfl
    · exact (Fin.cast h0 i).elim0

/-- A tangle of the incoming end of a bordism runs through, without points at the outgoing end. -/
theorem isThrough_empty_right {P : BandedPoints R} {M : BordismB R.surface S.surface}
    {V : Set M.carrier} :
    IsThrough P (BandedPoints.empty S) M V ↔ P.IsTangle M.inCollar V := by
  have h0 : (BandedPoints.empty S).strandCount = 0 := rfl
  constructor
  · exact fun h => h.isTangle_inCollar h0
  · intro h
    obtain ⟨ε, hε, hε'⟩ := exists_collar_avoid (c := M.outCollar)
      M.isLocalDiffeomorph_outCollar.contMDiff.continuous
      (fun y => M.boundary_eq ▸ Or.inr ⟨_, by simp [halfLineMk], rfl⟩)
      (fun i t y he => disjoint_left.1 M.disjoint_range ⟨_, he.symm⟩ (mem_range_self _)) h.isRelLink
    refine ⟨h.isRelLink.comp_neg.reindex (finCongr (by rw [h0, zero_add])) fun i t _ => ?_, h.2,
      ⟨ε, hε, fun q hq => iff_of_false (hε' q hq) (by simp [BandedPoints.cableSet_empty])⟩⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (Fin.cast h0 i).elim0
    · rw [Fin.append_right]
      congr 3
      exact Fin.ext (by simp [h0])

/-- **Two disjoint tangles that run through are one.** -/
theorem IsJoin.isThrough_union {P₁ P₂ P : BandedPoints R} {Q₁ Q₂ Q : BandedPoints S}
    (hP : IsJoin P₁ P₂ P) (hQ : IsJoin Q₁ Q₂ Q) {M : BordismB R.surface S.surface}
    {V₁ V₂ : Set M.carrier} (h₁ : IsThrough P₁ Q₁ M V₁) (h₂ : IsThrough P₂ Q₂ M V₂)
    (hd : Disjoint V₁ V₂) : IsThrough P Q M (V₁ ∪ V₂) := by
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, by linarith [ht.1]⟩
  obtain ⟨ε₁, hε₁, hi₁⟩ := h₁.exists_inCollar
  obtain ⟨ε₂, hε₂, hi₂⟩ := h₂.exists_inCollar
  obtain ⟨δ₁, hδ₁, ho₁⟩ := h₁.exists_outCollar
  obtain ⟨δ₂, hδ₂, ho₂⟩ := h₂.exists_outCollar
  refine ⟨isRelLink_union (fun i => ?_) (fun i => ?_) (fun j => ?_) h₁.isRelLink h₂.isRelLink hd,
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq => ?_⟩, ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨j, hj⟩ := hQ.left i
      exact ⟨Fin.castAdd _ j, fun t ht => by rw [Fin.append_left, Fin.append_left, hj t ht]⟩
    · obtain ⟨j, hj⟩ := hP.left i
      exact ⟨Fin.natAdd _ j, fun t ht => by
        rw [Fin.append_right, Fin.append_right, hj _ (hneg t ht)]⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨j, hj⟩ := hQ.right i
      exact ⟨Fin.castAdd _ j, fun t ht => by rw [Fin.append_left, Fin.append_left, hj t ht]⟩
    · obtain ⟨j, hj⟩ := hP.right i
      exact ⟨Fin.natAdd _ j, fun t ht => by
        rw [Fin.append_right, Fin.append_right, hj _ (hneg t ht)]⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine (hQ.cases j).imp ?_ ?_
      all_goals
        rintro ⟨k, hk⟩
        exact ⟨Fin.castAdd _ k, by rw [Fin.append_left, Fin.append_left, hk 0 (by norm_num)]⟩
    · refine (hP.cases j).imp ?_ ?_
      all_goals
        rintro ⟨k, hk⟩
        exact ⟨Fin.natAdd _ k, by
          rw [Fin.append_right, Fin.append_right, hk _ (hneg 0 (by norm_num))]⟩
  · rw [hP.cableSet_eq, mem_union, mem_union, hi₁ q (hq.trans_le (min_le_left _ _)),
      hi₂ q (hq.trans_le (min_le_right _ _))]
  · rw [hQ.cableSet_eq, mem_union, mem_union, ho₁ q (hq.trans_le (min_le_left _ _)),
      ho₂ q (hq.trans_le (min_le_right _ _))]

/-- No points beside the banded points. -/
theorem isJoin_empty (P : BandedPoints S) : IsJoin P (BandedPoints.empty S) P :=
  ⟨fun k => ⟨k, fun _ _ => rfl⟩, fun k => k.elim0, fun j => Or.inl ⟨j, fun _ _ => rfl⟩⟩

/-- **The straight strands run through.** -/
theorem isThrough_strands (P : BandedPoints S) :
    IsThrough P P (cylinder S).toBordismB P.strands := by
  obtain ⟨θ, hθ, -⟩ := exists_spotLevels
  choose N M b a h hset using fun i => GilmerMasbaum.exists_straightPicture (P.colour i)
  have h0 : Skein.bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → (BordismB.cylinder S.surface).carrier) =
      ∅ := eq_empty_iff_forall_notMem.2 fun _ ⟨i, _⟩ => i.elim0
  obtain ⟨_, _, b', a', hp, hS, -, -, -, ⟨ε, hε, hc⟩, -⟩ :=
    GilmerMasbaum.exists_cylinderBands (P := P) (fun _ => hθ) P.colour P.colour h (k := 0)
      (b₀ := Fin.elim0) ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩ (fun i => i.elim0) fun i => h0 ▸ empty_disjoint _
  have hP : Skein.bandSet b' ∪ Skein.arcSet a' = P.strands := by
    rw [hS, h0, empty_union, ← GilmerMasbaum.iUnion_straightPictures P fun _ => hθ]
    simp only [hset]
  rw [← hP]
  exact ⟨⟨_, _, b', a', hp, rfl⟩, ⟨ε, hε, fun q hq => (hc q hq).2⟩,
    ⟨ε, hε, fun q hq => (hc q hq).1⟩⟩

/-- **A framed link beside the straight strands** acts by its tangle. -/
theorem toState_comp_throughMap (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    (hA' : IsPrimitiveRoot (A : ℂ) (2 * p))
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    (hL : IsThrough P P (cylinder S).toBordismB (offSqueeze P '' L ∪ P.strands)) :
    toState p A P ∘ₗ throughMap hp hA' hL =
      pointMap hp hA P (SkeinModule.mk (offOrientation P) ℂ A L) ∘ₗ toState p A P := by
  refine raw_hom_ext fun F => ?_
  obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 (cylinder S)
  have hX := hL.isTangle hj
  rw [LinearMap.comp_apply, LinearMap.comp_apply, throughMap_rawMk hp hA' hL hX hj rfl, pointMap_mk]
  exact (pointOperator_mk hp hA hj L hX rfl).symm

end FurtherNotions.PointAction
