/-
The parts of the edge of a filling and those of the piece.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.OneCap

/-!
# The parts of the edge of a filling of one suture

On the part of the edge that a piece shares with its filling the signs are the same.  If the two
parts of the edge of a filling of one suture are connected, so are those of the piece, as the disc
in the place of a collar has a connected rim.

## Main results

* `FurtherTheorems.ZeroSurgery.mem_outerPart_iff`
* `FurtherTheorems.ZeroSurgery.isConnected_parts`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}

/-- The map of a filling is continuous and injective on the piece. -/
theorem continuousOn_injOn_side (hQ : IsFilling ι γ P Q) :
    ContinuousOn ι P.side ∧ InjOn ι P.side := by
  obtain ⟨U, -, hPU, hι, -⟩ := hQ.exists_nhds
  exact ⟨(continuousOn_iff_continuous_domRestrict.2 hι.continuous).mono hPU,
    (injOn_iff_injective.2 hι.injective).mono hPU⟩

/-- A point that stays on the edge stays in its part. -/
theorem mem_outerPart_iff (hQ : IsFilling ι γ P Q) {y : N} (hy : y ∈ P.edge) (h : ι y ∈ Q.edge)
    (b : Bool) : ι y ∈ outerPart Q 0 b ↔ y ∈ outerPart P 0 b := by
  obtain ⟨h1, h2⟩ := hQ.sign y hy h
  refine (and_iff_right h).trans (Iff.trans ?_ (and_iff_right hy).symm)
  cases b
  · rw [Piece.sideSign, neg_one_mul, neg_one_mul, Left.nonneg_neg_iff, Left.nonneg_neg_iff,
      ← not_lt, ← not_lt, h1]
  · rw [Piece.sideSign, one_mul, one_mul, le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, ← h2,
      eq_comm]

/-- A closed set that contains the collar of the filled suture in a part of the edge contains the
part, if its complement there is closed and the part of the filling is connected. -/
private theorem part_subset_of_collar [T2Space N] [T2Space M] (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) {b : Bool} (hb : IsPreconnected (Q.part b)) {u v : Set N}
    (hu : IsClosed u) (hv : IsClosed v) (huv : P.part b ⊆ u ∪ v) (hd : Disjoint u v)
    (hcol : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, c (z, Piece.sideSign b * t) ∈ u) : P.part b ⊆ u := by
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  have hpc : IsClosed (P.part b) := by
    cases b
    exacts [P.isCompact_rMinus.isClosed, P.isCompact_rPlus.isClosed]
  have hCP : coreEdge P c ⊆ P.side := fun y hy => Piece.edge_subset_side hy.1
  have hpart {y} (hy : y ∈ coreEdge P c) : ι y ∈ Q.part b ↔ y ∈ P.part b := by
    rw [Piece.mem_part_iff, Piece.mem_part_iff]
    exact mem_outerPart_iff hQ hy.1 (hc.core y hy).1 b
  have hcl {w : Set N} (hw : IsClosed w) : IsClosed (ι '' (coreEdge P c ∩ P.part b ∩ w)) :=
    (((hc.isCompact_coreEdge.inter_right hpc).inter_right hw).image_of_continuousOn
      (hιc.mono fun y hy => hCP hy.1.1)).isClosed
  have hcap : IsClosed (f b '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hc.continuousOn_cap b)).isClosed
  have h1 : Q.part b ⊆ ι '' (coreEdge P c ∩ P.part b ∩ u) ∪ f b '' closedBall 0 1 ∪
      ι '' (coreEdge P c ∩ P.part b ∩ v) := by
    intro x hx
    rcases hc.cover x (Piece.part_subset_edge b hx) with ⟨y, hy, rfl⟩ | ⟨b', w, hw, rfl⟩
    · have hyb := (hpart hy).1 hx
      exact (huv hyb).elim (fun h => .inl (.inl ⟨y, ⟨⟨hy, hyb⟩, h⟩, rfl⟩))
        fun h => .inr ⟨y, ⟨⟨hy, hyb⟩, h⟩, rfl⟩
    · have h2 := (hc.mapsTo_cap b' hw).2
      have h3 := (Piece.mem_part_iff.1 hx).2
      obtain rfl : b' = b := by
        cases b <;> cases b' <;> simp only [Piece.sideSign] at h2 h3 <;> first | rfl | linarith
      exact .inl (.inr ⟨w, ball_subset_closedBall hw, rfl⟩)
  have h2 : Disjoint (ι '' (coreEdge P c ∩ P.part b ∩ u) ∪ f b '' closedBall 0 1)
      (ι '' (coreEdge P c ∩ P.part b ∩ v)) := by
    rw [disjoint_left]
    rintro _ (⟨y, hy, rfl⟩ | ⟨w, hw, rfl⟩) ⟨y', hy', h3⟩
    · rw [hιi (hCP hy'.1.1) (hCP hy.1.1) h3] at hy'
      exact disjoint_left.1 hd hy.2 hy'.2
    · have hw1 : ‖w‖ = 1 := (mem_closedBall_zero_iff.1 hw).antisymm <| not_lt.1 fun h =>
        (hc.core y' hy'.1.1).2 b ⟨w, mem_ball_zero_iff.2 h, h3.symm⟩
      obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩, h4⟩ :=
        (hc.rim_cap b).le ⟨w, mem_sphere_zero_iff_norm.2 hw1, rfl⟩
      rw [hιi (hCP hy'.1.1) (hCP (hc.mem_coreEdge z b)) (h3.trans h4.symm)] at hy'
      exact disjoint_left.1 hd (by simpa using hcol z 1 (right_mem_Icc.2 zero_le_one)) hy'.2
  have h3 := ((isPreconnected_iff_subset_of_disjoint_closed.1 hb _ _ ((hcl hu).union hcap)
    (hcl hv) h1 (by rw [h2.inter_eq, inter_empty])).resolve_right fun h => ?_)
  · intro y hy
    refine (huv hy).resolve_right fun hyv => ?_
    by_cases hyc : y ∈ coreEdge P c
    · exact disjoint_left.1 h2 (h3 ((hpart hyc).2 hy)) ⟨y, ⟨⟨hyc, hy⟩, hyv⟩, rfl⟩
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := not_not.1 fun h => hyc ⟨Piece.part_subset_edge b hy, h⟩
      obtain ⟨h4, h5⟩ := hc.sign z t (Ioo_subset_Icc_self (Ioo_subset_Ioo (by norm_num)
        (by norm_num) ht))
      have h6 := (Piece.mem_part_iff.1 hy).2
      have h7 : 0 ≤ Piece.sideSign b * t := by
        cases b <;> simp only [Piece.sideSign] at h6 ⊢
        · have : t ≤ 0 := not_lt.1 fun h => by linarith [h4.2 h]
          linarith
        · rcases (show 0 ≤ P.sign (c (z, t)) by linarith).eq_or_lt with h | h
          · rw [h5.1 h.symm, mul_zero]
          · linarith [h4.1 h]
      have h8 : Piece.sideSign b * t ≤ 1 := by
        cases b <;> simp only [Piece.sideSign] <;> linarith [ht.1, ht.2]
      refine disjoint_left.1 hd ?_ hyv
      have := hcol z _ ⟨h7, h8⟩
      cases b <;> simpa [Piece.sideSign] using this
  · have h4 : f b 0 ∈ Q.part b := by
      obtain ⟨h5, h6⟩ := hc.mapsTo_cap b (mem_ball_self one_pos)
      exact Piece.mem_part_iff.2 ⟨h5, h6.le⟩
    exact disjoint_left.1 h2 (.inr ⟨0, mem_closedBall_self zero_le_one, rfl⟩) (h h4)

/-- If both parts of the edge of a filling of one suture are connected, so are those of the
piece. -/
theorem isConnected_parts [T2Space N] [T2Space M] [IsManifold (𝓡 3) ∞ N]
    (hQ : IsFilling ι γ P Q) (hf : IsConnected P.filled) (hp : IsPreconnected Q.rPlus)
    (hm : IsPreconnected Q.rMinus) : IsConnected P.rPlus ∧ IsConnected P.rMinus := by
  obtain ⟨c, f, hc⟩ := exists_isOneCap hQ hf
  have key (b) (hb : IsPreconnected (Q.part b)) : IsConnected (P.part b) := by
    refine ⟨hf.nonempty.mono fun x hx => Piece.sutures_subset_part b (P.filled_subset hx), ?_⟩
    have hpc : IsClosed (P.part b) := by
      cases b
      exacts [P.isCompact_rMinus.isClosed, P.isCompact_rPlus.isClosed]
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed hpc]
    intro u v hu hv huv hd
    -- the collar of the filled suture in the part
    set H := (fun p : Circle × ℝ => c (p.1, Piece.sideSign b * p.2)) '' (univ ×ˢ Icc 0 1)
    have hI (t) (ht : t ∈ Icc (0 : ℝ) 1) : Piece.sideSign b * t ∈ Icc (-2 : ℝ) 2 := by
      cases b <;> simp only [Piece.sideSign] <;> constructor <;> linarith [ht.1, ht.2]
    have hH : IsPreconnected H :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (hc.continuousOn.comp (by fun_prop) fun p hp => ⟨trivial, hI _ hp.2⟩)
    have hHP : H ⊆ P.part b := by
      rintro _ ⟨⟨z, t⟩, ⟨-, ht : t ∈ Icc (0 : ℝ) 1⟩, rfl⟩
      refine Piece.mem_part_iff.2 ⟨hc.mapsTo ⟨trivial, hI t ht⟩, ?_⟩
      obtain ⟨h1, h2⟩ := hc.sign z _ (hI t ht)
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [h2.2 (by rw [← h0, mul_zero]), mul_zero]
      · cases b <;> simp only [Piece.sideSign] at h1 h2 ⊢
        · have : P.sign (c (z, -1 * t)) ≤ 0 := not_lt.1 fun h => by linarith [h1.1 h]
          linarith
        · linarith [h1.2 (by linarith)]
    have hmem (z) (t) (ht : t ∈ Icc (0 : ℝ) 1) : c (z, Piece.sideSign b * t) ∈ H :=
      ⟨(z, t), ⟨trivial, ht⟩, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hH u v hu hv (hHP.trans huv)
      (by rw [hd.inter_eq, inter_empty]) with h | h
    · exact .inl (part_subset_of_collar hQ hc hb hu hv huv hd fun z t ht => h (hmem z t ht))
    · exact .inr (part_subset_of_collar hQ hc hb hv hu (union_comm u v ▸ huv) hd.symm
        fun z t ht => h (hmem z t ht))
  exact ⟨key true hp, key false hm⟩

end FurtherTheorems.ZeroSurgery
