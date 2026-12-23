/-
The edge of a filling of one suture.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# The edge of a filling of one suture

In a filling of one suture an annulus about the suture is replaced on the edge by two discs, one on
each side.  What is left of the edge of the piece is the core.

## Main definitions

* `FurtherTheorems.ZeroSurgery.coreEdge`
* `FurtherTheorems.ZeroSurgery.IsOneCap`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isOneCap`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}

/-- The edge of the piece off the inside of the annulus `c`. -/
def coreEdge (P : Piece N) (c : Circle × ℝ → N) : Set N :=
  P.edge \ c '' (univ ×ˢ Ioo (-1) 1)

/-- The filled sutures of `P` are one circle, and the edge of `Q` is that of `P` with the inside of
the annulus `c` about this circle replaced by the discs `f true` above it and `f false` below. -/
structure IsOneCap (ι : N → M) (P : Piece N) (Q : Piece M) (c : Circle × ℝ → N)
    (f : Bool → ℂ → M) : Prop where
  continuousOn : ContinuousOn c (univ ×ˢ Icc (-2) 2)
  injOn : InjOn c (univ ×ˢ Icc (-2) 2)
  mapsTo : MapsTo c (univ ×ˢ Icc (-2) 2) P.edge
  zero : c '' (univ ×ˢ {0}) = P.filled
  sign : ∀ z, ∀ t ∈ Icc (-2 : ℝ) 2, (0 < P.sign (c (z, t)) ↔ 0 < t) ∧
    (P.sign (c (z, t)) = 0 ↔ t = 0)
  isOpen_annulus : IsOpen ((↑) ⁻¹' (c '' (univ ×ˢ Ioo (-1) 1)) : Set P.edge)
  continuousOn_cap : ∀ b, ContinuousOn (f b) (closedBall 0 1)
  injOn_cap : ∀ b, InjOn (f b) (closedBall 0 1)
  mapsTo_cap : ∀ b, MapsTo (f b) (ball 0 1) {x | x ∈ Q.edge ∧ 0 < Piece.sideSign b * Q.sign x}
  rim_cap : ∀ b, f b '' sphere 0 1 = ι '' (c '' (univ ×ˢ {Piece.sideSign b}))
  core : ∀ y ∈ coreEdge P c, ι y ∈ Q.edge ∧ ∀ b, ι y ∉ f b '' ball 0 1
  cover : ∀ x ∈ Q.edge, x ∈ ι '' coreEdge P c ∨ ∃ b, x ∈ f b '' ball 0 1

namespace IsOneCap

/-- The core is compact. -/
theorem isCompact_coreEdge [T2Space N] (hc : IsOneCap ι P Q c f) : IsCompact (coreEdge P c) := by
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 hc.isOpen_annulus
  have h : coreEdge P c = P.edge \ O := Set.ext fun y => and_congr_right fun hy =>
    (not_congr (Set.ext_iff.1 hOc ⟨y, hy⟩)).symm
  exact h ▸ P.isCompact_edge.diff hO

/-- The ends of the annulus lie in the core. -/
theorem mem_coreEdge (hc : IsOneCap ι P Q c f) (z : Circle) (b : Bool) :
    c (z, Piece.sideSign b) ∈ coreEdge P c := by
  have h1 : Piece.sideSign b ∈ Icc (-2 : ℝ) 2 := by
    cases b <;> norm_num [Piece.sideSign]
  refine ⟨hc.mapsTo ⟨trivial, h1⟩, fun ⟨p, ⟨_, hp⟩, h2⟩ => ?_⟩
  have h3 := congrArg Prod.snd (hc.injOn ⟨trivial, Icc_subset_Icc (by norm_num) (by norm_num)
    (Ioo_subset_Icc_self hp)⟩ ⟨trivial, h1⟩ h2)
  rw [h3] at hp
  cases b <;> norm_num [Piece.sideSign] at hp

/-- The discs lie on the edge of the filling off its sutures. -/
theorem sign_cap_ne_zero (hc : IsOneCap ι P Q c f) (hQ : IsFilling ι γ P Q) (b : Bool) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : f b w ∈ Q.edge ∧ Q.sign (f b w) ≠ 0 := by
  rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
  · obtain ⟨h1, h2⟩ := hc.mapsTo_cap b (mem_ball_zero_iff.2 h)
    exact ⟨h1, fun h0 => by simp [h0] at h2⟩
  · obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩, h1⟩ :=
      (hc.rim_cap b).le ⟨w, mem_sphere_zero_iff_norm.2 h, rfl⟩
    have h2 := hc.mem_coreEdge z b
    have h3 := (hc.core _ h2).1
    rw [← h1]
    refine ⟨h3, fun h0 => ?_⟩
    have h4 := (hc.sign z (Piece.sideSign b) (by cases b <;> norm_num [Piece.sideSign])).2.1
      ((hQ.sign _ h2.1 h3).2.2 h0)
    cases b <;> norm_num [Piece.sideSign] at h4

end IsOneCap

/-- If the filled sutures are connected, the edge of a filling arises in this way. -/
theorem exists_isOneCap [T2Space N] [T2Space M] [IsManifold (𝓡 3) ∞ N] (hQ : IsFilling ι γ P Q)
    (hf : IsConnected P.filled) : ∃ c f, IsOneCap ι P Q c f := by
  obtain ⟨_, _, c, fp, fm, _, hcap, hconst, -, -, hcore, hcov, -⟩ := hQ.exists_handles
  obtain ⟨x, hx⟩ := hf.nonempty
  have hC := hf.isPreconnected.connectedComponentIn hx
  have hone {y} (hy : y ∈ P.filled) : c y = c x ∧ fp y = fp x ∧ fm y = fm x :=
    (hconst x hx y (hC.symm ▸ hy)).2.2
  obtain ⟨-, h, -⟩ := hcap x hx
  set T : Set ℝ := Icc (-2) (-1) ∪ Icc 1 2
  have hT : T ⊆ Icc (-2) 2 :=
    union_subset (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) le_rfl)
  have hcT : IsClosed (c x '' (univ ×ˢ T)) :=
    ((isCompact_univ.prod (isCompact_Icc.union isCompact_Icc)).image_of_continuousOn
      (h.continuousOn.mono (prod_mono_right hT))).isClosed
  have hann : c x '' (univ ×ˢ Ioo (-1) 1) = c x '' (univ ×ˢ Ioo (-2) 2) \ c x '' (univ ×ˢ T) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨⟨_, ⟨trivial, Ioo_subset_Ioo (by norm_num) (by norm_num) ht⟩, rfl⟩, ?_⟩
      rintro ⟨⟨w, s⟩, ⟨-, hs⟩, h1⟩
      obtain rfl : s = t := congrArg Prod.snd (h.injOn ⟨trivial, hT hs⟩
        ⟨trivial, Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self ht)⟩ h1)
      rcases hs with hs | hs <;> linarith [ht.1, ht.2, hs.1, hs.2]
    · rintro _ ⟨⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, h1⟩
      refine ⟨(z, t), ⟨trivial, not_le.1 fun h2 => ?_, not_le.1 fun h2 => ?_⟩, rfl⟩
      · exact h1 ⟨(z, t), ⟨trivial, .inl ⟨ht.1.le, h2⟩⟩, rfl⟩
      · exact h1 ⟨(z, t), ⟨trivial, .inr ⟨h2, ht.2.le⟩⟩, rfl⟩
  refine ⟨c x, fun b => cond b (fp x) (fm x), h.continuousOn, h.injOn, h.mapsTo, h.zero.trans hC,
    h.sign, ?_, ?_, ?_, ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hann, preimage_sdiff]
    exact h.isOpen.sdiff (hcT.preimage continuous_subtype_val)
  · exact Bool.forall_bool.2 ⟨h.cap_neg.1, h.cap_pos.1⟩
  · exact Bool.forall_bool.2 ⟨h.cap_neg.2.1, h.cap_pos.2.1⟩
  · refine Bool.forall_bool.2 ⟨fun w hw => ?_, fun w hw => ?_⟩
    · simpa [Piece.sideSign] using h.cap_neg.2.2.1 hw
    · simpa [Piece.sideSign] using h.cap_pos.2.2.1 hw
  · exact Bool.forall_bool.2 ⟨h.cap_neg.2.2.2, h.cap_pos.2.2.2⟩
  · obtain ⟨h1, h2⟩ := hcore y hy.1 fun z hz => (hone hz).1 ▸ hy.2
    have h3 := h2 x hx
    exact ⟨h1, Bool.forall_bool.2 ⟨fun h4 => h3 (.inr h4), fun h4 => h3 (.inl h4)⟩⟩
  · rcases hcov y hy with ⟨z, hz, rfl, h1⟩ | ⟨z, hz, h1⟩
    · exact .inl ⟨z, ⟨hz, h1 x hx⟩, rfl⟩
    · rw [(hone hz).2.1, (hone hz).2.2] at h1
      exact .inr (h1.elim (fun h2 => ⟨true, h2⟩) fun h2 => ⟨false, h2⟩)

end FurtherTheorems.ZeroSurgery
