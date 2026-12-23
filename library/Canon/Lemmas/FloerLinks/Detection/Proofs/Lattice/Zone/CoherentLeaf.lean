/-
Lemmas only: a reaching rim leaves no coherent leaf.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.ReachingRim
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.NoCoherentLeaf

/-!
# Coherent leaves and reaching rims

The rim next to a leaf that sees all of it from the coherent side is a union of components of the
rim.  If one of its points reaches a suture off that union, the path leaves the closure of the
leaf, which it can only do across the rim.  So a sheet with a reaching rim has no coherent leaf.

## Main results

* `Canon.Sutured.Piece.HasReachingRim.hasNoCoherentLeaf`
-/

noncomputable section

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- **A sheet with a reaching rim has no coherent leaf.** -/
theorem HasReachingRim.hasNoCoherentLeaf (h : P.HasReachingRim φ) (hφ : P.IsSheet φ) :
    P.HasNoCoherentLeaf φ := by
  intro a ha L hL hside hco
  obtain ⟨x₀, hcomp, hdisj, hne⟩ := hL
  set R := {y ∈ P.edge | 0 ≤ a * P.sign y}
  obtain ⟨hx₀, hLe⟩ : x₀ ∈ R \ P.rim φ ∧ L = connectedComponentIn (R \ P.rim φ) x₀ := by
    rcases hcomp with ⟨hx, hL'⟩ | ⟨hx, hL'⟩
    all_goals
      have hxL : x₀ ∈ L := hL' ▸ mem_connectedComponentIn hx
      have hne0 : P.sign x₀ ≠ 0 := fun h0 =>
        disjoint_left.1 hdisj (subset_closure hxL) ⟨hx.1.1, h0⟩
      have hs := hside x₀ hxL
      have hx2 := hx.1.2
      rcases ha with rfl | rfl
    · rw [show R = P.rPlus by simp [R, rPlus, edge]]
      exact ⟨hx, hL'⟩
    · exact absurd (le_antisymm (by linarith) hx2) hne0
    · exact absurd (le_antisymm hx2 (by linarith)) hne0
    · rw [show R = P.rMinus by simp [R, rMinus, edge]]
      exact ⟨hx, hL'⟩
  have hx₀L : x₀ ∈ L := hLe ▸ mem_connectedComponentIn hx₀
  have hgrow : ∀ {S : Set N}, IsPreconnected S → ∀ {z}, z ∈ S → z ∈ L → S ⊆ R \ P.rim φ → S ⊆ L :=
    fun {S} hS {z} hzS hzL hSR => by
      rw [hLe, connectedComponentIn_eq (hLe ▸ hzL : z ∈ connectedComponentIn (R \ P.rim φ) x₀)]
      exact hS.subset_connectedComponentIn hzS hSR
  have hcont : Continuous fun y => a * P.sign y := continuous_const.mul P.continuous_sign
  have hcl : closure L ⊆ R := closure_minimal
    (fun y hy => ((hLe ▸ connectedComponentIn_subset _ _ : L ⊆ R \ P.rim φ) hy).1)
    ((isClosed_eq P.continuous_height continuous_const).inter (isClosed_le continuous_const hcont))
  have hpos : ∀ y ∈ closure L, 0 < a * P.sign y := fun y hy => (hcl hy).2.lt_of_ne fun h0 =>
    disjoint_left.1 hdisj hy ⟨(hcl hy).1, (mul_eq_zero.1 h0.symm).resolve_left
      (by rcases ha with rfl | rfl <;> norm_num)⟩
  have hclosed : ∀ q ∈ closure L, q ∉ P.rim φ → q ∈ L := fun q hq hqr =>
    hgrow ((hLe ▸ isPreconnected_connectedComponentIn : IsPreconnected L).subset_closure
      (subset_insert _ _) (insert_subset hq subset_closure)) (mem_insert_of_mem _ hx₀L) hx₀L
      (insert_subset ⟨hcl hq, hqr⟩ (hLe ▸ connectedComponentIn_subset _ _)) (mem_insert _ _)
  -- next to each of its rim points the coherent side is in the leaf
  set W := P.rim φ ∩ closure L
  have hbox : ∀ p ∈ W, ∃ O, IsOpen O ∧ p ∈ O ∧
      O ∩ {y ∈ P.edge | a * (φ y).im < 0} ⊆ L ∧
      p ∈ closure (O ∩ {y ∈ P.edge | a * (φ y).im < 0}) ∧ O ∩ P.rim φ ⊆ W := by
    rintro p ⟨hpr, hpL⟩
    obtain ⟨O, hO, hpO, hOU, hOr, -, hhalf⟩ :=
      hφ.exists_rimBox hpr ((isOpen_lt continuous_const hcont).mem_nhds (hpos p hpL))
    obtain ⟨hj, hdense⟩ := hhalf (-a) (by rcases ha with rfl | rfl <;> norm_num)
    simp only [neg_mul, Left.neg_pos_iff] at hj hdense
    set H := O ∩ {y ∈ P.edge | a * (φ y).im < 0}
    have : (𝓝[L] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpL
    obtain ⟨w, hwL, hwO, hwim⟩ := ((eventually_mem_nhdsWithin (a := p) (s := L)).and
      ((show ∀ᶠ y in 𝓝[L] p, y ∈ O from nhdsWithin_le_nhds (hO.mem_nhds hpO)).and
        (hco p ⟨hpr, hpL⟩))).exists
    have hwH : w ∈ H := ⟨hwO, (hcl (subset_closure hwL)).1, hwim⟩
    have hHR : H ⊆ R \ P.rim φ := fun y hy => ⟨⟨hy.2.1, (show 0 < a * P.sign y from hOU hy.1).le⟩,
      fun hr => absurd hy.2.2 (by rw [(hOr y hy.1 hy.2.1).1 hr]; simp)⟩
    have hHL : H ⊆ L := hgrow
      (IsPathConnected.isConnected ⟨w, hwH, fun {y} hy => hj w hwH y hy⟩).isPreconnected hwH hwL hHR
    exact ⟨O, hO, hpO, hHL, hdense ⟨hpO, hpr⟩,
      fun z hz => ⟨hz.2, closure_mono hHL (hdense hz)⟩⟩
  choose O hO hpO hHL hdense hOW using hbox
  have hrim : IsClosed (P.rim φ) := (isClosed_eq P.continuous_height continuous_const).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  have hsdiff : P.rim φ \ W = P.rim φ ∩ (⋃ (p) (hp : p ∈ W), O p hp)ᶜ := by
    refine Set.ext fun z => ⟨fun hz => ⟨hz.1, fun hu => hz.2 ?_⟩, fun hz => ⟨hz.1, fun hzW => ?_⟩⟩
    · obtain ⟨p, hp, hzO⟩ := mem_iUnion₂.1 hu
      exact hOW p hp ⟨hzO, hz.1⟩
    · exact hz.2 (mem_iUnion₂.2 ⟨z, hzW, hpO z hzW⟩)
  have hW : P.IsRimPart φ W := ⟨inter_subset_left, hrim.inter isClosed_closure,
    hsdiff ▸ hrim.inter (isOpen_iUnion fun p => isOpen_iUnion fun hp => hO p hp).isClosed_compl⟩
  obtain ⟨x, hxW, hev⟩ := h a ha W hW (by rwa [show W = closure L ∩ P.rim φ from inter_comm _ _])
    fun y hy => hpos y hy.2
  obtain ⟨U, hU, hxU, hUz⟩ := mem_nhdsWithin.1 hev
  obtain ⟨y, hyU, hyH⟩ := mem_closure_iff.1 (hdense x hxW) U hU hxU
  obtain ⟨z, hz, hj⟩ := hUz ⟨hyU, hyH.2⟩
  obtain ⟨γ, hγ⟩ := hj
  have hγ' : ∀ t, γ.extend t ∈ R \ W := fun t => by
    have hr : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
    obtain ⟨s, hs⟩ := hr
    exact hs ▸ hγ s
  -- the path cannot leave the closure of the leaf
  have hA : IsClopen {t : ℝ | γ.extend t ∈ closure L} := by
    refine ⟨isClosed_closure.preimage γ.continuous_extend, ?_⟩
    rw [isOpen_iff_eventually]
    intro t ht
    have htr : γ.extend t ∉ P.rim φ := fun hr => (hγ' t).2 ⟨hr, ht⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((hrim.isOpen_compl.preimage γ.continuous_extend).mem_nhds htr)
    have hsub : γ.extend '' ball t r ⊆ L := hgrow
      ((convex_ball t r).isPreconnected.image _ γ.continuous_extend.continuousOn)
      ⟨t, mem_ball_self hr, rfl⟩ (hclosed _ ht htr)
      (image_subset_iff.2 fun s hs => ⟨(hγ' s).1, hball hs⟩)
    filter_upwards [ball_mem_nhds t hr] with s hs
    exact subset_closure (hsub ⟨s, hs, rfl⟩)
  have hmem : (1 : ℝ) ∈ {t : ℝ | γ.extend t ∈ closure L} := by
    rw [hA.eq_univ ⟨0, by simpa using subset_closure (hHL x hxW hyH)⟩]
    trivial
  exact disjoint_left.1 hdisj (by simpa using hmem) hz

end Canon.Sutured.Piece

end
