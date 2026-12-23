/-
Smooth spheres near a set bound balls if those near the two parts into which it is cut do.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Basic
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.FillableWall
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.WallFunctions

/-!
# Cutting a compact set across

A compact set in a closed 3-manifold is cut by a function into two overlapping parts.  If smooth
spheres near each part bound balls, and loops near the slices in the overlap bound singular discs
there, then smooth spheres near the whole set bound balls: they are cut along a surface of least
weight that crosses the set in the overlap.

## Main results

* `FurtherProofs.NearSpheres.BallsNear.of_cut`
-/

open Set Metric CassonGordon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NearSpheres

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- If spheres near the two overlapping parts of a compact set bound balls, and loops near the
slices of the overlap bound singular discs near them, spheres near the whole set bound balls. -/
theorem BallsNear.of_cut {K : Set N} (hK : IsCompact K) {u : N → ℝ} (hu : Continuous u)
    {a b : ℝ} (hab : a < b) (h₁ : BallsNear (K ∩ {x | u x ≤ b}))
    (h₂ : BallsNear (K ∩ {x | a ≤ u x}))
    (hl : ∀ s t, a < s → s ≤ t → t < b → LoopsFill (K ∩ u ⁻¹' Icc s t)) : BallsNear K := by
  obtain ⟨U₁, hU₁, hK₁, hb₁⟩ := h₁
  obtain ⟨U₂, hU₂, hK₂, hb₂⟩ := h₂
  obtain ⟨d, hd⟩ : ∃ d, d = (b - a) / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  have hum : Continuous fun x => |u x - m| := (hu.sub continuous_const).abs
  have hA : K ∩ {x | |u x - m| ≤ d} ⊆ U₁ ∩ U₂ := fun x ⟨hx, hxd⟩ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (show |u x - m| ≤ d from hxd)
    exact ⟨hK₁ ⟨hx, show u x ≤ b by linarith⟩, hK₂ ⟨hx, show a ≤ u x by linarith⟩⟩
  obtain ⟨h₀, σ, hh₀, hσ, hreg₀, htr, hσA, hσU, hclose⟩ := exists_wall_functions
    (hK.isClosed.inter (isClosed_le hum continuous_const)) (hU₁.inter hU₂) hA
    (u := fun x => u x - m) (hu.sub continuous_const) hd0
  -- far from the middle slice the wall does not meet the set
  have hsign : ∀ x, d ≤ |u x - m| → m < u x ∧ 0 < h₀ x ∨ u x < m ∧ h₀ x < 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hclose x)
    rcases le_abs.1 hx with h | h
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  set F := K ∩ {x | d ≤ |u x - m|}
  have hF : IsClosed F := hK.isClosed.inter (isClosed_le continuous_const hum)
  obtain ⟨h, C, hh, hreg, -, hC, heq, hfill⟩ := exists_fillable_wall hh₀ hσ hreg₀ htr hF
    fun x hx _ => (hsign x hx.2).elim (fun h => h.2.ne') fun h => h.2.ne
  have heqF : ∀ x ∈ F, h x = h₀ x := fun x hx => heq fun hxC => (hC hxC).2 hx
  -- the wall meets the set in a slice near which loops bound singular discs
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K ∩ {x | h x = 0}, c ≤ d - |u x - m| :=
    (hK.inter_right (isClosed_eq hh.continuous continuous_const)).exists_forall_le'
      (continuous_const.sub hum).continuousOn fun x hx => sub_pos.2 <| not_le.1 fun hxd => by
        have := hsign x hxd
        rw [← heqF x ⟨hx.1, hxd⟩, show h x = 0 from hx.2] at this
        simp at this
  have hcd : 0 < min c d := lt_min hc hd0
  obtain ⟨W, hW, hKW, hWl⟩ := hl (m - (d - min c d)) (m + (d - min c d)) (by linarith)
    (by linarith [min_le_right c d]) (by linarith) {x | 0 < σ x ∧ x ∉ F}
    ((isOpen_lt continuous_const hσ.continuous).inter hF.isOpen_compl) fun x hx => by
      have hxd : |u x - m| < d :=
        (abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩).trans_lt (sub_lt_self d hcd)
      exact ⟨hσA x ⟨hx.1, hxd.le⟩, fun hxF => hxF.2.not_gt hxd⟩
  set P := {x | 0 < h x ∧ (0 < σ x ∨ x ∈ U₂ ∧ m < u x)}
  set Q := {x | h x < 0 ∧ (0 < σ x ∨ x ∈ U₁ ∧ u x < m)}
  have hσo : IsOpen {x | 0 < σ x} := isOpen_lt continuous_const hσ.continuous
  have hPo : IsOpen P := (isOpen_lt continuous_const hh.continuous).inter
    (hσo.union (hU₂.inter (isOpen_lt continuous_const hu)))
  have hQo : IsOpen Q := (isOpen_lt hh.continuous continuous_const).inter
    (hσo.union (hU₁.inter (isOpen_lt hu continuous_const)))
  have hTo : IsOpen ({x | 0 < σ x} ∩ W) := hσo.inter hW
  have hfill' : ∀ A, WaldhausenSphere.Fillable A {x | x ∈ {x | 0 < σ x} ∧ h x = 0}
      ({x | x ∈ {x | 0 < σ x} ∧ h x = 0} ∩ W) := fun A G hG _ hGW => by
    obtain ⟨G₁, hG₁, hG₁m, hG₁G⟩ := hWl G (hG.mono sphere_subset_closedBall) fun z hz => (hGW hz).2
    obtain ⟨G₂, hG₂, hG₂m, hG₂G⟩ := hfill G₁ hG₁ hG₁m fun z hz => hG₁G hz ▸ (hGW hz).1
    exact ⟨G₂, hG₂, hG₂m, hG₂G.trans hG₁G⟩
  refine ⟨P ∪ Q ∪ {x | 0 < σ x} ∩ W, (hPo.union hQo).union hTo, fun x hx => ?_, fun Z hZ hZU => ?_⟩
  · rcases eq_or_ne (h x) 0 with h0 | h0
    · have hxc : c ≤ d - |u x - m| := hcK x ⟨hx, h0⟩
      have := abs_le.1 (show |u x - m| ≤ d - min c d by linarith [min_le_left c d])
      have hxd : |u x - m| ≤ d := by linarith
      exact .inr ⟨hσA x ⟨hx, hxd⟩, hKW ⟨hx, by linarith [this.1], by linarith [this.2]⟩⟩
    · rcases le_total d |u x - m| with hxd | hxd
      · rcases hsign x hxd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (.inl ⟨heqF x ⟨hx, hxd⟩ ▸ h2, .inr ⟨hK₂ ⟨hx, show a ≤ u x by linarith⟩, h1⟩⟩)
        · exact .inl (.inr ⟨heqF x ⟨hx, hxd⟩ ▸ h2, .inr ⟨hK₁ ⟨hx, show u x ≤ b by linarith⟩, h1⟩⟩)
      · have hxσ := hσA x ⟨hx, hxd⟩
        exact .inl (h0.lt_or_gt.symm.imp (fun h1 => ⟨h1, .inl hxσ⟩) fun h1 => ⟨h1, .inl hxσ⟩)
  · have hcase : ∀ x, 0 < σ x → x ∈ P ∪ Q ∨ h x = 0 := fun x hx => by
      rcases lt_trichotomy (h x) 0 with h0 | h0 | h0
      exacts [.inl (.inr ⟨h0, .inl hx⟩), .inr h0, .inl (.inl ⟨h0, .inl hx⟩)]
    have hU : P ∪ Q ∪ {x | x ∈ {x | 0 < σ x} ∧ h x = 0} = P ∪ Q ∪ {x | 0 < σ x} :=
      (union_subset_union_right _ fun x hx => hx.1).antisymm <| union_subset subset_union_left
        fun x hx => (hcase x hx).imp_right fun h0 => ⟨hx, h0⟩
    refine boundsSmoothBallIn_of_cut
      (U := P ∪ Q ∪ {x | x ∈ {x | 0 < σ x} ∧ h x = 0})
      (hU ▸ (hPo.union hQo).union hσo) hPo hQo hσo ?_ hh.contMDiffOn (fun x _ => hreg x) rfl
      ?_ ?_ hW (hfill' _) (hfill' _) ?_ ?_ hZ ?_ ?_
    · exact disjoint_left.2 fun x hx hx' => hx.1.not_gt hx'.1
    · exact fun x hx => ⟨And.left, fun h => ⟨h, .inl hx⟩⟩
    · exact fun x hx => ⟨And.left, fun h => ⟨h, .inl hx⟩⟩
    · exact hb₂.mono fun x hx => hx.2.elim (fun h => (hσU x h.le).2) And.left
    · exact hb₁.mono fun x hx => hx.2.elim (fun h => (hσU x h.le).1) And.left
    · exact hU ▸ hZU.trans (union_subset_union_right _ inter_subset_left)
    · intro x hx
      rcases hZU hx.1 with (hxP | hxQ) | hxW
      exacts [absurd hx.2.2 hxP.1.ne', absurd hx.2.2 hxQ.1.ne, hxW.2]

end FurtherProofs.NearSpheres
