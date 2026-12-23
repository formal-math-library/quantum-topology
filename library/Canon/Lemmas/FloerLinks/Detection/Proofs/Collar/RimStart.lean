/-
Lemmas only: where the parallel sheet of a collar starts from.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.RimSheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Normalised
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Shrink
import Canon.Lemmas.FloerLinks.Detection.Refinement.Exact

/-!
# The start of a collar in space

A modelled piece is modelled with small overlap in the lattice refined three times.  There the
parallel sheet of a pushed twin has no zero where both signs of the faces have a given share, so
it needs no straightening before it is placed.

## Main results

* `FloerLinks.Lattice.IsModel.exists_collarModel`
* `FloerLinks.Lattice.IsCarriedSheet.exists_slabLike_of_rim`
-/

noncomputable section

open Set Filter Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree toSphereThree)
open FloerLinks.Detection (scaled)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- A modelled piece is modelled at overlap at most a sixteenth in the layout refined three
times. -/
theorem IsModel.exists_collarModel (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hreg : L.IsRegular) :
    ∃ κ' e', κ' ≤ 1 / 16 ∧ (L.refined 3).IsRegular ∧ (L.refined 3).HasThirdPlanes ∧
      IsModel (N * 3) κ' (L.refined 3) (scaled 3 c₀) P e' := by
  obtain ⟨e', h'⟩ := h.exists_shrink hN (lt_min h.pos (by norm_num : (0 : ℝ) < 1 / 48))
    (min_le_left _ _)
  have h' : IsModel N (min κ (1 / 48)) L (coarseCube 3 (scaled 3 c₀)) P e' := by
    rwa [(Detection.coarseCube_scaled (by norm_num) c₀).1]
  have hle : min κ (1 / 48) * ((3 : ℕ) : ℝ) ≤ 1 / 16 := by
    push_cast
    linarith [min_le_right κ (1 / 48 : ℝ)]
  exact ⟨_, e', hle, hreg.refine (by norm_num) (Layout.mem_refined (by norm_num))
    fun _ _ _ hs => (Layout.refined_keep (by norm_num) hs).1, L.hasThirdPlanes_refined,
    h'.refined (by norm_num) hreg.acute (hle.trans (by norm_num))⟩

/-- **A carried sheet without zeros near the sutures is slab-like** where both signs have a
share. -/
theorem IsCarriedSheet.exists_slabLike_of_rim {φ : SphereThree → ℂ} {g : Space → ℂ}
    (hg : IsCarriedSheet N κ L c₀ P φ e g) (hN : 0 < N) (hac : ∀ v, IsAcuteAt L.sheets v)
    {a c : ℝ} (ha : a = 1 ∨ a = -1)
    (hrim : ∀ y ∈ frontier (roundedPart N κ L.sheets c₀), g y = 1 →
      a * signBalance N κ L y < -c) :
    ∃ W, IsOpen W ∧ {y | readHeight P e y = 0 ∧ IsBalancedWithin N κ L c y} ⊆ W ∧
      IsSlabLike N g W := by
  refine ⟨_, isOpen_setOf_unitValue_ne_one hg.contDiff.continuous, fun y hy => ?_,
    fun z hz h1 => absurd h1 hz.2⟩
  obtain ⟨hh, hb⟩ := hy
  have hfr : y ∈ frontier (roundedPart N κ L.sheets c₀) := by
    refine (toSphereThree_mem_frontier_roundedSide_iff hac hg.model.pos hg.model.le_one).1 ?_
    rw [← hg.model.edge]
    exact ⟨_, hh, e.apply_symm_apply _⟩
  obtain ⟨hy₁, hy₂⟩ := (mem_frontier_roundedPart_iff hN hac hg.model.pos hg.model.le_one).1 hfr
  have hnorm := hg.norm_eq_one y hy₁
  refine ⟨fun h0 => by rw [h0, norm_zero] at hnorm; norm_num at hnorm, fun h1 => ?_⟩
  rw [unitValue_eq_self hnorm] at h1
  have hpos : 0 < faceShare L.sheets (vertexNear N y) (octantOf N y)
      (magnified N κ (vertexNear N y) y) := by
    have hF : sectorFun L.sheets (vertexNear N y) (octantOf N y)
        (magnified N κ (vertexNear N y) y) = 15 / 16 := hy₂
    exact faceShare_pos (by rw [hF]; norm_num) (by rw [hF]; norm_num)
  have habs : |signBalance N κ L y| ≤ c := by
    rw [signBalance, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hb
  rcases ha with rfl | rfl <;> linarith [hrim y hfr h1, abs_le.1 habs]

end FloerLinks.Lattice

end
