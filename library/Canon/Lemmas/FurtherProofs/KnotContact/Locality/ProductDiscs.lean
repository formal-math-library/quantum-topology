/-
Where the boundaries of discs with two positive ends at one slice lie, for structures near the
quadric.
-/
import Canon.KnotContact.Enhanced
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ProductTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ExistsFamily

/-!
# The boundaries of product discs over a thin knot

The boundary of a disc for a structure near the quadric is near that of a building of discs of the
quadric.  So the discs that the product of two chords at one narrow slice counts have their boundary
over the origin and near this slice.

## Main results

* `KnotContact.Thin.IsSliced.eventually_isOver_product`
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin

open Compactness

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- **The boundaries of the discs of a product at a narrow slice**, for structures near the
quadric. -/
theorem IsSliced.eventually_isOver_product (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) →
      ∀ᶠ l in atTop, ∀ (v u : LinkChord K 0) (D : LinkDisc K 0 (J l)), IsProductDisc v u D →
        ∀ (i j : Fin n) (θ : ℝ), point r z ε i θ = v.finish.1 → point r z ε j θ = u.start.1 →
        Real.cos (2 * m * θ) < 0 → D.IsOver ({0} ∪ strandsOver r z ε
          (Icc (θ - 13 / 4 * (Real.pi / (2 * m))) (θ + 13 / 4 * (Real.pi / (2 * m))))) := by
  obtain ⟨C, hC, hC', hlim⟩ := h.exists_eventually_isTrace hm hρ hr hz
  filter_upwards [self_mem_nhdsWithin, hlim, eventually_norm_lt h.toIsConfLoop,
    IsTame.eventually_product_trace_subset (n := n) hm C
      (k₀ := fun a => Real.smoothTransition (5 - a))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
      (fun a => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      fun a ha => Real.smoothTransition.one_of_one_le (by linarith)]
    with ε (hε : 0 < ε) ⟨hcrit, hlim⟩ hnorm h2 K hK J hJ hJl
  obtain ⟨hnd, -⟩ := hlim K hK
  obtain ⟨i₀, hi₀⟩ := id hK
  obtain ⟨S, Θ, F, -, -, hF⟩ := exists_linkCoordinates h.toIsConfLoop hε hi₀
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · rw [← hs, hi₀]
      exact (hnorm _ _).le.trans (by norm_num)
    · rw [hx.1, norm_zero]
      norm_num
  have hw : 0 < Real.pi / (2 * m) / 4 := by positivity
  filter_upwards [hJ.eventually_exists_isEndTrace hJl isCylindrical_modelStructure
    (fun x hx hx' v => modelStructure_apply hx hx'.le v) hR hnd hF (half_pos hw)]
    with l h4 v u D hD i j θ hθ hθ' hcos
  have hdisc := D.isDisc
  have hbd := D.boundary
  suffices key : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → (D.toFun s).1 ∈ ({0} ∪ strandsOver r z ε (Icc
      (θ - 13 / 4 * (Real.pi / (2 * m))) (θ + 13 / 4 * (Real.pi / (2 * m)))) : Set Space) from
    LinkDisc.isOver_of_isClosed S (isClosed_singleton.union
      (isClosed_strandsOver h.toIsConfLoop isCompact_Icc)) key
  obtain ⟨k, x, _, b, w, v, e, _, _, _, _, _, _, _, _⟩ := D
  obtain ⟨⟨hv, hk, hb, hlast, hb'⟩, rfl, hu, hpure, -⟩ := hD
  dsimp only at *
  obtain _ | k := k
  · exact absurd hk (lt_irrefl 0)
  obtain rfl : e (Fin.last k) = u := hu _ rfl
  have hb' (i : Fin k) : b i.castSucc = false := hb' _ i.2
  have hpure (i : Fin k) : (e i.castSucc).IsPure := hpure _ (Nat.succ_lt_succ i.2)
  obtain ⟨B, hB, hB'⟩ := h4 (v, false) (k + 1) x (fun i => (e i, b i)) w (fun i hi => by
    induction i using Fin.lastCases with
    | cast i => exact absurd hi (by simp [hb'])
    | last =>
      refine ⟨hlast, fun j hj => ?_⟩
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact ⟨Fin.castSucc_lt_last j, hb' j, hpure j⟩) hdisc
  rw [List.ofFn_succ', List.concat_eq_append, show b (Fin.last k) = true from hb] at hB
  have h5 := h2 hC hr hC' hcrit K hK hnd _ _ _ B hB hv hlast (by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact ⟨hb' i, hpure i⟩) i j θ hθ hθ' hcos
  intro s hs
  obtain ⟨y, hy, hsy⟩ := hB' s hs
  obtain ⟨-, t, ht, -⟩ | h6 := hbd s hs
  swap
  · exact .inl h6.1
  replace hsy : dist (w s).1 y.1 < Real.pi / (2 * m) / 4 / 2 := lt_of_le_of_lt (le_max_left _ _) hsy
  obtain h6 | h6 := h5 y hy
  · -- the knot is far from the origin
    have h7 : Real.pi / (2 * m) / 4 / 2 ≤ 1 := by
      have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
      rw [div_div, div_div, div_le_one (by positivity)]
      linarith [Real.pi_le_four]
    rw [h6, dist_zero_right, ← ht] at hsy
    exact absurd (hK.one_lt_norm h.toIsConfLoop hε t) (hsy.trans_le h7).not_gt
  · refine .inr (strandsOver_mono (fun b hb => ?_) (mem_strandsOver_of_dist_lt h.toIsConfLoop hε.le
      h6 (mem_strandsOver.2 ⟨i₀, _, mem_univ _, (hi₀ t).symm.trans ht⟩)
      ((dist_comm _ _).trans_lt hsy)))
    obtain ⟨a, ha, hab⟩ := Metric.mem_thickening_iff.1 hb
    rw [Real.dist_eq, abs_lt] at hab
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

end KnotContact.Thin
