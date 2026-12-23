/-
The crossing of a weight with the flows of the graph.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PointPotential
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Pieces
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# Crossings and flows

A weight on the curves, paired in the top sheet with the potentials of a flow, gives the pairing
of the flow with the crossings of a local potential of the weight. So for a pairing without right
kernel the weights with zero chain that pair trivially with every flow are the jumps of functions
on the pieces, and there are `|G|^(C - c)` of them.

## Main results

* `LatticeConjectures.crossing_flip`: crossings change sign along an edge.
* `LatticeConjectures.sum_top_pairing_eq`: the top pairing of a weight with a flow.
* `LatticeConjectures.mem_range_pieceJump_iff`: jumps in terms of pairings.
* `LatticeConjectures.card_pairingKernel_mul`: their number among the assignments to the curves.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {G : Type*} [AddCommGroup G]
  {s : Γ.SidePoint L.mid L.corner → G} {f : L.Gap → G}

/-- The weight on the middle of an edge sums to opposite values from the two ends. -/
theorem sum_mid_flip (hj : ∀ x, s (joinPoint x) = -s x) (d : D) (top : Bool) :
    ∑ i, s ⟨Γ.flip d, false, top, i⟩ = -∑ i, s ⟨d, false, top, i⟩ := by
  rw [← Finset.sum_neg_distrib]
  have hn : L.mid (Γ.edge d) top = L.mid (Γ.edge (Γ.flip d)) top := by rw [Γ.edge_flip_apply]
  exact (Fintype.sum_equiv (Fin.revPerm.trans (finCongr hn)) _ _
    fun i => (hj ⟨d, false, top, i⟩).symm).symm

/-- Crossings change sign along an edge. -/
theorem crossing_flip (hj : ∀ x, s (joinPoint x) = -s x)
    (hf : IsLocalPotential L (sheetJump L s) f) (d : D) :
    crossing L f (Γ.flip d) = -crossing L f d := by
  have hff : ∀ d', d' = d → f ⟨d', false, true, 0⟩ = f ⟨d, false, true, 0⟩ := by
    rintro _ rfl
    rfl
  simp only [crossing, joinGap_mid_zero, hf.apply_last, sheetJump, if_true, sum_mid_flip hj,
    hff _ (Γ.flip_flip d)]
  abel

variable [DecidableEq V] [Fintype E] [DecidableEq E] (r : V → D) (dir : E → D)

/-- A weight paired in the top sheet with the potentials of a flow is the flow paired with the
crossings of a local potential of the weight. -/
theorem sum_top_pairing_eq {H K : Type*} [AddCommGroup H] [AddCommGroup K]
    (hr : ∀ v, Γ.vert (r v) = v) (hdir : ∀ e, Γ.edge (dir e) = e) (β : H →+ G →+ K) {z : D → H}
    (hz : z ∈ Flows.flows Γ H) (hc : ∀ x, s (L.chord x) = -s x)
    (hf : IsLocalPotential L (sheetJump L s) f) :
    ∑ x, (if x.2.2.1 then β (pointPotential Γ r dir z x) (s x) else 0) =
      ∑ e, β (z (dir e)) (crossing L f (dir e)) := by
  classical
  obtain ⟨hz₁, hz₀⟩ := (Flows.mem_flows Γ).1 hz
  have hΓ := L.trivalent
  let g : D → G := fun d =>
    if dir (Γ.edge d) = d then f ⟨d, false, true, 0⟩ else f ⟨d, false, true, Fin.last _⟩
  have key : ∀ d, hexagonSum L (fun w => if cutPosition Γ r d < cutPosition Γ r w.1 +
      pointShift Γ dir w then s w else 0) (r (Γ.vert d)) true =
        f ⟨r (Γ.vert d), false, true, 0⟩ - g d := by
    intro d
    obtain ⟨p₀, p₁, p₂⟩ := cutPosition_cases Γ r hΓ hr (Γ.vert d)
    obtain ⟨a, ha⟩ : ∃ a, r (Γ.vert d) = a := ⟨_, rfl⟩
    have hv : Γ.vert d = Γ.vert a := by rw [← ha, hr]
    have h0 := hexagonSum_eq_zero L (sheetJump_chord hc) a true
    rw [ha] at p₀ p₁ p₂ ⊢
    simp only [hexagonSum_eq, sheetJump, if_true, Fintype.sum_bool] at h0
    have e1 := hf.apply_rot a true
    have e2 := hf.apply_rot (Γ.rot a) true
    simp only [sheetJump, if_true, Fintype.sum_bool] at e1 e2
    rw [hexagonSum_eq, eq_sub_iff_add_eq]
    simp only [g, hf.apply_last, sheetJump, if_true, Fintype.sum_bool, pointShift]
    by_cases o₀ : dir (Γ.edge a) = a <;> by_cases o₁ : dir (Γ.edge (Γ.rot a)) = Γ.rot a <;>
      by_cases o₂ : dir (Γ.edge (Γ.rot (Γ.rot a))) = Γ.rot (Γ.rot a) <;>
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl <;>
      simp only [sidePoints, cond_true, cond_false] at h0 ⊢ <;>
      simp [o₀, o₁, o₂, p₀, p₁, p₂, e1, e2] <;>
      grind
  have swap : ∑ x, (if x.2.2.1 then β (pointPotential Γ r dir z x) (s x) else 0) =
      ∑ d, β (z d) (f ⟨r (Γ.vert d), false, true, 0⟩ - g d) := by
    simp only [← key, hexagonSum_eq_sum_filter, hr, pointPotential_eq_sum Γ r dir hΓ hr, map_sum,
      AddMonoidHom.finsetSum_apply, Finset.sum_filter]
    rw [Finset.sum_comm (γ := D)]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases x.2.2.1
    · simp
    · simp only [if_true, and_true]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : Γ.vert d = Γ.vert x.1
      · rw [if_pos h, if_pos h.symm]
        split_ifs <;> simp
      · rw [if_neg h, if_neg (Ne.symm h)]
        simp
  have base : ∑ d, β (z d) (f ⟨r (Γ.vert d), false, true, 0⟩) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image Γ.vert) (g := Γ.vert)
      (fun d _ => Finset.mem_image_of_mem _ (Finset.mem_univ d))]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2],
      ← AddMonoidHom.finsetSum_apply, ← map_sum, Finset.sum_filter, hz₀ v, map_zero,
      AddMonoidHom.zero_apply]
  rw [swap]
  simp only [map_sub, Finset.sum_sub_distrib, base, zero_sub, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_fiberwise Finset.univ Γ.edge]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hfib : Finset.univ.filter (fun d => Γ.edge d = e) = {dir e, Γ.flip (dir e)} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact fun h => (Γ.edge_eq_iff (dir e) d).1 ((hdir e).trans h.symm)
    · rintro (rfl | rfl) <;> simp [Γ.edge_flip_apply, hdir]
  rw [hfib, Finset.sum_pair (Γ.flip_ne _).symm]
  simp only [g, Γ.edge_flip_apply, hdir, if_true, if_neg (Γ.flip_ne (dir e)).symm, hz₁, map_neg,
    AddMonoidHom.neg_apply, neg_neg, crossing, joinGap_mid_zero, map_sub]
  abel

/-- For a pairing without right kernel, a signed weight is the jump of a function on the pieces
exactly when its chain is zero and it pairs trivially in the top sheet with every flow. -/
theorem mem_range_pieceJump_iff {H K : Type*} [AddCommGroup H] [AddCommGroup K] [Fintype V]
    (hr : ∀ v, Γ.vert (r v) = v) (hdir : ∀ e, Γ.edge (dir e) = e) (β : H →+ G →+ K)
    (hβ : ∀ x, (∀ h, β h x = 0) → x = 0) (hc : ∀ x, s (L.chord x) = -s x)
    (hj : ∀ x, s (joinPoint x) = -s x) :
    s ∈ (pieceJump L).range ↔ (∀ d, ∑ top, ∑ i, s ⟨d, false, top, i⟩ = 0) ∧
      ∀ z ∈ Flows.flows Γ H,
        ∑ x, (if x.2.2.1 then β (pointPotential Γ r dir z x) (s x) else 0) = 0 := by
  let b : H → G → Multiplicative K := fun h x => Multiplicative.ofAdd (β h x)
  have hl : ∀ x y a, b (x + y) a = b x a * b y a := fun x y a => by simp [b]
  have hr' : ∀ h x y, b h (x + y) = b h x * b h y := fun h x y => by simp [b]
  rw [AddMonoidHom.mem_range, exists_pieceJump_eq_iff L hc hj]
  refine and_congr_right fun hchain => ⟨fun h z hz => ?_, fun h f hf => ?_⟩
  · obtain ⟨f, hf⟩ := exists_isLocalPotential (L := L) (sheetJump_chord hc) (sheetJump_corner hj)
      fun d => by
        have := hchain d
        rw [Fintype.sum_bool] at this
        simp only [sheetJump, if_true, Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
        rwa [neg_eq_iff_add_eq_zero, add_comm]
    obtain ⟨c, hcf⟩ := h f hf
    rw [sum_top_pairing_eq r dir hr hdir β hz hc hf]
    have := Flows.pairing_potential Γ hdir b hl hr' hz c
    simp only [b, ← hcf, ← ofAdd_sum, ofAdd_eq_one] at this
    exact this
  · refine Flows.exists_potential Γ hdir b hl hr' (fun x hx => hβ x fun g => ?_) _
      (crossing_flip hj hf) fun z hz => ?_
    · simpa [b] using hx g
    · simp only [b, ← ofAdd_sum, ofAdd_eq_one]
      rw [← sum_top_pairing_eq r dir hr hdir β hz hc hf]
      exact h z hz

/-- The assignments to the curves with zero chain that pair trivially in the top sheet with every
flow, times `|G|^c`, are `|G|^C` in number. -/
theorem card_pairingKernel_mul {H K : Type*} [AddCommGroup H] [AddCommGroup K] [Fintype V]
    [Fintype P] (hr : ∀ v, Γ.vert (r v) = v) (hdir : ∀ e, Γ.edge (dir e) = e)
    (β : H →+ G →+ K) (hβ : ∀ x, (∀ h, β h x = 0) → x = 0) :
    Nat.card {σ : P → G //
        (∀ d, ∑ top, ∑ i, curveWeight L.chord joinPoint L.start σ ⟨d, false, top, i⟩ = 0) ∧
          ∀ z ∈ Flows.flows Γ H, ∑ x : Γ.SidePoint L.mid L.corner, (if x.2.2.1 then
            β (pointPotential Γ r dir z x) (curveWeight L.chord joinPoint L.start σ x)
            else 0) = 0} *
        Nat.card G ^ Nat.card (Flows.Component Γ) =
      Nat.card G ^ Nat.card (Quot L.AreAdjacent) := by
  rw [← card_range_pieceJump_mul L (G := G)]
  refine congrArg (· * _) (Nat.card_congr (Equiv.ofBijective
    (fun σ => ⟨curveWeight L.chord joinPoint L.start σ.1,
      (mem_range_pieceJump_iff r dir hr hdir β hβ (L.isCurveFamily.curveWeight_chord σ.1)
        (L.isCurveFamily.curveWeight_join σ.1)).2 σ.2⟩) ⟨?_, ?_⟩))
  · exact fun σ τ h => Subtype.ext (L.isCurveFamily.curveWeight_injective (Subtype.ext_iff.1 h))
  · rintro ⟨t, ht⟩
    obtain ⟨φ, rfl⟩ := AddMonoidHom.mem_range.1 ht
    obtain ⟨σ, hσ⟩ : ∃ σ, curveWeight L.chord joinPoint L.start σ = pieceJump L φ :=
      ⟨_, L.isCurveFamily.curveWeight_comp_start ⟨pieceJump_chord φ, pieceJump_joinPoint φ⟩⟩
    have hmem := (mem_range_pieceJump_iff r dir hr hdir β hβ (pieceJump_chord φ)
      (pieceJump_joinPoint φ)).1 ht
    rw [← hσ] at hmem
    exact ⟨⟨σ, hmem⟩, Subtype.ext hσ⟩

end LatticeConjectures
