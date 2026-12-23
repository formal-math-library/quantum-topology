/-
An edge of colour two between two points.
-/
import Canon.Lemmas.FurtherTheory.GraphPoints.EdgeBand
import Canon.Lemmas.FurtherTheory.GraphPoints.SquarePair
import Canon.Lemmas.Skein.RingTwoStrands
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum

/-!
# The edge coloured two between two coloured points

The straight edge coloured two carries `f₂`, the two strands across minus `δ⁻¹` times the pair
of half circles which turn back to their own ends.

## Main results

* `FurtherTheory.GraphPoints.pair_isColouredRelSkein`: this combination is its element.
-/

open scoped Manifold
open Set Skein Skein.StripGraph Skein.LadderGraph
open TemperleyLiebB (Diagram)

noncomputable section

namespace FurtherTheory.GraphPoints

variable {G : StripGraph Plane 2 1}

/-- The middle of a strand at an end of the edge coloured two, in the parameters of the strip. -/
def pairEnd : Fin 2 ⊕ Fin 2 → ℝ × ℝ :=
  Sum.elim (fun k => (0, cableCentre 2 k)) fun k => (1, cableCentre 2 k)

/-- The centres of the two strands are the heights `∓1/2`. -/
theorem cableCentre_two (k : Fin 2) : cableCentre 2 k = strandMid k := by
  fin_cases k <;> norm_num [cableCentre, strandMid]

/-- Equal points of the straight strip have equal parameters. -/
theorem rung_zero_injective : Function.Injective (rung 0) :=
  fun _ _ h => rungLinear_injective (add_left_cancel h)

/-- Two arcs in the square between the four middles of strands are a tangle state. -/
theorem isTangleState_pair (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) {g : Fin 2 → ℝ × ℝ → ℝ × ℝ} {a : Fin 2 → Fin 2 ⊕ Fin 2}
    {E : Diagram 2 2} (hc : ∀ j, Continuous (g j))
    (hin : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, g j (s, 0) ∈ rect ∧
      ((g j (s, 0)).1 = 0 ∨ (g j (s, 0)).1 = 1 → s = 0 ∨ s = 1))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, g 0 (s, 0) ≠ g 1 (s', 0))
    (hend : ∀ j, g j (0, 0) = pairEnd (a j) ∧ g j (1, 0) = pairEnd (E.1 (a j)))
    (hall : ∀ p, ∃ j, p = a j ∨ p = E.1 (a j)) {D : Fin 1 → Diagram 2 2} (hD : D 0 = E) :
    G.IsTangleState (fun _ => 2) D (midLine (g 0) ∪ midLine (g 1)) := by
  set C := midLine (g 0) ∪ midLine (g 1) with hCdef
  have hdp : ∀ p, G.diagramPoint (fun _ => 2) 0 p = rung 0 (pairEnd p) := by
    rintro (k | k) <;> simp [diagramPoint, endPoint, hs, pairEnd]
  have hsubj : ∀ j, midLine (g j) ⊆ C := fun j => by
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with (rfl : j = 0) | (rfl : j = 1)
    · exact subset_union_left
    · exact subset_union_right
  have hof : ∀ x ∈ C, ∃ j, x ∈ midLine (g j) := fun x hx => hx.elim (⟨0, ·⟩) (⟨1, ·⟩)
  have hcut : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, g j (s, 0) = pairEnd p →
      p = a j ∨ p = E.1 (a j) := fun j s hs' p hp => by
    have hinj : Function.Injective pairEnd := by
      rintro (k | k) (l | l) h <;> simp [pairEnd, cableCentre_two] at h <;>
        fin_cases k <;> fin_cases l <;> simp [strandMid] at h ⊢ <;> linarith
    rcases (hin j s hs').2 (by rw [hp]; rcases p with k | k <;> simp [pairEnd]) with rfl | rfl
    · exact Or.inl (hinj (hp.symm.trans (hend j).1))
    · exact Or.inr (hinj (hp.symm.trans (hend j).2))
  have hmemj : ∀ j, rung 0 (pairEnd (a j)) ∈ midLine (g j) ∧
      rung 0 (pairEnd (E.1 (a j))) ∈ midLine (g j) := fun j =>
    ⟨⟨0, left_mem_Icc.2 zero_le_one, congrArg _ (hend j).1⟩,
      ⟨1, right_mem_Icc.2 zero_le_one, congrArg _ (hend j).2⟩⟩
  have hmem : ∀ p, rung 0 (pairEnd p) ∈ C := fun p => by
    obtain ⟨j, rfl | rfl⟩ := hall p
    · exact hsubj j (hmemj j).1
    · exact hsubj j (hmemj j).2
  have hstrip : C ⊆ G.strip 0 '' rect := fun x hx => by
    obtain ⟨j, s, hs', rfl⟩ := hof x hx
    exact ⟨g j (s, 0), (hin j s hs').1, congrFun hs _⟩
  refine ⟨fun x hx => Or.inr (mem_iUnion.2 ⟨0, hstrip hx⟩), fun e b => ?_, fun e x hx => ?_,
    fun v hv => (hv (card_halfEdges h0 h1 v)).elim⟩
  · obtain rfl := Subsingleton.elim e 0
    ext x
    constructor
    · rintro ⟨hx, t, -, rfl⟩
      obtain ⟨j, s, hs', he⟩ := hof _ hx
      rw [hs] at he
      have heq : g j (s, 0) = (if b then 1 else 0, t) := rung_zero_injective he
      have hfst : (g j (s, 0)).1 = 0 ∨ (g j (s, 0)).1 = 1 := by
        rw [heq]; cases b <;> simp
      obtain ⟨p, hp⟩ : ∃ p, g j (s, 0) = pairEnd p := by
        rcases (hin j s hs').2 hfst with rfl | rfl
        exacts [⟨_, (hend j).1⟩, ⟨_, (hend j).2⟩]
      rw [heq] at hp
      rcases p with k | k <;> cases b <;> simp [pairEnd] at hp <;>
        exact ⟨k, by simp [endPoint, hs, hp]⟩
    · rintro ⟨k, rfl⟩
      have hb : G.endPoint (fun _ => 2) 0 b k =
          rung 0 (pairEnd (if b then Sum.inr k else Sum.inl k)) := by
        cases b <;> simp [endPoint, hs, pairEnd]
      refine ⟨hb ▸ hmem _, cableCentre 2 k, ?_, rfl⟩
      rw [cableCentre_two]
      fin_cases k <;> norm_num [strandMid]
  · obtain rfl := Subsingleton.elim e 0
    rw [inter_eq_left.2 hstrip] at hx ⊢
    obtain ⟨j, hj⟩ := hof x hx
    have hcpt : ∀ j, IsCompact (midLine (g j)) ∧ IsPreconnected (midLine (g j)) := fun j => by
      have hf : Continuous fun s : ℝ => rung 0 (g j (s, 0)) :=
        (by unfold rung; fun_prop : Continuous (rung 0)).comp ((hc j).comp (by fun_prop))
      exact ⟨isCompact_Icc.image hf, isPreconnected_Icc.image _ hf.continuousOn⟩
    have hd : Disjoint (midLine (g 0)) (midLine (g 1)) := by
      rw [disjoint_left]
      rintro _ ⟨s, hs', rfl⟩ ⟨s', hs'', he⟩
      exact hne s hs' s' hs'' (rung_zero_injective he).symm
    have hcomp : connectedComponentIn C x = midLine (g j) := by
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with (rfl : j = 0) | (rfl : j = 1)
      · exact RingGraph.connectedComponentIn_union (hcpt 0).1 (hcpt 1).1 (hcpt 0).2 hd hj
      · rw [hCdef, union_comm]
        exact RingGraph.connectedComponentIn_union (hcpt 1).1 (hcpt 0).1 (hcpt 1).2 hd.symm hj
    refine ⟨a j, ?_⟩
    rw [hcomp, hdp, hdp, hD]
    ext y
    constructor
    · rintro ⟨⟨s, hs', rfl⟩, p, hp⟩
      rw [hdp] at hp
      rcases hcut j s hs' p (rung_zero_injective hp).symm with rfl | rfl
      exacts [Or.inl hp.symm, Or.inr hp.symm]
    · rintro (rfl | rfl)
      exacts [⟨(hmemj j).1, a j, hdp _⟩, ⟨(hmemj j).2, E.1 (a j), hdp _⟩]

/-- The two segments are the tangle state of the identity. -/
theorem isTangleState_across (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) {D : Fin 1 → Diagram 2 2} (hD : D 0 = Diagram.id 2) :
    G.IsTangleState (fun _ => 2) D (midLine (across 0) ∪ midLine (across 1)) := by
  refine isTangleState_pair h0 h1 hs (a := Sum.inl) (fun j => by unfold across; fun_prop)
    (fun j s hs' => ⟨⟨hs', ?_⟩, fun h => h⟩) (fun s _ s' _ h => ?_) (fun j => ?_)
    (by decide) hD
  · fin_cases j <;> norm_num [across, strandMid]
  · simp [across, strandMid] at h
    linarith [h.2]
  · rw [show (Diagram.id 2).1 (Sum.inl j) = Sum.inr j from rfl]
    simp [across, pairEnd, cableCentre_two]

/-- The two half circles are the tangle state of the turnback. -/
theorem isTangleState_back (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) {D : Fin 1 → Diagram 2 2}
    (hD : D 0 = Diagram.cupCap 0 (by decide)) :
    G.IsTangleState (fun _ => 2) D (midLine (back 0) ∪ midLine (back 1)) := by
  have hsin : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (Real.pi * s) ∧ Real.sin (Real.pi * s) ≤ 1 :=
    fun s hs => ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hs.1)
      (mul_le_of_le_one_right Real.pi_pos.le hs.2), Real.sin_le_one _⟩
  refine isTangleState_pair h0 h1 hs (a := ![Sum.inl 0, Sum.inr 0])
    (fun j => by unfold back; fun_prop) (fun j s hs' => ⟨⟨?_, ?_⟩, fun h => ?_⟩)
    (fun s hs' s' hs'' h => ?_) (fun j => ?_) (by decide) hD
  · fin_cases j <;> simp [back, strandMid] <;> constructor <;>
      linarith [(hsin s hs').1, (hsin s hs').2]
  · simp only [back, mul_zero, zero_div, add_zero, mem_Icc]
    constructor <;> linarith [Real.neg_one_le_cos (Real.pi * s), Real.cos_le_one (Real.pi * s)]
  · by_contra hne
    rw [not_or] at hne
    have hp := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne hs'.1 (Ne.symm hne.1)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hs'.2 hne.2))
    fin_cases j <;> simp [back, strandMid] at h <;>
      rcases h with h | h <;> linarith [(hsin s hs').2]
  · have e := congrArg Prod.fst h
    simp [back, strandMid] at e
    linarith [(hsin s hs').2, (hsin s' hs'').2, (hsin s hs').1, (hsin s' hs'').1]
  · fin_cases j <;> constructor <;> ext <;>
      norm_num [back, pairEnd, cableCentre, strandMid, Diagram.cupCap,
        TemperleyLiebB.cupCapPartner]

/-- The four intervals, lower and upper at either end, are the cables of the two points. -/
theorem isPointCable_pair (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) : G.IsPointCable (fun _ => 2) pairPoints := by
  let φ : Fin 4 ≃ Σ h : G.pointEnds, Fin ((fun _ : Fin 1 => 2) h.1.1) :=
    { toFun := fun i => ⟨⟨(0, decide (2 ≤ i)), by simp [pointEnds, card_halfEdges h0 h1]⟩,
        (![0, 1, 0, 1] : Fin 4 → Fin 2) i⟩
      invFun := fun s => ![![0, 1], ![2, 3]] (if s.1.1.2 then 1 else 0) s.2
      left_inv := fun i => by fin_cases i <;> simp
      right_inv := by
        rintro ⟨⟨⟨e, b⟩, hm⟩, k⟩
        obtain rfl := Subsingleton.elim e 0
        revert hm k
        cases b <;> intro hm k <;> fin_cases k <;> simp }
  refine ⟨φ, fun i => ⟨if 2 ≤ i then 1 else -1, by fin_cases i <;> simp, fun t _ => ?_⟩⟩
  fin_cases i <;> simp [pairPoints, φ, hs, cableStrand, cableCentre] <;> ring_nf

/-- **The element of the straight edge coloured two** is the straight pair minus `δ⁻¹` times the
pair of half rings. -/
theorem pair_isColouredRelSkein (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) (o : Manifold.Orientation (𝓡 2) Plane) (A : ℂˣ) :
    G.IsColouredRelSkein o A (fun _ => 2) pairPoints
      (RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
          pairPoints ℂ A (flat (across 0) '' rect ∪ flat (across 1) '' rect) -
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)⁻¹ •
          RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
            pairPoints ℂ A (flat (back 0) '' rect ∪ flat (back 1) '' rect)) := by
  have h2 : ∀ E : Diagram 2 2, E = Diagram.id 2 ∨ E = Diagram.cupCap 0 (by decide) := by decide
  have hne : (Diagram.cupCap 0 (by decide) : Diagram 2 2) ≠ Diagram.id 2 := by decide
  refine ⟨isPointCable_pair h0 h1 hs, fun D => if D 0 = Diagram.id 2
    then flat (across 0) '' rect ∪ flat (across 1) '' rect
    else flat (back 0) '' rect ∪ flat (back 1) '' rect, fun D => ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · dsimp only
      split_ifs <;> rintro _ (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) <;> exact ⟨mem_univ _, rfl⟩
    · dsimp only
      rw [pointSurface_of_strip h0 h1 hs]
      rcases h2 (D 0) with h | h
      · exact ⟨_, isTangleState_across h0 h1 hs h, by rw [if_pos h]; exact isRelFramingOf_across⟩
      · exact ⟨_, isTangleState_back h0 h1 hs h,
          by rw [if_neg (h ▸ hne)]; exact isRelFramingOf_back⟩
  · have hu : (Finset.univ : Finset (Fin 1 → Diagram 2 2)) =
        {fun _ => Diagram.id 2, fun _ => Diagram.cupCap 0 (by decide)} := by
      ext D
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      refine (h2 (D 0)).imp (fun h => ?_) (fun h => ?_) <;>
        exact funext fun e => by rw [Subsingleton.elim e 0, h]
    rw [hu, Finset.sum_pair fun h => hne (congrFun h 0).symm]
    simp only [Fin.prod_univ_one, if_true, if_neg hne]
    rw [TemperleyLiebB.jonesWenzl_two, map_sub, map_smul, ← TemperleyLiebB.TL.basis_id,
      TemperleyLiebB.TL.gen, Module.Basis.repr_self, Module.Basis.repr_self]
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul,
      Ring.inverse_eq_inv', mul_zero, sub_zero, one_smul, mul_one, zero_sub, neg_smul]
    exact sub_eq_add_neg _ _

end FurtherTheory.GraphPoints

end
