/-
Nodes of fields on four-manifolds with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Cut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique

/-!
# Nodes on a manifold with standard ends

A node of a tame Morse function is a node of one of its standard pseudo-gradients whose cut is
standard.  Nodes exist for fields without bad connections, are carried to other standard cuts
dividing the zeros in the same way by isotopies of compact support, and are unique up to moves.
The moves are those of closed manifolds, with pairs of indices one and two born only over a low
part which is one of a tame Morse function.

## Main definitions

* `HandleCalculus.Ends.IsNodeOf`, `HandleCalculus.Ends.IsMove`.

## Main results

* `HandleCalculus.Ends.IsGradient.exists_isFieldNode`: a node of a field without bad connections.
* `HandleCalculus.Ends.IsGradient.isKeptMove_recut`: carrying to another cut is a move.
* `HandleCalculus.Ends.IsGradient.eqvGen_isKeptMove`: any two nodes of one field.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] (E : Ends 4 M)

/-- The node belongs to `f`: a standard pseudo-gradient of `f` cuts it out along a standard
cut. -/
def IsNodeOf (f : M → ℝ) (N : Node M) : Prop :=
  ∃ X φ, E.IsGradient f X ∧ IsFieldNode X φ N ∧ E.IsStdCut N.cut

/-- The lower side and the level are those of a node of a tame Morse function. -/
def HasMorseLow (N : Node M) : Prop :=
  ∃ (f : M → ℝ) (N₀ : Node M), E.IsMorse f ∧ E.IsNodeOf f N₀ ∧ N₀.low = N.low ∧
    N₀.level = N.level

/-- One move between regular nodes.  Pairs of indices one and two are born only where the node
has the lower side and the level of a node of a tame Morse function. -/
def IsMove (N N' : Node M) : Prop :=
  N.IsKeptMove N' ∨ N.IsRegular ∧ N'.IsRegular ∧
    ((E.HasMorseLow N ∧ N.IsBirthOneTwo N') ∨ N.IsBirthTwoThree N')

variable {E} {f h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N N' : Node M}

/-- Nodes joined by moves which are no births are joined by moves. -/
theorem eqvGen_isMove_of_isKeptMove (h : Relation.EqvGen Node.IsKeptMove N N') :
    Relation.EqvGen E.IsMove N N' :=
  h.mono fun _ _ => Or.inl

namespace IsGradient

variable [T2Space M] (hX : E.IsGradient f X) (hf : E.IsMorse f)
include hX hf

/-- The tubes of a node cross every standard cut which divides the zeros in the same way. -/
theorem tube_mem_crossed (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) (hh : IsFlowCut X h)
    (hhs : E.IsStdCut h) (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) (i : Fin N.count)
    (p : ℝ × ℂ) : N.tube i p ∈ IsFlowCut.crossed φ h := by
  rw [hX.crossed_eq hf hN.isFlow hh hhs hN.isFlowCut hs hz]
  exact ⟨0, by rw [hN.isFlow.map_zero]; exact hN.isTubeSystem.mem i p⟩

/-- A node carried to a standard cut dividing the zeros in the same way is a node of the same
field. -/
theorem recut (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) (hh : IsFlowCut X h)
    (hhs : E.IsStdCut h) (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) :
    IsFieldNode X φ (N.recut φ h) :=
  hN.recut_of_crossed hh hz (hX.tube_mem_crossed hf hN hs hh hhs hz)

/-- Every standard cut with exactly the zeros of index at most one below it, of a standard
pseudo-gradient without orbits from zeros of index at least two into zeros of index two, is the
cut of a node. -/
theorem exists_isFieldNode_of_cut (hφ : IsFlowOf φ X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) (hh : IsFlowCut X h) (hhs : E.IsStdCut h)
    (hneg : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) :
    ∃ N : Node M, N.cut = h ∧ IsFieldNode X φ N := by
  refine exists_isFieldNode_of_crossed hX.pseudo.contMDiff_field hφ hlin
    ((hX.finite_setOf_eq_zero hf).subset fun p hp => IsLinearZero.field_eq_zero hp) hh hneg hno
    fun {c} hc hc2 {u} hu => ?_
  have htop := box_tendsto_center hc (x := u) (by linarith)
  refine (hX.mem_crossed_iff hf hφ hh hhs _).2 ⟨fun a ha hta => ?_, fun b hb htb => ?_⟩
  · obtain ⟨i, hi⟩ := hlin a ha
    refine (hneg a i hi).2 ?_
    by_contra hgt
    have e := hno _ a (c 0) i hi (by omega) hc2 hta htop
    have e' := hc.injOn (show ((u, 0) : ℂ × ℂ) ∈ boxDomain from ⟨by linarith, by simp⟩)
      (show (0 : ℂ × ℂ) ∈ boxDomain from ⟨by simp, by simp⟩) e
    have e0 : u = 0 := congrArg Prod.fst e'
    simp [e0] at hu
  · rw [tendsto_nhds_unique htb htop]
    exact (hh.ne_zero_of_field_eq_zero hc2.field_eq_zero).lt_or_gt.resolve_left fun hlt =>
      absurd ((hneg _ 2 hc2).1 hlt) (by norm_num)

/-- A standard pseudo-gradient with linear zeros and no orbit from a zero of index at least two to
another zero of index at most two has a node with a standard cut. -/
theorem exists_isFieldNode [SigmaCompactSpace M] (hφ : IsFlowOf φ X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i)
    (hnc : ∀ x p q i j, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q j → j ≤ 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q) :
    ∃ N : Node M, IsFieldNode X φ N ∧ E.IsStdCut N.cut := by
  set L : Set M := {p | ∃ i, i ≤ 1 ∧ IsLinearZero X p i}
  have hno : HasNoConnection X φ L := by
    rintro x a b ha - haL ⟨j, hj, hb⟩ hbot htop
    obtain ⟨i, hi⟩ := hlin a ha
    have hi2 : 2 ≤ i := by
      by_contra hlt
      exact haL ⟨i, by omega, hi⟩
    have e := hnc x a b i j hi hi2 hb (by omega) hbot htop
    have hfix : Tendsto (fun t => φ t x) atBot (𝓝 b) := tendsto_const_nhds.congr fun t => by
      rw [e, hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hb.field_eq_zero]
    have := (tendsto_nhds_unique hfix hbot ▸ hb).unique hi
    omega
  obtain ⟨h, hh, hhs, hz, -⟩ := hX.exists_isFlowCut hf hφ hno
  obtain ⟨N, hN, hNX⟩ := hX.exists_isFieldNode_of_cut hf hφ hlin hh hhs (fun p i hp => by
      rw [hz p hp.field_eq_zero]
      exact ⟨fun ⟨j, hj, hj'⟩ => (hp.unique hj').trans_le hj, fun hi => ⟨i, hi, hp⟩⟩)
    fun x p q i hp hi hq => hnc x p q i 2 hp hi hq le_rfl
  exact ⟨N, hNX, hN ▸ hhs⟩

variable [SigmaCompactSpace M]

/-- Two standard cuts of a standard pseudo-gradient which divide the zeros in the same way differ
by a flow of compact support which carries each point of the first level to the crossing of its
orbit with the second, moving no point outside a given open set which contains the segments
between the levels. -/
theorem exists_flow_crossPoint_within {h' : M → ℝ} (hφ : IsFlowOf φ X) (hh : IsFlowCut X h)
    (hs : E.IsStdCut h) (hh' : IsFlowCut X h') (hs' : E.IsStdCut h')
    (hz : ∀ p, X p = 0 → (h' p < 0 ↔ h p < 0)) {O : Set M} (hO : IsOpen O)
    (hin : ∀ x, h x = 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      φ (u * (IsFlowCut.crossTime φ h x - IsFlowCut.crossTime φ h' x)) x ∈ O) :
    ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin 4)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) ∧
      IsFlowOf ψ Y ∧ IsFlowMap (ψ 1) ∧ (∀ x, h' (ψ 1 x) = 0 ↔ h x = 0) ∧
      (∀ x, h' (ψ 1 x) < 0 ↔ h x < 0) ∧ (∀ x, h x = 0 → ψ 1 x = crossPoint φ h' x) ∧
      ∀ x ∉ O, ψ 1 x = x := by
  have hc := hh.contMDiff.continuous
  have hc' := hh'.contMDiff.continuous
  have hout : ∀ K : Set M, K ⊆ IsFlowCut.crossed φ h → ∀ p, X p = 0 → p ∉ K :=
    fun K hKD p hp hpK => by
      obtain ⟨t, ht⟩ := hKD hpK
      rw [hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hp] at ht
      exact hh.ne_zero_of_field_eq_zero hp ht
  refine exists_flow_crossPoint_of_crossed_within hX.pseudo.contMDiff_field hφ hh hh'
    (hs.isCompact_level hc)
    (fun x => by rw [hX.crossed_eq hf hφ hh hs hh' hs' fun p hp => (hz p hp).symm])
    (fun K hK hKD x hx => ?_) (fun K hK hKD x hx => ?_) hO hin
  · refine (Eventually.and (eventually_le_atBot 0) ?_).exists
    rcases hX.backward_limit hf hφ x with ⟨a, ha, hta⟩ | hta
    · have hneg : h a < 0 := not_le.1 fun hge => by
        obtain ⟨s, hs, hs0⟩ := ((((hc.tendsto a).comp hta).eventually
          (eventually_gt_nhds (hge.lt_of_ne' (hh.ne_zero_of_field_eq_zero ha)))).and
            (eventually_lt_atBot 0)).exists
        have := hh.pos_of_lt hφ (le_of_lt hs) hs0
        rw [hφ.map_zero] at this
        exact this.not_gt hx
      exact (hta.eventually (hK.isClosed.isOpen_compl.mem_nhds (hout K hKD a ha))).and
        (((hc'.tendsto a).comp hta).eventually (eventually_lt_nhds ((hz a ha).2 hneg)))
    · exact hta.eventually ((Eventually.filter_mono inf_le_left hK.compl_mem_cocompact).and hs'.neg)
  · refine (Eventually.and (eventually_ge_atTop 0) ?_).exists
    rcases hX.forward_limit hf hφ x with ⟨b, hb, htb⟩ | htb
    · have hpos : 0 < h b := not_le.1 fun hle => by
        obtain ⟨s, hs, hs0⟩ := ((((hc.tendsto b).comp htb).eventually
          (eventually_lt_nhds (hle.lt_of_ne (hh.ne_zero_of_field_eq_zero hb)))).and
            (eventually_gt_atTop 0)).exists
        have := hh.pos_of_lt hφ (s := 0) (by rw [hφ.map_zero]; exact hx.le) hs0
        simp only [comp_apply] at hs
        exact this.not_gt hs
      have hpos' : 0 < h' b := (hh'.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun h1 =>
        hpos.not_gt ((hz b hb).1 h1)
      exact (htb.eventually (hK.isClosed.isOpen_compl.mem_nhds (hout K hKD b hb))).and
        (((hc'.tendsto b).comp htb).eventually (eventually_gt_nhds hpos'))
    · exact htb.eventually ((Eventually.filter_mono inf_le_left hK.compl_mem_cocompact).and hs'.pos)

/-- Two standard cuts of a standard pseudo-gradient which divide the zeros in the same way differ
by a flow of compact support which carries each point of the first level to the crossing of its
orbit with the second. -/
theorem exists_flow_crossPoint {h' : M → ℝ} (hφ : IsFlowOf φ X) (hh : IsFlowCut X h)
    (hs : E.IsStdCut h) (hh' : IsFlowCut X h') (hs' : E.IsStdCut h')
    (hz : ∀ p, X p = 0 → (h' p < 0 ↔ h p < 0)) :
    ∃ (ψ : ℝ → M → M) (Y : M → EuclideanSpace ℝ (Fin 4)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M)) ∧
      IsFlowOf ψ Y ∧ IsFlowMap (ψ 1) ∧ (∀ x, h' (ψ 1 x) = 0 ↔ h x = 0) ∧
      (∀ x, h' (ψ 1 x) < 0 ↔ h x < 0) ∧ ∀ x, h x = 0 → ψ 1 x = crossPoint φ h' x :=
  let ⟨ψ, Y, hY, hψ, hm, h₁, h₂, h₃, _⟩ := hX.exists_flow_crossPoint_within hf hφ hh hs hh' hs' hz
    isOpen_univ fun _ _ _ _ => mem_univ _
  ⟨ψ, Y, hY, hψ, hm, h₁, h₂, h₃⟩

/-- Carrying a node to another standard cut which divides the zeros in the same way is a move. -/
theorem isKeptMove_recut (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut) (hh : IsFlowCut X h)
    (hhs : E.IsStdCut h) (hz : ∀ p, X p = 0 → (h p < 0 ↔ N.cut p < 0)) :
    N.IsKeptMove (N.recut φ h) := by
  obtain ⟨ψ, Y, -, hψ, hψm, hlevel, hlow, htube⟩ :=
    hX.exists_flow_crossPoint hf hN.isFlow hN.isFlowCut hs hh hhs hz
  exact ⟨hN.isRegular, (hX.recut hf hN hs hh hhs hz).isRegular,
    .inl (Node.isAmbient_recut_of_map hψm (fun y => ⟨ψ (-1) y, hψ.apply_neg _ _⟩) hlevel hlow
      htube hN.isTubeSystem)⟩

/-- Any two nodes of one standard pseudo-gradient with standard cuts are joined by moves which
are no births. -/
theorem eqvGen_isKeptMove (hN : IsFieldNode X φ N) (hs : E.IsStdCut N.cut)
    (hN' : IsFieldNode X φ N') (hs' : E.IsStdCut N'.cut) :
    Relation.EqvGen Node.IsKeptMove N N' := by
  have hz : ∀ p, X p = 0 → (N'.cut p < 0 ↔ N.cut p < 0) := fun p hp =>
    let ⟨i, hi⟩ := hN.isLinearZero p hp
    (hN'.neg_iff p i hi).trans (hN.neg_iff p i hi).symm
  exact .trans _ _ _ (.rel _ _ (hX.isKeptMove_recut hf hN hs hN'.isFlowCut hs' hz))
    (eqvGen_isKeptMove_of_boxes (hX.recut hf hN hs hN'.isFlowCut hs' hz) hN' rfl)

end IsGradient

end Ends

end HandleCalculus

end
