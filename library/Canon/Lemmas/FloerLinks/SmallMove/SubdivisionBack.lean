/-
The chain map back from a subdivision of a drawn diagram.
-/
import Canon.Lemmas.FloerLinks.SmallMove.SubdivisionMap

/-!
# Back from a subdivision of a diagram

The straight foam back from a subdivision of a web fills the same product as the one to it.  Back,
to and back again, stacked, is thus a trace of the isotopy that does not move, and its map is the
inverse of the isomorphism of the subdivision.  So the inverse of the map of a subdivision of a
diagram is the map of that isotopy from the subdivision to the diagram.

## Main results

* `FloerLinks.foamSupport_upFoam`: the straight foam back from a subdivision fills the product.
* `FloerLinks.exists_isTracingMap_subdivision_back`: the chain map back.
-/

open GlFoam GlFoam.FoamBetween GlFoam.StateSpace FoamCat Set

noncomputable section

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Webs

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  (h : IsSubdivision Γ Γ' parent)

/-- The cell of the foam back over the cell of the foam to a subdivision with the slab turned
over. -/
private def turnCell : SubdivisionCell Γ Γ' → SubdivisionCell Γ Γ'
  | .inl (e, j) => .inl (e, ![0, 3, 2, 1] j)
  | .inr (.inl (e, j)) => .inr (.inl (e, ![0, 3, 2, 1] j))
  | .inr (.inr (.inl (e, j))) => .inr (.inr (.inl (e, ![0, 2, 1] j)))
  | .inr (.inr (.inr e)) => .inr (.inr (.inr e))

private theorem turnCell_surjective :
    Function.Surjective (turnCell (Γ := Γ) (Γ' := Γ')) := by
  have h4 : ∀ j : Fin 4, ∃ j', (![0, 3, 2, 1] : Fin 4 → Fin 4) j' = j := by decide
  have h3 : ∀ j : Fin 3, ∃ j', (![0, 2, 1] : Fin 3 → Fin 3) j' = j := by decide
  rintro (⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e)
  · obtain ⟨j', rfl⟩ := h4 j
    exact ⟨.inl (e, j'), rfl⟩
  · obtain ⟨j', rfl⟩ := h4 j
    exact ⟨.inr (.inl (e, j')), rfl⟩
  · obtain ⟨j', rfl⟩ := h3 j
    exact ⟨.inr (.inr (.inl (e, j'))), rfl⟩
  · exact ⟨.inr (.inr (.inr e)), rfl⟩

/-- The straight foam back from a subdivision fills the product of the web with the interval. -/
theorem foamSupport_upFoam :
    foamSupport h.upFoam = webSupport Γ ×ˢ Icc (0 : ℝ) 1 := by
  let turn : (ℝ × ℝ) × ℝ →ᵃ[ℝ] (ℝ × ℝ) × ℝ :=
    ((LinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (-LinearMap.snd ℝ (ℝ × ℝ) ℝ)).toAffineMap +
      AffineMap.const ℝ ((ℝ × ℝ) × ℝ) (((0, 0), 1) : (ℝ × ℝ) × ℝ)
  have hturn : ∀ x : (ℝ × ℝ) × ℝ, turn x = (x.1, 1 - x.2) := fun x => by
    simp [turn, Prod.ext_iff]
    ring
  have hcell : ∀ u, range (h.upFoam.vertex (subdivisionCell Γ Γ' (turnCell u))) =
      turn '' range (h.downFoam.vertex (subdivisionCell Γ Γ' u)) := fun u => by
    show range (subdivisionVertex Γ Γ' parent true _) =
      turn '' range (subdivisionVertex Γ Γ' parent false _)
    rw [subdivisionVertex_cell, subdivisionVertex_cell, ← range_comp]
    ext x
    simp only [mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_succ, hturn]
    have h4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    have a1 : (1 : Fin 4) + 1 = 2 := rfl
    have a2 : (2 : Fin 4) + 1 = 3 := rfl
    have a3 : (3 : Fin 4) + 1 = 0 := rfl
    rcases u with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
    on_goal 1 => rcases h4 j with rfl | rfl | rfl | rfl
    on_goal 5 => rcases h4 j with rfl | rfl | rfl | rfl
    on_goal 9 => rcases h3 j with rfl | rfl | rfl
    all_goals
      norm_num [turnCell, cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish,
        subdivisionLevel, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, a1, a2, a3]
      tauto
  have hsupp : foamSupport h.upFoam = turn '' foamSupport h.downFoam := by
    simp only [foamSupport, image_iUnion, AffineMap.image_convexHull]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨v, rfl⟩ := (subdivisionCell Γ Γ').surjective t
      obtain ⟨u, rfl⟩ := turnCell_surjective v
      exact ⟨_, hcell u ▸ ht⟩
    · rintro ⟨t, ht⟩
      obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
      exact ⟨_, (hcell u).symm ▸ ht⟩
  rw [hsupp, foamSupport_downFoam h]
  ext x
  constructor
  · rintro ⟨y, ⟨hy, h0, h1⟩, rfl⟩
    rw [hturn]
    exact ⟨hy, by show (0 : ℝ) ≤ 1 - y.2; linarith, by show 1 - y.2 ≤ 1; linarith⟩
  · rintro ⟨hx, h0, h1⟩
    refine ⟨(x.1, 1 - x.2), ⟨hx, by show (0 : ℝ) ≤ 1 - x.2; linarith,
      by show 1 - x.2 ≤ 1; linarith⟩, ?_⟩
    rw [hturn]
    simp

omit h in
/-- Foams that fill the product with one set stack to a foam that fills it. -/
theorem foamSupport_stack_eq_prod {Δ Δ' Δ'' : PlaneWeb} {W : FoamBetween Δ Δ'}
    {W' : FoamBetween Δ' Δ''} {S : Set (ℝ × ℝ)} (hW : foamSupport W = S ×ˢ Icc (0 : ℝ) 1)
    (hW' : foamSupport W' = S ×ˢ Icc (0 : ℝ) 1) :
    foamSupport (W.stack W') = S ×ˢ Icc (0 : ℝ) 1 := by
  rw [foamSupport_stack, hW, hW']
  ext ⟨x, z⟩
  constructor
  · rintro (⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩ | ⟨⟨a, b⟩, ⟨ha, hb⟩, e⟩) <;>
      simp only [lowerHalf, upperHalf, Prod.ext_iff] at e <;>
      refine ⟨?_, ⟨by linarith [e.2, hb.1, hb.2], by linarith [e.2, hb.1, hb.2]⟩⟩ <;>
      rwa [show x = a from Prod.ext e.1.1.symm e.1.2.symm]
  · rintro ⟨hx, h0, h1⟩
    rcases le_total z (1 / 2) with hz | hz
    · exact Or.inl ⟨(x, 2 * z), ⟨hx, mul_nonneg zero_le_two h0, by linarith⟩,
        Prod.ext rfl (show 2 * z / 2 = z by ring)⟩
    · exact Or.inr ⟨(x, 2 * z - 1), ⟨hx, by linarith, sub_le_iff_le_add.2
        ((two_mul _).trans_le (add_le_add h1 h1))⟩,
        Prod.ext rfl (show (2 * z - 1 + 1) / 2 = z by ring)⟩

omit h in
/-- A subdivision of a web keeps its points. -/
theorem webSupport_subdivision (h : IsSubdivision Γ Γ' parent) :
    webSupport Γ' = webSupport Γ := by
  refine Subset.antisymm (iUnion_subset fun f => ?_) (iUnion_subset fun e x hx => ?_)
  · exact (h.segment_subset f).trans
      (subset_iUnion (fun e => segment ℝ (Γ.tail e) (Γ.head e)) (parent f))
  · obtain ⟨f, -, hf⟩ := exists_piece_mem_segment h hx
    exact mem_iUnion.2 ⟨f, hf⟩

/-- A trace of the constant isotopy back from a subdivision, with the inverse map. -/
theorem exists_traceFoam_back : ∃ W : FoamBetween Γ' Γ, IsTraceFoam PlaneIsotopy.refl W ∧
    ∀ N, foamMap N ℤ W = (h.stateSpaceEquiv (N := N) (k := ℤ)).symm.toLinearMap := by
  refine ⟨h.upFoam.stack (h.downFoam.stack h.upFoam),
    ⟨isUndecorated_stack (fun _ => rfl) (isUndecorated_stack (fun _ => rfl) (fun _ => rfl)), ?_⟩,
    fun N => LinearMap.ext fun x => ?_⟩
  · rw [foamSupport_stack_eq_prod (foamSupport_upFoam h)
      (foamSupport_stack_eq_prod (foamSupport_downFoam h) (foamSupport_upFoam h))]
    ext ⟨x, z⟩
    rw [webSupport_subdivision h]
    exact ⟨fun ⟨hx, hz⟩ => ⟨hz, x, hx, rfl⟩, fun ⟨hz, _, hy, e⟩ => ⟨e ▸ hy, hz⟩⟩
  · rw [FoamCat.foamMap_stack, FoamCat.foamMap_stack]
    rfl

end Webs

variable {D D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- Renumbering back has the sign of renumbering. -/
theorem renumberSign_symm (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (m : DrawnDiagram.CodeMatch D D') (r : D.State) :
    renumberSign (D' := D) m.crossing.symm (m.stateEquiv hD hD' r) =
      renumberSign (D' := D') m.crossing r := by
  classical
  have hval := m.val_stateEquiv hD hD' r
  unfold renumberSign
  congr 2
  refine Finset.sum_nbij' (fun x : Fin D'.numCrossings × Fin D'.numCrossings =>
      (m.crossing.symm x.2, m.crossing.symm x.1))
    (fun x : Fin D.numCrossings × Fin D.numCrossings => (m.crossing x.2, m.crossing x.1))
    ?_ ?_ ?_ ?_ ?_
  all_goals intro x hx
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  · simp
  · simp
  · obtain ⟨a, b⟩ := x
    obtain ⟨a, rfl⟩ := m.crossing.surjective a
    obtain ⟨b, rfl⟩ := m.crossing.surjective b
    simp only [hval]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_comm]

/-- The isotopy that does not move carries a subdivision back onto the diagram. -/
theorem carriesDiagram_back (h : IsSegmentSubdivision D D' p σ) :
    CarriesDiagram D' D PlaneIsotopy.refl σ.symm := by
  obtain ⟨hc, hsign, himage, hline⟩ := h.carriesDiagram
  refine ⟨fun c' => ?_, fun c' => ?_, ?_,
    fun e' a he' ha s t s' t' hs ht hs' ht' h₁ h₂ hst => ?_⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    obtain ⟨h1, h2, h3, h4⟩ := hc c
    simp only [Equiv.symm_apply_apply]
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c'
    rw [Equiv.symm_apply_apply]
    exact (hsign c).symm
  · show id '' plainSupport D' = plainSupport D
    rw [image_id, ← himage]
    exact image_id _
  · rcases lt_trichotomy s' t' with hlt | heq | hgt
    · exact hlt
    · subst heq
      exact absurd (AffineMap.lineMap_injective ℝ (D'.tail_ne_head e') (h₁.trans h₂.symm))
        hst.ne
    · exact absurd (hline a e' ha he' t' s' t s ht' hs' ht hs h₂.symm h₁.symm hgt) hst.not_gt

/-- The inverse of the isomorphism of matched complexes, in a choice of resolutions. -/
theorem chainEquiv_symm_apply (m : DrawnDiagram.CodeMatch D D') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) {N : ℕ}
    (φ : ∀ r : D.State, StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution (m.stateEquiv hD hD' r)))
    (i : ℤ) (s : {r : D.State // D.stateDegree r = i}) (x : D'.Chain N ℤ i) :
    (m.chainEquiv hD hD' φ i).symm x s =
      m.stateSign s.1 • (φ s.1).symm (x (m.degreeEquiv hD hD' i s)) := by
  obtain ⟨y, rfl⟩ := (m.chainEquiv hD hD' φ i).surjective x
  rw [LinearEquiv.symm_apply_apply, m.chainEquiv_apply hD hD' φ i y s, map_zsmul,
    LinearEquiv.symm_apply_apply, smul_smul, m.stateSign_mul_self, one_smul]

set_option maxHeartbeats 400000 in
/-- **Back from a subdivision.**  A subdivision and the diagram have the map of the isotopy that
does not move, the crossings renumbered back. -/
theorem exists_isTracingMap_subdivision_back (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    (h : IsSegmentSubdivision D D' p σ) (N : ℕ) :
    ∃ G : GradedChainMap N D' D 0, IsTracingMap PlaneIsotopy.refl σ.symm G := by
  classical
  let m := h.codeMatch
  let φ := fun r : D.State =>
    (h.isSubdivision_resolution hD hD' r).stateSpaceEquiv (N := N) (k := ℤ)
  have hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (hs : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ (D'.stepFoam ((m.isStepAt_iff hD hD' c r r').2 hs))).comp
          (φ r).toLinearMap =
        (φ r').toLinearMap.comp (StateSpace.foamMap N ℤ (D.stepFoam hs)) := fun c r r' hs =>
    foamMap_stepFoam_comm hD N (h.isSubdivision_resolution hD hD' r)
      (h.isSubdivision_resolution hD hD' r') (h.node_eq c) (h.positive_iff c) hs _
  have hpart : ∀ r j, (StateSpace.part N ℤ (D.resolution r) j).map
      ((φ r).toLinearMap.restrictScalars ℤ) =
        StateSpace.part N ℤ (D'.resolution (m.stateEquiv hD hD' r)) j := fun r j => by
    refine Submodule.ext fun y => ⟨?_, fun hy => ⟨(φ r).symm y, ?_, (φ r).apply_symm_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ((h.isSubdivision_resolution hD hD' r).stateSpaceEquiv_mem_part_iff z j).2 hz
    · exact ((h.isSubdivision_resolution hD hD' r).stateSpaceEquiv_mem_part_iff _ j).1
        (by rwa [(φ r).apply_symm_apply])
  let e := fun i => m.chainEquiv hD hD' φ i
  let G : GradedChainMap N D' D 0 :=
    { toFun := fun i => (e i).symm.toLinearMap
      comm := fun i i' => LinearMap.ext fun x => by
        refine (e i').injective ?_
        have hx := m.differential_chainEquiv hD hD' hstep i i' ((e i).symm x)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        change D'.differential N ℤ i i' (e i ((e i).symm x)) = _ at hx
        rw [LinearEquiv.apply_symm_apply] at hx
        rw [LinearEquiv.apply_symm_apply]
        exact hx.symm
      shifts := fun i j x hx => by
        rw [← m.map_chainPart hD hD' (φ := φ) hpart i j] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [add_zero]
        show (e i).symm (e i y) ∈ _
        rwa [LinearEquiv.symm_apply_apply] }
  have hsymm := chainEquiv_symm_apply m hD hD' φ
  refine ⟨G, hD', hD, carriesDiagram_back h, fun r' r => ⟨fun ⟨c', hc⟩ => ?_, fun hr => ?_⟩⟩
  · unfold GradedChainMap.component
    split_ifs with hdeg
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
        LinearMap.zero_apply]
      refine (hsymm _ ⟨r, hdeg⟩ _).trans ?_
      rw [Pi.single_eq_of_ne]
      · exact (congrArg _ ((φ r).symm.map_zero)).trans (smul_zero _)
      intro hsr
      refine hc ?_
      obtain ⟨c, rfl⟩ := σ.surjective c'
      have h1 : r' = m.stateEquiv hD hD' r := (congrArg Subtype.val hsr).symm
      subst h1
      rw [Equiv.symm_apply_apply]
      exact m.val_stateEquiv hD hD' r c
    · rfl
  · obtain rfl : r' = IsSegmentSubdivision.subdividedState hD hD' h r := funext fun c' => by
      obtain ⟨c, rfl⟩ := σ.surjective c'
      refine Fin.ext ?_
      exact (hr (σ c)).trans (by rw [Equiv.symm_apply_apply]
                                 exact (m.val_stateEquiv hD hD' r c).symm)
    obtain ⟨W, hW, hmap⟩ := exists_traceFoam_back (h.isSubdivision_resolution hD hD' r)
    refine ⟨W, hW, ?_⟩
    rw [GradedChainMap.component, dif_pos (m.stateDegree_eq hD hD' r).symm, hmap,
      show renumberSign (D' := D) σ.symm (m.stateEquiv hD hD' r) = m.stateSign r from
        (renumberSign_symm hD hD' m r).trans (h.stateSign_codeMatch r).symm]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
      LinearMap.smul_apply]
    refine (hsymm _ ⟨r, (m.stateDegree_eq hD hD' r).symm⟩ _).trans ?_
    refine congrArg (fun z => m.stateSign r • (φ r).symm z) ?_
    exact Pi.single_eq_same (M := fun s : {s : D'.State // D'.stateDegree s =
      D'.stateDegree (IsSegmentSubdivision.subdividedState hD hD' h r)} =>
        StateSpace N ℤ (D'.resolution s.1)) ⟨_, rfl⟩ x

end FloerLinks
