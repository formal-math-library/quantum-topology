/-
The drawing at the end of a tracked motion.
-/
import Canon.Lemmas.FloerLinks.SameLink.Events
import Canon.Lemmas.FloerLinks.SameLink.FinalStage
import Canon.Lemmas.FloerLinks.SameLink.Nested
import Canon.Lemmas.FloerLinks.SameLink.ShortCuts
import Canon.Lemmas.FloerLinks.SameLink.Stretch

/-!
# The end of a tracked motion

The diagram at the last stage, with the placement that followed it there, subdivides a short cut
of the first diagram, and this placement differs from that of the first diagram by a stretching
of its segments.  So the two drawings are joined.

## Main results

* `FloerLinks.SameLink.IsFinalStage.exists_parents`: the segments under the moved pieces.
* `FloerLinks.SameLink.IsFinalStage.keeps_of_followed`: the end keeps the segments.
* `FloerLinks.SameLink.IsFinalStage.exists_isShort_subdivision`: the subdivided short cut.
* `FloerLinks.SameLink.IsFinalStage.exists_isJoined_end`: the statement.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {n : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A placement that differs by a stretching of the segments draws the diagram too. -/
theorem draws_of_stretch {k kn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L k)
    (hkn : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = kn x)
    (hG : ∀ e, (kn.trans k.symm) (D.tail e) = D.tail e ∧
      (kn.trans k.symm) '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e)) :
    Draws D L kn := by
  choose φ hc hm h₀ h₁ he using exists_segment_param hG
  refine IsCarriedInto.draws (D := D) (E := D) (h := k) (p := id) (φ := φ) (σ := Equiv.refl _)
    ⟨fun e => (hc e).continuousOn, hm, fun e => mapsTo_of_ends (hm e) (h₀ e) (h₁ e),
      fun e s hs => ?_, fun e e' hf => .inr ⟨hf, h₁ e, h₀ e'⟩, fun e s hs => ?_, fun c => rfl,
      fun c => rfl⟩ hkn hd
  · exact (k.apply_symm_apply _).symm.trans (congrArg k (he e s hs))
  · obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc zero_le_one (hc e).continuousOn
      (show s ∈ Icc (φ e 0) (φ e 1) by rwa [h₀, h₁])
    exact ⟨e, r, hr, rfl, hrs⟩

variable {D' : DrawnDiagram} {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} {S : Fin D'.numEdges → Finset ℝ}
  {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ} {v p m : Fin D'.numCrossings → ℝ × ℝ} {N : ℕ}

namespace IsFinalStage

variable (H : IsFinalStage D D' g σ S F r R ρ η v p m)
include H

/-- The outer ends of the over germs are no corners. -/
theorem over_end_ne_tail (c : Fin D.numCrossings) {ε : ℝ} (hε : |ε| = ρ) (b : Fin D.numEdges) :
    crossPt D c + ε • v (σ c) ≠ D.tail b := fun h => by
  have hI : overParam D' (σ c) + ε ∈ Icc (0 : ℝ) 1 :=
    (H.radius_bounds (σ c)).1 ⟨by linarith [neg_abs_le ε], by linarith [le_abs_self ε]⟩
  have he := H.repair.germs.over_eq (σ c) (overParam D' (σ c) + ε)
    (by rw [add_sub_cancel_left, hε]; exact H.repair.radii.ρ_le)
  rw [add_sub_cancel_left, H.apply_crossPt, h, ← H.fixed b] at he
  have := (H.marks b _ _ hI (H.repair.germs.injective (point_mem_diagramSupport hI)
    (H.map_mem (left_mem_segment ℝ _ _)) he)).2.1 (σ c) rfl
  rw [add_sub_cancel_left, hε] at this
  exact lt_irrefl _ this

/-- The mean direction at a crossing runs along its under segment, within it at the radius. -/
theorem exists_mid (c : Fin D.numCrossings) : ∃ τ : ℝ, mid p m (σ c) =
    τ • (D.head (D.underEdge c) - D.tail (D.underEdge c)) ∧ τ ≠ 0 ∧
    underParam D c + η * τ ∈ Ioo (0 : ℝ) 1 ∧ underParam D c - η * τ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨α, β, hp, hm, hαβ, -, -, hI, hI'⟩ := H.exists_under c
  refine ⟨(α + β) / 2, ?_, fun h => ?_, hI, hI'⟩
  · rw [mid, hp, hm]
    module
  · rw [show β = -α by linarith] at hαβ
    nlinarith [mul_self_nonneg α]

/-- **The segments under the moved pieces**, those of the crossings under the crossing pieces. -/
theorem exists_parents : ∃ A : Fin (cutPieces D' S).card → Fin D.numEdges,
    (∀ q, segment ℝ (movedPoint D' F p m η (parent q) (start q))
        (movedPoint D' F p m η (parent q) (stop q)) ⊆
      segment ℝ (D.tail (A q)) (D.head (A q))) ∧
    (∀ q, ∀ y ∈ Icc (start q) (stop q),
      F (point D' (parent q) y) ∈ segment ℝ (D.tail (A q)) (D.head (A q))) ∧
    ∀ c, A (H.repair.cuts.toIsCuts.overPiece (σ c)) = D.overEdge c ∧
      A (H.repair.cuts.toIsCuts.underPiece (σ c)) = D.underEdge c := by
  have hS := H.repair.cuts.toIsCuts
  have hρ := H.repair.ρ_pos
  have η0 := H.repair.radii.η_pos
  choose A hA₁ hA₂ using H.exists_parent
  refine ⟨A, hA₁, hA₂, fun c => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := H.repair.ends_eq (σ c)
    have hseg := hA₁ (hS.overPiece (σ c))
    rw [e₁, e₂, H.apply_crossPt] at hseg
    obtain ⟨γ, hγ, hv⟩ := H.exists_over c
    refine (eq_edge_of_mem (κ := ρ * γ) (mul_ne_zero hρ.ne' hγ) ?_).1 ?_
    · exact hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    · rw [← smul_smul, ← hv]
      exact hseg (right_mem_segment ℝ _ _)
  · obtain ⟨-, e₁, e₂⟩ := H.repair.ends_eq (σ c)
    have hseg := hA₁ (hS.underPiece (σ c))
    rw [e₁, e₂, H.apply_crossPt] at hseg
    obtain ⟨τ, hτ, hτ0, -⟩ := H.exists_mid c
    refine (eq_edge_of_mem (κ := η * τ) (mul_ne_zero η0.ne' hτ0) ?_).2 ?_
    · exact hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    · rw [← smul_smul, ← hτ]
      exact hseg (right_mem_segment ℝ _ _)

/-- A corner goes to an end of a piece, which moves to that corner. -/
theorem exists_corner_piece (e : Fin D.numEdges) : ∃ q : Fin (cutPieces D' S).card,
    (point D' (parent q) (start q) = g (D.tail e) ∧
      movedPoint D' F p m η (parent q) (start q) = D.tail e) ∨
    (point D' (parent q) (stop q) = g (D.tail e) ∧
      movedPoint D' F p m η (parent q) (stop q) = D.tail e) := by
  have hS := H.repair.cuts.toIsCuts
  obtain ⟨e', he'⟩ := mem_iUnion.1 (H.map_mem (left_mem_segment ℝ (D.tail e) (D.head e)))
  obtain ⟨y, hy, hyz⟩ := mem_segment_iff.1 he'
  obtain ⟨q, rfl, hq⟩ := exists_piece hS e' hy
  obtain ⟨hyS, -, hmu⟩ := H.marks e _ y hy hyz
  have hF : movedPoint D' F p m η (parent q) y = D.tail e := by
    rw [movedPoint_outer fun c hc => H.repair.radii.η_lt.trans (hmu c hc), hyz, H.fixed]
  rcases hS.eq_end_of_mem hyS hq with h | h <;> subst h
  exacts [⟨q, .inl ⟨hyz, hF⟩⟩, ⟨q, .inr ⟨hyz, hF⟩⟩]

/-- Some piece starts moved to a given corner. -/
theorem exists_moved_corner (e : Fin D.numEdges) : ∃ q : Fin (cutPieces D' S).card,
    movedPoint D' F p m η (parent q) (start q) = D.tail e := by
  obtain ⟨q, ⟨-, h⟩ | ⟨-, h⟩⟩ := H.exists_corner_piece e
  exacts [⟨q, h⟩, ⟨_, (H.repair.moved_head q).trans h⟩]

variable {A : Fin (cutPieces D' S).card → Fin D.numEdges}
  (hA₁ : ∀ q, segment ℝ (movedPoint D' F p m η (parent q) (start q))
      (movedPoint D' F p m η (parent q) (stop q)) ⊆ segment ℝ (D.tail (A q)) (D.head (A q)))
  (hcr : ∀ c, A (H.repair.cuts.toIsCuts.overPiece (σ c)) = D.overEdge c ∧
    A (H.repair.cuts.toIsCuts.underPiece (σ c)) = D.underEdge c)
include hA₁ hcr

/-- **The end keeps the segments.**  The placement that followed differs from `g` and the first
placement by a map that fixes the corners and keeps every segment. -/
theorem keeps_of_followed (hA₂ : ∀ q, ∀ y ∈ Icc (start q) (stop q),
      F (point D' (parent q) y) ∈ segment ℝ (D.tail (A q)) (D.head (A q)))
    {k' kn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hf : IsFollowedBy (cutDiagram D' S H.repair.cuts.toIsCuts)
      (cutDiagram D' S H.repair.cuts.toIsCuts).tail
      (fun q => movedPoint D' F p m η (parent q) (start q)) k' kn) (e : Fin D.numEdges) :
    ((g.trans k').trans kn.symm) (D.tail e) = D.tail e ∧
      ((g.trans k').trans kn.symm) '' segment ℝ (D.tail e) (D.head e) =
        segment ℝ (D.tail e) (D.head e) := by
  revert e
  have hS := H.repair.cuts.toIsCuts
  set C := cutDiagram D' S hS with hC
  set T : Fin C.numEdges → ℝ × ℝ := fun q => movedPoint D' F p m η (parent q) (start q) with hTdef
  have hnext : ∀ q, T (C.succEdge q) = movedPoint D' F p m η (parent q) (stop q) :=
    H.repair.moved_head
  have hsub : ∀ q : Fin C.numEdges, segment ℝ (T q) (T (C.succEdge q)) ⊆
      segment ℝ (D.tail (A q)) (D.head (A q)) := fun q => (hnext q).symm ▸ hA₁ q
  -- where the placement that followed sends the pieces
  have hmem : ∀ q : Fin C.numEdges, ∀ y ∈ Icc (start q) (stop q),
      kn.symm (k' (point D' (parent q) y)) ∈ segment ℝ (T q) (T (C.succEdge q)) ∧
      (y = start q → kn.symm (k' (point D' (parent q) y)) = T q) ∧
      (y = stop q → kn.symm (k' (point D' (parent q) y)) = T (C.succEdge q)) := by
    intro q y hy
    obtain ⟨φ, hc, hm, h₀, h₁, he⟩ := hf q
    have hpt : ∀ u, lineMap (C.tail q) (C.tail (C.succEdge q)) u =
        point D' (parent q) (lineMap (start q) (stop q) u) := fun u => by
      rw [C.tail_succEdge q]
      exact lineMap_point (parent q) (start q) (stop q) u
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · have hl := (hS.piece_spec q).2.2.2.2.1
      rw [← segment_eq_Icc hl.le, segment_eq_image_lineMap] at hy
      obtain ⟨u, hu', rfl⟩ := hy
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc zero_le_one hc
        (show u ∈ Icc (φ 0) (φ 1) by rwa [h₀, h₁])
      rw [← hpt, ← he s hs, Homeomorph.symm_apply_apply, segment_eq_image_lineMap]
      exact mem_image_of_mem _ hs
    · have := he 0 (left_mem_Icc.2 zero_le_one)
      rw [h₀, hpt, lineMap_apply_zero, lineMap_apply_zero] at this
      rw [h, ← this, Homeomorph.symm_apply_apply]
    · have := he 1 (right_mem_Icc.2 zero_le_one)
      rw [h₁, hpt, lineMap_apply_one, lineMap_apply_one] at this
      rw [h, ← this, Homeomorph.symm_apply_apply]
  set G := (g.trans k').trans kn.symm with hGdef
  have hGg : ∀ x, G x = kn.symm (k' (g x)) := fun x => rfl
  have hon : ∀ {z : ℝ × ℝ} {e : Fin D.numEdges}, z ∈ segment ℝ (D.tail e) (D.head e) →
      ∃ (q : Fin C.numEdges) (y : ℝ), y ∈ Icc (start q) (stop q) ∧
        point D' (parent q) y = g z := fun {z e} hz => by
    obtain ⟨e', he'⟩ := mem_iUnion.1 (H.map_mem hz)
    obtain ⟨y, hy, hyz⟩ := mem_segment_iff.1 he'
    obtain ⟨q, rfl, hq⟩ := exists_piece hS e' hy
    exact ⟨q, y, hq, hyz⟩
  have hfix : ∀ e, G (D.tail e) = D.tail e := fun e => by
    obtain ⟨q, ⟨he, hF⟩ | ⟨he, hF⟩⟩ := H.exists_corner_piece e
    · obtain ⟨-, h₀, -⟩ := hmem q (start q) (left_mem_Icc.2 (hS.piece_spec q).2.2.2.2.1.le)
      rw [hGg, ← he, h₀ rfl]
      exact hF
    · obtain ⟨-, -, h₁⟩ := hmem q (stop q) (right_mem_Icc.2 (hS.piece_spec q).2.2.2.2.1.le)
      rw [hGg, ← he, h₁ rfl]
      exact (hnext q).trans hF
  have hcross : ∀ c, G (crossPt D c) = crossPt D c := fun c => by
    have hX : point D' (D'.underEdge (σ c)) (underParam D' (σ c)) = crossPt D' (σ c) :=
      (point_overParam _).symm
    refine eq_crossPt ?_ ?_ <;> rw [hGg, H.map_crossPt]
    · have := (hmem _ _ (Ioo_subset_Icc_self (hS.overParam_mem_Ioo (σ c)))).1
      rw [hS.parent_overPiece] at this
      exact (hcr c).1 ▸ hsub _ this
    · have := (hmem _ _ (Ioo_subset_Icc_self (hS.underParam_mem_Ioo (σ c)))).1
      rw [hS.parent_underPiece, hX] at this
      exact (hcr c).2 ▸ hsub _ this
  have hGsub : ∀ e, ∀ z ∈ segment ℝ (D.tail e) (D.head e),
      G z ∈ segment ℝ (D.tail e) (D.head e) := by
    intro e z hz
    by_cases ht : ∃ b, z = D.tail b
    · obtain ⟨b, rfl⟩ := ht
      rwa [(hfix b)]
    by_cases hc : ∃ c, z = crossPt D c
    · obtain ⟨c, rfl⟩ := hc
      rwa [hcross c]
    obtain ⟨q, y, hy, he⟩ := hon hz
    have hAe : A q = e := by
      by_contra hne
      obtain ⟨a, haI, hae⟩ := mem_segment_iff.1 (hA₂ q y hy)
      obtain ⟨b, hbI, hbe⟩ := mem_segment_iff.1 ((H.keeps e).subset (mem_image_of_mem (F ∘ g) hz))
      have hFz : ∀ w, g w ∈ diagramSupport D' → F (g z) = F (g w) → z = w := fun w hw h =>
        g.injective (H.repair.germs.injective (H.map_mem hz) hw h)
      have hab : point D (A q) a = point D e b := hae.trans ((congrArg F he).trans hbe.symm)
      rcases point_eq_cases hne haI hbI hab with
        ⟨-, h | h⟩ | ⟨c, ⟨-, e₂, -, e₄⟩ | ⟨-, e₂, -, e₄⟩⟩ <;>
        rw [Function.comp_apply] at hbe
      · rw [h, point_zero, ← H.fixed e] at hbe
        exact ht ⟨e, hFz _ (H.map_mem (left_mem_segment ℝ _ (D.head e))) hbe.symm⟩
      · rw [h, point_one, ← D.tail_succEdge, ← H.fixed (D.succEdge e)] at hbe
        exact ht ⟨_, hFz _ (H.map_mem (left_mem_segment ℝ _ (D.head _))) hbe.symm⟩
      all_goals
        refine hc ⟨c, hFz _ (H.map_mem (crossPt_mem c).1) (hbe.symm.trans ?_)⟩
        rw [H.map_crossPt, H.apply_crossPt, e₂, e₄]
      · exact (point_overParam c).symm
      · rfl
    rw [hGg, ← he]
    exact hAe ▸ hsub _ (hmem q y hy).1
  intro e
  refine ⟨hfix e, Subset.antisymm (image_subset_iff.2 (hGsub e)) fun z hz => ?_⟩
  set d := D.head e - D.tail e with hdir
  have hd0 : d.1 * d.1 + d.2 * d.2 ≠ 0 := fun h => D.tail_ne_head e (sub_eq_zero.1
    (Prod.ext (mul_self_eq_zero.1 (by linarith [mul_self_nonneg d.1, mul_self_nonneg d.2]))
      (mul_self_eq_zero.1 (by linarith [mul_self_nonneg d.1, mul_self_nonneg d.2])) :
        d = 0)).symm
  set f : ℝ × ℝ → ℝ := fun w => ((w.1 - (D.tail e).1) * d.1 + (w.2 - (D.tail e).2) * d.2) /
    (d.1 * d.1 + d.2 * d.2) with hfdef
  have hfp : ∀ s, f (point D e s) = s := fun s => by
    simp only [hfdef, point_eq, ← hdir, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, add_sub_cancel_left]
    rw [div_eq_iff hd0]
    ring
  obtain ⟨y, hy, rfl⟩ := mem_segment_iff.1 hz
  have hcont : Continuous fun u => f (G (point D e u)) := by
    simp only [hfdef, point_eq]
    fun_prop
  have hends : f (G (point D e 0)) = 0 ∧ f (G (point D e 1)) = 1 := by
    rw [point_zero, point_one, (hfix e), ← D.tail_succEdge, (hfix _),
      D.tail_succEdge, ← point_zero e, ← point_one e, hfp, hfp]
    exact ⟨rfl, rfl⟩
  obtain ⟨u, hu', hfu⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show y ∈ Icc _ _ by rw [hends.1, hends.2]; exact hy)
  obtain ⟨y', -, hy'⟩ := mem_segment_iff.1 (hGsub e _ (mem_segment_iff.2 ⟨u, hu', rfl⟩))
  refine ⟨point D e u, mem_segment_iff.2 ⟨u, hu', rfl⟩, ?_⟩
  simp only [← hy', hfp] at hfu
  rw [← hy', hfu]

/-- **The subdivided short cut.**  When the moved pieces run forwards on their segments, they
subdivide a cut of the first diagram that shortens the crossing segments. -/
theorem exists_isShort_subdivision
    (hpos : ∀ q, ∃ t : ℝ, 0 < t ∧ movedPoint D' F p m η (parent q) (stop q) -
      movedPoint D' F p m η (parent q) (start q) = t • (D.head (A q) - D.tail (A q))) :
    ∃ S₀, ∃ hS₀ : IsShort D S₀, ∃ P, IsSegmentSubdivision (cutDiagram D S₀ hS₀.toIsCuts)
      (reposition (cutDiagram D' S H.repair.cuts.toIsCuts) _ H.repair.isPosition) P σ := by
  have hS := H.repair.cuts.toIsCuts
  set C := cutDiagram D' S hS with hC
  set T : Fin C.numEdges → ℝ × ℝ := fun q => movedPoint D' F p m η (parent q) (start q) with hTdef
  have hρ := H.repair.ρ_pos
  have η0 := H.repair.radii.η_pos
  have hnext : ∀ q, T (C.succEdge q) = movedPoint D' F p m η (parent q) (stop q) :=
    H.repair.moved_head
  have hsub : ∀ q : Fin C.numEdges, segment ℝ (T q) (T (C.succEdge q)) ⊆
      segment ℝ (D.tail (A q)) (D.head (A q)) := fun q => (hnext q).symm ▸ hA₁ q
  have hpos' : ∀ q : Fin C.numEdges, ∃ t : ℝ, 0 < t ∧
      T (C.succEdge q) - T q = t • (D.head (A q) - D.tail (A q)) := fun q => by
    rw [hnext]
    exact hpos q
  have hdir : ∀ c, ∃ γ τ : ℝ, (0 < γ ∧ 0 < τ) ∧
      (T (hS.overPiece (σ c)) = point D (D.overEdge c) (overParam D c - ρ * γ) ∧
        T (C.succEdge (hS.overPiece (σ c))) = point D (D.overEdge c) (overParam D c + ρ * γ)) ∧
      (T (hS.underPiece (σ c)) = point D (D.underEdge c) (underParam D c - η * τ) ∧
        T (C.succEdge (hS.underPiece (σ c))) = point D (D.underEdge c) (underParam D c + η * τ)) ∧
      (0 < overParam D c - ρ * γ ∧ overParam D c + ρ * γ < 1) ∧
      (0 < underParam D c - η * τ ∧ underParam D c + η * τ < 1) := fun c => by
    obtain ⟨⟨o₁, o₂⟩, u₁, u₂⟩ := H.repair.ends_eq (σ c)
    obtain ⟨γ, -, hv⟩ := H.exists_over c
    obtain ⟨τ, hw, -, hI, hI'⟩ := H.exists_mid c
    have hX : crossPt D c = point D (D.underEdge c) (underParam D c) := point_overParam c
    have ho : ∀ z : ℝ, crossPt D c + z • v (σ c) =
        point D (D.overEdge c) (overParam D c + z * γ) := fun z => by
      rw [crossPt, hv, point_eq, point_eq]
      module
    have hu' : ∀ z : ℝ, crossPt D c + z • mid p m (σ c) =
        point D (D.underEdge c) (underParam D c + z * τ) := fun z => by
      rw [hX, hw, point_eq, point_eq]
      module
    rw [H.apply_crossPt, ho] at o₁ o₂
    rw [H.apply_crossPt, hu'] at u₁ u₂
    rw [neg_mul, ← sub_eq_add_neg] at o₁ u₁
    obtain ⟨t, ht, het⟩ := hpos' (hS.overPiece (σ c))
    have het := (congr_arg₂ (· - ·) ((hnext _).trans o₂) o₁).symm.trans het
    simp only [(hcr c).1, point_eq, add_sub_add_left_eq_sub, ← sub_smul] at het
    have hγ := smul_left_injective ℝ (sub_ne_zero.2 (D.tail_ne_head _).symm) het
    obtain ⟨t', ht', het'⟩ := hpos' (hS.underPiece (σ c))
    have het' := (congr_arg₂ (· - ·) ((hnext _).trans u₂) u₁).symm.trans het'
    simp only [(hcr c).2, point_eq, add_sub_add_left_eq_sub, ← sub_smul] at het'
    have hτ := smul_left_injective ℝ (sub_ne_zero.2 (D.tail_ne_head _).symm) het'
    have hγ0 : 0 < γ := by nlinarith
    refine ⟨γ, τ, ⟨hγ0, by nlinarith⟩, ⟨o₁, (hnext _).trans o₂⟩, ⟨u₁, (hnext _).trans u₂⟩, ?_,
      hI'.1, hI.2⟩
    have hseg := hsub (hS.overPiece (σ c))
    rw [(hcr c).1] at hseg
    obtain ⟨s₁, hs₁, e₁⟩ := mem_segment_iff.1 (hseg (left_mem_segment ℝ _ _))
    obtain ⟨s₂, hs₂, e₂⟩ := mem_segment_iff.1 (hseg (right_mem_segment ℝ _ _))
    obtain rfl := point_injective _ (e₁.trans o₁)
    obtain rfl := point_injective _ (e₂.trans ((hnext _).trans o₂))
    refine ⟨lt_of_le_of_ne hs₁.1 fun h => ?_, lt_of_le_of_ne hs₂.2 fun h => ?_⟩
    · refine H.over_end_ne_tail c (ε := -ρ) (by rw [abs_neg, abs_of_pos hρ]) (D.overEdge c) ?_
      rw [ho, neg_mul, ← sub_eq_add_neg, ← h, point_zero]
    · refine H.over_end_ne_tail c (ε := ρ) (abs_of_pos hρ) (D.succEdge (D.overEdge c)) ?_
      rw [ho, h, point_one, D.tail_succEdge]
  choose γ τ hpos₂ hTo hTu hbo hbu using hdir
  -- the short cuts
  obtain ⟨S₀, hS₀, hS₀e⟩ := exists_isShort D (a := fun c => overParam D c - ρ * γ c)
    (b := fun c => overParam D c + ρ * γ c) (a' := fun c => underParam D c - η * τ c)
    (b' := fun c => underParam D c + η * τ c)
    (fun c => ⟨(hbo c).1, by nlinarith [(hpos₂ c).1], by nlinarith [(hpos₂ c).1], (hbo c).2⟩)
    (fun c => ⟨(hbu c).1, by nlinarith [(hpos₂ c).2], by nlinarith [(hpos₂ c).2], (hbu c).2⟩)
  have hmarks : ∀ e, ∀ y ∈ S₀ e, ∃ q : Fin C.numEdges, T q = point D e y := by
    intro e y hy
    have h0 : ∃ q : Fin C.numEdges, T q = point D e 0 := by
      rw [point_zero]
      exact H.exists_moved_corner e
    have h1 : ∃ q : Fin C.numEdges, T q = point D e 1 := by
      rw [point_one, ← D.tail_succEdge]
      exact H.exists_moved_corner _
    by_cases hplain : D.IsPlain e
    · rw [hS₀.plain e hplain] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hplain
    obtain ⟨c, hc | hc⟩ := hplain <;> subst hc
    · rw [(hS₀e c).1] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [h0, ⟨_, (hTo c).1⟩, ⟨_, (hTo c).2⟩, h1]
    · rw [(hS₀e c).2] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [h0, ⟨_, (hTu c).1⟩, ⟨_, (hTu c).2⟩, h1]
  exact ⟨S₀, hS₀, exists_isSegmentSubdivision (E := reposition C T H.repair.isPosition)
    hS₀.toIsCuts A hsub hpos' hmarks σ
    (fun c => by
      obtain ⟨b₁, b₂⟩ := hS₀.toIsCuts.overPiece_of_eq (hbo c).1.le
        (by nlinarith [(hpos₂ c).1]) (by nlinarith [(hpos₂ c).1]) (hbo c).2.le (hS₀e c).1
      rw [b₁, b₂]
      exact ⟨(hcr c).1, hTo c⟩)
    fun c => by
      obtain ⟨b₁, b₂⟩ := hS₀.toIsCuts.underPiece_of_eq (hbu c).1.le
        (by nlinarith [(hpos₂ c).2]) (by nlinarith [(hpos₂ c).2]) (hbu c).2.le (hS₀e c).2
      rw [b₁, b₂]
      exact ⟨(hcr c).2, hTu c⟩⟩

omit hA₁ hcr in
/-- **The end.**  The drawing that followed to the last stage is joined to a short cut of the first
drawing. -/
theorem exists_isJoined_end {k k' kn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : D.IsUncoloured)
    (hA : CrossingsApart D) (hd : Draws D L k) (hgk : ∀ x, k' (g x) = k x)
    (hf : IsFollowedBy (cutDiagram D' S H.repair.cuts.toIsCuts)
      (cutDiagram D' S H.repair.cuts.toIsCuts).tail
      (fun q => movedPoint D' F p m η (parent q) (start q)) k' kn)
    {hu : (reposition (cutDiagram D' S H.repair.cuts.toIsCuts) _ H.repair.isPosition).IsUncoloured}
    {ha : CrossingsApart (reposition (cutDiagram D' S H.repair.cuts.toIsCuts) _
      H.repair.isPosition)}
    (hdn : Draws (reposition (cutDiagram D' S H.repair.cuts.toIsCuts) _ H.repair.isPosition)
      L kn) :
    ∃ S₀, ∃ hS₀ : IsShort D S₀, Drawing.IsJoined N ⟨_, kn, hu, ha, hdn⟩
      (⟨cutDiagram D S₀ hS₀.toIsCuts, k, isUncoloured_cutDiagram hD,
        crossingsApart_cutDiagram hA, draws_cutDiagram _ hd⟩ : Drawing L) := by
  obtain ⟨A, hA₁, hA₂, hcr⟩ := H.exists_parents
  set G := (g.trans k').trans kn.symm with hGdef
  have hG := H.keeps_of_followed hA₁ hcr hA₂ hf
  have hG' : ∀ e, G.symm (D.tail e) = D.tail e ∧
      G.symm '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e) := fun e =>
    ⟨G.symm_apply_eq.2 (hG e).1.symm, (congrArg (G.symm '' ·) (hG e).2.symm).trans
      ((image_image _ _ _).trans
        ((image_congr fun x _ => G.symm_apply_apply x).trans (image_id' _)))⟩
  have hkn : ∀ x, G.symm.trans k x = kn x := fun x =>
    (hgk _).symm.trans ((congrArg k' (g.apply_symm_apply _)).trans (k'.apply_symm_apply _))
  have hdD : Draws D L kn := draws_of_stretch hd hdn.1 fun e => by
    rw [show kn.trans k.symm = G.symm from
      Homeomorph.ext fun x => k.symm_apply_eq.2 (hkn x).symm]
    exact hG' e
  obtain ⟨S₀, hS₀, P, hP⟩ := H.exists_isShort_subdivision hA₁ hcr fun q => by
    rw [← H.repair.moved_head q]
    exact exists_pos_smul_of_draws hdn hdD
      (E := reposition (cutDiagram D' S H.repair.cuts.toIsCuts) _ H.repair.isPosition) (q := q)
      (by
        have h := hA₁ q
        rw [← H.repair.moved_head q] at h
        exact h)
  have hdG : Draws D L (G.symm.trans k) := by
    rwa [show G.symm.trans k = kn from Homeomorph.ext hkn]
  refine ⟨S₀, hS₀, ((isJoined_of_subdivision (hu := isUncoloured_cutDiagram hD)
    (ha := crossingsApart_cutDiagram hA) (hd := draws_cutDiagram hS₀.toIsCuts hdD) hP).symm.trans
    ((Drawing.isJoined_of_eqOn (hd' := draws_cutDiagram hS₀.toIsCuts hdG)
      fun x _ => (hkn x).symm).trans ?_))⟩
  exact (isJoined_of_stretch (isCarriedInto_cut hS₀.toIsCuts k) hd G.symm hG').symm

end IsFinalStage

end FloerLinks.SameLink
