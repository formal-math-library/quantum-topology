/-
Standard walls at the levels of the collars over ends without inner segments.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.Fans
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamJunction

/-!
# The levels of the collars over outer ends

Over an end of segments that all leave the disc, at the height where two layers meet, there are
two glued stars of walls.

## Main results

* `FloerLinks.TangleMaps.WallFrame.layerSteps_eq_single`: one step in each layer.
* `FloerLinks.TangleMaps.WallFrame.junction_laws`: the two laws of a foam at such a point.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'} {ε ε' : ℝ}

/-- The points of a cell are the two of its step and the centre. -/
theorem range_cellVertex (c : FanCell U W ε ε') :
    range (cellVertex U W ε ε' c) = {c.2.1.1, c.2.1.2, cellVertex U W ε ε' c 2} := by
  refine (range_subset_iff.2 fun k => ?_).antisymm ?_
  · fin_cases k
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rintro x (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, mem_range_self 2]

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- Over an end without inner segments each layer has one step. -/
theorem layerSteps_eq_single {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (hnone : p ∈ U → innerAt U Γ p = ∅) (l : Fin 3) :
    layerSteps (localPieces U W) ε ε' p l =
      {(wallLevel ε ε' l.castSucc, wallLevel ε ε' l.succ)} := by
  have hp : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 he with rfl | rfl
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  fin_cases l
  · rfl
  · ext z
    simp [layerSteps, rimSteps, wallLevel, h.pieceSteps_eq_empty hp hout hnone]
  · rfl

/-- A cell at a level over an end where its layer has one step: it has the centre and beside it
the far end at that level or the end at the other level. -/
theorem range_cell_at_level (c : FanCell U W ε ε') {p : ℝ × ℝ} {z : ℝ}
    (hc : (p, z) ∈ range (cellVertex U W ε ε' c)) (hp : p ≠ Γ.segmentMiddle c.1.1.1)
    (hz : z = wallLevel ε ε' c.1.2.castSucc ∨ z = wallLevel ε ε' c.1.2.succ)
    (hsteps : layerSteps (localPieces U W) ε ε' p c.1.2 =
      {(wallLevel ε ε' c.1.2.castSucc, wallLevel ε ε' c.1.2.succ)}) :
    ∃ he : Γ.tail c.1.1.1 = p ∨ Γ.head c.1.1.1 = p,
      range (cellVertex U W ε ε' c) = {(p, z), cellVertex U W ε ε' c 2,
          (Γ.farEnd ⟨c.1.1.1, he⟩, z)} ∨
        range (cellVertex U W ε ε' c) = {(p, z), cellVertex U W ε ε' c 2,
          (p, wallLevel ε ε' c.1.2.castSucc + wallLevel ε ε' c.1.2.succ - z)} := by
  classical
  have hlt := h.wallLevel_lt c.1.2
  rw [range_cellVertex] at hc ⊢
  have hC : (p, z) ≠ cellVertex U W ε ε' c 2 := fun q => hp (congrArg Prod.fst q)
  generalize cellVertex U W ε ε' c 2 = C at hc hC ⊢
  obtain ⟨⟨⟨e, he⟩, l⟩, σ, hσ⟩ := c
  dsimp only at *
  set lo := wallLevel ε ε' l.castSucc
  set hi := wallLevel ε ε' l.succ
  simp only [mem_insert_iff, mem_singleton_iff, hC, or_false] at hc
  have far : ∀ (q : Γ.tail e = p ∨ Γ.head e = p),
      (Γ.tail e = p → Γ.farEnd ⟨e, q⟩ = Γ.head e) ∧
        (Γ.head e = p → Γ.farEnd ⟨e, q⟩ = Γ.tail e) := fun q =>
    ⟨fun q' => by simp [PlaneWeb.farEnd, q'], fun q' => by
      simp [PlaneWeb.farEnd, show Γ.tail e ≠ p from fun q'' => Γ.tail_ne_head e (q''.trans q'.symm)]⟩
  rcases IsLayer.side_cases hσ with rfl | rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
    simp only [Prod.mk.injEq] at hc
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inr rfl, Or.inl (by rw [(far _).2 rfl]; ext x; simp; tauto)⟩
    · exact ⟨Or.inl rfl, Or.inl (by rw [(far _).1 rfl]; ext x; simp; tauto)⟩
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inl (by rw [(far _).1 rfl]; ext x; simp; tauto)⟩
    · exact ⟨Or.inr rfl, Or.inl (by rw [(far _).2 rfl]; ext x; simp; tauto)⟩
  all_goals
    have hq := hc.elim And.left And.left
    subst hq
    rw [hsteps, mem_singleton_iff] at hw
    subst hw
    dsimp only at hc ⊢
  · refine ⟨Or.inl rfl, Or.inr ?_⟩
    rcases hz with rfl | rfl
    · rw [add_sub_cancel_left]; ext x; simp; tauto
    · rw [add_sub_cancel_right]; ext x; simp; tauto
  · refine ⟨Or.inr rfl, Or.inr ?_⟩
    rcases hz with rfl | rfl
    · rw [add_sub_cancel_left]; ext x; simp; tauto
    · rw [add_sub_cancel_right]; ext x; simp; tauto

/-- **The two laws of a foam where two layers meet over an end without inner segments.** -/
theorem junction_laws
    {next : Fin (fanSize U W ε ε') × Fin 3 → Fin (fanSize U W ε ε') × Fin 3}
    (hR : IsRightHanded (fanVertex U W ε ε') next) {p : ℝ × ℝ} {e₀ : Fin Γ.numEdges}
    (he₀ : e₀ ∈ Γ.segmentsThrough p) (hout₀ : Γ.tail e₀ ∉ U ∨ Γ.head e₀ ∉ U)
    (hnone : p ∈ U → innerAt U Γ p = ∅) {l₀ l₁ : Fin 3} (hl : l₀.succ = l₁.castSucc) :
    IsInteriorLink (linkGraph (fanVertex U W ε ε') (p, wallLevel ε ε' l₁.castSucc)) ∧
      IsCompatibleAt (fanVertex U W ε ε') next (p, wallLevel ε ε' l₁.castSucc) := by
  classical
  set z := wallLevel ε ε' l₁.castSucc with hz
  have hz₀ : wallLevel ε ε' l₀.succ = z := by rw [hz, hl]
  let lyr : Bool → Fin 3 := fun s => cond s l₁ l₀
  let zt : Bool → ℝ := fun s => cond s (wallLevel ε ε' l₁.succ) (wallLevel ε ε' l₀.castSucc)
  let zm : Bool → ℝ := fun s =>
    (wallLevel ε ε' (lyr s).castSucc + wallLevel ε ε' (lyr s).succ) / 2
  have hlt₁ : z < zt true := h.wallLevel_lt l₁
  have hlt₀ : zt false < z := by rw [← hz₀]; exact h.wallLevel_lt l₀
  have hzm : zm false < z ∧ z < zm true := by
    constructor
    · show (_ + wallLevel ε ε' l₀.succ) / 2 < z
      rw [hz₀]
      change zt false < z at hlt₀
      simp only [zt, lyr, cond_false] at hlt₀ ⊢
      exact add_div_two_lt_right.2 hlt₀
    · show z < (z + _) / 2
      simp only [zt, lyr, cond_true] at hlt₁ ⊢
      exact left_lt_add_div_two.2 hlt₁
  have houtE : ∀ e : Γ.SegmentsAt p, Γ.tail e.1 ∉ U ∨ Γ.head e.1 ∉ U := fun e => by
    by_contra hb
    rw [not_or, not_not, not_not] at hb
    have hpU : p ∈ U := e.2.elim (fun q => q ▸ hb.1) fun q => q ▸ hb.2
    exact Finset.notMem_empty e.1 (hnone hpU ▸
      Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2 e.2, hb⟩)
  have hsteps := h.layerSteps_eq_single he₀ hout₀ hnone
  have hz₁ : wallLevel ε ε' l₁.castSucc = z := rfl
  -- the two triangles of a layer at a segment
  have hex : ∀ (s : Bool) (e : Γ.SegmentsAt p),
      (∃ c : FanCell U W ε ε', range (cellVertex U W ε ε' c) =
          {(p, z), (Γ.segmentMiddle e.1, zm s), (Γ.farEnd e, z)}) ∧
        ∃ c : FanCell U W ε ε', range (cellVertex U W ε ε' c) =
          {(p, z), (Γ.segmentMiddle e.1, zm s), (p, zt s)} := by
    intro s e
    constructor
    · cases s
      · refine ⟨⟨(⟨e.1, houtE e⟩, l₀), ((Γ.tail e.1, wallLevel ε ε' l₀.succ),
          (Γ.head e.1, wallLevel ε ε' l₀.succ)), Or.inl (Or.inl (Or.inr rfl))⟩, ?_⟩
        rw [range_cellVertex, cell_centre]
        simp only [hz₀, PlaneWeb.farEnd, zm, lyr, cond_false]
        ext x
        rcases e.2 with q | q
        · simp [q]; tauto
        · have : Γ.tail e.1 ≠ p := fun q' => Γ.tail_ne_head e.1 (q'.trans q.symm)
          simp [q, this]; tauto
      · refine ⟨⟨(⟨e.1, houtE e⟩, l₁), ((Γ.head e.1, z), (Γ.tail e.1, z)),
          Or.inl (Or.inl (Or.inl rfl))⟩, ?_⟩
        rw [range_cellVertex, cell_centre]
        simp only [hz₁, PlaneWeb.farEnd, zm, lyr, cond_true]
        ext x
        rcases e.2 with q | q
        · simp [q]; tauto
        · have : Γ.tail e.1 ≠ p := fun q' => Γ.tail_ne_head e.1 (q'.trans q.symm)
          simp [q, this]; tauto
    · rcases e.2 with q | q
      · refine ⟨⟨(⟨e.1, houtE e⟩, lyr s), ((Γ.tail e.1, wallLevel ε ε' (lyr s).castSucc),
          (Γ.tail e.1, wallLevel ε ε' (lyr s).succ)),
          Or.inl (Or.inr ⟨(_, _), by rw [q, hsteps]; rfl, rfl⟩)⟩, ?_⟩
        rw [range_cellVertex, cell_centre]
        dsimp only
        rw [q]
        ext x
        cases s <;> simp [zm, zt, lyr, hz₀, hz₁] <;> tauto
      · refine ⟨⟨(⟨e.1, houtE e⟩, lyr s), ((Γ.head e.1, wallLevel ε ε' (lyr s).succ),
          (Γ.head e.1, wallLevel ε ε' (lyr s).castSucc)),
          Or.inr ⟨(_, _), by rw [q, hsteps]; rfl, rfl⟩⟩, ?_⟩
        rw [range_cellVertex, cell_centre]
        dsimp only
        rw [q]
        ext x
        cases s <;> simp [zm, zt, lyr, hz₀, hz₁] <;> tauto
  choose ct hct using fun s e => (hex s e).1
  choose cs hcs using fun s e => (hex s e).2
  refine vertical_junction_laws hR Γ ⟨⟨e₀, PlaneWeb.mem_segmentsThrough.1 he₀⟩⟩ zt zm
    (fun _ e => Γ.segmentMiddle e.1) (fun _ e => ⟨1 / 2, by norm_num, ?_⟩) (Or.inl ⟨hlt₁, hlt₀⟩)
    (top := fun s e => fanIndex U W ε ε' (.inr (ct s e)))
    (side := fun s e => fanIndex U W ε ε' (.inr (cs s e))) ?_
  · simp only [PlaneWeb.segmentMiddle, PlaneWeb.farEnd]
    rcases e.2 with q | q
    · simp only [q, if_true]; module
    · have : Γ.tail e.1 ≠ p := fun q' => Γ.tail_ne_head e.1 (q'.trans q.symm)
      simp only [q, this, if_false]; module
  have hp : ∀ g : Fin Γ.numEdges, p ≠ Γ.segmentMiddle g := fun g e => by
    have hmid : p ∈ segment ℝ (Γ.tail g) (Γ.head g) :=
      e ▸ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
    obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne g
    by_cases hg : g = e₀
    · subst hg
      exact (PlaneWeb.mem_segmentsThrough.1 he₀).elim (fun q => g₁ (e.symm.trans q.symm))
        fun q => g₂ (e.symm.trans q.symm)
    · have hp₀ : p ∈ segment ℝ (Γ.tail e₀) (Γ.head e₀) := by
        rcases PlaneWeb.mem_segmentsThrough.1 he₀ with q | q <;> rw [← q]
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      exact (Γ.meet g e₀ hg ⟨hmid, hp₀⟩).1.elim (fun q => g₁ (e.symm.trans q))
        fun q => g₂ (e.symm.trans q)
  refine ⟨h.fan_vertex_injective, ?_, ?_, fun s e => ?_, fun s e => ?_, fun t ht => ?_⟩
  · rintro (s | e | ⟨s, e⟩) (s' | e' | ⟨s', e'⟩) q <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at q
    · cases s <;> cases s' <;> first | rfl | (exfalso; linarith [q.2, hlt₀, hlt₁])
    · exact absurd q.1.symm (Γ.farEnd_ne e')
    · exact absurd q.1 (hp _)
    · exact absurd q.1 (Γ.farEnd_ne e)
    · rw [Γ.farEnd_injective q.1]
    · cases s' <;> exfalso <;> linarith [q.2, hzm.1, hzm.2]
    · exact absurd q.1.symm (hp _)
    · cases s <;> exfalso <;> linarith [q.2, hzm.1, hzm.2]
    · cases s <;> cases s' <;> first
        | exact congrArg (fun e => Sum.inr (Sum.inr (_, e)))
            (Subtype.ext (Γ.segmentMiddle_injective q.1))
        | (exfalso; linarith [q.2, hzm.1, hzm.2])
  · rintro (s | e | ⟨s, e⟩) q <;> simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at q
    · cases s <;> linarith [q.2, hlt₀, hlt₁]
    · exact Γ.farEnd_ne e q.1
    · exact hp _ q.1.symm
  · rw [fanVertex_index]; exact hct s e
  · rw [fanVertex_index]; exact hcs s e
  -- every triangle at the point is one of these
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨d, rfl⟩ <;> rw [fanVertex_index] at ht
  · obtain ⟨i, hi⟩ := ht
    change W.vertex u.1 i = (p, z) at hi
    have hpU : p ∈ U := (show (W.vertex u.1 i).1 = p from congrArg Prod.fst hi) ▸ u.2 i
    have hseg : p ∈ segment ℝ (Γ.tail e₀) (Γ.head e₀) := by
      rcases PlaneWeb.mem_segmentsThrough.1 he₀ with q | q <;> rw [← q]
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    exact absurd (congrArg Prod.fst hi) (h.fst_ne_of_isLocal hpU (mem_iUnion.2 ⟨e₀, hseg⟩)
      (h.isArcEnd.notMem_interior hout₀ hseg) (hnone hpU) u.2 i)
  change (p, z) ∈ range (cellVertex U W ε ε' d) at ht
  obtain ⟨⟨⟨e, he⟩, l⟩, σ, hσ⟩ := d
  have hc := (h.cell_mem_box ⟨(⟨e, he⟩, l), σ, hσ⟩ (subset_convexHull ℝ _ ht)).2
  dsimp only at hc
  have hlay : l = l₀ ∧ z = wallLevel ε ε' l.succ ∨ l = l₁ ∧ z = wallLevel ε ε' l.castSucc := by
    have hval : (l₁ : ℕ) = l₀ + 1 := by
      have := congrArg Fin.val hl
      simpa using this.symm
    rcases lt_trichotomy l l₀ with hlt | rfl | hlt
    · linarith [hc.2, h.wallLevel_mono hlt, h.wallLevel_lt l₀, hz₀]
    · exact Or.inl ⟨rfl, hz₀.symm⟩
    rcases lt_trichotomy l l₁ with hlt' | rfl | hlt'
    · exfalso; omega
    · exact Or.inr ⟨rfl, rfl⟩
    · linarith [hc.1, h.wallLevel_mono hlt', h.wallLevel_lt l₁, hz₁]
  have hd : p ≠ Γ.segmentMiddle e := hp e
  have hsl : z = wallLevel ε ε' l.castSucc ∨ z = wallLevel ε ε' l.succ :=
    hlay.elim (fun q => Or.inr q.2) fun q => Or.inl q.2
  obtain ⟨hpe, hr⟩ := h.range_cell_at_level ⟨(⟨e, he⟩, l), σ, hσ⟩ ht hd hsl (hsteps l)
  set E : Γ.SegmentsAt p := ⟨e, hpe⟩
  obtain ⟨s, hls, hzs⟩ : ∃ s, lyr s = l ∧
      zt s = wallLevel ε ε' l.castSucc + wallLevel ε ε' l.succ - z := by
    rcases hlay with ⟨rfl, q⟩ | ⟨rfl, q⟩
    · exact ⟨false, rfl, by rw [← q, add_sub_cancel_right]; rfl⟩
    · exact ⟨true, rfl, by rw [← q, add_sub_cancel_left]; rfl⟩
  refine ⟨s, E, hr.imp (fun q => ?_) fun q => ?_⟩
  · exact congrArg (fun c => fanIndex U W ε ε' (.inr c))
      (h.cell_eq_of_range (q.trans (by rw [hct, cell_centre]; simp only [zm, hls, E])))
  · exact congrArg (fun c => fanIndex U W ε ε' (.inr c))
      (h.cell_eq_of_range (q.trans (by rw [hcs, cell_centre]; simp only [zm, hls, hzs, E])))

end WallFrame

end FloerLinks.TangleMaps

end
