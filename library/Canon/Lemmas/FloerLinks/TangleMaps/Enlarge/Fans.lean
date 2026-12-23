/-
The piece in a disc with standard walls outside.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Enlarge.FanCells
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Mathlib.Data.Fintype.EquivFin

/-!
# A piece with standard walls

The triangles of a foam over a disc, and over every segment that leaves the disc the fans of its
three rectangles, make a triangulation in space.

## Main definitions

* `FloerLinks.TangleMaps.fanVertex`: the triangles.
* `FloerLinks.TangleMaps.fanLabel`: their thicknesses.
* `FloerLinks.TangleMaps.uprightSteps`: the steps of the whole upright line over an end.

## Main results

* `FloerLinks.TangleMaps.WallFrame.fan_inter`: the triangles meet properly.
* `FloerLinks.TangleMaps.WallFrame.exists_end_of_mem`: the piece meets the fans over ends.
-/

noncomputable section

open GlFoam GlFoam.Triangulation FoamCat Set FloerLinks.OneLine

namespace FloerLinks.TangleMaps

variable {Γ Γ' : PlaneWeb} (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (ε ε' : ℝ)

/-- The steps of the whole upright line over a point. -/
def uprightSteps (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  ⋃ l, layerSteps (localPieces U W) ε ε' p l

/-- A step of the rim of a rectangle over a segment that leaves the set. -/
abbrev FanCell : Type :=
  Σ x : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U} × Fin 3,
    ↥(wallSides (localPieces U W) ε ε' (Γ.tail x.1.1) (Γ.head x.1.1) x.2)

/-- The triangles of the piece with standard walls: those over the set and the cells. -/
abbrev FanIndex : Type :=
  {t : Fin W.numTriangles // IsLocal U W t} ⊕ FanCell U W ε ε'

/-- The steps over a point are finitely many. -/
theorem pieceSteps_finite (p : ℝ × ℝ) : (pieceSteps (localPieces U W) ε ε' p).Finite := by
  refine (Set.finite_range fun x : Fin W.numTriangles × Fin 3 × Fin 3 =>
    ((W.vertex x.1 x.2.1).2, (W.vertex x.1 x.2.2).2)).subset fun z hz => ?_
  obtain ⟨-, -, -, t, -, ⟨i, hi⟩, j, hj⟩ := WallFrame.mem_pieceSteps_iff.1 hz
  exact ⟨(t, i, j), by simp [hi, hj]⟩

/-- The rims have finitely many steps. -/
theorem wallSides_finite (a b : ℝ × ℝ) (l : Fin 3) :
    (wallSides (localPieces U W) ε ε' a b l).Finite := by
  have hrim : ∀ p, (rimSteps (localPieces U W) ε ε' p).Finite := fun p =>
    (pieceSteps_finite U W ε ε' p).union
      ((Set.finite_singleton (ε, 1 - ε')).subset fun _ hz => hz.1)
  have hsteps : ∀ p, (layerSteps (localPieces U W) ε ε' p l).Finite := fun p => by
    fin_cases l <;> simp [layerSteps, hrim p]
  exact ((Set.toFinite _).union ((hsteps a).image _)).union ((hsteps b).image _)

/-- The rims have finitely many steps. -/
instance (a b : ℝ × ℝ) (l : Fin 3) : Finite (wallSides (localPieces U W) ε ε' a b l) :=
  (wallSides_finite U W ε ε' a b l).to_subtype

/-- The triangles are finitely many. -/
instance : Fintype (FanIndex U W ε ε') := Fintype.ofFinite _

/-- The number of triangles. -/
abbrev fanSize : ℕ := Fintype.card (FanIndex U W ε ε')

/-- The numbering of the triangles. -/
def fanIndex : FanIndex U W ε ε' ≃ Fin (fanSize U W ε ε') := Fintype.equivFin _

/-- The vertices of a cell. -/
def cellVertex (c : FanCell U W ε ε') : Fin 3 → (ℝ × ℝ) × ℝ :=
  wallTriangle ε ε' (Γ.tail c.1.1.1) (Γ.head c.1.1.1) c.1.2 c.2

/-- The vertices of the triangles of the piece with standard walls. -/
def fanVertex (t : Fin (fanSize U W ε ε')) : Fin 3 → (ℝ × ℝ) × ℝ :=
  Sum.elim (fun t => W.vertex t.1) (cellVertex U W ε ε') ((fanIndex U W ε ε').symm t)

/-- The thicknesses of the triangles: those of the foam in the piece, of the segment outside. -/
def fanLabel (t : Fin (fanSize U W ε ε')) : ℕ :=
  Sum.elim (fun t => W.thickness (W.toFoam.facet t.1)) (fun c => Γ.thickness c.1.1.1)
    ((fanIndex U W ε ε').symm t)

variable {U W ε ε'}

/-- The triangle of a place has its vertices. -/
theorem fanVertex_index (i : FanIndex U W ε ε') :
    fanVertex U W ε ε' (fanIndex U W ε ε' i) =
      Sum.elim (fun t => W.vertex t.1) (cellVertex U W ε ε') i := by
  simp only [fanVertex, Equiv.symm_apply_apply]

/-- The triangle of a place has its thickness. -/
theorem fanLabel_index (i : FanIndex U W ε ε') :
    fanLabel U W ε ε' (fanIndex U W ε ε' i) =
      Sum.elim (fun t => W.thickness (W.toFoam.facet t.1)) (fun c => Γ.thickness c.1.1.1) i := by
  simp only [fanLabel, Equiv.symm_apply_apply]

/-- Every triangle is one of the piece or a cell. -/
theorem fanIndex_cases (t : Fin (fanSize U W ε ε')) :
    (∃ u, t = fanIndex U W ε ε' (.inl u)) ∨ ∃ c, t = fanIndex U W ε ε' (.inr c) := by
  obtain ⟨i, rfl⟩ := (fanIndex U W ε ε').surjective t
  rcases i with u | c
  exacts [Or.inl ⟨u, rfl⟩, Or.inr ⟨c, rfl⟩]

namespace WallFrame

variable (h : WallFrame U W ε ε')
include h

/-- The four levels rise. -/
theorem wallLevel_lt (l : Fin 3) : wallLevel ε ε' l.castSucc < wallLevel ε ε' l.succ := by
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  exacts [h.pos, h.room, show 1 - ε' < (1 : ℝ) by linarith [h.posTop]]

/-- The layers lie in the slab and are in order. -/
theorem wallLevel_mem (m : Fin 4) : wallLevel ε ε' m ∈ Icc (0 : ℝ) 1 := by
  have h₁ := h.pos
  have h₂ := h.posTop
  have h₃ := h.room
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  exacts [⟨le_rfl, zero_le_one⟩, ⟨h₁.le, show ε ≤ (1 : ℝ) by linarith⟩,
    ⟨show (0 : ℝ) ≤ 1 - ε' by linarith, show 1 - ε' ≤ (1 : ℝ) by linarith⟩, ⟨zero_le_one, le_rfl⟩]

/-- A layer ends below the next. -/
theorem wallLevel_mono {l m : Fin 3} (hlm : l < m) :
    wallLevel ε ε' l.succ ≤ wallLevel ε ε' m.castSucc := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (l = 0 ∧ m = 1) ∨ (l = 0 ∧ m = 2) ∨ (l = 1 ∧ m = 2) := by omega
  exacts [le_rfl, h.room.le, le_rfl]

/-- The steps in a layer over an end of a segment that leaves the set follow each other. -/
theorem layerSteps_isChain {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) (l : Fin 3) :
    IsStepChain (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ)
      (layerSteps (localPieces U W) ε ε' p l) := by
  have one : ∀ {u v : ℝ}, u < v → IsStepChain u v {(u, v)} := fun {u v} huv =>
    ⟨Set.finite_singleton _, fun z hz => by rw [mem_singleton_iff] at hz; subst hz; exact ⟨le_rfl, huv, le_rfl⟩,
      fun x hx => ⟨_, rfl, hx⟩, fun z hz w hw _ _ => (mem_singleton_iff.1 hz).trans hw.symm⟩
  fin_cases l
  · exact one h.pos
  · exact h.rimSteps_isChain he hout
  · exact one (show 1 - ε' < (1 : ℝ) by linarith [h.posTop])

/-- The steps of the whole upright line follow each other. -/
theorem uprightSteps_isChain {p : ℝ × ℝ} {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p)
    (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U) : IsStepChain 0 1 (uprightSteps U W ε ε' p) := by
  have hl := h.layerSteps_isChain he hout
  have mono : ∀ {l m : Fin 3}, l < m → wallLevel ε ε' l.succ ≤ wallLevel ε ε' m.castSucc :=
    h.wallLevel_mono
  refine ⟨Set.finite_iUnion fun l => (hl l).finite, fun z hz => ?_, fun x hx => ?_,
    fun z hz w hw h₁ h₂ => ?_⟩
  · obtain ⟨l, hzl⟩ := mem_iUnion.1 hz
    obtain ⟨a, b, c⟩ := (hl l).mem z hzl
    exact ⟨(h.wallLevel_mem _).1.trans a, b, c.trans (h.wallLevel_mem _).2⟩
  · obtain ⟨l, hxl⟩ : ∃ l : Fin 3, x ∈ Icc (wallLevel ε ε' l.castSucc) (wallLevel ε ε' l.succ) := by
      rcases le_total x ε with hxε | hxε
      · exact ⟨0, hx.1, hxε⟩
      rcases le_total x (1 - ε') with hxε' | hxε'
      · exact ⟨1, hxε, hxε'⟩
      · exact ⟨2, hxε', hx.2⟩
    obtain ⟨z, hz, hxz⟩ := (hl l).cover x hxl
    exact ⟨z, mem_iUnion.2 ⟨l, hz⟩, hxz⟩
  · obtain ⟨l, hzl⟩ := mem_iUnion.1 hz
    obtain ⟨m, hwm⟩ := mem_iUnion.1 hw
    rcases lt_trichotomy l m with hlt | rfl | hlt
    · linarith [((hl l).mem z hzl).2.2, mono hlt, ((hl m).mem w hwm).1]
    · exact (hl l).eq_of_overlap z hzl w hwm h₁ h₂
    · linarith [((hl m).mem w hwm).2.2, mono hlt, ((hl l).mem z hzl).1]

omit h in
/-- A segment starts and stops in the segments through its ends. -/
theorem self_mem_segmentsThrough (e : Fin Γ.numEdges) :
    e ∈ Γ.segmentsThrough (Γ.tail e) ∧ e ∈ Γ.segmentsThrough (Γ.head e) :=
  ⟨PlaneWeb.mem_segmentsThrough.2 (Or.inl rfl), PlaneWeb.mem_segmentsThrough.2 (Or.inr rfl)⟩

/-- Each layer over a segment that leaves the set is a rectangle with steps. -/
theorem isLayer (x : {e : Fin Γ.numEdges // Γ.tail e ∉ U ∨ Γ.head e ∉ U} × Fin 3) :
    IsLayer (Γ.tail x.1.1) (Γ.head x.1.1) (wallLevel ε ε' x.2.castSucc) (wallLevel ε ε' x.2.succ)
      (layerSteps (localPieces U W) ε ε' (Γ.tail x.1.1) x.2)
      (layerSteps (localPieces U W) ε ε' (Γ.head x.1.1) x.2) :=
  ⟨Γ.tail_ne_head _, h.wallLevel_lt _,
    h.layerSteps_isChain (self_mem_segmentsThrough _).1 x.1.2 _,
    h.layerSteps_isChain (self_mem_segmentsThrough _).2 x.1.2 _⟩

/-- A cell is over its segment and in its layer. -/
theorem cell_mem_box (c : FanCell U W ε ε') {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (cellVertex U W ε ε' c))) :
    x.1 ∈ segment ℝ (Γ.tail c.1.1.1) (Γ.head c.1.1.1) ∧
      x.2 ∈ Icc (wallLevel ε ε' c.1.2.castSucc) (wallLevel ε ε' c.1.2.succ) :=
  (h.isLayer c.1).mem_box c.2.2 hx

omit h in
/-- The centre of a cell. -/
theorem cell_centre (c : FanCell U W ε ε') :
    cellVertex U W ε ε' c 2 = (Γ.segmentMiddle c.1.1.1,
      (wallLevel ε ε' c.1.2.castSucc + wallLevel ε ε' c.1.2.succ) / 2) := rfl

/-- A cell has a vertex off the set. -/
theorem cell_not_local (c : FanCell U W ε ε') : ∃ k, (cellVertex U W ε ε' c k).1 ∉ U := by
  by_contra hall
  push Not at hall
  have hseg : ∀ k, (cellVertex U W ε ε' c k).1 ∈ segment ℝ (Γ.tail c.1.1.1) (Γ.head c.1.1.1) :=
    fun k => (h.cell_mem_box c (subset_convexHull ℝ _ (mem_range_self k))).1
  have e := eq_of_mem_outer h.strict h.rim c.1.1.2 (hseg 0) (hall 0) (hseg 2) (hall 2)
  obtain ⟨h₁, h₂⟩ := Γ.segmentMiddle_ne c.1.1.1
  rw [cell_centre] at e
  change (c.2.1.1).1 = Γ.segmentMiddle c.1.1.1 at e
  rcases ((h.isLayer c.1).side_ends c.2.2).1 with e' | e'
  · exact h₁ (e.symm.trans e')
  · exact h₂ (e.symm.trans e')

/-- A vertex of the piece over the end of an inner segment is at a level of the steps. -/
theorem exists_step_of_vertex {p : ℝ × ℝ} (hp : p ∈ U) {e : Fin Γ.numEdges}
    (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty) {t : Fin W.numTriangles} {i : Fin 3}
    (hi : (W.vertex t i).1 = p) :
    ∃ z ∈ uprightSteps U W ε ε' p, (W.vertex t i).2 = z.1 ∨ (W.vertex t i).2 = z.2 := by
  obtain ⟨u, a, b, hu, ha, hb, hab, hmem⟩ := h.exists_local_upright hp he hout hin
    (z := (W.vertex t i).2) (W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩))
  refine ⟨((W.vertex u a).2, (W.vertex u b).2), ?_, ?_⟩
  · refine mem_iUnion.2 ?_
    rcases h.upright_cases hp he hout hin hu ha hb hab with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | hz
    · exact ⟨0, by simp [layerSteps, e₁, e₂]⟩
    · exact ⟨2, by simp [layerSteps, e₁, e₂]⟩
    · exact ⟨1, Or.inl hz⟩
  · by_contra hne
    rw [not_or] at hne
    set s := ((W.vertex t i).2 - (W.vertex u a).2) / ((W.vertex u b).2 - (W.vertex u a).2) with hs
    have hab' : a ≠ b := fun e' => lt_irrefl _ (e' ▸ hab)
    obtain ⟨⟨m, hm⟩, n, hn⟩ := mem_range_of_mem_side (t := u) (t' := t) hab' (s := s)
      ⟨div_pos (sub_pos.2 (lt_of_le_of_ne hmem.1 (Ne.symm hne.1))) (sub_pos.2 hab),
        (div_lt_one (sub_pos.2 hab)).2 (by linarith [lt_of_le_of_ne hmem.2 hne.2])⟩ (by
          convert subset_convexHull ℝ _ (mem_range_self (f := W.vertex t) i) using 1
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, Prod.smul_fst, ha, hb, hi]; module
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hs]
            field_simp [(sub_pos.2 hab).ne']
            ring)
    have hmn : m ≠ n := fun e' => hab.ne (by rw [← hm, ← hn, e'])
    have him : i ≠ m := fun e' => hne.1 (by rw [e', hm])
    have hin' : i ≠ n := fun e' => hne.2 (by rw [e', hn])
    exact third_fst_ne hmn him.symm hin'.symm (by rw [hm, ha]) (by rw [hn, hb]) hi

/-- **The piece meets a cell only over the end of an inner segment.** -/
theorem exists_end_of_mem {t : Fin W.numTriangles} (ht : IsLocal U W t) (c : FanCell U W ε ε')
    {x : (ℝ × ℝ) × ℝ} (hx : x ∈ convexHull ℝ (range (W.vertex t)))
    (hx' : x ∈ convexHull ℝ (range (cellVertex U W ε ε' c))) :
    x.1 ∈ U ∧ c.1.1.1 ∈ Γ.segmentsThrough x.1 ∧ (innerAt U Γ x.1).Nonempty ∧
      x ∈ convexHull ℝ (range (W.vertex t) ∩ Prod.fst ⁻¹' {x.1}) := by
  classical
  obtain ⟨hseg, -⟩ := h.cell_mem_box c hx'
  have hxU : x.1 ∈ U := convexHull_min (t := Prod.fst ⁻¹' U) (range_subset_iff.2 ht)
    (h.strict.convex.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx
  have hint := h.isArcEnd.notMem_interior c.1.1.2 hseg
  -- the rim point is extreme
  have hface : x ∈ convexHull ℝ (range (W.vertex t) ∩ Prod.fst ⁻¹' {x.1}) := by
    obtain ⟨w, hw₀, hw₁, hwx⟩ := (Trace.mem_hull_iff t _).1 hx
    simp only [Trace.comb] at hwx
    have hzero : ∀ k, w k = 0 ∨ (W.vertex t k).1 = x.1 := by
      intro k
      by_contra hk
      rw [not_or] at hk
      have hwk : 0 < w k := lt_of_le_of_ne (hw₀ k) (Ne.symm hk.1)
      rcases eq_or_ne (w k) 1 with h1 | h1
      · refine hk.2 ?_
        have hz : ∀ m ∈ (Finset.univ.erase k : Finset (Fin 3)), w m = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun m _ => hw₀ m).1 (by
            have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ k)
            linarith)
        rw [← hwx, Finset.sum_eq_single k (fun m _ hm => by
          rw [hz m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩), zero_smul])
          (fun hm => absurd (Finset.mem_univ k) hm), h1, one_smul]
      have hlt : w k < 1 := by
        refine lt_of_le_of_ne ?_ h1
        rw [← hw₁]
        exact Finset.single_le_sum (fun m _ => hw₀ m) (Finset.mem_univ k)
      set r := (1 - w k)⁻¹ • (x - w k • W.vertex t k) with hr
      have hrx : w k • W.vertex t k + (1 - w k) • r = x := by
        rw [hr, smul_smul, mul_inv_cancel₀ (sub_pos.2 hlt).ne', one_smul, add_sub_cancel]
      have hrU : r ∈ Prod.fst ⁻¹' U := by
        have hsum := (h.strict.convex.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).sum_mem
          (t := Finset.univ.erase k) (w := fun m => (1 - w k)⁻¹ * w m) (z := W.vertex t)
          (fun m _ => mul_nonneg (inv_nonneg.2 (sub_pos.2 hlt).le) (hw₀ m))
          (by rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ k), hw₁,
            inv_mul_cancel₀ (sub_pos.2 hlt).ne'])
          (fun m _ => ht m)
        have e : r = ∑ m ∈ Finset.univ.erase k, ((1 - w k)⁻¹ * w m) • W.vertex t m := by
          rw [hr, ← hwx, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left,
            Finset.smul_sum]
          simp only [mul_smul]
        rw [e]
        exact hsum
      have hne : (W.vertex t k).1 ≠ r.1 := fun e => hk.2 (by
        rw [← hrx]; simp only [Prod.fst_add, Prod.smul_fst, ← e]; module)
      exact hint (by
        have := h.strict (ht k) hrU hne hwk (sub_pos.2 hlt) (by ring)
        rwa [← Prod.smul_fst, ← Prod.smul_fst, ← Prod.fst_add, hrx] at this)
    have hsupp : x = ∑ k ∈ Finset.univ.filter (fun k => w k ≠ 0), w k • W.vertex t k :=
      hwx.symm.trans (Finset.sum_filter_of_ne (s := Finset.univ) (p := fun k => w k ≠ 0)
        (f := fun k => w k • W.vertex t k)
        fun k _ hk (e : w k = 0) => hk (by rw [e, zero_smul])).symm
    have hmem := (convex_convexHull ℝ (range (W.vertex t) ∩ Prod.fst ⁻¹' {x.1})).sum_mem
      (t := Finset.univ.filter fun k => w k ≠ 0) (w := w) (z := W.vertex t) (fun k _ => hw₀ k)
      (by rw [Finset.sum_filter_ne_zero, hw₁]) fun k hk => subset_convexHull ℝ _
        ⟨mem_range_self k, (hzero k).resolve_left (Finset.mem_filter.1 hk).2⟩
    rwa [← hsupp] at hmem
  obtain ⟨v, ⟨k, rfl⟩, hv⟩ := convexHull_nonempty_iff.1 ⟨x, hface⟩
  rw [mem_preimage, mem_singleton_iff] at hv
  have hin : (innerAt U Γ x.1).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h0 =>
    h.fst_ne_of_isLocal hxU (mem_iUnion.2 ⟨c.1.1.1, hseg⟩) hint h0 ht k hv
  obtain ⟨f, hf⟩ := id hin
  exact ⟨hxU, (innerAt_outer h.rim hxU hf c.1.1.2 hseg).1, hin, hface⟩

/-- A triangle of the piece has over the end of an inner segment a part of one step. -/
theorem local_face {t : Fin W.numTriangles} (ht : IsLocal U W t) {p : ℝ × ℝ} (hp : p ∈ U)
    {e : Fin Γ.numEdges} (he : e ∈ Γ.segmentsThrough p) (hout : Γ.tail e ∉ U ∨ Γ.head e ∉ U)
    (hin : (innerAt U Γ p).Nonempty)
    (hne : (range (W.vertex t) ∩ Prod.fst ⁻¹' {p}).Nonempty) :
    ∃ z ∈ uprightSteps U W ε ε' p,
      range (W.vertex t) ∩ Prod.fst ⁻¹' {p} ⊆ {(p, z.1), (p, z.2)} := by
  classical
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hne
  rw [mem_preimage, mem_singleton_iff] at hi
  by_cases h2 : ∃ j, j ≠ i ∧ (W.vertex t j).1 = p
  · obtain ⟨j, hji, hj⟩ := h2
    have hne2 : (W.vertex t i).2 ≠ (W.vertex t j).2 := fun e' =>
      hji (W.vertex_injective t (Prod.ext (hj.trans hi.symm) e'.symm))
    obtain ⟨a, b, ha, hb, hab, hcases⟩ : ∃ a b, (W.vertex t a).1 = p ∧ (W.vertex t b).1 = p ∧
        (W.vertex t a).2 < (W.vertex t b).2 ∧ ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by
      rcases lt_or_gt_of_ne hne2 with hlt | hlt
      exacts [⟨i, j, hi, hj, hlt, Or.inl ⟨rfl, rfl⟩⟩, ⟨j, i, hj, hi, hlt, Or.inr ⟨rfl, rfl⟩⟩]
    refine ⟨((W.vertex t a).2, (W.vertex t b).2), ?_, ?_⟩
    · refine mem_iUnion.2 ?_
      rcases h.upright_cases hp he hout hin ht ha hb hab with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | hz
      · exact ⟨0, by simp [layerSteps, e₁, e₂]⟩
      · exact ⟨2, by simp [layerSteps, e₁, e₂]⟩
      · exact ⟨1, Or.inl hz⟩
    · rintro _ ⟨⟨k, rfl⟩, hk⟩
      rw [mem_preimage, mem_singleton_iff] at hk
      have hab' : a ≠ b := fun e' => lt_irrefl _ (e' ▸ hab)
      by_contra hk'
      simp only [mem_insert_iff, mem_singleton_iff, Prod.ext_iff, hk, true_and, not_or] at hk'
      exact third_fst_ne hab' (fun e' => hk'.1 (by rw [e'])) (fun e' => hk'.2 (by rw [e'])) ha hb hk
  · push Not at h2
    obtain ⟨z, hz, hzi⟩ := h.exists_step_of_vertex hp he hout hin hi
    refine ⟨z, hz, ?_⟩
    rintro _ ⟨⟨k, rfl⟩, hk⟩
    rw [mem_preimage, mem_singleton_iff] at hk
    obtain rfl : k = i := by_contra fun hki => h2 k hki hk
    exact hzi.imp (fun e' => Prod.ext hk e') fun e' => Prod.ext hk e'

/-- A cell has over an end a part of one step. -/
theorem cell_face (c : FanCell U W ε ε') {p : ℝ × ℝ}
    (hp : p = Γ.tail c.1.1.1 ∨ p = Γ.head c.1.1.1) :
    ∃ z ∈ layerSteps (localPieces U W) ε ε' p c.1.2,
      range (cellVertex U W ε ε' c) ∩ Prod.fst ⁻¹' {p} ⊆ {(p, z.1), (p, z.2)} := by
  obtain ⟨z, hz, hsub⟩ := (h.isLayer c.1).face_end c.2.2 hp
  rcases hz with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ <;> exact ⟨z, hz, hsub⟩

/-- The part of a cell over an end of its segment spans all of it over that end. -/
theorem cell_end_hull (c : FanCell U W ε ε') {p : ℝ × ℝ}
    (hp : p = Γ.tail c.1.1.1 ∨ p = Γ.head c.1.1.1) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (cellVertex U W ε ε' c))) (hxp : x.1 = p) :
    x ∈ convexHull ℝ (range (cellVertex U W ε ε' c) ∩ Prod.fst ⁻¹' {p}) := by
  obtain ⟨ξ, -, ξa, ξb, -, -, -, ξc, -⟩ := (h.isLayer c.1).exists_gauge
  obtain ⟨p₁, p₂, -, -⟩ := (h.isLayer c.1).side_ends c.2.2
  set σ : ℝ := if p = Γ.tail c.1.1.1 then 1 else -1
  let f : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := σ • ξ + AffineMap.const ℝ _ 1
  have hf : ∀ y, f y = σ * ξ y + 1 := fun y => by simp [f]
  have hval : ∀ k, 0 ≤ f (cellVertex U W ε ε' c k) ∧
      (f (cellVertex U W ε ε' c k) = 0 → (cellVertex U W ε ε' c k).1 = p) := by
    have at_end : ∀ v : (ℝ × ℝ) × ℝ, v.1 = Γ.tail c.1.1.1 ∨ v.1 = Γ.head c.1.1.1 →
        0 ≤ f v ∧ (f v = 0 → v.1 = p) := by
      rintro ⟨v₁, v₂⟩ (e | e) <;> dsimp only at e <;> subst e <;> rw [hf]
      · rw [ξa]; rcases hp with rfl | rfl <;> simp [σ, (Γ.tail_ne_head _).symm]
      · rw [ξb]; rcases hp with rfl | rfl <;> simp [σ, (Γ.tail_ne_head _).symm]
    intro k
    fin_cases k
    · exact at_end _ p₁
    · exact at_end _ p₂
    · show 0 ≤ f (layerCentre _ _ _ _) ∧ (f (layerCentre _ _ _ _) = 0 → _)
      rw [hf, ξc]
      norm_num
  have hfx : f x = 0 := by
    rw [hf, show x = (p, x.2) from Prod.ext hxp rfl]
    rcases hp with rfl | rfl
    · rw [ξa]; simp [σ]
    · rw [ξb]; simp [σ, (Γ.tail_ne_head _).symm]
  refine convexHull_mono ?_ (mem_convexHull_face f (by rintro _ ⟨k, rfl⟩; exact (hval k).1) hx hfx)
  rintro _ ⟨⟨k, rfl⟩, hk⟩
  exact ⟨mem_range_self k, (hval k).2 hk⟩

/-- The vertices of a triangle differ. -/
theorem fan_vertex_injective (t : Fin (fanSize U W ε ε')) :
    Function.Injective (fanVertex U W ε ε' t) := by
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index]
  · exact W.vertex_injective u.1
  · exact ((h.isLayer c.1).affineIndependent c.2.2).injective

/-- The triangles are not degenerate. -/
theorem fan_affineIndependent (t : Fin (fanSize U W ε ε')) :
    AffineIndependent ℝ (fanVertex U W ε ε' t) := by
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index]
  · exact W.embedded.2.1 u.1
  · exact (h.isLayer c.1).affineIndependent c.2.2

/-- The triangles lie in the slab. -/
theorem fan_mem_slab (t : Fin (fanSize U W ε ε')) (k : Fin 3) :
    (fanVertex U W ε ε' t k).2 ∈ Icc (0 : ℝ) 1 := by
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;> rw [fanVertex_index]
  · exact W.mem_slab _ (Finset.mem_image.2 ⟨(u.1, k), Finset.mem_univ _, rfl⟩)
  · have hb := (h.cell_mem_box c (subset_convexHull ℝ _ (mem_range_self k))).2
    obtain ⟨hb₁, hb₂⟩ := hb
    exact ⟨(h.wallLevel_mem _).1.trans hb₁, hb₂.trans (h.wallLevel_mem _).2⟩

/-- A triangle of the piece and a cell do not have the same points. -/
theorem local_ne_cell {t : Fin W.numTriangles} (ht : IsLocal U W t) (c : FanCell U W ε ε') :
    range (W.vertex t) ≠ range (cellVertex U W ε ε' c) := by
  intro e
  obtain ⟨k, hk⟩ := h.cell_not_local c
  obtain ⟨m, hm⟩ : cellVertex U W ε ε' c k ∈ range (W.vertex t) := e ▸ mem_range_self k
  exact hk (hm ▸ ht m)

/-- Cells with the same points are one. -/
theorem cell_eq_of_range {c d : FanCell U W ε ε'}
    (e : range (cellVertex U W ε ε' c) = range (cellVertex U W ε ε' d)) : c = d := by
  have hmid : cellVertex U W ε ε' c 2 = cellVertex U W ε ε' d 2 := by
    have hne : ∀ (c : FanCell U W ε ε'), ∀ q, q = Γ.tail c.1.1.1 ∨ q = Γ.head c.1.1.1 →
        ∀ g, q ≠ Γ.segmentMiddle g := by
      rintro c q hq g rfl
      have hseg : Γ.segmentMiddle g ∈ segment ℝ (Γ.tail g) (Γ.head g) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, (smul_add _ _ _).symm⟩
      obtain ⟨g₁, g₂⟩ := Γ.segmentMiddle_ne g
      by_cases hg : g = c.1.1.1
      · subst hg
        exact hq.elim (fun e => g₁ e) fun e => g₂ e
      · have hc : Γ.segmentMiddle g ∈ segment ℝ (Γ.tail c.1.1.1) (Γ.head c.1.1.1) := by
          rcases hq with e | e <;> rw [e]
          exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
        exact (Γ.meet g c.1.1.1 hg ⟨hseg, hc⟩).1.elim g₁ g₂
    obtain ⟨k, hk⟩ : cellVertex U W ε ε' c 2 ∈ range (cellVertex U W ε ε' d) :=
      e ▸ mem_range_self 2
    obtain ⟨p₁, p₂, -, -⟩ := (h.isLayer d.1).side_ends d.2.2
    fin_cases k
    · exact absurd (congrArg Prod.fst hk) (hne d _ p₁ c.1.1.1)
    · exact absurd (congrArg Prod.fst hk) (hne d _ p₂ c.1.1.1)
    · exact hk.symm
  rw [cell_centre, cell_centre, Prod.mk.injEq] at hmid
  obtain ⟨⟨⟨ec, hec⟩, lc⟩, sc, hsc⟩ := c
  obtain ⟨⟨⟨ed, hed⟩, ld⟩, sd, hsd⟩ := d
  dsimp only at hmid
  obtain rfl := Γ.segmentMiddle_injective hmid.1
  obtain rfl : lc = ld := by
    have h₂ := hmid.2
    fin_cases lc <;> fin_cases ld <;>
      first | rfl | (exfalso; simp [wallLevel] at h₂; linarith [h.pos, h.posTop, h.room])
  obtain rfl := (h.isLayer (⟨ec, hec⟩, lc)).eq_of_range hsc hsd e
  rfl

/-- No two triangles have the same points. -/
theorem fan_triangle_injective :
    Function.Injective fun t => Finset.univ.image (fanVertex U W ε ε' t) := by
  intro t t' e
  have e' : range (fanVertex U W ε ε' t) = range (fanVertex U W ε ε' t') := by
    simpa using congrArg (fun s : Finset ((ℝ × ℝ) × ℝ) => (s : Set ((ℝ × ℝ) × ℝ))) e
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases fanIndex_cases t' with ⟨u', rfl⟩ | ⟨c', rfl⟩ <;>
    rw [fanVertex_index, fanVertex_index] at e' <;> simp only [Sum.elim_inl, Sum.elim_inr] at e'
  · exact congrArg (fun i => fanIndex U W ε ε' (.inl i))
      (Subtype.ext (W.triangle_injective (Finset.coe_injective (by simpa using e'))))
  · exact absurd e' (h.local_ne_cell u.2 c')
  · exact absurd e'.symm (h.local_ne_cell u'.2 c)
  · exact congrArg (fun i => fanIndex U W ε ε' (.inr i)) (h.cell_eq_of_range e')

/-- Two cells meet in what their common points span. -/
theorem cell_inter (c d : FanCell U W ε ε') :
    convexHull ℝ (range (cellVertex U W ε ε' c)) ∩ convexHull ℝ (range (cellVertex U W ε ε' d)) ⊆
      convexHull ℝ (range (cellVertex U W ε ε' c) ∩ range (cellVertex U W ε ε' d)) := by
  classical
  rintro x ⟨hx, hy⟩
  obtain ⟨hxs, hxl⟩ := h.cell_mem_box c hx
  obtain ⟨hys, hyl⟩ := h.cell_mem_box d hy
  by_cases he : c.1.1 = d.1.1
  · obtain ⟨⟨ec, lc⟩, sc, hsc⟩ := c
    obtain ⟨⟨ed, ld⟩, sd, hsd⟩ := d
    dsimp only at he hxs hxl hys hyl hx hy ⊢
    subst he
    by_cases hl : lc = ld
    · subst hl
      exact (h.isLayer (ec, lc)).inter hsc hsd ⟨hx, hy⟩
    -- two layers meet in their common level
    obtain ⟨u, hu₁, hu₂, hu⟩ : ∃ u, (u = wallLevel ε ε' lc.castSucc ∨ u = wallLevel ε ε' lc.succ) ∧
        (u = wallLevel ε ε' ld.castSucc ∨ u = wallLevel ε ε' ld.succ) ∧ x.2 = u := by
      rcases lt_or_gt_of_ne hl with hlt | hlt
      · exact ⟨x.2, Or.inr (le_antisymm hxl.2 ((h.wallLevel_mono hlt).trans hyl.1)),
          Or.inl (le_antisymm (hxl.2.trans (h.wallLevel_mono hlt)) hyl.1), rfl⟩
      · exact ⟨x.2, Or.inl (le_antisymm (hyl.2.trans (h.wallLevel_mono hlt)) hxl.1),
          Or.inr (le_antisymm hyl.2 ((h.wallLevel_mono hlt).trans hxl.1)), rfl⟩
    have face : ∀ (l : Fin 3) (s) (hs : s ∈ wallSides (localPieces U W) ε ε' (Γ.tail ec.1) (Γ.head ec.1) l),
        (u = wallLevel ε ε' l.castSucc ∨ u = wallLevel ε ε' l.succ) →
        x ∈ convexHull ℝ (range (cellVertex U W ε ε' ⟨(ec, l), s, hs⟩)) →
        ∃ A ⊆ range (cellVertex U W ε ε' ⟨(ec, l), s, hs⟩) ∩ {(Γ.tail ec.1, u), (Γ.head ec.1, u)},
          x ∈ convexHull ℝ A := by
      intro l s hs hul hxm
      obtain ⟨-, η, -, -, ηlo, ηhi, hη, -, -⟩ := (h.isLayer (ec, l)).exists_gauge
      set σ : ℝ := if u = wallLevel ε ε' l.castSucc then 1 else -1
      let f : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := σ • η + AffineMap.const ℝ _ 1
      have hf : ∀ y, f y = σ * η y + 1 := fun y => by simp [f]
      have hlt := h.wallLevel_lt l
      have hbox : ∀ y ∈ range (cellVertex U W ε ε' ⟨(ec, l), s, hs⟩), 0 ≤ f y ∧
          (f y = 0 → y.2 = u) := by
        intro y hy'
        obtain ⟨hy₁, hy₂⟩ := (h.cell_mem_box ⟨(ec, l), s, hs⟩ (subset_convexHull ℝ _ hy')).2
        dsimp only at hy₁ hy₂ hlt
        rw [hf, hη]
        have hd : 0 < wallLevel ε ε' l.succ - wallLevel ε ε' l.castSucc := sub_pos.2 hlt
        rcases hul with e | e
        · simp only [σ, if_pos e, one_mul]
          rw [show (2 * y.2 - wallLevel ε ε' l.castSucc - wallLevel ε ε' l.succ) /
            (wallLevel ε ε' l.succ - wallLevel ε ε' l.castSucc) + 1 =
            2 * (y.2 - u) / (wallLevel ε ε' l.succ - wallLevel ε ε' l.castSucc) by
              rw [e]; field_simp; ring]
          exact ⟨div_nonneg (by linarith) hd.le, fun e' => by
            rcases div_eq_zero_iff.1 e' with e'' | e'' <;> linarith⟩
        · have e₁ : ¬ u = wallLevel ε ε' l.castSucc := fun e' => hlt.ne (e'.symm.trans e)
          simp only [σ, if_neg e₁]
          rw [show -1 * ((2 * y.2 - wallLevel ε ε' l.castSucc - wallLevel ε ε' l.succ) /
            (wallLevel ε ε' l.succ - wallLevel ε ε' l.castSucc)) + 1 =
            2 * (u - y.2) / (wallLevel ε ε' l.succ - wallLevel ε ε' l.castSucc) by
              rw [e]; field_simp; ring]
          exact ⟨div_nonneg (by linarith) hd.le, fun e' => by
            rcases div_eq_zero_iff.1 e' with e'' | e'' <;> linarith⟩
      have hfx : f x = 0 := by
        rw [show x = (x.1, u) from Prod.ext rfl hu, hf]
        rcases hul with e | e
        · simp only [σ, if_pos e]; rw [e, ηlo]; norm_num
        · have e₁ : ¬ u = wallLevel ε ε' l.castSucc := fun e' => hlt.ne (e'.symm.trans e)
          simp only [σ, if_neg e₁]; rw [e, ηhi]; norm_num
      refine ⟨_, fun y hy' => ⟨hy'.1, ?_⟩,
        mem_convexHull_face f (fun y hy' => (hbox y hy').1) hxm hfx⟩
      exact (h.isLayer (ec, l)).face_level hs hul ⟨hy'.1, (hbox y hy'.1).2 hy'.2⟩
    obtain ⟨A, hA, hxA⟩ := face lc sc hsc hu₁ hx
    obtain ⟨B, hB, hyB⟩ := face ld sd hsd hu₂ hy
    exact convexHull_mono (inter_subset_inter (fun y hy' => (hA hy').1) fun y hy' => (hB hy').1)
      (convexHull_inter_of_subset_pair (fun y hy' => (hA hy').2) (fun y hy' => (hB hy').2)
        ⟨hxA, hyB⟩)
  · -- two segments meet over a common end
    have hne : c.1.1.1 ≠ d.1.1.1 := fun e => he (Subtype.ext e)
    obtain ⟨hp₁, hp₂⟩ := Γ.meet _ _ hne ⟨hxs, hys⟩
    obtain ⟨z, hz, hzs⟩ := h.cell_face c hp₁
    obtain ⟨w, hw, hws⟩ := h.cell_face d hp₂
    have hchain := h.uprightSteps_isChain (p := x.1) (e := c.1.1.1)
      (PlaneWeb.mem_segmentsThrough.2 (hp₁.imp Eq.symm Eq.symm)) c.1.1.2
    refine convexHull_mono ?_ (hchain.hull_inter (mem_iUnion.2 ⟨_, hz⟩) (mem_iUnion.2 ⟨_, hw⟩)
      hzs hws ⟨h.cell_end_hull c hp₁ hx rfl, h.cell_end_hull d hp₂ hy rfl⟩)
    exact fun y hy' => ⟨hy'.1.1, hy'.2.1⟩

/-- A triangle of the piece and a cell meet in what their common points span. -/
theorem local_cell_inter {t : Fin W.numTriangles} (ht : IsLocal U W t) (c : FanCell U W ε ε') :
    convexHull ℝ (range (W.vertex t)) ∩ convexHull ℝ (range (cellVertex U W ε ε' c)) ⊆
      convexHull ℝ (range (W.vertex t) ∩ range (cellVertex U W ε ε' c)) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨hxU, hce, hin, hface⟩ := h.exists_end_of_mem ht c hx hx'
  have hp : x.1 = Γ.tail c.1.1.1 ∨ x.1 = Γ.head c.1.1.1 :=
    (PlaneWeb.mem_segmentsThrough.1 hce).imp Eq.symm Eq.symm
  obtain ⟨z, hz, hzs⟩ := h.local_face ht hxU hce c.1.1.2 hin
    (convexHull_nonempty_iff.1 ⟨x, hface⟩)
  obtain ⟨w, hw, hws⟩ := h.cell_face c hp
  refine convexHull_mono ?_ ((h.uprightSteps_isChain hce c.1.1.2).hull_inter hz
    (mem_iUnion.2 ⟨_, hw⟩) hzs hws ⟨hface, h.cell_end_hull c hp hx' rfl⟩)
  exact fun y hy' => ⟨hy'.1.1, hy'.2.1⟩

/-- **The triangles meet in what their common points span.** -/
theorem fan_inter (t t' : Fin (fanSize U W ε ε')) :
    convexHull ℝ (range (fanVertex U W ε ε' t)) ∩ convexHull ℝ (range (fanVertex U W ε ε' t')) ⊆
      convexHull ℝ (range (fanVertex U W ε ε' t) ∩ range (fanVertex U W ε ε' t')) := by
  rcases fanIndex_cases t with ⟨u, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases fanIndex_cases t' with ⟨u', rfl⟩ | ⟨c', rfl⟩ <;>
    simp only [fanVertex_index, Sum.elim_inl, Sum.elim_inr]
  · simpa using W.embedded.2.2.1 u.1 u'.1
  · exact h.local_cell_inter u.2 c'
  · rw [inter_comm, inter_comm (range (cellVertex U W ε ε' c))]
    exact h.local_cell_inter u'.2 c
  · exact h.cell_inter c c'

end WallFrame

end FloerLinks.TangleMaps

end
