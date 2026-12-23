/-
How the pieces of the new diagram are joined when the contents of a cube are replaced.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Pieces
import Canon.Lemmas.RibbonGraph.Replace

/-!
# The joints of the new diagram

The outer parts of the ribbons of `T` and the ribbons of `F` in the cube are joined at the gates.
The coupons are those of `T` outside the cube and those of `F` in it.

## Main definitions

* `FurtherNotions.CubeReplace.Data.Piece`, `FurtherNotions.CubeReplace.Data.Coupon`: the pieces and coupons.
* `FurtherNotions.CubeReplace.Data.Joined`: two bases of pieces are joined.
* `FurtherNotions.CubeReplace.Data.matching`: the matching of the joined bases.

## Main results

* `FurtherNotions.CubeReplace.Data.Joined.fit`: joined bases fit together smoothly.
* `FurtherNotions.CubeReplace.Data.outer`: the free bases are those of `T`.
* `FurtherNotions.CubeReplace.Data.curve_injective`: the pieces meet only where they are joined.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace.Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {T : Diagram A B} {F : Diagram X Y} (D : Data T F)

/-- The pieces: the outer parts and the ribbons of `F`. -/
abbrev Piece : Type :=
  D.Out ⊕ Fin F.graph.ribbons

/-- The coupons: those of `T` outside the cube and those of `F`. -/
abbrev Coupon : Type :=
  {c : Fin T.graph.coupons // ∀ q ∈ unitSquare, T.plaque c q ∉ D.cube} ⊕ Fin F.graph.coupons

/-- The core curves of the pieces. -/
def pieceCurve : D.Piece → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim Out.curve D.inCurve

/-- The framings of the pieces. -/
def pieceFrame : D.Piece → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim Out.frame D.inFrame

/-- The squares of the coupons. -/
def square : D.Coupon → ℝ × ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun c => T.plaque c.1) (fun c q => D.Φ (F.plaque c q))

/-- The directions of the pieces. -/
def dir : D.Piece → Bool :=
  Sum.elim (fun g => T.graph.dir g.rib) F.graph.dir

/-- The colours of the pieces. -/
def col : D.Piece → C :=
  Sum.elim (fun g => T.colouring.ribbon g.rib) F.colouring.ribbon

/-- The colours of the coupons. -/
def arrow : D.Coupon → Arrow C :=
  Sum.elim (fun c => Arrow.mk (T.colouring.coupon c.1)) (fun c => Arrow.mk (F.colouring.coupon c))

/-- A base of a ribbon at a coupon outside the cube is outside the cube. -/
theorem notMem_cube_of_mem_legs {c : Fin T.graph.coupons}
    (hc : ∀ q ∈ unitSquare, T.plaque c q ∉ D.cube) {top : Bool}
    (b : Fin T.graph.ribbons × Bool) (hb : b ∈ T.graph.legs c top) :
    T.strand b.1 (level b.2) ∉ D.cube := by
  obtain ⟨xs, -, hxs, hall⟩ := T.legs_attached c top
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hall
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hb
  have hmem : (b, xs[i]'(hlen ▸ hi)) ∈ (T.graph.legs c top).zip xs :=
    List.mem_iff_getElem.2 ⟨i, by simp [← hlen, hi], by simp [hie]⟩
  rw [(hzip hmem).1]
  exact hc _ ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), level_mem_Icc top⟩

/-- The outer part at an end of a ribbon outside the cube. -/
def outEnd (b : Fin T.graph.ribbons × Bool) (hb : T.strand b.1 (level b.2) ∉ D.cube) : D.Out :=
  (D.exists_out_level hb).choose

/-- The outer part at an end of a ribbon belongs to this ribbon. -/
theorem rib_outEnd (b : Fin T.graph.ribbons × Bool) (hb : T.strand b.1 (level b.2) ∉ D.cube) :
    (D.outEnd b hb).rib = b.1 :=
  (D.exists_out_level hb).choose_spec.1

/-- The outer part at an end of a ribbon ends there with the ribbon. -/
theorem stop_outEnd (b : Fin T.graph.ribbons × Bool) (hb : T.strand b.1 (level b.2) ∉ D.cube) :
    (D.outEnd b hb).stop b.2 = level b.2 :=
  (D.exists_out_level hb).choose_spec.2

/-- The bases attached to the coupons. -/
def legs (κ : D.Coupon) (top : Bool) : List (D.Piece × Bool) :=
  Sum.elim
    (fun c => (T.graph.legs c.1 top).pmap (fun b hb => (Sum.inl (D.outEnd b hb), b.2))
      (D.notMem_cube_of_mem_legs c.2))
    (fun c => (F.graph.legs c top).map (Prod.map Sum.inr id)) κ

/-- Two bases of pieces are joined. -/
def Joined (z w : D.Piece × Bool) : Prop :=
  match z, w with
  | (Sum.inl g, e), (Sum.inl g', e') => T.graph.annular g.rib = true ∧ g'.rib = g.rib ∧ e' = !e ∧
      g.stop e = level e ∧ g'.stop e' = level e'
  | (Sum.inr r, e), (Sum.inr r', e') => F.graph.annular r = true ∧ r' = r ∧ e' = !e
  | (Sum.inl g, e), (Sum.inr r', e') => Meet g e r' e'
  | (Sum.inr r', e'), (Sum.inl g, e) => Meet g e r' e'

variable {D}

/-- The ends of a ribbon are no gates. -/
theorem not_atGate_level {r : Fin T.graph.ribbons} {e : Bool} : ¬D.AtGate r (level e) := fun h => by
  have h1 := h.mem_Ioo (level_mem_Icc e)
  cases e <;> simp [level] at h1

/-- An outer part is determined by its ribbon and one of its ends. -/
theorem Out.eq_of_stop {g g' : D.Out} {e : Bool} (hr : g.rib = g'.rib) (h : g.stop e = g'.stop e) :
    g = g' :=
  Out.eq_of_mem hr (g.stop_mem_Icc e) (h ▸ g'.stop_mem_Icc e)

/-- Being joined is symmetric. -/
theorem Joined.symm {z w : D.Piece × Bool} (h : D.Joined z w) : D.Joined w z := by
  obtain ⟨g | r, e⟩ := z <;> obtain ⟨g' | r', e'⟩ := w
  · obtain ⟨h1, h2, rfl, h3, h4⟩ := h
    exact ⟨h2 ▸ h1, h2.symm, by simp, h4, h3⟩
  · exact h
  · exact h
  · obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨h1, rfl, by simp⟩

/-- A base is joined to at most one base. -/
theorem Joined.unique {z w w' : D.Piece × Bool} (h : D.Joined z w) (h' : D.Joined z w') :
    w = w' := by
  obtain ⟨g | r, e⟩ := z <;> obtain ⟨g₁ | r₁, e₁⟩ := w <;> obtain ⟨g₂ | r₂, e₂⟩ := w'
  · obtain ⟨-, h1, rfl, -, h2⟩ := h
    obtain ⟨-, h1', rfl, -, h2'⟩ := h'
    rw [Out.eq_of_stop (h1.trans h1'.symm) (h2.trans h2'.symm)]
  · exact absurd (h.2.2.2.1 ▸ (show Meet g e r₂ e₂ from h').atGate) not_atGate_level
  · exact absurd (h'.2.2.2.1 ▸ (show Meet g e r₁ e₁ from h).atGate) not_atGate_level
  · obtain ⟨rfl, rfl⟩ := Meet.right_unique (show Meet g e r₁ e₁ from h) h'
    rfl
  · obtain ⟨rfl, rfl⟩ := Meet.left_unique (show Meet g₁ e₁ r e from h) h'
    rfl
  · exact absurd h'.1 (by rw [(show Meet g₁ e₁ r e from h).1.1]; simp)
  · exact absurd h.1 (by rw [(show Meet g₂ e₂ r e from h').1.1]; simp)
  · obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := h'
    rfl

/-- No base is joined to itself. -/
theorem Joined.ne {z w : D.Piece × Bool} (h : D.Joined z w) : w ≠ z := by
  rintro rfl
  obtain ⟨g | r, e⟩ := w
  · simpa using h.2.2.1
  · simpa using h.2.2

variable (D)

open Classical in
/-- The base joined to a base of a piece, or the base itself if it is joined to none. -/
def mate (z : D.Piece × Bool) : D.Piece × Bool :=
  if h : ∃ w, D.Joined z w then h.choose else z

variable {D}

/-- The mate of a base is the base to which it is joined. -/
theorem Joined.mate_eq {z w : D.Piece × Bool} (h : D.Joined z w) : D.mate z = w := by
  have h' : ∃ w, D.Joined z w := ⟨w, h⟩
  rw [mate, dif_pos h']
  exact h'.choose_spec.unique h

/-- A base that is joined to none is its own mate. -/
theorem mate_eq_self {z : D.Piece × Bool} (h : ¬∃ w, D.Joined z w) : D.mate z = z := by
  rw [mate, dif_neg h]

/-- A base that is not its own mate is joined to its mate. -/
theorem joined_mate {z : D.Piece × Bool} (h : D.mate z ≠ z) : D.Joined z (D.mate z) := by
  by_cases h' : ∃ w, D.Joined z w
  · obtain ⟨w, hw⟩ := h'
    rw [hw.mate_eq]
    exact hw
  · exact absurd (mate_eq_self h') h

/-- A base that is its own mate is joined to none. -/
theorem not_joined {z : D.Piece × Bool} (h : D.mate z = z) : ¬∃ w, D.Joined z w := by
  rintro ⟨w, hw⟩
  exact hw.ne (hw.mate_eq.symm.trans h)

variable (D)

/-- The matching of the joined bases. -/
def matching : Matching D.Piece where
  mate := D.mate
  mate_mate z := by
    by_cases h' : ∃ w, D.Joined z w
    · obtain ⟨w, hw⟩ := h'
      rw [hw.mate_eq]
      exact hw.symm.mate_eq
    · rw [mate_eq_self h', mate_eq_self h']

variable {D}

/-- The bases of outer parts attached to a coupon are the bases of their ribbons at the coupons of
`T` outside the cube. -/
theorem mem_legs_inl {g : D.Out} {e : Bool} {κ : D.Coupon} {top : Bool} :
    ((Sum.inl g, e) : D.Piece × Bool) ∈ D.legs κ top ↔
      g.stop e = level e ∧ ∃ c, κ = Sum.inl c ∧ (g.rib, e) ∈ T.graph.legs c.1 top := by
  rcases κ with c | c
  · simp only [legs, Sum.elim_inl, List.mem_pmap, Prod.mk.injEq, Sum.inl.injEq, exists_eq_left']
    constructor
    · rintro ⟨b, hb, rfl, rfl⟩
      refine ⟨D.stop_outEnd b _, ?_⟩
      rw [D.rib_outEnd]
      exact hb
    · rintro ⟨h1, h2⟩
      refine ⟨(g.rib, e), h2, ?_, rfl⟩
      exact Out.eq_of_stop (D.rib_outEnd (g.rib, e) _)
        ((D.stop_outEnd (g.rib, e) (D.notMem_cube_of_mem_legs c.2 _ h2)).trans h1.symm)
  · simp [legs]

/-- The bases of ribbons of `F` attached to a coupon are those attached to it in `F`. -/
theorem mem_legs_inr {r : Fin F.graph.ribbons} {e : Bool} {κ : D.Coupon} {top : Bool} :
    ((Sum.inr r, e) : D.Piece × Bool) ∈ D.legs κ top ↔
      ∃ c, κ = Sum.inr c ∧ (r, e) ∈ F.graph.legs c top := by
  rcases κ with c | c <;> simp [legs]

/-- Joined bases belong to pieces of the same colour. -/
theorem Joined.col {z w : D.Piece × Bool} (h : D.Joined z w) : D.col w.1 = D.col z.1 := by
  obtain ⟨g | r, e⟩ := z <;> obtain ⟨g' | r', e'⟩ := w
  · exact congrArg T.colouring.ribbon h.2.1
  · exact (show Meet g e r' e' from h).isGate.colour.symm
  · exact (show Meet g' e' r e from h).isGate.colour
  · exact congrArg F.colouring.ribbon h.2.1

/-- At joined bases the directions of the pieces continue each other. -/
theorem Joined.dir {z w : D.Piece × Bool} (h : D.Joined z w) :
    (D.dir w.1 == !w.2) = (D.dir z.1 == z.2) := by
  obtain ⟨g | r, e⟩ := z <;> obtain ⟨g' | r', e'⟩ := w
  · obtain ⟨-, h1, rfl, -, -⟩ := h
    simp [Data.dir, h1]
  · exact (show Meet g e r' e' from h).isGate.dir
  · have h1 := (show Meet g' e' r e from h).isGate.dir
    simp only [Data.dir, Sum.elim_inl, Sum.elim_inr]
    revert h1
    cases e <;> cases e' <;> cases F.graph.dir r <;> cases T.graph.dir g'.rib <;> simp
  · obtain ⟨-, rfl, rfl⟩ := h
    simp

/-- Two joined bases fit together. -/
theorem Joined.fit {z w : D.Piece × Bool} (h : D.Joined z w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), D.pieceCurve z.1 (fromEnd z.2 t) = D.pieceCurve w.1 (fromEnd w.2 (-t)) ∧
      D.pieceFrame z.1 (fromEnd z.2 t) = D.pieceFrame w.1 (fromEnd w.2 (-t)) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hend : ∀ e, Tendsto (fromEnd e) (𝓝 0) (𝓝 (level e)) := fun e => by
    have := (continuous_fromEnd e).continuousAt (x := 0)
    rwa [ContinuousAt, fromEnd_zero] at this
  obtain ⟨g | r, e⟩ := z <;> obtain ⟨g' | r', e'⟩ := w
  · obtain ⟨h1, h2, rfl, h3, h4⟩ := h
    obtain ⟨hp1, hp2⟩ := T.annular_periodic g.rib h1
    filter_upwards [(hend e).eventually (g.eventually_eq h3),
      hneg.eventually ((hend (!e)).eventually (g'.eventually_eq h4))] with t ht ht'
    show g.curve _ = g'.curve _ ∧ g.frame _ = g'.frame _
    rw [ht.1, ht.2, ht'.1, ht'.2, h2]
    exact ⟨periodic_fromEnd hp1 e t, periodic_fromEnd hp2 e t⟩
  · exact (show Meet g e r' e' from h).fits
  · filter_upwards [hneg.eventually (show Meet g' e' r e from h).fits] with t ht
    rw [neg_neg] at ht
    exact ⟨ht.1.symm, ht.2.symm⟩
  · obtain ⟨h1, rfl, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := F.annular_periodic r' h1
    have hfree : ∀ e, ¬F.graph.IsFree (r', e) := fun e h => by
      rw [h.1] at h1
      exact Bool.false_ne_true h1
    filter_upwards [(hend e).eventually ((D.isFit r' e).2 (hfree e)),
      hneg.eventually ((hend (!e)).eventually ((D.isFit r' (!e)).2 (hfree _)))] with t ht ht'
    show D.inCurve r' _ = D.inCurve r' _ ∧ D.inFrame r' _ = D.inFrame r' _
    rw [ht.1, ht.2, ht'.1, ht'.2, Data.curve, Data.curve, Data.frame, Data.frame,
      periodic_fromEnd hp1 e t, periodic_fromEnd hp2 e t]
    exact ⟨rfl, rfl⟩

/-- A base attached to a coupon is joined to none. -/
theorem not_joined_of_mem_legs {z : D.Piece × Bool} {κ : D.Coupon} {top : Bool}
    (hz : z ∈ D.legs κ top) : ¬∃ w, D.Joined z w := by
  rintro ⟨w, hw⟩
  obtain ⟨g | r, e⟩ := z <;> obtain ⟨g' | r', e'⟩ := w
  · obtain ⟨-, c, -, hc⟩ := mem_legs_inl.1 hz
    exact T.graph.annular_not_leg g.rib e c.1 top hw.1 hc
  · obtain ⟨h, -⟩ := mem_legs_inl.1 hz
    exact not_atGate_level (h ▸ (show Meet g e r' e' from hw).atGate)
  · obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hz
    exact (show Meet g' e' r e from hw).1.2 c top hc
  · obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hz
    exact F.graph.annular_not_leg r e c top hw.1 hc

/-- An unjoined base of a piece that is attached to no coupon is a free base of `T`. -/
theorem outer {z : D.Piece × Bool} (hz : D.mate z = z) (hlegs : ∀ κ top, z ∉ D.legs κ top) :
    ∃ g : D.Out, z.1 = Sum.inl g ∧ g.stop z.2 = level z.2 ∧ T.graph.IsFree (g.rib, z.2) := by
  have hnot := not_joined hz
  obtain ⟨g | r, e⟩ := z
  · rcases g.stop_cases e with ⟨h, hcube⟩ | h
    · refine ⟨g, rfl, h, ?_, fun c top hc => ?_⟩
      · by_contra hann
        have hann' : T.graph.annular g.rib = true := by simpa using hann
        have h1 : T.strand g.rib (level !e) ∉ D.cube := by
          have h2 := (T.annular_periodic g.rib hann').1 0
          rw [h] at hcube
          cases e <;> simp [level] at h2 hcube ⊢
          · rwa [h2]
          · rwa [← h2]
        obtain ⟨g', h2, h3⟩ := D.exists_out_level h1
        exact hnot ⟨(Sum.inl g', !e), hann', h2, rfl, h, h3⟩
      · rcases D.plaque_cases c with h1 | h1
        · exact hlegs (Sum.inl ⟨c, h1⟩) top (mem_legs_inl.2 ⟨h, _, rfl, hc⟩)
        · obtain ⟨xs, -, hxs, hall⟩ := T.legs_attached c top
          obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hall
          obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hc
          have hmem : ((g.rib, e), xs[i]'(hlen ▸ hi)) ∈ (T.graph.legs c top).zip xs :=
            List.mem_iff_getElem.2 ⟨i, by simp [← hlen, hi], by simp [hie]⟩
          have h2 := h1 (xs[i]'(hlen ▸ hi), level top)
            ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), level_mem_Icc top⟩
          rw [← (hzip hmem).1] at h2
          exact hcube (h ▸ image_mono openCube_subset_Icc h2)
    · obtain ⟨r', e', hfree, hpt⟩ := h.exists_isFree
      exact absurd ⟨(Sum.inr r', e'), (⟨hfree, hpt⟩ : Meet g e r' e')⟩ hnot
  · exfalso
    have hfr : F.graph.IsFree (r, e) := by
      refine ⟨?_, fun c top hc => hlegs (Sum.inr c) top (mem_legs_inr.2 ⟨c, rfl, hc⟩)⟩
      by_contra hann
      exact hnot ⟨(Sum.inr r, !e), by simpa using hann, rfl, rfl⟩
    obtain ⟨g, e', hm⟩ := exists_meet (D := D) hfr
    exact hnot ⟨(Sum.inl g, e'), hm⟩

/-- A free end of a ribbon of `T` is its own mate and is attached to no coupon. -/
theorem outer_inl {g : D.Out} {e : Bool} (h : T.graph.IsFree (g.rib, e))
    (hstop : g.stop e = level e) :
    D.mate (Sum.inl g, e) = (Sum.inl g, e) ∧
      ∀ κ top, ((Sum.inl g, e) : D.Piece × Bool) ∉ D.legs κ top := by
  constructor
  · apply mate_eq_self
    rintro ⟨⟨g' | r', e'⟩, hw⟩
    · have h1 : T.graph.annular g.rib = true := hw.1
      rw [h.1] at h1
      exact Bool.false_ne_true h1
    · exact not_atGate_level (hstop ▸ (show Meet g e r' e' from hw).atGate)
  · intro κ top hmem
    obtain ⟨-, c, -, hc⟩ := mem_legs_inl.1 hmem
    exact h.2 c.1 top hc

/-- If an outer part comes to an end of its ribbon, it ends there. -/
theorem Out.stop_eq_level (g : D.Out) {s : ℝ} {e : Bool} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : g.param s = level e) : g.stop e = level e ∧ s = level e := by
  have h1 := g.bijOn_param.mapsTo hs
  have h2 : g.stop e = level e := by
    cases e
    · exact le_antisymm (h ▸ h1.1) (g.stop_mem false).1
    · exact le_antisymm (g.stop_mem true).2 (h ▸ h1.2)
  exact ⟨h2, g.eq_level_of_param hs (h.trans h2.symm)⟩

/-- Two pieces of ribbons meet only at bases that are joined. -/
theorem curve_injective (p p' : D.Piece) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : D.pieceCurve p s = D.pieceCurve p' s') :
    (p = p' ∧ s = s') ∨ ∃ e e', s = level e ∧ s' = level e' ∧
      D.mate (p, e) = (p', e') ∧ (p, e) ≠ (p', e') := by
  -- an outer part and an inner ribbon
  have cross : ∀ (g : D.Out) (r' : Fin F.graph.ribbons) (s s' : ℝ), s ∈ Icc (0 : ℝ) 1 →
      s' ∈ Icc (0 : ℝ) 1 → g.curve s = D.inCurve r' s' →
        ∃ e e', s = level e ∧ s' = level e' ∧ Meet g e r' e' := by
    intro g r' s s' hs hs' h
    obtain ⟨e, he⟩ := g.exists_eq_stop (g.bijOn_param.mapsTo hs)
      (show g.curve s ∈ D.cube from h ▸ D.inCurve_mem_cube r' hs')
    obtain rfl := g.eq_level_of_param hs he
    obtain ⟨top, a, ha, hpt⟩ := (g.stop_cases e).resolve_left fun h1 => h1.2 (by
      rw [← he]
      exact (h ▸ D.inCurve_mem_cube r' hs' : g.curve (level e) ∈ D.cube))
    obtain ⟨ψ, hψ, hψe, hψs⟩ := D.sameBand r'
    have h1 : F.strand r' (ψ s') = (a.1.1, a.1.2, level top) := by
      refine D.injOn (strand_mem_Icc F r' (hψ.mapsTo hs')) (mem_Icc_of_mem_pts ha) ?_
      rw [← hpt, ← he]
      exact ((hψs s' hs').1.symm.trans h.symm)
    obtain ⟨e', a', h2, h3⟩ := D.straight.exists_endsAt_of_height r' (hψ.mapsTo hs')
      (top := top) (by rw [h1])
    have h4 : s' = level e' := hψ.injOn hs' (level_mem_Icc e') (h2.trans (hψe e').symm)
    subst h4
    refine ⟨e, e', rfl, rfl, h3.1, ?_⟩
    rw [← D.inCurve_level, ← h, Out.curve, g.param_level]
  rcases p with g | r <;> rcases p' with g' | r'
  · obtain ⟨hr, h1 | ⟨h1, h2⟩⟩ := T.strand_injective g.rib g'.rib _ _
      (g.mem_Icc (g.bijOn_param.mapsTo hs)) (g'.mem_Icc (g'.bijOn_param.mapsTo hs')) h
    · obtain rfl := Out.eq_of_mem hr (g.bijOn_param.mapsTo hs) (h1 ▸ g'.bijOn_param.mapsTo hs')
      exact Or.inl ⟨rfl, g.bijOn_param.injOn hs hs' h1⟩
    · obtain ⟨e, h3, h4⟩ := exists_level_of_abs_sub_eq_one
        (g.mem_Icc (g.bijOn_param.mapsTo hs)) (g'.mem_Icc (g'.bijOn_param.mapsTo hs')) h2
      obtain ⟨h5, rfl⟩ := g.stop_eq_level hs h3
      obtain ⟨h6, rfl⟩ := g'.stop_eq_level hs' h4
      have hj : D.Joined (Sum.inl g, e) (Sum.inl g', !e) := ⟨h1, hr.symm, rfl, h5, h6⟩
      exact Or.inr ⟨e, !e, rfl, rfl, hj.mate_eq, hj.ne.symm⟩
  · obtain ⟨e, e', rfl, rfl, hm⟩ := cross g r' s s' hs hs' h
    have hj : D.Joined (Sum.inl g, e) (Sum.inr r', e') := hm
    exact Or.inr ⟨e, e', rfl, rfl, hj.mate_eq, hj.ne.symm⟩
  · obtain ⟨e', e, rfl, rfl, hm⟩ := cross g' r s' s hs' hs h.symm
    have hj : D.Joined (Sum.inr r, e) (Sum.inl g', e') := hm
    exact Or.inr ⟨e, e', rfl, rfl, hj.mate_eq, hj.ne.symm⟩
  · obtain rfl : r = r' := by
      obtain ⟨ψ, hψ, -, hψs⟩ := D.sameBand r
      obtain ⟨χ, hχ, -, hχs⟩ := D.sameBand r'
      exact (F.strand_injective r r' _ _ (hψ.mapsTo hs) (hχ.mapsTo hs')
        (D.injOn (strand_mem_Icc F r (hψ.mapsTo hs)) (strand_mem_Icc F r' (hχ.mapsTo hs'))
          ((hψs s hs).1.symm.trans (h.trans (hχs s' hs').1)))).1
    obtain ⟨ψ, hψ, hψe, hψs⟩ := D.sameBand r
    have h1 := D.injOn (strand_mem_Icc F r (hψ.mapsTo hs)) (strand_mem_Icc F r (hψ.mapsTo hs'))
      ((hψs s hs).1.symm.trans (h.trans (hψs s' hs').1))
    obtain ⟨-, h2 | ⟨h2, h3⟩⟩ := F.strand_injective r r _ _ (hψ.mapsTo hs) (hψ.mapsTo hs') h1
    · exact Or.inl ⟨rfl, hψ.injOn hs hs' h2⟩
    · obtain ⟨e, h4, h5⟩ := exists_level_of_abs_sub_eq_one (hψ.mapsTo hs) (hψ.mapsTo hs') h3
      obtain rfl : s = level e := hψ.injOn hs (level_mem_Icc e) (h4.trans (hψe e).symm)
      obtain rfl : s' = level !e := hψ.injOn hs' (level_mem_Icc _) (h5.trans (hψe _).symm)
      have hj : D.Joined (Sum.inr r, e) (Sum.inr r, !e) := ⟨h2, rfl, rfl⟩
      exact Or.inr ⟨e, !e, rfl, rfl, hj.mate_eq, hj.ne.symm⟩

end FurtherNotions.CubeReplace.Data

end
