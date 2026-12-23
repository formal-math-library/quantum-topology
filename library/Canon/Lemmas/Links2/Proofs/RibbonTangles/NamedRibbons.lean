/-
Diagrams whose closed curves have names draw ribbon tangles whose closed ribbons have names.
-/
import Canon.Lemmas.Links2.Proofs.RibbonTangles.Colours
import Canon.Lemmas.Links2.Proofs.SlicedTangle.NamedCurves
import Canon.Lemmas.RibbonGraph.Repaint

/-!
# Ribbon tangles whose closed ribbons have names

The strands of a sliced diagram without coupons may carry names, so that each name is the colour of
exactly one closed curve and the arcs have none.  This is so exactly when each name is the colour of
one closed ribbon of the ribbon tangle that the diagram draws and there are no other closed ribbons.

## Main definitions

* `Published2.Links.RibbonTangles.HasNamedRibbons`

## Main results

* `Published2.Links.RibbonTangles.hasNamedRibbons_iff`
-/

open CategoryTheory

universe w v u

noncomputable section

namespace Published2.Links.RibbonTangles

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle
open SlicedTangle (HasNamedCurves Occurs hasNamedCurves_iff hasNamedCurves_iff_of_equivalent
  markEnd)
open RibbonGraphB (Boundary Diagram)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type w}

/-- Diagrams that can be deformed into each other have the same ribbons. -/
theorem exists_ribbonEquiv {A B : Boundary C} {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    ∃ e : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons, ∀ r,
      D'.graph.annular (e r) = D.graph.annular r ∧
        D'.colouring.ribbon (e r) = D.colouring.ribbon r := by
  induction h with
  | rel D D' h =>
    rcases h with h | h
    · exact ⟨Diagram.ribbonEquiv h, fun r =>
        ⟨Diagram.annular_ribbonEquiv h r, Diagram.ribbon_ribbonEquiv h r⟩⟩
    · obtain ⟨F, rfl, rfl⟩ := h.exists_family
      exact ⟨.refl _, fun r => ⟨rfl, rfl⟩⟩
  | refl D => exact ⟨.refl _, fun r => ⟨rfl, rfl⟩⟩
  | symm D D' _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e.symm, fun r => by simpa [eq_comm] using he (e.symm r)⟩
  | trans D D' D'' _ _ ih ih' =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := ih'
    exact ⟨e.trans e', fun r => ⟨(he' _).1.trans (he r).1, (he' _).2.trans (he r).2⟩⟩

/-- The ribbons that are not closed have the colours of the ends. -/
theorem ribbon_mem_endColours {X Y : FreeMonoidalCategory (C × Bool)}
    {D : Diagram (boundary X) (boundary Y)} (h0 : D.graph.coupons = 0) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) : D.colouring.ribbon r ∈ endColours X ∪ endColours Y := by
  obtain ⟨top, a, ha, h, -⟩ := D.free_end (r, false) ⟨hr, fun c => (Fin.cast h0 c).elim0⟩
  cases top
  · exact .inl (h ▸ mem_endColours_of_mem_boundary_pts ha)
  · exact .inr (h ▸ mem_endColours_of_mem_boundary_pts ha)

/-! ### Marked colours -/

section Marks

/-- Objects for the names with a mark. -/
abbrev Marks (ι : Type w) := DiagramCategory (Option ι × Bool) (NoCoupon (Option ι × Bool))

/-- The object for a name with a mark. -/
def mark (k : Option ι × Bool) : Marks ι := ⟨[(k, true)]⟩

theorem mark_injective : (mark (ι := ι)).Injective := fun k k' h => by
  simpa [mark] using h

/-- The row of the ends `s` with the mark `false`. -/
abbrev markedRow (s : List (TangleEnd (Option ι))) : FreeMonoidalCategory (Marks ι × Bool) :=
  nest ((s.map (markEnd false)).map (Prod.map mark _root_.id))

/-- A ribbon whose colour has the mark `true` is closed. -/
theorem annular_of_ribbon_eq_mark {s t : List (TangleEnd (Option ι))}
    {E : Diagram (boundary (markedRow s)) (boundary (markedRow t))} (h0 : E.graph.coupons = 0)
    {r : Fin E.graph.ribbons} {k : Option ι} (hr : E.colouring.ribbon r = mark (k, true)) :
    E.graph.annular r = true := by
  by_contra h
  have := ribbon_mem_endColours h0 (Bool.eq_false_of_not_eq_true h)
  rw [hr, endColours_nest_map, endColours_nest_map] at this
  rcases this with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ <;> obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha <;>
    simpa [markEnd] using congrArg Prod.snd (mark_injective e)

variable (F : Option ι → C)

/-- The colour of a name, without its mark. -/
def unmark : Marks ι → C :=
  Function.extend mark (fun k => F k.1) fun _ => F none

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem unmark_mark (k : Option ι × Bool) : unmark F (mark k) = F k.1 :=
  mark_injective.extend_apply _ _ k

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row of ends without their marks. -/
theorem nest_eq_mapRow_unmark (s : List (TangleEnd (Option ι))) :
    nest (s.map (Prod.map F _root_.id)) = DGGPR.mapRow (unmark F) (markedRow s) := by
  rw [Supplements.mapRow_nest, List.map_map, List.map_map]
  exact congrArg nest (List.map_congr_left fun a _ =>
    Prod.ext (unmark_mark F (a.1, false)).symm rfl)

variable {F}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row of ends with the mark `false`. -/
theorem markedRow_eq_mapRow {χ : C → Marks ι} (hχ : ∀ k, χ (F k) = mark (k, false))
    (s : List (TangleEnd (Option ι))) :
    markedRow s = DGGPR.mapRow χ (nest (s.map (Prod.map F _root_.id))) := by
  rw [Supplements.mapRow_nest, markedRow, List.map_map, List.map_map]
  exact congrArg nest (List.map_congr_left fun a _ => Prod.ext (hχ a.1).symm rfl)

end Marks

/-! ### Named ribbons -/

section Names

variable {F : Option ι → C} {s t : List (TangleEnd (Option ι))}
  {T : SlicedTangle (Option ι) (NoCoupon (Option ι)) s t}
  {D : Diagram (boundary (nest (s.map (Prod.map F _root_.id))))
    (boundary (nest (t.map (Prod.map F _root_.id))))}

/-- Each name `i` is the colour `F (some i)` of exactly one closed ribbon, and there are no other
closed ribbons and no coupons. -/
def HasNamedRibbons (F : Option ι → C) {A B : Boundary C} (D : Diagram A B) : Prop :=
  D.graph.coupons = 0 ∧ ∃ e : ι ≃ {r // D.graph.annular r = true},
    ∀ i, D.colouring.ribbon (e i) = F (some i)

/-- A diagram with the figure of a ribbon tangle has no coupons. -/
theorem coupons_eq_zero_of_tangle {κ : Type*} {G : κ → C} {s t : List (TangleEnd κ)}
    {T : SlicedTangle κ (NoCoupon κ) s t} {X Y : FreeMonoidalCategory (C × Bool)}
    {hX : ends X = s.map (Prod.map G _root_.id)} {hY : ends Y = t.map (Prod.map G _root_.id)}
    {D : Diagram (boundary X) (boundary Y)} (hD : D.figure = (tangle G hX hY T).figure) :
    D.graph.coupons = 0 :=
  (Diagram.coupons_eq_zero_iff_figure D).2
    (hD ▸ figure_snd_of_isTangle _ (isTangle_tangle hX hY T))

/-- A ribbon with the colour of a name is closed. -/
theorem annular_of_ribbon_eq (hF : F.Injective) (hst : ∀ a ∈ s ++ t, a.1 = none)
    (h0 : D.graph.coupons = 0) {r : Fin D.graph.ribbons} {i : ι}
    (hr : D.colouring.ribbon r = F (some i)) : D.graph.annular r = true := by
  by_contra h
  have := ribbon_mem_endColours h0 (Bool.eq_false_of_not_eq_true h)
  rw [hr, endColours_nest_map, endColours_nest_map] at this
  rcases this with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ <;>
    exact absurd ((hF e).symm.trans (hst a (by simp [ha]))) (Option.some_ne_none i)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Rows in other colours have painted boundaries. -/
theorem isPainted_boundary {K : Type*} [Category* K] {φ : K → C}
    {X : FreeMonoidalCategory (C × Bool)} {X' : FreeMonoidalCategory (K × Bool)}
    (h : X = DGGPR.mapRow φ X') : Diagram.IsPainted φ (boundary X') (boundary X) := by
  subst h
  exact DGGPR.pts_mapRow φ X'

/-- If the closed ribbons have names, then so do the closed curves: the marks of the strands are
marks of the ribbons. -/
theorem hasNamedCurves_of_hasNamedRibbons (hF : F.Injective) (hst : ∀ a ∈ s ++ t, a.1 = none)
    (hD : D.figure = (tangle F (ends_nest _) (ends_nest _) T).figure) (h : HasNamedRibbons F D) :
    HasNamedCurves T.slices := by
  obtain ⟨h0, e, he⟩ := h
  rw [hasNamedCurves_iff T.isPath hst]
  refine ⟨fun i => ?_, fun v hv hw => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := (exists_ribbon_iff _ _ hD).1 ⟨_, he i⟩
    exact hF hk' ▸ hk
  let T' : SlicedTangle (Option ι × Bool) (NoCoupon (Option ι × Bool)) (s.map (markEnd false))
    (t.map (markEnd false)) := ⟨v, hv⟩
  obtain ⟨E, hE⟩ := isDrawn (tangle mark (ends_nest _) (ends_nest _) T')
  have hE0 := coupons_eq_zero_of_tangle hE
  have hE0' : IsEmpty (Fin E.graph.coupons) := by rw [hE0]; infer_instance
  have hs := nest_eq_mapRow_unmark F s
  have ht := nest_eq_mapRow_unmark F t
  have hfig := (Diagram.figure_repaint (isPainted_boundary hs) (isPainted_boundary ht)
    fun _ => Arrow.mk (𝟙 (F none))).trans ((congrArg _ hE).trans ((figure_tangle (f := Prod.fst)
      (fun k => (unmark_mark F k).symm) _ _ _ _ hw hs ht).symm.trans hD.symm))
  obtain ⟨ε, hε⟩ : ∃ ε : Fin E.graph.ribbons ≃ Fin D.graph.ribbons, ∀ r,
      D.graph.annular (ε r) = E.graph.annular r ∧
        D.colouring.ribbon (ε r) = unmark F (E.colouring.ribbon r) :=
    ⟨Diagram.ribbonEquiv hfig, fun r =>
      ⟨Diagram.annular_ribbonEquiv hfig r, Diagram.ribbon_ribbonEquiv hfig r⟩⟩
  have key : ∀ {k}, Occurs (s.map (markEnd false)) v k →
      ∃ r, E.colouring.ribbon r = mark k ∧ D.colouring.ribbon (ε r) = F k.1 := fun {k} hk => by
    obtain ⟨r, hr⟩ := (exists_ribbon_iff _ _ hE).2 ⟨k, hk, rfl⟩
    exact ⟨r, hr, (hε r).2.trans (hr ▸ unmark_mark F k)⟩
  have closed : ∀ {r k}, D.graph.annular r = true → D.colouring.ribbon r = F k →
      ∃ i, k = some i ∧ r = e i := fun {r k} h hr => by
    obtain ⟨i, hi⟩ := e.surjective ⟨r, h⟩
    obtain rfl := congrArg Subtype.val hi
    exact ⟨i, hF (hr.symm.trans (he i)), rfl⟩
  refine ⟨fun ho => ?_, fun i ⟨h₁, h₂⟩ => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := key ho
    obtain ⟨i, hi, -⟩ := closed ((hε r).1.trans (annular_of_ribbon_eq_mark hE0 hr)) hr'
    cases hi
  · obtain ⟨r₁, hr₁, h₁⟩ := key h₁
    obtain ⟨r₂, hr₂, h₂⟩ := key h₂
    obtain ⟨j₁, hj₁, e₁⟩ := closed (annular_of_ribbon_eq hF hst h0 h₁) h₁
    obtain ⟨j₂, hj₂, e₂⟩ := closed (annular_of_ribbon_eq hF hst h0 h₂) h₂
    obtain rfl := Option.some_injective _ (hj₁.symm.trans hj₂)
    obtain rfl := ε.injective (e₁.trans e₂.symm)
    simpa using congrArg Prod.snd (mark_injective (hr₁.symm.trans hr₂))

/-- If the closed curves have names, then so do the closed ribbons: a mark on one of these ribbons
is a mark of the strands of an isotopic diagram. -/
theorem hasNamedRibbons_of_hasNamedCurves (hF : F.Injective) (hst : ∀ a ∈ s ++ t, a.1 = none)
    (hD : D.figure = (tangle F (ends_nest _) (ends_nest _) T).figure)
    (h : HasNamedCurves T.slices) : HasNamedRibbons F D := by
  have h0 := coupons_eq_zero_of_tangle hD
  have h0' : IsEmpty (Fin D.graph.coupons) := by rw [h0]; infer_instance
  choose f hf using fun i => (exists_ribbon_iff _ _ hD).2
    ⟨_, ((hasNamedCurves_iff T.isPath hst).1 h).1 i, rfl⟩
  let g : ι → {r // D.graph.annular r = true} := fun i =>
    ⟨f i, annular_of_ribbon_eq hF hst h0 (hf i)⟩
  suffices hg : Function.Bijective g from ⟨h0, .ofBijective g hg, hf⟩
  refine ⟨fun i j hij => Option.some_injective _ (hF ((hf i).symm.trans ?_)), fun ⟨r, hr⟩ => ?_⟩
  · exact (congrArg (fun r => D.colouring.ribbon r.1) hij).trans (hf j)
  choose c hc using fun r => (exists_ribbon_iff _ _ hD).1 ⟨r, rfl⟩
  let χ : C → Marks ι := Function.extend F (fun k => mark (k, false)) fun _ => mark (none, false)
  have hχ : ∀ k, χ (F k) = mark (k, false) := fun k => hF.extend_apply _ _ k
  let E := D.repaint (isPainted_boundary (markedRow_eq_mapRow hχ s))
    (isPainted_boundary (markedRow_eq_mapRow hχ t)) (fun r' => mark (c r', decide (r' = r)))
    fun r' hr' => by
      rw [decide_eq_false (by rintro rfl; simp [hr] at hr'), ← (hc r').2, hχ]
  obtain ⟨T', E', hE', hEE'⟩ := exists_isDeformableTo_tangle mark_injective (ends_nest _)
    (ends_nest _) (D := E) h0 fun r => ⟨_, rfl⟩
  have hE0' : IsEmpty (Fin E'.graph.coupons) := by
    rw [coupons_eq_zero_of_tangle hE']
    infer_instance
  have hs := nest_eq_mapRow_unmark F s
  have ht := nest_eq_mapRow_unmark F t
  have hmark : ∀ s : List (TangleEnd (Option ι)),
      (s.map (markEnd false)).map (Prod.map Prod.fst _root_.id) = s := fun s => by
    simp [markEnd, Function.comp_def]
  let T₂ : SlicedTangle (Option ι) (NoCoupon (Option ι)) s t :=
    (T'.colourStrands Prod.fst).copy (hmark s) (hmark t)
  have h₁ := hEE'.repaint (isPainted_boundary hs) (isPainted_boundary ht) (h₀ := h0')
  have h₂ := (Diagram.figure_repaint (isPainted_boundary hs) (isPainted_boundary ht)
    fun _ => Arrow.mk (𝟙 (F none))).trans ((congrArg _ hE').trans
      (figure_tangle (T := T₂) (f := Prod.fst) (fun k => (unmark_mark F k).symm) (ends_nest _)
        (ends_nest _) _ _ rfl hs ht).symm)
  have hE0 : IsEmpty (Fin E.graph.coupons) := h0'
  have h₃ : D.figure = (E.repaint (isPainted_boundary hs) (isPainted_boundary ht)
      (fun r => unmark F (E.colouring.ribbon r)) fun _ _ => rfl).figure := by
    have hcol : D.colouring.ribbon = fun r => unmark F (E.colouring.ribbon r) :=
      funext fun r' => (hc r').2.symm.trans (unmark_mark F (c r', decide (r' = r))).symm
    refine Prod.ext ?_ ((Diagram.figure_snd_eq_empty h0).trans
      (Diagram.figure_snd_eq_empty (D := E.repaint _ _ _ _) h0).symm)
    simp only [Diagram.figure, Diagram.strandFigure, hcol]
    rfl
  have hT : T.Equivalent T₂ := (isotopicB_tangle_iff hF _ _).1
    ((FurtherNotions.RibbonPresentation.isotopicB_iff_isDeformableTo hD h₂).2
      ((Diagram.isDeformableTo_of_figure_eq h₃).trans h₁))
  obtain ⟨-, hn⟩ := (hasNamedCurves_iff T₂.isPath hst).1
    ((hasNamedCurves_iff_of_equivalent hst hT).1 h)
  obtain ⟨hn, hn'⟩ := hn T'.slices T'.isPath rfl
  have ho : ∀ r', Occurs (s.map (markEnd false)) T'.slices (c r', decide (r' = r)) := fun r' => by
    obtain ⟨ε, hε⟩ := exists_ribbonEquiv hEE'
    obtain ⟨k, hk, e⟩ := (exists_ribbon_iff _ _ hE').1 ⟨_, (hε r').2⟩
    exact mark_injective e ▸ hk
  rcases hi : c r with _ | i
  · exact absurd (by simpa [hi] using ho r) hn
  · refine by_contra fun hr' => hn' i ⟨by simpa [hi] using ho r, ?_⟩
    have hne : f i ≠ r := fun e => hr' ⟨i, Subtype.ext e⟩
    have hfi : c (f i) = some i := hF ((hc (f i)).2.trans (hf i))
    simpa [hfi, hne] using ho (f i)

/-- **Named curves are named ribbons.**  Let a sliced diagram whose arcs have no name draw the
ribbon tangle `D`, with different colours for different names.  Each name is the colour of exactly
one closed curve, and no closed curve is without a name, exactly when this holds for the closed
ribbons of `D`. -/
theorem hasNamedRibbons_iff (hF : F.Injective) (hst : ∀ a ∈ s ++ t, a.1 = none)
    {X Y : FreeMonoidalCategory (C × Bool)} (hX : X = nest (s.map (Prod.map F _root_.id)))
    (hY : Y = nest (t.map (Prod.map F _root_.id))) {D : Diagram (boundary X) (boundary Y)}
    (hD : D.figure = (tangle F (hX ▸ ends_nest _) (hY ▸ ends_nest _) T).figure) :
    HasNamedRibbons F D ↔ HasNamedCurves T.slices := by
  subst hX hY
  exact ⟨hasNamedCurves_of_hasNamedRibbons hF hst hD, hasNamedRibbons_of_hasNamedCurves hF hst hD⟩

/-- A deformation keeps the names of the ribbons. -/
theorem hasNamedRibbons_iff_of_isDeformableTo {A B : Boundary C} {D D' : Diagram A B}
    (h : D.IsDeformableTo D') : HasNamedRibbons F D ↔ HasNamedRibbons F D' := by
  suffices ∀ {D D' : Diagram A B}, D.IsDeformableTo D' → HasNamedRibbons F D → HasNamedRibbons F D'
    from ⟨this h, this h.symm⟩
  rintro D D' h ⟨h0, e, he⟩
  obtain ⟨ε, hε⟩ := exists_ribbonEquiv h
  exact ⟨h.isomorphic.coupons_eq ▸ h0, e.trans (ε.subtypeEquiv fun r => by rw [(hε r).1]),
    fun i => (hε _).2.trans (he i)⟩

end Names

end Published2.Links.RibbonTangles

end
