/-
A morphism slides along a ribbon of a ribbon diagram.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.SlidCoupon
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponExists
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# A morphism slides along a ribbon

The value of a ribbon diagram with annuli is that of a diagram where every annulus passes a coupon
coloured by an identity.  Such a coupon is put in the same way for every colouring of the diagram.
So a morphism slides along a ribbon also if there are annuli.

## Main definitions

* `FurtherNotions.KirbyPair.cutColouring`: another colouring of a diagram, for the diagram with one more
  coupon.

## Main results

* `FurtherNotions.KirbyPair.isSlidBy_of_eqToHom`: the coupons which do not change.
* `FurtherNotions.KirbyPair.presentedVal_eq_of_slid`: a morphism slides along a ribbon.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram TangleB.RibbonCat
open Set

noncomputable section

namespace FurtherNotions.KirbyPair

open KirbyPlug

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

section Coupon

variable [IsStrict V]

attribute [local instance] arrowMonoid

omit [RightRigidCategory V] in
/-- The product of a row of identities is the identity of the tensor product. -/
theorem prod_map_arrow_id {ι : Type*} (F : ι → V) : ∀ l : List ι,
    (l.map fun i => Arrow.mk (𝟙 (F i))).prod = Arrow.mk (𝟙 (tensorList (l.map F)))
  | [] => rfl
  | [_] => List.prod_singleton
  | i :: j :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_arrow_id F (j :: l)]
    exact congrArg Arrow.mk (id_tensorHom_id _ _)

variable {Γ Γ' : RibbonGraphB} {φ κ : Γ.Colouring V} {f : ∀ r, φ.ribbon r ⟶ κ.ribbon r}
  {c : Fin Γ.coupons}

/-- Identities slide along the ribbons at a coupon. -/
theorem isSlidBy_of_eqToHom (hf : ∀ top, ∀ x ∈ Γ.legs c top, ∃ e, f x.1 = eqToHom e)
    (hc : Arrow.mk (κ.coupon c) = Arrow.mk (φ.coupon c)) : IsSlidBy φ κ f c := by
  obtain ⟨h, h', e⟩ := (Arrow.mk_eq_mk_iff _ _).1 hc
  have hid : ∀ {X Y : V} (h : X = Y), Arrow.mk (eqToHom h) = Arrow.mk (𝟙 X) ∧
      Arrow.mk (eqToHom h) = Arrow.mk (𝟙 Y) := fun h => by
    subst h
    exact ⟨rfl, rfl⟩
  have key : ∀ (top : Bool) (Z : Fin Γ.ribbons → V) (F : Fin Γ.ribbons × Bool → Arrow V),
      (∀ x ∈ Γ.legs c top, F x = Arrow.mk (𝟙 (Γ.legColour Z (!top) x))) →
        Arrow.mk (𝟙 (Γ.baseColour Z c top)) = ((Γ.legs c top).map F).prod := fun top Z F h => by
    rw [List.map_congr_left h, prod_map_arrow_id]
    rfl
  refine ⟨_, _, 𝟙 _, φ.coupon c, 𝟙 _, eqToHom h, eqToHom h'.symm, by simp, by simpa using e,
    key false φ.ribbon _ fun x hx => ?_, key true φ.ribbon _ fun x hx => ?_,
    Eq.trans ?_ (key false κ.ribbon _ fun x hx => ?_),
    Eq.trans ?_ (key true κ.ribbon _ fun x hx => ?_)⟩
  · obtain ⟨e, he⟩ := hf _ x hx
    rw [he, arrow_mk_fromSource_eqToHom]
    exact congrArg (fun Z => Arrow.mk (𝟙 Z)) (legColour_true _ x).symm
  · obtain ⟨e, he⟩ := hf _ x hx
    rw [he, arrow_mk_toSource_eqToHom]
    exact congrArg (fun Z => Arrow.mk (𝟙 Z)) (legColour_eq_signedObj _ _ _ x).symm
  · exact (hid _).1
  · obtain ⟨e, he⟩ := hf _ x hx
    rw [he, arrow_mk_fromTarget_eqToHom]
    exact congrArg (fun Z => Arrow.mk (𝟙 Z)) (legColour_true _ x).symm
  · exact (hid _).2
  · obtain ⟨e, he⟩ := hf _ x hx
    rw [he, arrow_mk_toTarget_eqToHom, e]
    exact congrArg (fun Z => Arrow.mk (𝟙 Z)) (legColour_eq_signedObj _ _ _ x).symm

/-- Sliding at a coupon only depends on the colours and the directions of its legs. -/
theorem IsSlidBy.of_mk_eq {φ' κ' : Γ'.Colouring V} {f' : ∀ r, φ'.ribbon r ⟶ κ'.ribbon r}
    {c' : Fin Γ'.coupons} (h : IsSlidBy φ κ f c)
    (hφ : Arrow.mk (φ'.coupon c') = Arrow.mk (φ.coupon c))
    (hκ : Arrow.mk (κ'.coupon c') = Arrow.mk (κ.coupon c))
    {e : Fin Γ.ribbons × Bool → Fin Γ'.ribbons × Bool}
    (he : ∀ top, Γ'.legs c' top = (Γ.legs c top).map e)
    (hf : ∀ top, ∀ z ∈ Γ.legs c top, Γ'.upward (e z) false = Γ.upward z false ∧
      Arrow.mk (f' (e z).1) = Arrow.mk (f z.1)) : IsSlidBy φ' κ' f' c' := by
  obtain ⟨P, Q, a, m, b, a', b', e₁, e₂, ha, hb, ha', hb'⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 hφ
  obtain ⟨k₁, k₂, k₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 hκ
  have key : ∀ (top : Bool) (F : ∀ {X Y : V}, (X ⟶ Y) → Bool → Arrow V),
      ((Γ.legs c top).map fun x => F (f x.1) (Γ.upward x false)).prod =
        ((Γ'.legs c' top).map fun x => F (f' x.1) (Γ'.upward x false)).prod := fun top F => by
    rw [he, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun z hz => ?_)
    obtain ⟨h, h'⟩ := hf top z hz
    exact (congrArg (fun a : Arrow V => F a.hom _) h'.symm).trans (congrArg (F _) h.symm)
  exact ⟨P, Q, eqToHom h₁ ≫ a, m, b ≫ eqToHom h₂.symm, eqToHom k₁ ≫ a', b' ≫ eqToHom k₂.symm,
    by simp [h₃, e₁], by simp [k₃, e₂],
    (Arrow.arrow_mk_eqToHom_comp _ _).trans (ha.trans (key _ fun g s => Arrow.mk (fromSource g s))),
    (Arrow.arrow_mk_comp_eqToHom _ _).trans (hb.trans (key _ fun g s => Arrow.mk (toSource g s))),
    (Arrow.arrow_mk_eqToHom_comp _ _).trans
      (ha'.trans (key _ fun g s => Arrow.mk (fromTarget g s))),
    (Arrow.arrow_mk_comp_eqToHom _ _).trans (hb'.trans (key _ fun g s => Arrow.mk (toTarget g s)))⟩

end Coupon

variable {A B : Boundary V} {D : Diagram A B}

section Cut

/-- The colour of a free ribbon is the colour of the point of the boundary at its end. -/
theorem mem_pts_of_isFree (D : Diagram A B) (top : Bool) (a₀ : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool)
    (ha₀ : a₀ ∈ (if top then B else A).pts) (b : Fin D.graph.ribbons × Bool)
    (hb : D.graph.IsFree b) (h : D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top)) :
    (a₀.1, a₀.2.1, D.colouring.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts := by
  obtain ⟨top', a, ha, hcol, -, hv⟩ := D.free_end b hb
  have e := hv.1.symm.trans h
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
  obtain rfl := level_inj e₄
  obtain rfl := (if top' then B else A).position_injective a ha a₀ ha₀ (Prod.ext e₁ e₃)
  rw [hcol]
  exact ha

variable (x : D.Cut)

/-- Ends of pieces that are joined belong to pieces of one ribbon of the diagram. -/
theorem rib_mate (z : Cut.Piece D × Bool) : x.rib (x.mate z).1 = x.rib z.1 := by
  obtain ⟨r | u, e⟩ := z
  · by_cases hr : r = x.r
    · subst hr
      cases e
      · rw [x.mate_fore_false]
        split_ifs <;> rfl
      · rw [x.mate_fore_true]
    · rw [x.mate_inl_of_ne hr]
      split_ifs <;> rfl
  · cases e
    · exact congrArg (fun z => x.rib z.1) x.mate_aft_false
    · refine (congrArg (fun z => x.rib z.1) x.mate_aft_true).trans ?_
      split_ifs <;> rfl

/-- The ribbon of a diagram on which a ribbon of the diagram of a cut lies. -/
def cutRibbon (r : Fin x.diagram.graph.ribbons) : Fin D.graph.ribbons :=
  x.rib (x.assembly.M.start (x.assembly.chain r)).1

/-- A ribbon of the diagram of a cut lies on the same ribbon of the old diagram as each of its
pieces. -/
theorem cutRibbon_endMap (z : Cut.Piece D × Bool) :
    cutRibbon x (x.assembly.endMap z).1 = x.rib z.1 := by
  have hp : ∀ R j, x.rib (x.assembly.M.piece R j).1 = x.rib (x.assembly.M.start R).1 := by
    intro R j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [x.assembly.M.piece_succ]
      exact (rib_mate x _).trans ih
  have hc : x.assembly.chain (x.assembly.endMap z).1 = x.assembly.M.chainOf z :=
    x.assembly.chain_idx _
  change x.rib (x.assembly.M.start (x.assembly.chain (x.assembly.endMap z).1)).1 = _
  rw [hc]
  obtain ⟨j, -, h | h⟩ := x.assembly.M.exists_piece z <;>
    exact (hp _ j).symm.trans (congrArg (fun z => x.rib z.1) h.symm)

variable (κ : D.graph.Colouring V)
  (hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
    ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1)
  (hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
    D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
    (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts)

/-- A cut of a diagram as a cut of the diagram with another colouring. -/
def recolourCut : (D.recolour κ hcov hfree).Cut :=
  ⟨x.r, x.lo, x.hi, x.up, x.square, x.xin, x.xout, x.lo_pos, x.lo_lt_hi, x.hi_lt_one,
    x.square_contDiff, x.square_upward, x.square_immersion, x.square_injOn, x.square_mem_openCube,
    x.square_ne_plaque, x.xin_mem, x.xout_mem, x.square_entry, x.square_exit, x.arc_subset, x.meets,
    x.tangent_lo, x.tangent_hi, x.front_lo, x.front_hi⟩

set_option smartUnfolding false in
/-- Another colouring of a diagram colours the diagram of a cut. -/
def cutColouring : x.diagram.graph.Colouring V :=
  ⟨fun r => κ.ribbon (cutRibbon x r), (recolourCut x κ hcov hfree).diagram.colouring.coupon⟩

set_option smartUnfolding false in
/-- With the new colouring a free ribbon of the diagram of a cut has the colour of a point of the
boundary at its end. -/
theorem mem_pts_cutColouring (top : Bool) (a₀ : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool)
    (ha₀ : a₀ ∈ (if top then B else A).pts) (b : Fin x.diagram.graph.ribbons × Bool)
    (hb : x.diagram.graph.IsFree b)
    (h : x.diagram.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top)) :
    (a₀.1, a₀.2.1, (cutColouring x κ hcov hfree).ribbon b.1, a₀.2.2.2) ∈
      (if top then B else A).pts :=
  mem_pts_of_isFree (recolourCut x κ hcov hfree).diagram top a₀ ha₀ b hb h

set_option smartUnfolding false in
/-- The diagram of the recoloured cut is the diagram of the cut with its new colouring. -/
theorem diagram_recolourCut : (recolourCut x κ hcov hfree).diagram =
    x.diagram.recolour (cutColouring x κ hcov hfree) hcov (mem_pts_cutColouring x κ hcov hfree) :=
  rfl

set_option smartUnfolding false in
/-- The new colour of a coupon of the diagram of a cut is the morphism that the recoloured cut puts
there. -/
theorem arrow_mk_cutColouring (c : Fin x.diagram.graph.coupons) :
    Arrow.mk ((cutColouring x κ hcov hfree).coupon c) =
      (recolourCut x κ hcov hfree).arrow ((Finite.equivFin (Cut.Coupon D)).symm c) :=
  Assembly.arrow_mk_eqToHom _ _ _

/-- Morphisms that slide along the ribbons of a diagram slide along those of the diagram of a
cut. -/
theorem isSlidBy_cut [IsStrict V] {f : ∀ r, D.colouring.ribbon r ⟶ κ.ribbon r}
    (hc : ∀ c, IsSlidBy D.colouring κ f c) (hx : ∃ e, f x.r = eqToHom e)
    (c : Fin x.diagram.graph.coupons) : IsSlidBy x.diagram.colouring (cutColouring x κ hcov hfree)
      (fun r => f (cutRibbon x r)) c := by
  have h₁ : Arrow.mk (x.diagram.colouring.coupon c) =
    x.arrow ((Finite.equivFin (Cut.Coupon D)).symm c) := Assembly.arrow_mk_eqToHom _ _ _
  have h₂ := arrow_mk_cutColouring x κ hcov hfree c
  have hl : ∀ top, x.diagram.graph.legs c top =
    (x.legs ((Finite.equivFin (Cut.Coupon D)).symm c) top).map x.assembly.endMap := fun _ => rfl
  cases hs : (Finite.equivFin (Cut.Coupon D)).symm c with
  | none =>
    rw [hs] at h₁ h₂ hl
    refine isSlidBy_of_eqToHom (fun top b hb => ?_) ?_
    · rw [hl] at hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
      have e : cutRibbon x (x.assembly.endMap z).1 = x.r := by
        rw [cutRibbon_endMap]
        obtain ⟨-, rfl⟩ | ⟨-, rfl⟩ := x.mem_legs_none.1 hz <;> rfl
      have key : ∀ r, r = x.r → ∃ e, f r = eqToHom e := by
        rintro _ rfl
        exact hx
      exact key _ e
    · rw [h₁, h₂]
      obtain ⟨e, -⟩ := hx
      change Arrow.mk (𝟙 (if (D.graph.dir x.r == x.up) = true then κ.ribbon x.r
        else (κ.ribbon x.r)ᘁ)) = Arrow.mk (𝟙 (if (D.graph.dir x.r == x.up) = true then
          D.colouring.ribbon x.r else (D.colouring.ribbon x.r)ᘁ))
      rw [e]
  | some c' =>
    rw [hs] at h₁ h₂ hl
    refine (hc c').of_mk_eq h₁ h₂ (e := x.assembly.endMap ∘ x.legMap)
      (fun top => (hl top).trans List.map_map) fun top b hb => ⟨?_,
        congrArg (fun r => Arrow.mk (f r)) ((cutRibbon_endMap x _).trans (x.rib_legMap b))⟩
    refine (x.assembly.upward_endMap (x.legs_unmatched (some c') top _
      (List.mem_map_of_mem hb)) false).trans ?_
    change (((x.legMap b).2 == D.graph.dir (x.rib (x.legMap b).1)) == false) = _
    rw [x.legMap_snd, x.rib_legMap]
    rfl

/-- A ribbon other than the one of a cut is a ribbon of the diagram of the cut. -/
theorem exists_cutRibbon_eq {r : Fin D.graph.ribbons} (hr : r ≠ x.r)
    (hl : ∀ e, ∃ c top, (r, e) ∈ D.graph.legs c top) :
    ∃ r₁, (∀ e, ∃ c top, (r₁, e) ∈ x.diagram.graph.legs c top) ∧
      ∀ r', cutRibbon x r' = r → r' = r₁ := by
  have hz : ∀ e, x.legMap (r, e) = (Sum.inl r, e) := fun e => x.legMap_of_ne hr
  have hch : ∀ e, x.assembly.M.chainOf (Sum.inl r, e) = x.assembly.M.chainOf (Sum.inl r, false) :=
    fun e => by
      cases e
      · rfl
      · exact x.assembly.M.chainOf_turn (Sum.inl r, false)
  have hmem : ∀ e, ∃ c top, x.assembly.endMap (Sum.inl r, e) ∈ x.diagram.graph.legs c top ∧
      x.assembly.M.mate (Sum.inl r, e) = (Sum.inl r, e) := fun e => by
    obtain ⟨c, top, h⟩ := hl e
    have h' : (Sum.inl r, e) ∈ x.legs (some c) top := hz e ▸ List.mem_map_of_mem h
    refine ⟨Finite.equivFin (Cut.Coupon D) (some c), top, List.mem_map.2 ⟨_, ?_, rfl⟩,
      x.legs_unmatched _ _ _ h'⟩
    rw [Equiv.symm_apply_apply]
    exact h'
  have hfst : ∀ e, (x.assembly.endMap (Sum.inl r, e)).1 =
      (x.assembly.endMap (Sum.inl r, false)).1 := fun e => congrArg x.assembly.idx (hch e)
  refine ⟨(x.assembly.endMap (Sum.inl r, false)).1, fun e => ?_, fun r' h => ?_⟩
  · obtain ⟨e', he'⟩ : ∃ e', (x.assembly.endMap (Sum.inl r, e')).2 = e := by
      by_contra! h
      have h₁ := h false
      have h₂ := h true
      have := x.assembly.endMap_inj (hmem false).choose_spec.choose_spec.2
        (hmem true).choose_spec.choose_spec.2 (Prod.ext (hfst true).symm (by
          revert h₁ h₂
          cases e <;> simp +contextual))
      simp at this
    obtain ⟨c, top, h, -⟩ := hmem e'
    exact ⟨c, top, (Prod.ext (hfst e') he' : x.assembly.endMap (Sum.inl r, e') = (_, e)) ▸ h⟩
  · have hs := x.assembly.M.chainOf_start (x.assembly.chain r')
    rw [cutRibbon] at h
    generalize x.assembly.M.start (x.assembly.chain r') = z at h hs
    obtain ⟨p | u, e⟩ := z
    · obtain rfl : p = r := h
      exact (x.assembly.idx_chain r').symm.trans (congrArg x.assembly.idx (hs.symm.trans (hch e)))
    · exact absurd h.symm hr

end Cut

variable [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)

/-- **Morphisms slide along the ribbons** of a diagram. -/
theorem presentedVal_eq_of_isSlidBy {D : Diagram A B} {κ : D.graph.Colouring V}
    {hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1}
    {hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
      D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
      (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts}
    {r : Fin D.graph.ribbons} (hr : ∀ e, ∃ c top, (r, e) ∈ D.graph.legs c top)
    {f : ∀ r', D.colouring.ribbon r' ⟶ κ.ribbon r'} (hf : ∀ r', r' ≠ r → ∃ e, f r' = eqToHom e)
    (hc : ∀ c, IsSlidBy D.colouring κ f c) :
    D.presentedVal hθ hA hB = (D.recolour κ hcov hfree).presentedVal hθ hA hB := by
  induction hn : D.graph.numCircles using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hann : ∀ r, D.graph.annular r = false
    · rw [presentedVal_eq_val hθ hA hB hann,
        presentedVal_eq_val (D := D.recolour κ hcov hfree) hθ hA hB hann]
      exact val_eq_of_isSlidBy hθ hA hB hann hr hf hc
    · push Not at hann
      obtain ⟨ρ, hρ⟩ := hann
      replace hρ : D.graph.annular ρ = true := by simpa using hρ
      obtain ⟨x, rfl, -, -, -, hx⟩ := D.exists_cut ρ (s₀ := 1 / 2) ⟨by norm_num, by norm_num⟩
        Filter.univ_mem
      have hx' : (recolourCut x κ hcov hfree).IsChord := ⟨hx.arc_eq, hx.tangent, hx.front⟩
      have hne : r ≠ x.r := by
        rintro rfl
        obtain ⟨c, top, h⟩ := hr true
        exact D.graph.annular_not_leg _ _ _ _ hρ h
      obtain ⟨r₁, hr₁, hr₁'⟩ := exists_cutRibbon_eq x hne hr
      refine ((x.isErasure_diagram hx).presentedVal_eq hθ hA hB).symm.trans (Eq.trans ?_
        (((recolourCut x κ hcov hfree).isErasure_diagram hx').presentedVal_eq hθ hA hB))
      rw [diagram_recolourCut]
      exact ih _ (hn ▸ x.numCircles_diagram_lt hρ)
        (hfree := mem_pts_cutColouring x κ hcov hfree) hr₁ (fun r' h => hf _ fun e => h (hr₁' r' e))
        (isSlidBy_cut x κ hcov hfree hc (hf _ hne.symm)) rfl

/-- **A morphism slides along a ribbon.** Let the colour of every coupon be a composite in which a
morphism `h` stands at the end of the ribbon `r` and identities stand at the other legs.  With `h`
at the start of `r`, and with the target of `h` as colour of `r`, the diagram has the same value. -/
theorem presentedVal_eq_of_slid (D : Diagram A B) (κ : D.graph.Colouring V)
    (hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1)
    (hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
      D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
      (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts)
    {r : Fin D.graph.ribbons} (hr : ∀ e, ∃ c top, (r, e) ∈ D.graph.legs c top)
    (hκ : ∀ r', r' ≠ r → κ.ribbon r' = D.colouring.ribbon r')
    (h : D.colouring.ribbon r ⟶ κ.ribbon r) (hc : ∀ c, IsSlidAt D.colouring κ r h c) :
    D.presentedVal hθ hA hB = (D.recolour κ hcov hfree).presentedVal hθ hA hB :=
  presentedVal_eq_of_isSlidBy hθ hA hB hr (f := ribbonHom h hκ)
    (fun _ e => ⟨_, ribbonHom_of_ne h hκ e⟩) fun c => (hc c).isSlidBy hκ

end FurtherNotions.KirbyPair
