/-
Ribbon graphs without their ribbons of trivial colour.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.Lemmas.RibbonGraph.EraseRibbons
import Canon.RibbonGraph.Deformation

/-!
# Ribbons of trivial colour

The ribbons of a coloured ribbon graph whose colour is the unit, and the coupons whose colour is the
identity of the unit, can be erased.  In a strict category in which the unit has no factors the
other ribbons and coupons form a coloured ribbon graph again, with the same colours.

## Main definitions

* `FurtherNotions.KirbyValue.HasPrimeUnit`: only the unit is a factor of the unit.  Kirby tangles with
  the feet of 1-handles have this property.
* `FurtherNotions.KirbyValue.erasedFigure`: a figure without its ribbons and coupons of trivial colour.
* `FurtherNotions.KirbyValue.erased`: a diagram without them.

## Main results

* `FurtherNotions.KirbyValue.isDeformableTo_erased`: deformations are kept.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict)

universe w v u

noncomputable section

namespace FurtherNotions.KirbyValue

section Part

variable (Γ : RibbonGraphB) (P : Fin Γ.ribbons → Prop) (Q : Fin Γ.coupons → Prop)

/-- A numbering of the elements of a finite type with a property. -/
def numbering {n : ℕ} (P : Fin n → Prop) : Fin (Nat.card {i // P i}) ≃ {i // P i} :=
  (Finite.equivFin _).symm

open Classical in
/-- A base of a ribbon with the property `P`, in the numbering of these ribbons. -/
def partLeg (b : Fin Γ.ribbons × Bool) : Option (Fin (Nat.card {r // P r}) × Bool) :=
  if h : P b.1 then some ((numbering P).symm ⟨b.1, h⟩, b.2) else none

variable {Γ P}

/-- The base of a ribbon in the numbering of the part. -/
theorem partLeg_eq_some {b : Fin Γ.ribbons × Bool} {b' : Fin (Nat.card {r // P r}) × Bool} :
    partLeg Γ P b = some b' ↔ b = ((numbering P b'.1 : Fin Γ.ribbons), b'.2) := by
  obtain ⟨r, e⟩ := b
  obtain ⟨r', e'⟩ := b'
  unfold partLeg
  split_ifs with h
  · simp only [Option.some.injEq, Prod.mk.injEq, Equiv.symm_apply_eq]
    rw [Subtype.ext_iff]
  · simp only [Prod.mk.injEq, false_iff, not_and]
    rintro rfl
    exact absurd (numbering P r').2 h

variable (Γ P)

/-- The part of a ribbon graph that consists of the ribbons with the property `P` and the coupons
with the property `Q`. -/
abbrev part : RibbonGraphB where
  ribbons := Nat.card {r // P r}
  coupons := Nat.card {c // Q c}
  dir r := Γ.dir (numbering P r)
  annular r := Γ.annular (numbering P r)
  legs c top := (Γ.legs (numbering Q c) top).filterMap (partLeg Γ P)
  legs_nodup c top := (Γ.legs_nodup _ top).filterMap fun b b' a h h' =>
    (partLeg_eq_some.1 h).trans (partLeg_eq_some.1 h').symm
  legs_disjoint c top c' top' h b hb hb' := by
    simp only [List.mem_filterMap, partLeg_eq_some, exists_eq_right] at hb hb'
    refine Γ.legs_disjoint _ top _ top' (fun e => h ?_) hb hb'
    rw [Prod.mk.injEq] at e ⊢
    exact ⟨(numbering Q).injective (Subtype.ext e.1), e.2⟩
  annular_not_leg r e c top h hb := by
    simp only [List.mem_filterMap, partLeg_eq_some, exists_eq_right] at hb
    exact Γ.annular_not_leg _ e _ top h hb

variable {Γ P Q}

/-- The legs of a coupon of the part are those of the coupon in the given graph. -/
theorem mem_legs_part {c : Fin (Nat.card {c // Q c})} {top : Bool}
    {b : Fin (Nat.card {r // P r}) × Bool} : b ∈ (part Γ P Q).legs c top ↔
      ((numbering P b.1 : Fin Γ.ribbons), b.2) ∈ Γ.legs (numbering Q c) top := by
  change b ∈ List.filterMap _ _ ↔ _
  simp only [List.mem_filterMap, partLeg_eq_some, exists_eq_right]

/-- The bases that are left of a list of bases form a sublist. -/
theorem sublist_filterMap_partLeg (l : List (Fin Γ.ribbons × Bool)) :
    ((l.filterMap (partLeg Γ P)).map fun b => ((numbering P b.1 : Fin Γ.ribbons), b.2)).Sublist
      l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons b l ih =>
    rcases h : partLeg Γ P b with _ | b'
    · rw [List.filterMap_cons_none h]
      exact ih.cons _
    · rw [List.filterMap_cons_some h, List.map_cons, ← partLeg_eq_some.1 h]
      exact ih.cons_cons _

/-- If the ribbons at the omitted coupons are omitted, then free bases are free in the whole
graph. -/
theorem isFree_part (h : ∀ c, ¬ Q c → ∀ top, ∀ b ∈ Γ.legs c top, ¬ P b.1)
    (b : Fin (Nat.card {r // P r}) × Bool) :
    (part Γ P Q).IsFree b ↔ Γ.IsFree ((numbering P b.1 : Fin Γ.ribbons), b.2) := by
  refine and_congr_right fun _ => ⟨fun hb c top hc => ?_, fun hb c top hc =>
    hb _ top (mem_legs_part.1 hc)⟩
  by_cases hQ : Q c
  · refine hb ((numbering Q).symm ⟨c, hQ⟩) top (mem_legs_part.2 ?_)
    rwa [Equiv.apply_symm_apply]
  · exact h c hQ top _ hc (numbering P b.1).2

end Part

/-- The unit is its own dual, by identities, and only the unit is a factor of the unit. -/
class HasPrimeUnit (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] :
    Prop where
  eq_unit_of_tensor_eq {X Y : V} (h : X ⊗ Y = 𝟙_ V) : X = 𝟙_ V ∧ Y = 𝟙_ V
  dual_eq_unit_iff {X : V} : Xᘁ = 𝟙_ V ↔ X = 𝟙_ V
  arrow_coevaluation {X : V} (h : X = 𝟙_ V) : Arrow.mk (η_ X Xᘁ) = Arrow.mk (𝟙 (𝟙_ V))
  arrow_evaluation {X : V} (h : X = 𝟙_ V) : Arrow.mk (ε_ X Xᘁ) = Arrow.mk (𝟙 (𝟙_ V))

section Kirby

open Kirby Kirby.KirbyTangleCat KirbyPlug

attribute [local instance] KirbyValue.rightRigidCategory

instance hasPrimeUnit_kirbyTangleCat : HasPrimeUnit KirbyTangleCat where
  eq_unit_of_tensor_eq {X Y} h := by
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.1 (congrArg KirbyTangleCat.ends h)
    exact ⟨congrArg KirbyTangleCat.mk h₁, congrArg KirbyTangleCat.mk h₂⟩
  dual_eq_unit_iff := Iff.rfl
  arrow_coevaluation := by
    rintro X rfl
    exact congrArg Arrow.mk (bundlePairing_coevaluation _)
  arrow_evaluation := by
    rintro X rfl
    exact congrArg Arrow.mk (bundlePairing_evaluation _)

open Enlargement in
instance hasPrimeUnit_obj {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [HasPrimeUnit C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} {E : Enlargement.{w} R} :
    HasPrimeUnit E.Obj where
  eq_unit_of_tensor_eq {X Y} h := by
    obtain ⟨h₁, h₂⟩ := HasPrimeUnit.eq_unit_of_tensor_eq (congrArg Obj.base h)
    exact ⟨Obj.ext h₁, Obj.ext h₂⟩
  dual_eq_unit_iff {X} := ⟨fun h => Obj.ext (HasPrimeUnit.dual_eq_unit_iff.1 (congrArg Obj.base h)),
    fun h => Obj.ext (HasPrimeUnit.dual_eq_unit_iff.2 (congrArg Obj.base h))⟩
  arrow_coevaluation h := congrArg
    (fun f : Arrow C => Arrow.mk (incl f.hom : (⟨f.left⟩ : E.Obj) ⟶ ⟨f.right⟩))
    (HasPrimeUnit.arrow_coevaluation (congrArg Obj.base h))
  arrow_evaluation h := congrArg
    (fun f : Arrow C => Arrow.mk (incl f.hom : (⟨f.left⟩ : E.Obj) ⟶ ⟨f.right⟩))
    (HasPrimeUnit.arrow_evaluation (congrArg Obj.base h))

end Kirby

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

section Objects

variable [IsStrict V]

/-- The tensor product of a list is that of its first entry and of the rest. -/
theorem tensorList_cons_eq (X : V) (l : List V) : tensorList (X :: l) = X ⊗ tensorList l := by
  cases l with
  | nil =>
    obtain ⟨h, -⟩ := IsStrict.exists_rightUnitor_eq X
    exact h.symm
  | cons Y l => rfl

variable [RightRigidCategory V] [HasPrimeUnit V]

/-- The factors of a tensor product that is the unit are units. -/
theorem eq_unit_of_tensorList_eq {l : List V} (h : tensorList l = 𝟙_ V) : ∀ X ∈ l, X = 𝟙_ V := by
  induction l with
  | nil => simp
  | cons X l ih =>
    rw [tensorList_cons_eq] at h
    obtain ⟨h₁, h₂⟩ := HasPrimeUnit.eq_unit_of_tensor_eq h
    simpa [h₁] using ih h₂

omit [IsStrict V] in
/-- The colour of a leg is the unit exactly when that of its ribbon is. -/
theorem legColour_eq_unit_iff {Γ : RibbonGraphB} {col : Fin Γ.ribbons → V} {below : Bool}
    {b : Fin Γ.ribbons × Bool} : Γ.legColour col below b = 𝟙_ V ↔ col b.1 = 𝟙_ V := by
  unfold legColour
  split_ifs
  · rfl
  · exact HasPrimeUnit.dual_eq_unit_iff

/-- The objects at the coupons do not change when ribbons of trivial colour are omitted. -/
theorem baseColour_part {Γ : RibbonGraphB} {P : Fin Γ.ribbons → Prop} {Q : Fin Γ.coupons → Prop}
    {col : Fin Γ.ribbons → V} (h : ∀ r, ¬ P r → col r = 𝟙_ V) (c : Fin (Nat.card {c // Q c}))
    (top : Bool) : (part Γ P Q).baseColour (fun r => col (numbering P r)) c top =
      Γ.baseColour col (numbering Q c) top := by
  unfold baseColour
  generalize (!top) = below
  change tensorList ((List.filterMap (partLeg Γ P) _).map _) = _
  induction Γ.legs (numbering Q c) top with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, tensorList_cons_eq]
    rcases hb : partLeg Γ P b with _ | b'
    · have h1 : col b.1 = 𝟙_ V := h _ fun hP => by simp [partLeg, hP] at hb
      obtain ⟨h2, -⟩ := IsStrict.exists_leftUnitor_eq (tensorList (l.map (Γ.legColour col below)))
      rw [List.filterMap_cons_none hb, legColour_eq_unit_iff.2 h1, h2]
      exact ih
    · rw [List.filterMap_cons_some hb, List.map_cons, tensorList_cons_eq, ih,
        partLeg_eq_some.1 hb]
      rfl

end Objects

/-- A figure without its ribbons whose colour is the unit and its coupons whose colour is the
identity of the unit. -/
def erasedFigure (T : Figure V) : Figure V :=
  ({z ∈ T.1 | z.2.2.2 ≠ 𝟙_ V}, {w ∈ T.2 | w.2 ≠ Arrow.mk (𝟙 (𝟙_ V))})

variable [RightRigidCategory V]

/-- The ribbon graph that is left when the ribbons whose colour is the unit and the coupons whose
colour is the identity of the unit are omitted. -/
abbrev erasedGraph {Γ : RibbonGraphB} (φ : Γ.Colouring V) : RibbonGraphB :=
  part Γ (fun r => φ.ribbon r ≠ 𝟙_ V) fun c => Arrow.mk (φ.coupon c) ≠ Arrow.mk (𝟙 (𝟙_ V))

variable [IsStrict V] [HasPrimeUnit V]

/-- The colours of the ribbons and coupons that are left. -/
def erasedColouring {Γ : RibbonGraphB} (φ : Γ.Colouring V) : (erasedGraph φ).Colouring V where
  ribbon r := φ.ribbon (numbering _ r)
  coupon c := eqToHom (baseColour_part (fun _ => not_not.1) c false) ≫ φ.coupon (numbering _ c) ≫
    eqToHom (baseColour_part (fun _ => not_not.1) c true).symm

/-- The coupons that are left keep their colours. -/
theorem arrow_erasedColouring {Γ : RibbonGraphB} (φ : Γ.Colouring V)
    (c : Fin (erasedGraph φ).coupons) : Arrow.mk ((erasedColouring φ).coupon c) =
      Arrow.mk (φ.coupon (numbering _ c)) := by
  simp [erasedColouring]

/-- The ends of ribbons that are left are free exactly when they were free. -/
theorem isFree_erasedGraph {Γ : RibbonGraphB} (φ : Γ.Colouring V)
    (b : Fin (erasedGraph φ).ribbons × Bool) :
    (erasedGraph φ).IsFree b ↔ Γ.IsFree ((numbering _ b.1 : Fin Γ.ribbons), b.2) := by
  refine isFree_part (fun c hc top b hb => not_not.2 ?_) b
  rw [not_not, Arrow.mk_eq_mk_iff] at hc
  obtain ⟨h₁, h₂, -⟩ := hc
  have h : Γ.baseColour φ.ribbon c top = 𝟙_ V := by
    cases top
    exacts [h₁, h₂]
  exact legColour_eq_unit_iff.1 (eq_unit_of_tensorList_eq h _ (List.mem_map_of_mem hb))

variable {A B A' B' : Boundary V}

/-- **A diagram without its ribbons and coupons of trivial colour.** -/
def erased (hA : A'.pts = {a ∈ A.pts | a.2.2.1 ≠ 𝟙_ V}) (hB : B'.pts = {a ∈ B.pts | a.2.2.1 ≠ 𝟙_ V})
    (T : Diagram A B) : Diagram A' B' where
  graph := erasedGraph T.colouring
  colouring := erasedColouring T.colouring
  strand r := T.strand (numbering _ r)
  framing r := T.framing (numbering _ r)
  plaque c := T.plaque (numbering _ c)
  boundary_covered top a ha := by
    have ha' : a ∈ (if top then B else A).pts ∧ a.2.2.1 ≠ 𝟙_ V := by
      cases top
      exacts [hA.le ha, hB.le ha]
    obtain ⟨⟨r, e⟩, hb, h⟩ := T.boundary_covered top a ha'.1
    obtain ⟨top', a', h1, h2, -, h3, -⟩ := T.free_end _ hb
    have h4 := h3.symm.trans h
    simp only [Prod.mk.injEq] at h4
    obtain rfl : top' = top := level_injective h4.2.2
    obtain rfl : a' = a := Boundary.position_injective _ _ h1 _ ha'.1 (Prod.ext h4.1 h4.2.1)
    refine ⟨((numbering _).symm ⟨r, h2 ▸ ha'.2⟩, e), (isFree_erasedGraph _ _).2 ?_, ?_⟩
    · rwa [Equiv.apply_symm_apply]
    · rwa [Equiv.apply_symm_apply]
  plaque_upward c := T.plaque_upward _
  strand_contDiff r := T.strand_contDiff _
  framing_contDiff r := T.framing_contDiff _
  plaque_contDiff c := T.plaque_contDiff _
  framing_independent r := T.framing_independent _
  plaque_immersion c := T.plaque_immersion _
  annular_periodic r := T.annular_periodic _
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := T.strand_injective _ _ s s' hs hs' h
    exact ⟨(numbering _).injective (Subtype.ext h1), h2⟩
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨h1, h2⟩ := T.plaque_injective _ _ q q' hq hq' h
    exact ⟨(numbering _).injective (Subtype.ext h1), h2⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, h1, h2⟩ := T.strand_plaque _ _ s q hs hq h
    exact ⟨e, top, mem_legs_part.2 h1, h2⟩
  legs_attached c top := by
    obtain ⟨xs, hsort, hxs, h⟩ := T.legs_attached (numbering _ c) top
    obtain ⟨xs', hsub, h'⟩ := exists_sublist_forall₂ (sublist_filterMap_partLeg _) h
    exact ⟨xs', (List.sortedLT_iff_pairwise.1 hsort |>.sublist hsub).sortedLT,
      fun x hx => hxs x (hsub.subset hx), List.forall₂_map_left_iff.1 h'⟩
  strand_mem_openCube r s hs h := T.strand_mem_openCube _ s hs fun e he =>
    h e ((isFree_erasedGraph _ (r, e)).2 he)
  plaque_mem_openCube c := T.plaque_mem_openCube _
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := T.free_end _ ((isFree_erasedGraph _ b).1 hb)
    refine ⟨top, a, ?_, h1, h2, h3⟩
    have h4 : a.2.2.1 ≠ 𝟙_ V := h1 ▸ (numbering _ b.1).2
    cases top
    exacts [hA.ge ⟨ha, h4⟩, hB.ge ⟨ha, h4⟩]

variable (hA : A'.pts = {a ∈ A.pts | a.2.2.1 ≠ 𝟙_ V})
  (hB : B'.pts = {a ∈ B.pts | a.2.2.1 ≠ 𝟙_ V})

/-- The figure of the diagram without its ribbons and coupons of trivial colour. -/
theorem figure_erased (T : Diagram A B) : (erased hA hB T).figure = erasedFigure T.figure := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨⟨_, s, hs, a, ha, b, hb, c, rfl⟩, (numbering _ r).2⟩
    · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, h⟩
      obtain ⟨r', hr⟩ := (numbering _).surjective (⟨r, h⟩ : {r // T.colouring.ribbon r ≠ 𝟙_ V})
      obtain rfl : (numbering _ r' : Fin T.graph.ribbons) = r := congrArg Subtype.val hr
      exact ⟨r', s, hs, a, ha, b, hb, c, rfl⟩
  · constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨_, Prod.ext rfl (arrow_erasedColouring _ c).symm⟩, fun h => (numbering _ c).2
        ((arrow_erasedColouring _ c).symm.trans h)⟩
    · rintro ⟨⟨c, rfl⟩, h⟩
      obtain ⟨c', hc⟩ := (numbering _).surjective
        (⟨c, h⟩ : {c // Arrow.mk (T.colouring.coupon c) ≠ Arrow.mk (𝟙 (𝟙_ V))})
      obtain rfl : (numbering _ c' : Fin T.graph.coupons) = c := congrArg Subtype.val hc
      exact ⟨c', Prod.ext rfl (arrow_erasedColouring _ c')⟩

/-- The curves, framings and squares that are left. -/
def erasedData (x : Σ Γ : RibbonGraphB, Γ.Colouring V ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) :
    Σ Γ : RibbonGraphB, Γ.Colouring V ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨erasedGraph x.2.1, erasedColouring x.2.1, fun r => x.2.2.1 (numbering _ r),
    fun r => x.2.2.2.1 (numbering _ r), fun c => x.2.2.2.2 (numbering _ c)⟩

/-- **Deformations are kept** when ribbons and coupons of trivial colour are erased. -/
theorem isDeformableTo_erased {T T' : Diagram A B} (h : T.IsDeformableTo T') :
    (erased hA hB T).IsDeformableTo (erased hA hB T') := by
  induction h with
  | rel T T' h =>
    obtain h | ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
    · exact .rel _ _ (Or.inl (by rw [figure_erased, figure_erased, h]))
    · refine .rel _ _ (Or.inr ⟨fun r => γ (numbering _ r), fun r => ν (numbering _ r),
        fun c => κ (numbering _ c), fun r => hγ _, fun r => hν _, fun c => hκ _, fun t ht => ?_,
        congrArg erasedData h0, congrArg erasedData h1⟩)
      obtain ⟨S, hSt⟩ := hS t ht
      exact ⟨erased hA hB S, congrArg erasedData hSt⟩
  | refl T => exact Relation.EqvGen.refl _
  | symm T T' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans T T' T'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end FurtherNotions.KirbyValue

end
