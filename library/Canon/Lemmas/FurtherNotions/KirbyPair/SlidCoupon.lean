/-
A morphism slides along a ribbon of a ribbon diagram without annuli.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.SlidFeet

/-!
# A morphism slides along a ribbon of a diagram without annuli

A ribbon of a ribbon diagram goes from one coupon to another one.  A morphism at its end, in the
colour of the coupon there, may be put at its start, in the colour of the coupon where the ribbon
starts.  Then the ribbon has another colour, and the diagram has the same value.

## Main definitions

* `FurtherNotions.KirbyPair.IsSlidAt`: the colours of a coupon before and after a morphism slides along
  a ribbon.
* `FurtherNotions.KirbyPair.IsSlidBy`: the same for a family of morphisms, one for every ribbon.

## Main results

* `FurtherNotions.KirbyPair.val_eq_of_isSlidBy`: morphisms slide along the ribbons of a diagram without
  annuli.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram TangleB.RibbonCat

noncomputable section

namespace FurtherNotions.KirbyPair

open KirbyPlug

variable {V : Type u} [Category.{v} V]

section Leg

variable {Γ : RibbonGraphB} {X Y : Fin Γ.ribbons → V} {r : Fin Γ.ribbons} (h : X r ⟶ Y r)
  (hne : ∀ r', r' ≠ r → Y r' = X r')

/-- A morphism between the colours of one ribbon, and the identities of the colours of the other
ribbons. -/
def ribbonHom (r' : Fin Γ.ribbons) : X r' ⟶ Y r' :=
  if e : r' = r then eqToHom (by rw [e]) ≫ h ≫ eqToHom (by rw [e]) else eqToHom (hne r' e).symm

/-- At the chosen ribbon the family has the given morphism. -/
theorem ribbonHom_self : ribbonHom h hne r = h := by
  simp [ribbonHom]

/-- At every other ribbon the family has an identity. -/
theorem ribbonHom_of_ne {r' : Fin Γ.ribbons} (e : r' ≠ r) :
    ribbonHom h hne r' = eqToHom (hne r' e).symm :=
  dif_neg e

variable [MonoidalCategory V] [RightRigidCategory V]

/-- For an equality of colours `fromSource` is an identity. -/
theorem arrow_mk_fromSource_eqToHom {X Y : V} (e : X = Y) (s : Bool) :
    Arrow.mk (fromSource (eqToHom e) s) = Arrow.mk (𝟙 (signedObj (X, !s))) := by
  subst e
  cases s <;> rfl

/-- For an equality of colours `fromTarget` is an identity. -/
theorem arrow_mk_fromTarget_eqToHom {X Y : V} (e : X = Y) (s : Bool) :
    Arrow.mk (fromTarget (eqToHom e) s) = Arrow.mk (𝟙 (signedObj (Y, !s))) := by
  subst e
  cases s
  · rfl
  · exact congrArg Arrow.mk rightAdjointMate_id

/-- A ribbon that hangs below a coupon contributes the letter whose sign is opposite to that of the
same base with the ribbon above it. -/
theorem legColour_true (Z : Fin Γ.ribbons → V) (x : Fin Γ.ribbons × Bool) :
    Γ.legColour Z true x = signedObj (Z x.1, !Γ.upward x false) := by
  rw [legColour_eq_signedObj]
  simp only [upward]
  cases x.2 <;> cases Γ.dir x.1 <;> rfl

/-- A base is the end of its ribbon exactly when the ribbon, standing above it, is directed
downwards. -/
theorem eq_end_iff (r : Fin Γ.ribbons) (e : Bool) :
    (r, e) = (r, Γ.dir r) ↔ Γ.upward (r, e) false = false := by
  simp only [upward, Prod.mk.injEq, true_and]
  cases e <;> cases Γ.dir r <;> simp

/-- A base is the start of its ribbon exactly when the ribbon, standing above it, is directed
upwards. -/
theorem eq_start_iff (r : Fin Γ.ribbons) (e : Bool) :
    (r, e) = (r, !Γ.dir r) ↔ Γ.upward (r, e) false = true := by
  simp only [upward, Prod.mk.injEq, true_and]
  cases e <;> cases Γ.dir r <;> simp

/-- Below a coupon the family puts the given morphism at the end of the chosen ribbon and identities
at all other legs. -/
theorem arrow_mk_fromSource (x : Fin Γ.ribbons × Bool) :
    Arrow.mk (fromSource (ribbonHom h hne x.1) (Γ.upward x false)) =
      if x = (r, Γ.dir r) then Arrow.mk h else Arrow.mk (𝟙 (Γ.legColour X true x)) := by
  rw [legColour_true]
  obtain ⟨r', e⟩ := x
  by_cases hr : r' = r
  · subst hr
    rw [ribbonHom_self]
    simp only [eq_end_iff]
    cases Γ.upward (r', e) false <;> rfl
  · rw [ribbonHom_of_ne h hne hr, if_neg fun h' => hr (congrArg Prod.fst h')]
    exact arrow_mk_fromSource_eqToHom _ _

/-- Above a coupon the family puts the dual of the given morphism at the end of the chosen ribbon
and identities at all other legs. -/
theorem arrow_mk_toSource (x : Fin Γ.ribbons × Bool) :
    Arrow.mk (toSource (ribbonHom h hne x.1) (Γ.upward x false)) =
      if x = (r, Γ.dir r) then Arrow.mk (rightAdjointMate h)
        else Arrow.mk (𝟙 (Γ.legColour X false x)) := by
  rw [legColour_eq_signedObj]
  obtain ⟨r', e⟩ := x
  by_cases hr : r' = r
  · subst hr
    rw [ribbonHom_self]
    simp only [eq_end_iff]
    cases Γ.upward (r', e) false <;> rfl
  · rw [ribbonHom_of_ne h hne hr, if_neg fun h' => hr (congrArg Prod.fst h')]
    exact arrow_mk_toSource_eqToHom _ _

/-- Below a coupon the family puts the dual of the given morphism at the start of the chosen ribbon
and identities at all other legs. -/
theorem arrow_mk_fromTarget (x : Fin Γ.ribbons × Bool) :
    Arrow.mk (fromTarget (ribbonHom h hne x.1) (Γ.upward x false)) =
      if x = (r, !Γ.dir r) then Arrow.mk (rightAdjointMate h)
        else Arrow.mk (𝟙 (Γ.legColour Y true x)) := by
  rw [legColour_true]
  obtain ⟨r', e⟩ := x
  by_cases hr : r' = r
  · subst hr
    rw [ribbonHom_self]
    simp only [eq_start_iff]
    cases Γ.upward (r', e) false <;> rfl
  · rw [ribbonHom_of_ne h hne hr, if_neg fun h' => hr (congrArg Prod.fst h')]
    exact arrow_mk_fromTarget_eqToHom _ _

/-- Above a coupon the family puts the given morphism at the start of the chosen ribbon and
identities at all other legs. -/
theorem arrow_mk_toTarget (x : Fin Γ.ribbons × Bool) :
    Arrow.mk (toTarget (ribbonHom h hne x.1) (Γ.upward x false)) =
      if x = (r, !Γ.dir r) then Arrow.mk h else Arrow.mk (𝟙 (Γ.legColour Y false x)) := by
  rw [legColour_eq_signedObj]
  obtain ⟨r', e⟩ := x
  by_cases hr : r' = r
  · subst hr
    rw [ribbonHom_self]
    simp only [eq_start_iff]
    cases Γ.upward (r', e) false <;> rfl
  · rw [ribbonHom_of_ne h hne hr, if_neg fun h' => hr (congrArg Prod.fst h')]
    exact (arrow_mk_toTarget_eqToHom _ _).trans (by rw [hne r' hr])

end Leg

attribute [local instance] arrowMonoid

variable [MonoidalCategory V] [RightRigidCategory V] [IsStrict V]

/-- The colours of a coupon before and after morphisms `f` slide along the ribbons: first they are
at the ends of the ribbons, and then they are at their starts. -/
def IsSlidBy {Γ : RibbonGraphB} (φ κ : Γ.Colouring V) (f : ∀ r, φ.ribbon r ⟶ κ.ribbon r)
    (c : Fin Γ.coupons) : Prop :=
  ∃ (P Q : V) (a : Γ.baseColour φ.ribbon c false ⟶ P) (m : P ⟶ Q)
    (b : Q ⟶ Γ.baseColour φ.ribbon c true) (a' : Γ.baseColour κ.ribbon c false ⟶ P)
    (b' : Q ⟶ Γ.baseColour κ.ribbon c true), φ.coupon c = a ≫ m ≫ b ∧ κ.coupon c = a' ≫ m ≫ b' ∧
    Arrow.mk a = ((Γ.legs c false).map fun x =>
      Arrow.mk (fromSource (f x.1) (Γ.upward x false))).prod ∧
    Arrow.mk b = ((Γ.legs c true).map fun x =>
      Arrow.mk (toSource (f x.1) (Γ.upward x false))).prod ∧
    Arrow.mk a' = ((Γ.legs c false).map fun x =>
      Arrow.mk (fromTarget (f x.1) (Γ.upward x false))).prod ∧
    Arrow.mk b' = ((Γ.legs c true).map fun x =>
      Arrow.mk (toTarget (f x.1) (Γ.upward x false))).prod

/-- The colours of a coupon before and after a morphism `h` slides along the ribbon `r`: first it is
at the end of `r`, and then it is at the start of `r`. -/
def IsSlidAt {Γ : RibbonGraphB} (φ κ : Γ.Colouring V) (r : Fin Γ.ribbons)
    (h : φ.ribbon r ⟶ κ.ribbon r) (c : Fin Γ.coupons) : Prop :=
  ∃ (P Q : V) (a : Γ.baseColour φ.ribbon c false ⟶ P) (m : P ⟶ Q)
    (b : Q ⟶ Γ.baseColour φ.ribbon c true) (a' : Γ.baseColour κ.ribbon c false ⟶ P)
    (b' : Q ⟶ Γ.baseColour κ.ribbon c true), φ.coupon c = a ≫ m ≫ b ∧ κ.coupon c = a' ≫ m ≫ b' ∧
    Arrow.mk a = ((Γ.legs c false).map fun x => if x = (r, Γ.dir r) then Arrow.mk h
      else Arrow.mk (𝟙 (Γ.legColour φ.ribbon true x))).prod ∧
    Arrow.mk b = ((Γ.legs c true).map fun x => if x = (r, Γ.dir r) then
      Arrow.mk (rightAdjointMate h) else Arrow.mk (𝟙 (Γ.legColour φ.ribbon false x))).prod ∧
    Arrow.mk a' = ((Γ.legs c false).map fun x => if x = (r, !Γ.dir r) then
      Arrow.mk (rightAdjointMate h) else Arrow.mk (𝟙 (Γ.legColour κ.ribbon true x))).prod ∧
    Arrow.mk b' = ((Γ.legs c true).map fun x => if x = (r, !Γ.dir r) then Arrow.mk h
      else Arrow.mk (𝟙 (Γ.legColour κ.ribbon false x))).prod

/-- A morphism that slides along one ribbon is a family of morphisms that slide along all ribbons,
with identities at the others. -/
theorem IsSlidAt.isSlidBy {Γ : RibbonGraphB} {φ κ : Γ.Colouring V} {r : Fin Γ.ribbons}
    {h : φ.ribbon r ⟶ κ.ribbon r} {c : Fin Γ.coupons} (hc : IsSlidAt φ κ r h c)
    (hne : ∀ r', r' ≠ r → κ.ribbon r' = φ.ribbon r') :
    IsSlidBy φ κ (ribbonHom h hne) c := by
  simp only [IsSlidBy, arrow_mk_fromSource, arrow_mk_toSource, arrow_mk_fromTarget,
    arrow_mk_toTarget]
  exact hc

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
  {D : Diagram A B} {κ : D.graph.Colouring V}
  {hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
    ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1}
  {hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
    D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
    (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts}

/-- **Morphisms slide along the ribbons** of a diagram without annuli. -/
theorem val_eq_of_isSlidBy (hann : ∀ r, D.graph.annular r = false) {r : Fin D.graph.ribbons}
    (hr : ∀ e, ∃ c top, (r, e) ∈ D.graph.legs c top)
    {f : ∀ r', D.colouring.ribbon r' ⟶ κ.ribbon r'} (hf : ∀ r', r' ≠ r → ∃ e, f r' = eqToHom e)
    (hc : ∀ c, IsSlidBy D.colouring κ f c) :
    D.val hθ hA hB = (D.recolour κ hcov hfree).val hθ hA hB := by
  have key : ∀ c, ∃ q : Arrow V, (∃ h', Arrow.mk (D.plug θ c) =
      comp q ((feet D.graph c).map fun b =>
        Arrow.mk (toSource (f b.1) (D.graph.upward b false))).prod h') ∧
      ∃ h', Arrow.mk ((D.recolour κ hcov hfree).plug θ c) = comp q ((feet D.graph c).map fun b =>
        Arrow.mk (toTarget (f b.1) (D.graph.upward b false))).prod h' := fun c => by
    obtain ⟨P, Q, a, m, b, a', b', h₁, h₂, ha, hb, ha', hb'⟩ := hc c
    let g : (Fin D.graph.ribbons → V) → Fin D.graph.ribbons × Bool → V × Bool := fun X x =>
      (X x.1, D.graph.upward x false)
    let g' : Fin D.graph.ribbons × Bool → V × Bool := fun x =>
      (cond (D.graph.upward x false) (D.colouring.ribbon x.1) (κ.ribbon x.1),
        D.graph.upward x false)
    obtain ⟨m₁, hm₁, e₁, k₁⟩ := exists_arrow_mk_plugOfHom θ (g := g D.colouring.ribbon) (g' := g')
      (fun x => fromSource (f x.1) (D.graph.upward x false))
      (fun x => toSource (f x.1) (D.graph.upward x false))
      (fun x => coevaluation_fromSource _ θ _) (D.graph.legs c false) (D.graph.legs c true)
      (m := m) ha hb (congrArg tensorList (D.map_signedObj_flipWord_baseWord c))
      (congrArg tensorList (D.map_signedObj_baseWord_true c).symm)
    obtain ⟨m₂, hm₂, e₂, k₂⟩ := exists_arrow_mk_plugOfHom θ (g := g κ.ribbon) (g' := g')
      (fun x => fromTarget (f x.1) (D.graph.upward x false))
      (fun x => toTarget (f x.1) (D.graph.upward x false))
      (fun x => coevaluation_fromTarget _ θ _) (D.graph.legs c false) (D.graph.legs c true)
      (m := m) ha' hb'
      (congrArg tensorList ((D.recolour κ hcov hfree).map_signedObj_flipWord_baseWord c))
      (congrArg tensorList ((D.recolour κ hcov hfree).map_signedObj_baseWord_true c).symm)
    obtain rfl := (Arrow.mk_inj _ _).1 (hm₁.symm.trans hm₂)
    refine ⟨_, ⟨e₁, Eq.trans ?_ k₁⟩, e₂, Eq.trans ?_ k₂⟩
    · rw [← h₁]
      rfl
    · rw [← h₂]
      rfl
  choose q hD hκ using key
  exact val_eq_of_feet hθ hA hB hann hr f hf q hD hκ

end FurtherNotions.KirbyPair
