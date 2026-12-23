/-
The boxes of a handle slide, turned upside down.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.SlideBox
import Canon.Lemmas.FurtherNotions.KirbyRoute.Moved
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedValue

/-!
# The boxes of a handle slide, turned upside down

In the boxes of `FurtherNotions.KirbyPlug.exists_slide` the strand that slides runs on the left of the
component over which it slides.  Here the boxes are turned by a half turn: the component runs on the
left.

## Main results

* `FurtherNotions.KirbyPlug.exists_turned_slide`: the two boxes.
* `FurtherNotions.KirbyRoute.Route.isMoved_box_down`: a morphism is led along a component that runs
  down on the left of a further strand.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat
open FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open RibbonGraphB hiding strands

noncomputable section

attribute [local instance] FurtherNotions.KirbyValue.rightRigidCategory FurtherNotions.KirbyPlug.arrowMonoid

namespace FurtherNotions.KirbyPlug

open KirbyRoute

/-- A maximum with a minimum above it, on the left of a strand, turned upside down. -/
theorem rightAdjointMate_turnBack :
    rightAdjointMate turnBack = strand ◁ (capOne ≫ cupOne) := by
  have e : turnBack = Undotted.toKirby.map
      ((Undotted.capOne ≫ Undotted.cupOne) ▷ Undotted.bundle 1) := by
    rw [turnBack, associator_eq, eqToIso.hom, eqToIso.inv, eqToHom_refl]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have h : Undotted.turned ((Undotted.capOne ≫ Undotted.cupOne) ▷ Undotted.bundle 1) =
      Undotted.bundle 1 ◁ (Undotted.capOne ≫ Undotted.cupOne) := by
    rw [← tensorHom_id, Undotted.turned_tensorHom, Undotted.turned_comp, Undotted.turned_cupOne,
      Undotted.turned_capOne, Undotted.turned_id, eqToHom_refl]
    exact ((Category.id_comp _).trans (Category.comp_id _)).trans (id_tensorHom _ _)
  rw [e]
  refine (KirbyValue.toKirby_turned _).symm.trans ?_
  rw [h]
  exact Undotted.toKirby_whiskerLeft _ _

variable {N : ℕ}

/-- A morphism made with some handles, turned upside down. -/
theorem rightAdjointMate_used {X Y : KirbyFeet N} (J : Set (Fin N)) (f : X.base ⟶ Y.base) :
    rightAdjointMate (used J f : X ⟶ Y) = used J (rightAdjointMate f) := by
  change incl (ρ_ _).inv ≫ _ ◁ incl (η_ X.base X.baseᘁ) ≫ _ ◁ (used J f : X ⟶ Y) ▷ _ ≫
    (α_ _ _ _).inv ≫ incl (ε_ Y.base Y.baseᘁ) ▷ _ ≫ incl (λ_ _).hom = _
  rw [Enlargement.associator_inv, used_whiskerRight, whiskerLeft_used, incl_whiskerRight,
    whiskerLeft_incl, incl_comp, incl_comp, used_comp_incl, incl_comp_used, incl_comp_used]
  rfl

/-- **The two boxes of a handle slide, turned upside down.**  In a box with the strands `K` and `J`
the identity, with a new handle `j` put in, is a composite of a morphism `g` and of a morphism
`turned c` at the strand `K`.  In the other order the handle `j` goes away as well, and `J` is
joined to the second one of the two strands of `K`, by a maximum and a minimum. -/
theorem exists_turned_slide (j : Fin N) : ∃ (c : (strands 1 : KirbyFeet N) ⟶ strands 2)
    (g : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ strands 2 ⊗ strands 1),
      g ≫ turned c ▷ strands 1 = used (X := strands 1 ⊗ strands 1) (Y := strands 1 ⊗ strands 1) {j}
        (𝟙 (strand ⊗ strand)) ∧
      turned c ▷ strands 1 ≫ g = used (X := strands 1 ⊗ (strands 1 ⊗ strands 1))
        (Y := strands 1 ⊗ (strands 1 ⊗ strands 1)) {j} (strand ◁ (capOne ≫ cupOne)) := by
  obtain ⟨c, g, h1, h2⟩ := exists_slide j
  have hc : turned (m := 2) (n := 3) (strands 1 ◁ c) = turned (m := 1) (n := 2) c ▷ strands 1 := by
    refine (Arrow.mk_inj _ _).1 ?_
    have h := arrow_mk_rightAdjointMate_tensorHom (𝟙 (strands 1 : KirbyFeet N)) c
    rw [id_tensorHom, rightAdjointMate_id] at h
    refine h.trans ?_
    rw [← tensorHom_id]
    rfl
  refine ⟨c, turned (m := 3) (n := 2) g, ?_, ?_⟩
  · rw [← hc]
    refine (turned_comp (m := 2) (n := 3) (k := 2) _ _).symm.trans
      ((congrArg (turned (m := 2) (n := 2)) h1).trans ((rightAdjointMate_used _ _).trans ?_))
    exact congrArg (used {j}) rightAdjointMate_id
  · rw [← hc]
    refine (turned_comp (m := 3) (n := 2) (k := 3) _ _).symm.trans
      ((congrArg (turned (m := 3) (n := 3)) h2).trans ((rightAdjointMate_used _ _).trans ?_))
    exact congrArg (used {j}) rightAdjointMate_turnBack

end FurtherNotions.KirbyPlug

namespace FurtherNotions.KirbyRoute.Route

variable {M N p q : ℕ} {Γ : RibbonGraphB} {ρ : Route Γ N}
    {c : (strands p : KirbyFeet M) ⟶ strands q}
  {d : Fin Γ.coupons}

/-- A coupon with two strands through it, the first one of which belongs to the curve and runs
downwards. -/
theorem isMoved_box_down {r r' : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) (hr' : r' ∈ ρ.arcs)
    {u u' : Fin Γ.ribbons × Bool} (hu : u.1 ∉ ρ.arcs) (hu' : u'.1 ∉ ρ.arcs)
    (h₀ : Γ.legs d false = [(r, !Γ.dir r), u]) (h₁ : Γ.legs d true = [(r', Γ.dir r'), u'])
    (v : (strands p ⊗ strands 1 : KirbyFeet M) ⟶ strands q ⊗ strands 1) :
    ρ.IsMoved c d (Arrow.mk (v ≫ turned c ▷ strands 1)) (Arrow.mk (turned c ▷ strands 1 ≫ v)) := by
  have e : ∀ {m n : ℕ} (f : (strands m : KirbyFeet M) ⟶ strands n),
      Arrow.mk (f ▷ strands 1) = [Arrow.mk f, Arrow.mk (𝟙 (strands 1 : KirbyFeet M))].prod :=
    fun f => by
      rw [List.prod_cons, List.prod_singleton, ← tensorHom_id]
      rfl
  have h := isMoved_of_arrow (ρ := ρ) (c := c) (d := d) (a := 𝟙 (strands p) ▷ strands 1)
    (a' := turned c ▷ strands 1) v (b := turned c ▷ strands 1) (b' := 𝟙 (strands q) ▷ strands 1)
    ?_ ?_ ?_ ?_
  · rwa [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id] at h
  · rw [e, h₀, List.map_cons, List.map_singleton, flag_eq_none hu, mark_eq_none hu, mark_start hr,
      flag_of_notMem hr (Set.notMem_empty r)]
    rfl
  · rw [e, h₀, List.map_cons, List.map_singleton, flag_eq_none hu, mark_eq_none hu, mark_start hr,
      flag_of_mem hr hr]
    rfl
  · rw [e, h₁, List.map_cons, List.map_singleton, flag_eq_none hu', mark_eq_none hu',
      mark_end hr', flag_of_notMem hr' (Set.notMem_empty r')]
    rfl
  · rw [e, h₁, List.map_cons, List.map_singleton, flag_eq_none hu', mark_eq_none hu',
      mark_end hr', flag_of_mem hr' hr']
    rfl

end FurtherNotions.KirbyRoute.Route

end
