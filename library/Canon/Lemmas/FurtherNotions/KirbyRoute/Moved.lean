/-
Coupons before and after a morphism has been led along a curve.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.Stage

/-!
# Coupons at a curve along which a morphism is led

When a morphism `c : strands p ⟶ strands q` has been led along a curve of ribbons that runs through
the feet of 1-handles, the other coupons at the curve have changed: before, `c` stands where the
curve ends at the coupon, and afterwards it stands where the curve starts (`Route.IsMoved`). This
file has the coupons that occur for links in handlebodies: a coupon with one leg, at which the curve
starts or ends, a coupon with a further strand beside the curve, and coupons without legs at the
curve.
-/

open CategoryTheory MonoidalCategory Kirby DefectTQFT.RT FurtherNotions.KirbyPlug
open RibbonGraphB hiding strands

noncomputable section

namespace FurtherNotions.KirbyRoute

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {M N p q : ℕ} {Γ : RibbonGraphB} (ρ : Route Γ N)

/-- The colours `f` and `f'` of a coupon that is no foot, before and after the change of the ribbons
of the curve: they are one morphism `w`, with the change put in at the legs where the curve ends
before it, and at the legs where it starts after it. -/
def Route.IsMoved (c : (strands p : KirbyFeet M) ⟶ strands q) (d : Fin Γ.coupons)
    (f f' : Arrow (KirbyFeet M)) : Prop :=
  ∃ w : CouponHom M p q ρ.mark d, f = Arrow.mk (stageHom c (ρ.flag ∅) ρ.mark w) ∧
    f' = Arrow.mk (stageHom c (ρ.flag ρ.arcs) ρ.mark w)

namespace Route

variable {ρ} {c : (strands p : KirbyFeet M) ⟶ strands q} {d : Fin Γ.coupons}

/-- A coupon whose colours before and after have a common middle factor `m`, with the changes of the
curve at the legs in front of it and behind it, has changed as the curve demands. -/
theorem isMoved_of_arrow {P Q X X' Y Y' : KirbyFeet M} {a : X ⟶ P} {a' : X' ⟶ P} (m : P ⟶ Q)
    {b : Q ⟶ Y} {b' : Q ⟶ Y'}
    (ha : Arrow.mk a =
      ((Γ.legs d false).map fun z => Arrow.mk (change c (ρ.flag ∅ z.1) (ρ.mark z))).prod)
    (ha' : Arrow.mk a' =
      ((Γ.legs d false).map fun z => Arrow.mk (change c (ρ.flag ρ.arcs z.1) (ρ.mark z))).prod)
    (hb : Arrow.mk b =
      ((Γ.legs d true).map fun z => Arrow.mk (change c (ρ.mark z) (ρ.flag ∅ z.1))).prod)
    (hb' : Arrow.mk b' =
      ((Γ.legs d true).map fun z => Arrow.mk (change c (ρ.mark z) (ρ.flag ρ.arcs z.1))).prod) :
    ρ.IsMoved c d (Arrow.mk (a ≫ m ≫ b)) (Arrow.mk (a' ≫ m ≫ b')) := by
  rw [← arrow_mk_rowHom] at ha ha' hb hb'
  obtain ⟨-, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 ha
  obtain ⟨rfl, -, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hb
  have e : ∀ S : Set (Fin Γ.ribbons), (fun z : Fin Γ.ribbons × Bool =>
      turned (change c (ρ.flag S z.1) (ρ.mark z))) = fun z => change c (ρ.mark z) (ρ.flag S z.1) :=
    fun S => funext fun z => turned_change c _ _
  refine ⟨m, arrow_mk_comp_congr ha (arrow_mk_comp_congr rfl ?_),
    arrow_mk_comp_congr ha' (arrow_mk_comp_congr rfl ?_)⟩
  · rw [hb, e]
  · rw [hb', e]

/-- A ribbon outside the curve is marked as such, whichever ribbons have been changed. -/
theorem flag_eq_none {z : Fin Γ.ribbons × Bool} (hz : z.1 ∉ ρ.arcs) (S : Set (Fin Γ.ribbons)) :
    ρ.flag S z.1 = none :=
  if_neg hz

/-- A leg at a ribbon outside the curve is marked as such. -/
theorem mark_eq_none {z : Fin Γ.ribbons × Bool} (hz : z.1 ∉ ρ.arcs) : ρ.mark z = none :=
  if_neg hz

/-- At its end, a ribbon of the curve has the new number of strands. -/
theorem mark_end {r : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) : ρ.mark (r, Γ.dir r) = some true := by
  simp [mark, hr]

/-- At its start, a ribbon of the curve has the old number of strands. -/
theorem mark_start {r : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) : ρ.mark (r, !Γ.dir r) = some false := by
  simp [mark, hr]

/-- A coupon with one leg above it, at which the curve starts. -/
theorem isMoved_start {r : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) (h₀ : Γ.legs d false = [])
    (h₁ : Γ.legs d true = [(r, !Γ.dir r)]) (v : (strands 0 : KirbyFeet M) ⟶ strands p) :
    ρ.IsMoved c d (Arrow.mk v) (Arrow.mk (v ≫ c)) := by
  have h := isMoved_of_arrow (ρ := ρ) (c := c) (d := d) (a := 𝟙 (strands 0)) (a' := 𝟙 (strands 0))
    v (b := 𝟙 (strands p)) (b' := c) (by rw [h₀]; rfl) (by rw [h₀]; rfl) ?_ ?_
  · rwa [Category.id_comp, Category.id_comp, Category.comp_id] at h
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_start hr,
      flag_of_notMem hr (Set.notMem_empty r)]
    rfl
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_start hr, flag_of_mem hr hr]
    rfl

/-- A coupon with one leg above it, at which the curve ends. -/
theorem isMoved_end {r : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) (h₀ : Γ.legs d false = [])
    (h₁ : Γ.legs d true = [(r, Γ.dir r)]) (v : (strands 0 : KirbyFeet M) ⟶ strands q) :
    ρ.IsMoved c d (Arrow.mk (v ≫ turned c)) (Arrow.mk v) := by
  have h := isMoved_of_arrow (ρ := ρ) (c := c) (d := d) (a := 𝟙 (strands 0)) (a' := 𝟙 (strands 0))
    v (b := turned c) (b' := 𝟙 (strands q)) (by rw [h₀]; rfl) (by rw [h₀]; rfl) ?_ ?_
  · rwa [Category.id_comp, Category.id_comp, Category.comp_id] at h
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_end hr,
      flag_of_notMem hr (Set.notMem_empty r)]
    rfl
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_end hr, flag_of_mem hr hr]
    rfl

/-- A coupon with one strand through it, at which the curve runs upwards. -/
theorem isMoved_up {r r' : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) (hr' : r' ∈ ρ.arcs)
    (h₀ : Γ.legs d false = [(r, Γ.dir r)]) (h₁ : Γ.legs d true = [(r', !Γ.dir r')])
    (v : (strands q : KirbyFeet M) ⟶ strands p) :
    ρ.IsMoved c d (Arrow.mk (c ≫ v)) (Arrow.mk (v ≫ c)) := by
  have h := isMoved_of_arrow (ρ := ρ) (c := c) (d := d) (a := c) (a' := 𝟙 (strands q)) v
    (b := 𝟙 (strands p)) (b' := c) ?_ ?_ ?_ ?_
  · rwa [Category.id_comp, Category.comp_id] at h
  · rw [h₀, List.map_singleton, List.prod_singleton, mark_end hr,
      flag_of_notMem hr (Set.notMem_empty r)]
    rfl
  · rw [h₀, List.map_singleton, List.prod_singleton, mark_end hr, flag_of_mem hr hr]
    rfl
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_start hr',
      flag_of_notMem hr' (Set.notMem_empty r')]
    rfl
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_start hr', flag_of_mem hr' hr']
    rfl

/-- A coupon with one strand through it, at which the curve runs downwards. -/
theorem isMoved_down {r r' : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) (hr' : r' ∈ ρ.arcs)
    (h₀ : Γ.legs d false = [(r, !Γ.dir r)]) (h₁ : Γ.legs d true = [(r', Γ.dir r')])
    (v : (strands p : KirbyFeet M) ⟶ strands q) :
    ρ.IsMoved c d (Arrow.mk (v ≫ turned c)) (Arrow.mk (turned c ≫ v)) := by
  have h := isMoved_of_arrow (ρ := ρ) (c := c) (d := d) (a := 𝟙 (strands p)) (a' := turned c) v
    (b := turned c) (b' := 𝟙 (strands q)) ?_ ?_ ?_ ?_
  · rwa [Category.id_comp, Category.comp_id] at h
  · rw [h₀, List.map_singleton, List.prod_singleton, mark_start hr,
      flag_of_notMem hr (Set.notMem_empty r)]
    rfl
  · rw [h₀, List.map_singleton, List.prod_singleton, mark_start hr, flag_of_mem hr hr]
    rfl
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_end hr',
      flag_of_notMem hr' (Set.notMem_empty r')]
    rfl
  · rw [h₁, List.map_singleton, List.prod_singleton, mark_end hr', flag_of_mem hr' hr']
    rfl

/-- A coupon with two strands through it, the second one of which belongs to the curve. -/
theorem isMoved_box {r r' : Fin Γ.ribbons} (hr : r ∈ ρ.arcs) (hr' : r' ∈ ρ.arcs)
    {u u' : Fin Γ.ribbons × Bool} (hu : u.1 ∉ ρ.arcs) (hu' : u'.1 ∉ ρ.arcs)
    (h₀ : Γ.legs d false = [u, (r, Γ.dir r)]) (h₁ : Γ.legs d true = [u', (r', !Γ.dir r')])
    (v : (strands 1 ⊗ strands q : KirbyFeet M) ⟶ strands 1 ⊗ strands p) :
    ρ.IsMoved c d (Arrow.mk (strands 1 ◁ c ≫ v)) (Arrow.mk (v ≫ strands 1 ◁ c)) := by
  have e : ∀ {m n : ℕ} (f : (strands m : KirbyFeet M) ⟶ strands n),
      Arrow.mk (strands 1 ◁ f) = [Arrow.mk (𝟙 (strands 1 : KirbyFeet M)), Arrow.mk f].prod :=
    fun f => by
      rw [List.prod_cons, List.prod_singleton, ← id_tensorHom]
      rfl
  have h := isMoved_of_arrow (ρ := ρ) (c := c) (d := d) (a := strands 1 ◁ c)
    (a' := strands 1 ◁ 𝟙 (strands q)) v (b := strands 1 ◁ 𝟙 (strands p)) (b' := strands 1 ◁ c)
    ?_ ?_ ?_ ?_
  · rwa [whiskerLeft_id, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  · rw [e, h₀, List.map_cons, List.map_singleton, flag_eq_none hu, mark_eq_none hu, mark_end hr,
      flag_of_notMem hr (Set.notMem_empty r)]
    rfl
  · rw [e, h₀, List.map_cons, List.map_singleton, flag_eq_none hu, mark_eq_none hu, mark_end hr,
      flag_of_mem hr hr]
    rfl
  · rw [e, h₁, List.map_cons, List.map_singleton, flag_eq_none hu', mark_eq_none hu',
      mark_start hr', flag_of_notMem hr' (Set.notMem_empty r')]
    rfl
  · rw [e, h₁, List.map_cons, List.map_singleton, flag_eq_none hu', mark_eq_none hu',
      mark_start hr', flag_of_mem hr' hr']
    rfl

end Route

end FurtherNotions.KirbyRoute
