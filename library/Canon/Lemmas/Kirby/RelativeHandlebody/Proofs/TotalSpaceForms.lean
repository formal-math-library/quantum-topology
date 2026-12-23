/-
The intersection forms of the total spaces of relative 2-handlebodies are glued along walls.
-/
import Canon.Lemmas.Kirby.RelativeHandlebody.EmptyHandlebody
import Canon.Lemmas.Kirby.RelativeHandlebody.Proofs.WallForms
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CollaredForm
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Equivalence

/-!
# The intersection forms of the morphisms of relative 2-handlebodies

Every morphism of `Kirby.HandlebodyCat` is the Kirby tangle of a relative 2-handlebody.  The
intersection forms of the total spaces of these handlebodies are glued along walls.

## Main results

* `Kirby.HandlebodyCat.exists_wallForms`
-/

open CategoryTheory Function MonoidalCategory FurtherNotions.RelativeHandlebody SingularHomology

noncomputable section

namespace Kirby.HandlebodyCat

/-- A biadditive form as a bilinear form over the integers. -/
def intForm {M : Type*} [AddCommGroup M] (B : M → M → ℤ)
    (h : ∀ x x' y, B (x + x') y = B x y + B x' y) (h' : ∀ x y y', B x (y + y') = B x y + B x y') :
    LinearMap.BilinForm ℤ M :=
  LinearMap.mk₂ ℤ B h (fun c x y => (map_zsmul (AddMonoidHom.mk' (B · y) fun x x' => h x x' y) c x))
    h' (fun c x y => map_zsmul (AddMonoidHom.mk' (B x) (h' x)) c y)

/-- Every morphism is the Kirby tangle of a relative 2-handlebody with collars. -/
theorem exists_collaredHandlebody {X Y : HandlebodyCat} (f : X ⟶ Y) :
    ∃ V : CollaredHandlebody X.genus Y.genus, kirbyTangle V.handlebody = tangle f := by
  obtain ⟨W, hW⟩ := isKirbyValue_kirbyTangle.exists_eq (tangle f) (by
    rw [tangle_comp_idClass, idClass_comp_tangle])
  obtain ⟨V, rfl⟩ := CollaredHandlebody.exists_handlebody_eq W
  exact ⟨V, hW⟩

/-- The total space of a composite is glued from the parts. -/
theorem nonempty_gluing {X Y Z : HandlebodyCat} {f : X ⟶ Y} {g : Y ⟶ Z}
    {V : CollaredHandlebody X.genus Y.genus} {V' : CollaredHandlebody Y.genus Z.genus}
    {V'' : CollaredHandlebody X.genus Z.genus} (hV : kirbyTangle V.handlebody = tangle f)
    (hV' : kirbyTangle V'.handlebody = tangle g)
    (hV'' : kirbyTangle V''.handlebody = tangle (f ≫ g)) : Nonempty (V.Gluing V' V'') :=
  CollaredHandlebody.nonempty_gluing ((isKirbyValue_kirbyTangle.eq_iff _ _).1 (by
    rw [isKirbyValue_kirbyTangle.stack, hV, hV', hV'', tangle_comp]))

/-- The identity of the unit has no classes. -/
theorem subsingleton_integralH2 {V : CollaredHandlebody 0 0}
    (h : kirbyTangle V.handlebody = tangle (𝟙 (𝟙_ HandlebodyCat))) :
    Subsingleton (integralH2 V.space) :=
  ((isKirbyValue_kirbyTangle.eq_iff _ _).1 (h.trans (isKirbyValue_kirbyTangle.cylinder
    0).symm)).subsingleton_homologyTwo V.isTotalSpace

/-- **The intersection forms of the total spaces** of relative 2-handlebodies are glued along
walls. -/
theorem exists_wallForms : ∃ G : WallForms, ∀ {X Y : HandlebodyCat} (f : X ⟶ Y),
    ∃ (V : CollaredHandlebody X.genus Y.genus) (e : integralH2 V.space ≃+ G.cycles f),
      kirbyTangle V.handlebody = tangle f ∧ ∀ x y, G.form f (e x) (e y) = V.form x y := by
  choose V hV using @exists_collaredHandlebody
  let G {X Y Z : HandlebodyCat} (f : X ⟶ Y) (g : Y ⟶ Z) : (V f).Gluing (V g) (V (f ≫ g)) :=
    (nonempty_gluing (hV f) (hV g) (hV (f ≫ g))).some
  refine ⟨{
    cycles := fun f => .of (integralH2 (V f).space)
    form := fun f => intForm (M := integralH2 (V f).space) (fun x y => (V f).form x y)
      (by simp) (by simp)
    top := fun f => (V f).top
    bottom := fun f => (V f).bottom
    below := fun f g => (integralH2Map (G f g).lower).toAddMonoidHom.toIntLinearMap
    above := fun f g => (integralH2Map (G f g).upper).toAddMonoidHom.toIntLinearMap
    wall := fun f g => (G f g).wall.toAddMonoidHom.toIntLinearMap
    form_comm := fun f x y => (V f).form_comm x y
    subsingleton_id := subsingleton_integralH2 (hV _)
    injective := fun f g => (injective_iff_map_eq_zero _).2 fun x h =>
      Prod.ext_iff.2 ((G f g).eq_zero x.1 x.2 h)
    exact := fun f g => SetLike.ext fun y => Prod.exists.trans ((G f g).wall_eq_zero_iff y).symm
    range_wall := fun f g => Submodule.ext fun v => (G f g).exists_wall_eq_iff v
    form_below := fun f g => (G f g).form_lower
    form_above := fun f g => (G f g).form_upper
    form_below_above := fun f g => (G f g).form_lower_upper
    form_below_eq := fun f g g' x hx y y' h => (G f g).form_lower_eq (G f g') hx h }, fun f =>
      ⟨V f, .refl _, hV f, fun x y => rfl⟩⟩

end Kirby.HandlebodyCat

end
