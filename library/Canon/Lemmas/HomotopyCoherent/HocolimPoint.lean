/-
The homotopy colimit of a diagram whose spaces, except one, are points.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Topology.Homeomorph.Defs

/-!
# Homotopy colimits of diagrams concentrated at one object

Let `x₀` be an object of a small category such that every morphism with source `x₀` is an
identity, and let `F` be a homotopy coherent diagram whose spaces at the other objects have
at most one point. Then the homotopy colimit of `F` is the space of `F` at `x₀`.

## Main results

* `HomotopyCoherentDiagram.Hocolim.exists_homeomorph_of_forall_eqToHom`: the inclusion of the
  space at `x₀` is a homeomorphism onto the homotopy colimit.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt) {x₀ : C}

/-- If every morphism with source `x₀` is an identity, a sequence of composable morphisms that
starts at `x₀` ends at `x₀`. -/
theorem eq_of_path_of_forall_eqToHom (hx₀ : ∀ {y : C} (f : x₀ ⟶ y), ∃ h : x₀ = y, f = eqToHom h)
    {y : C} (p : Quiver.Path x₀ y) : x₀ = y := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    obtain rfl := ih
    exact (hx₀ f).1

/-- If every morphism with source `x₀` is an identity, the map of a sequence of composable
morphisms that starts at `x₀` is the identity. -/
theorem map_eq_cast_of_forall_eqToHom
    (hx₀ : ∀ {y : C} (f : x₀ ⟶ y), ∃ h : x₀ = y, f = eqToHom h) {y : C} (p : Quiver.Path x₀ y)
    (h : x₀ = y) (t : Fin (p.length - 1) → unitInterval) (a : X x₀) :
    F.map p (t, a) = cast (congrArg X h) a := by
  induction p with
  | nil => exact F.map_nil x₀ t a
  | cons p f ih =>
    obtain rfl := eq_of_path_of_forall_eqToHom hx₀ p
    obtain ⟨h', rfl⟩ := hx₀ f
    subst h'
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    rw [eqToHom_refl]
    exact (F.map_id_last p t' a).trans (ih rfl _)

/-- If every morphism with source `x₀` is an identity, every point of the piece of a sequence
that starts at `x₀` is a point of the space at `x₀`. -/
theorem mk_eq_mk_nil_of_forall_eqToHom
    (hx₀ : ∀ {y : C} (f : x₀ ⟶ y), ∃ h : x₀ = y, f = eqToHom h) {y : C} (p : Quiver.Path x₀ y)
    (t : Fin p.length → unitInterval) (a : X x₀) :
    mk F p t a = mk F (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0) a := by
  induction p with
  | nil =>
    congr 1
    funext j
    exact j.elim0
  | cons p f ih =>
    obtain rfl := eq_of_path_of_forall_eqToHom hx₀ p
    obtain ⟨h', rfl⟩ := hx₀ f
    subst h'
    obtain ⟨t', rfl⟩ := exists_eq_restrict t
    rw [eqToHom_refl]
    cases p with
    | nil =>
      refine (mk_id_first F (Quiver.Path.nil : Quiver.Path x₀ x₀) t' a).trans ?_
      congr 1
      funext j
      exact j.elim0
    | cons p₀ g =>
      exact (mk_id_later F p₀ g Quiver.Path.nil t' a).trans (ih _)

open Classical in
/-- The function on the pieces of the homotopy colimit to the space at `x₀`: the point of a
piece of a sequence that starts at `x₀`, and the base point on the other pieces. -/
noncomputable def pointCell (pt : ∀ c, X c) (x₀ : C) ⦃x y : C⦄ (p : Quiver.Path x y)
    (_ : Fin p.length → unitInterval) (a : X x) : X x₀ :=
  if h : x = x₀ then cast (congrArg X h) a else pt x₀

omit [∀ c, TopologicalSpace (X c)] in
/-- On a piece of a sequence that starts at `x₀` the function to the space at `x₀` is the
point of the piece. -/
theorem pointCell_self {y : C} (p : Quiver.Path x₀ y) (t : Fin p.length → unitInterval)
    (a : X x₀) : pointCell pt x₀ p t a = a :=
  dif_pos rfl

omit [∀ c, TopologicalSpace (X c)] in
/-- On a piece of a sequence that does not start at `x₀` the function to the space at `x₀`
is the base point. -/
theorem pointCell_of_ne {x y : C} (hx : x ≠ x₀) (p : Quiver.Path x y)
    (t : Fin p.length → unitInterval) (a : X x) : pointCell pt x₀ p t a = pt x₀ :=
  dif_neg hx

/-- The function to the space at `x₀` respects the identifications of the homotopy colimit,
if every morphism with source `x₀` is an identity and the other spaces have at most one
point. -/
theorem pointCell_rel (hx₀ : ∀ {y : C} (f : x₀ ⟶ y), ∃ h : x₀ = y, f = eqToHom h)
    (hX : ∀ c, c ≠ x₀ → Subsingleton (X c)) (c c' : HocolimCells X) (h : HocolimRel F c c') :
    cellsLift (pt x₀) (pointCell pt x₀) c = cellsLift (pt x₀) (pointCell pt x₀) c' := by
  refine cellsLift_eq_of_hocolimRel F _ _ (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_
    (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_ c c' h
  · intro w x y z p f q t a ht
    by_cases hw : w = x₀
    · subst hw
      obtain rfl := eq_of_path_of_forall_eqToHom hx₀ (p.cons f)
      rw [pointCell_self, pointCell_self]
      exact (map_eq_cast_of_forall_eqToHom F hx₀ (p.cons f) rfl _ a).symm
    · rw [pointCell_of_ne hw]
      have ha : a = pt w := (hX w hw).elim _ _
      subst ha
      rw [F.map_base]
      by_cases hy : y = x₀
      · subst hy
        exact (pointCell_self q _ _).symm
      · exact (pointCell_of_ne hy q _ _).symm
  · intro x y p t
    by_cases hx : x = x₀
    · subst hx
      exact pointCell_self p t _
    · exact pointCell_of_ne hx p t _

/-- **The homotopy colimit of a diagram concentrated at one object.** Let every morphism with
source `x₀` be an identity, and let the spaces of the diagram at the objects other than `x₀`
have at most one point. Then the inclusion of the space at `x₀` is a homeomorphism onto the
homotopy colimit, and it sends the base point to the base point. -/
theorem exists_homeomorph_of_forall_eqToHom
    (hx₀ : ∀ {y : C} (f : x₀ ⟶ y), ∃ h : x₀ = y, f = eqToHom h)
    (hX : ∀ c, c ≠ x₀ → Subsingleton (X c)) :
    ∃ e : X x₀ ≃ₜ (Hocolim F).right, e (pt x₀) = (Hocolim F).pt ∧
      ∀ a, e a = mk F (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0) a := by
  have hleft : ∀ a, lift F (pt x₀) (pointCell pt x₀) (pointCell_rel F hx₀ hX)
      (mk F (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0) a) = a :=
    fun a => pointCell_self (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0) a
  have hright : ∀ z, mk F (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0)
      (lift F (pt x₀) (pointCell pt x₀) (pointCell_rel F hx₀ hX) z) = z := by
    intro z
    induction z using induction_on with
    | base => exact mk_base F _ _
    | @mk x y p t a =>
      change mk F (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0)
        (pointCell pt x₀ p t a) = mk F p t a
      by_cases hx : x = x₀
      · subst hx
        rw [pointCell_self]
        exact (mk_eq_mk_nil_of_forall_eqToHom F hx₀ p t a).symm
      · rw [pointCell_of_ne hx, (hX x hx).elim a (pt x), mk_base, mk_base]
  have hcont : Continuous (lift F (pt x₀) (pointCell pt x₀) (pointCell_rel F hx₀ hX)) := by
    refine continuous_lift F _ _ _ fun x y p => ?_
    by_cases hx : x = x₀
    · subst hx
      have h : (fun q : (Fin p.length → unitInterval) × X x => pointCell pt x p q.1 q.2) =
          fun q => q.2 := funext fun q => pointCell_self p q.1 q.2
      rw [h]
      exact continuous_snd
    · have h : (fun q : (Fin p.length → unitInterval) × X x => pointCell pt x₀ p q.1 q.2) =
          fun _ => pt x₀ := funext fun q => pointCell_of_ne hx p q.1 q.2
      rw [h]
      exact continuous_const
  exact ⟨⟨⟨fun a => mk F (Quiver.Path.nil : Quiver.Path x₀ x₀) (fun j => j.elim0) a,
    lift F (pt x₀) (pointCell pt x₀) (pointCell_rel F hx₀ hX), hleft, hright⟩,
    continuous_mk_nil F x₀, hcont⟩, mk_base F _ _, fun a => rfl⟩

end Hocolim

end HomotopyCoherentDiagram
