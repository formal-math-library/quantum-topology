/-
A lasagna algebra in which no label of the round unknot turns a sphere into the empty surface.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.KhovanovStudies.SurvivingClass.EmptySurfaces
import Canon.Lemmas.KhovanovStudies.SurvivingClass.ProductTheory
import Canon.Lemmas.Lasagna.ShiftedTheory

/-!
# The shifted product algebra with a marker of empty surfaces

The product of the shifted product algebra with its part on empty surfaces is a lasagna algebra
for every level `N`.  Its first factor gives `1` on the empty surface and `0` on every surface
with points, so no label of a ball meeting a sphere gives the class of the empty surface.  Its
second factor has rank one in every bidegree of every link, and diagrams with one ball keep the
value there.

## Main definitions and results

* `KhovanovStudies.SurvivingClass.theory R N`: the product.
* `KhovanovStudies.SurvivingClass.cap_ne_empty`: a sphere with a labelled ball is not the empty
  surface.
* `KhovanovStudies.SurvivingClass.snd_evaluate`: diagrams with one ball keep the second component.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna

noncomputable section

namespace KhovanovStudies.SurvivingClass

variable (R : Type) [CommRing R] (N : ℕ)

/-- The product of the part on empty surfaces of the shifted product algebra with that algebra. -/
abbrev theory : Theory.{0} R N :=
  ProductTheory.prodTheory (EmptySurfaces.restrict (ShiftedTheory.shiftedTheory R N))
    (ShiftedTheory.shiftedTheory R N)

/-- The round unknot has points. -/
theorem roundUnknot_carrier_ne_empty : roundUnknot.carrier ≠ ∅ :=
  Set.Nonempty.ne_empty ⟨Knot.SphereTube.greatCircle 0 0,
    ⟨_, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ)⟩,
    ⟨0, 1, one_pos, rfl⟩, rfl⟩

/-- **No label replaces the empty surface**: for any label a diagram from the round unknot to a
link differs from a diagram without balls and surface to that link. -/
theorem cap_ne_empty [Nontrivial R] {T : SphereLink} (C : Diagram (fun _ : Unit => roundUnknot) T)
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) T) (hZ : Z.surface.carrier = ∅)
    (d : Unit → ℤ × ℤ) (v : ∀ i, (theory R N).space roundUnknot (d i)) :
    DirectSum.of (fun p => (theory R N).space T p) (C.surface.degree N d)
        ((theory R N).evaluate C d v) ≠
      DirectSum.of (fun p => (theory R N).space T p) (Z.surface.degree N fun e : Empty => e.elim)
        ((theory R N).evaluate Z (fun e : Empty => e.elim) fun e => e.elim) := by
  intro h
  have hC : C.surface.carrier ≠ ∅ := fun hc =>
    roundUnknot_carrier_ne_empty ((EmptySurfaces.carrier_eq_empty C hc).2 ())
  let A := ShiftedTheory.shiftedTheory R N
  let e : Empty → ℤ × ℤ := fun e => e.elim
  let u : ∀ e' : Empty, EmptySurfaces.part A (e'.elim : SphereLink) (e e') := fun e' => e'.elim
  have h' : DirectSum.of (fun p => EmptySurfaces.part A T p) (C.surface.degree N d)
      (EmptySurfaces.value A C d fun i => (v i).1) =
      DirectSum.of (fun p => EmptySurfaces.part A T p) (Z.surface.degree N e)
        (EmptySurfaces.value A Z e u) := by
    refine (ProductTheory.of_eq_of_iff.1 h).1.trans ?_
    exact congrArg _ (congrArg (EmptySurfaces.value A Z e) (funext fun e' : Empty => e'.elim))
  have hzero : EmptySurfaces.value A C d (fun i => (v i).1) = 0 :=
    EmptySurfaces.value_of_nonempty A C hC d _
  have h0 := DirectSum.of_injective (β := fun p => EmptySurfaces.part A T p) _
    ((h'.symm.trans ((congrArg _ hzero).trans (map_zero _))).trans (map_zero _).symm)
  have h1 := (EmptySurfaces.value_of_empty A Z hZ e u).symm.trans (congrArg Subtype.val h0)
  refine one_ne_zero (α := R) (Eq.trans ?_ h1)
  exact (((ShiftedTheory.oddFreeProduct_apply R e fun e' => e'.elim).trans
    (if_pos fun i => i.elim)).trans (Fintype.prod_empty _)).symm.trans
      (congrArg (ShiftedTheory.oddFreeProduct R e) (funext fun e' : Empty => e'.elim))

variable {R N}

/-- A diagram with one ball keeps the second component. -/
theorem snd_evaluate {K K' : SphereLink} (E : Diagram (fun _ : Unit => K) K') (p : ℤ × ℤ)
    (x : (EmptySurfaces.restrict (ShiftedTheory.shiftedTheory R N)).space K p) (w : R) :
    ((theory R N).evaluate E (fun _ : Unit => p) fun _ => (x, w)).2 = w :=
  (ShiftedTheory.oddFreeProduct_apply R (fun _ : Unit => p) fun _ => w).trans
    ((if_pos fun _ _ _ _ => rfl).trans (Fintype.prod_unique fun _ : Unit => w))

end KhovanovStudies.SurvivingClass

end
