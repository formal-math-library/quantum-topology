/-
Kirby tangles as undotted tangles above a row of 1-handles.
-/
import Canon.Lemmas.FurtherNotions.AdjoinedStates.Form
import Canon.Lemmas.FurtherNotions.KirbyHandles.Undotted

/-!
# Normal forms of Kirby tangles

Every Kirby tangle can be drawn with its dotted unknots at the bottom, each with nested minima
through it, to the right of the lower ends, and with an undotted tangle above.  Two of these normal
forms are joined by a 2-deformation exactly when they are joined by the steps below.  All steps but
the first change only the last handles on the right and a simple tangle just above them.

* `exchange`: two neighbouring handles change places.
* `push`: a tangle on the right foot of a handle is pushed through the handle.
* `turn`: a full twist of the strands on a foot disappears.
* `passLeft` and `passRight`: an arc in front of the strands on a foot goes behind them.
* `erase`: a handle with a circle which runs over it once, inside `n` other strands, goes away.
* `slideOff`: a handle whose left foot is joined to another one by `n` of its strands is taken off
  these strands.

## Main definitions

* `FurtherNotions.KirbyHandles.NormalForm`: the numbers of strands of the handles and the tangle.
* `FurtherNotions.KirbyHandles.NormalForm.toHom`: the Kirby tangle.
* `FurtherNotions.KirbyHandles.NormalForm.Step`: the steps.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyHandles

open AdjoinedStates Undotted

/-- The strands on the two feet of a 1-handle. -/
abbrev legs (n : ℕ) : Undotted :=
  bundle n ⊗ bundle n

/-- A Kirby tangle in normal form: the list of the numbers of strands of the 1-handles, from the
right to the left, and an undotted tangle which starts from the lower ends and the feet. -/
abbrev NormalForm (a b : ℕ) : Type :=
  Form legs (bundle a) (bundle b)

namespace NormalForm

/-- The standing handle through which `n` strands run. -/
def feet (n : ℕ) : Form legs (𝟙_ Undotted) (legs n) :=
  ((Form.ofHom (𝟙 (𝟙_ Undotted))).state n).post (λ_ (legs n)).hom

/-- Attaching a standing handle is adding its states. -/
theorem attach_feet {A B : Undotted} (x : Form legs A B) (n : ℕ) :
    x.attach (feet n) = x.state n := by
  rw [feet, Form.attach_post, Form.attach_state, Form.attach_ofHom, Form.state_post,
    Form.post_post, Form.post_post]
  refine Eq.trans (congrArg _ ?_) (Form.post_id _)
  monoidal

/-- The row of the handles of a list beside `a` strands. -/
def row (a : ℕ) (l : List ℕ) : Form legs (bundle a) (withStates legs (bundle a) l) :=
  ⟨l, 𝟙 _⟩

open Kirby Kirby.KirbyTangleCat in
/-- The Kirby tangle of a standing handle: nested minima through a dotted unknot. -/
def standing (A : KirbyTangleCat) : 𝟙_ KirbyTangleCat ⟶ A ⊗ A :=
  cupAt A ≫ A ◁ ringAt A

open Kirby in
/-- The Kirby tangle of a row of standing handles beside `A`. -/
def rowHom (A : Undotted) :
    (l : List ℕ) → (toKirby.obj A ⟶ toKirby.obj (withStates legs A l))
  | [] => 𝟙 _
  | n :: l => rowHom A l ≫ (ρ_ (toKirby.obj (withStates legs A l))).inv ≫
      toKirby.obj (withStates legs A l) ◁ standing (KirbyTangleCat.mk n)

/-- The Kirby tangle of a normal form. -/
def toHom {a b : ℕ} (x : NormalForm a b) :
    Kirby.KirbyTangleCat.mk a ⟶ Kirby.KirbyTangleCat.mk b :=
  rowHom (bundle a) x.states ≫ toKirby.map x.hom

/-- The steps that change the last handles on the right. -/
inductive Move : ∀ X : Undotted, Form legs (𝟙_ Undotted) X → Form legs (𝟙_ Undotted) X → Prop
  | push {m n : ℕ} (f : bundle m ⟶ bundle n) (g : bundle n ⟶ bundle m)
      (h : minima m ≫ bundle m ◁ f = minima n ≫ g ▷ bundle n) :
      Move _ ((feet m).post (bundle m ◁ f)) ((feet n).post (g ▷ bundle n))
  | turn (n : ℕ) : Move _ ((feet n).post (bundle n ◁ curl n)) (feet n)
  | passLeft (n : ℕ) :
      Move (bundle 1 ⊗ (bundle n ⊗ bundle 1) ⊗ bundle n)
        (((Form.ofHom cupOne).attach (feet n)).post ((α_ _ _ _).hom ≫
          bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).hom ▷ bundle n)))
        (((Form.ofHom cupOne).attach (feet n)).post ((α_ _ _ _).hom ≫
          bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).inv ▷ bundle n)))
  | passRight (n : ℕ) :
      Move (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1)
        (((feet n).attach (Form.ofHom cupOne)).post ((α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).hom ▷ bundle 1)))
        (((feet n).attach (Form.ofHom cupOne)).post ((α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).inv ▷ bundle 1)))
  | erase (n : ℕ) : Move _ ((feet (n + 1)).post (innerCap n)) (Form.ofHom (minima n))
  | slideOff (m n : ℕ) :
      Move (bundle n ⊗ bundle m ⊗ bundle (n + m))
        (((feet n).attach (feet (n + m))).post ((α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫
            ((α_ (bundle n) (bundle n) (bundle m)).inv ≫ maxima n ▷ bundle m ≫ (λ_ _).hom) ▷
              bundle (n + m))))
        (((feet n).attach (feet m)).post ((α_ _ _ _).hom ≫
          bundle n ◁ ((β_ (bundle n) (legs m)).hom ≫ (α_ _ _ _).hom ≫
            bundle m ◁ (eqToHom (congrArg PROB.Presented.mk (Nat.add_comm m n))))))

/-- The steps between normal forms. -/
inductive Step {a b : ℕ} : NormalForm a b → NormalForm a b → Prop
  | exchange (l l' : List ℕ) (m n : ℕ)
      (T : withStates legs ((withStates legs (bundle a) l ⊗ legs n) ⊗ legs m) l' ⟶ bundle b) :
      Step
        ((((((row a l).state m).state n).post (exchange _ (legs m) (legs n)).hom).onto l').post T)
        (((((row a l).state n).state m).onto l').post T)
  | move (l : List ℕ) {X : Undotted} {s t : Form legs (𝟙_ Undotted) X} (h : Move X s t)
      (T : withStates legs (bundle a) l ⊗ X ⟶ bundle b) :
      Step (((row a l).attach s).post T) (((row a l).attach t).post T)

end NormalForm

end FurtherNotions.KirbyHandles
