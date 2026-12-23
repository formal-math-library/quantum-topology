import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.FurtherNotions.ModuleTensor.Bar

/-!
# The exchange of the base point and the marked point

On finite sets with a base point and one marked point, exchanging these two is a functor that does
not change the underlying pointed sets.  A module over a symmetric monoidal infinity-category
maps to its algebra over the sets with a marked point, also after the exchange: then the points
that go to the base point act.

## Main definitions

* `FurtherNotions.MarkedFin.exchange`, `FurtherNotions.NMarked.exchange`: the exchange.
* `FurtherNotions.exchangedToAlgebra`: the map of a module to its algebra after the exchange.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

namespace MarkedFin

/-- Exchange the base point and the marked point. -/
def exchange : InfinityCat.MarkedFin.{u} Unit ⥤ InfinityCat.MarkedFin.{u} Unit :=
  InfinityCat.MarkedFin.markBase ⋙ InfinityCat.MarkedFin.relabel InfinityCat.NMarked.keepFst

/-- Exchanging the base point and the marked point twice changes nothing. -/
theorem exchange_comp_exchange : exchange.{u} ⋙ exchange = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (funext fun i => by
    change (MarkedPos.markBase ((MarkedPos.markBase (f i)).relabel
      InfinityCat.NMarked.keepFst)).relabel InfinityCat.NMarked.keepFst = f i
    rcases f i with _ | _ | j <;> rfl)

/-- The exchange does not change the underlying pointed sets. -/
theorem exchange_comp_collapse :
    exchange.{u} ⋙ InfinityCat.MarkedFin.collapse = InfinityCat.MarkedFin.collapse :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (funext fun i => by
    change ((MarkedPos.markBase (f i)).relabel InfinityCat.NMarked.keepFst).elem? = (f i).elem?
    rcases f i with _ | _ | j <;> rfl)

end MarkedFin

namespace NMarked

/-- Exchange the base point and the marked point. -/
def exchange : InfinityCat.NMarked.{u} Unit ⟶ InfinityCat.NMarked.{u} Unit :=
  nerveMap MarkedFin.exchange

/-- Exchanging the base point and the marked point twice changes nothing. -/
theorem exchange_comp_exchange : exchange.{u} ≫ exchange = 𝟙 _ :=
  congrArg nerveMap MarkedFin.exchange_comp_exchange

/-- The exchange does not change the underlying pointed sets. -/
theorem exchange_collapse :
    exchange.{u} ≫ InfinityCat.NMarked.collapse = InfinityCat.NMarked.collapse :=
  congrArg nerveMap MarkedFin.exchange_comp_collapse

end NMarked

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ InfinityCat.NMarked.{u} Unit) (r : M ⟶ V)
  (h : r ≫ q = s ≫ InfinityCat.NMarked.collapse)

/-- The map of a module to its algebra over the sets with a marked point, after the exchange of the
base point and the marked one: now the points that go to the base point act. -/
noncomputable def exchangedToAlgebra : M ⟶ algebraOverMarked q Unit :=
  pullback.lift r (s ≫ NMarked.exchange) (by rw [h, Category.assoc, NMarked.exchange_collapse])

/-- The acting objects do not change. -/
@[reassoc (attr := simp)]
theorem exchangedToAlgebra_fst :
    exchangedToAlgebra q s r h ≫ pullback.fst q InfinityCat.NMarked.collapse = r :=
  pullback.lift_fst _ _ _

/-- The sets are exchanged. -/
@[reassoc (attr := simp)]
theorem exchangedToAlgebra_snd :
    exchangedToAlgebra q s r h ≫ pullback.snd q InfinityCat.NMarked.collapse =
      s ≫ NMarked.exchange :=
  pullback.lift_snd _ _ _

end FurtherNotions
