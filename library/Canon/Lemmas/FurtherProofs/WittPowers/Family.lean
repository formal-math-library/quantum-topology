import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaSetMonoid
import Canon.Lemmas.HigherCat.LoopingReplacement
import Canon.Lemmas.FurtherProofs.WittPowers.ElementsAdditive

/-!
# The components of a `Γ`-space named by tuples of integers

A map of `Γ`-sets from the tuples of integers to the path components of a `Γ`-space `Y` names one
component of `Y⟨m⟩` for every tuple of length `m`. These components form a functor on the category
of elements of the `Γ`-set of tuples.

## Main definitions

* `FurtherProofs.WittPowers.integerTuples`: the `Γ`-set of tuples of integers.
* `FurtherProofs.WittPowers.powersFamily θ`: the components named by `θ`, and their inclusion
  `powersFamilyι θ`.
-/

open CategoryTheory HigherCat CobordismGeneral Simplicial Opposite

noncomputable section

namespace FurtherProofs.WittPowers

/-- The `Γ`-set of tuples of integers, on which pointed maps act by sums over their fibres. -/
abbrev integerTuples : SegalGamma ⥤ Type := gammaSet.obj (AddCommMonCat.of ℤ)

/-- The Segal morphisms pick the entries of a tuple. -/
theorem map_segalMorphism {m : ℕ} (a : Fin m → ℤ) (i : Fin m) :
    integerTuples.map (SegalGamma.segalMorphism m i) a = fun _ => a i :=
  (Tuples.proj a i).2

variable {Y : SegalGamma ⥤ SSet.{0}} (θ : integerTuples ⟶ Y ⋙ SSet.π₀Functor)

/-- The maps of a `Γ`-space respect the components named by tuples. -/
theorem range_le_componentsSubcomplex {e e' : integerTuples.Elements} (g : e ⟶ e') :
    SSet.Subcomplex.range ((componentsSubcomplex (Y.obj e.1) {θ.app e.1 e.2}).ι ≫ Y.map g.1) ≤
      componentsSubcomplex (Y.obj e'.1) {θ.app e'.1 e'.2} := by
  rintro ⟨L⟩ _ ⟨⟨s, hs⟩, rfl⟩ i
  have h := NatTrans.naturality_apply θ g.1 e.2
  rw [g.2] at h
  have hv : vertex ((Y.map g.1).app (op L) s) i = (Y.map g.1).app (op ⦋0⦌) (vertex s i) :=
    (NatTrans.naturality_apply (Y.map g.1) _ s).symm
  exact (congrArg SSet.π₀.mk hv).trans ((SSet.mapπ₀_mk (Y.map g.1) (vertex s i)).symm.trans
    ((congrArg (SSet.mapπ₀ (Y.map g.1)) (hs i)).trans h.symm))

/-- The components of the values of a `Γ`-space named by tuples of integers. -/
def powersFamily : integerTuples.Elements ⥤ SSet.{0} where
  obj e := componentsSubcomplex (Y.obj e.1) {θ.app e.1 e.2}
  map g := SSet.Subcomplex.lift _ (range_le_componentsSubcomplex θ g)
  map_id e := by
    rw [← cancel_mono (componentsSubcomplex _ _).ι, SSet.Subcomplex.lift_ι,
      CategoryOfElements.id_val, Y.map_id, Category.comp_id, Category.id_comp]
  map_comp g g' := by
    rw [← cancel_mono (componentsSubcomplex _ _).ι, SSet.Subcomplex.lift_ι, Category.assoc,
      SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc, CategoryOfElements.comp_val,
      Y.map_comp, Category.assoc]

/-- The inclusion of the components named by tuples of integers. -/
def powersFamilyι : powersFamily θ ⟶ CategoryOfElements.π integerTuples ⋙ Y where
  app e := (componentsSubcomplex (Y.obj e.1) {θ.app e.1 e.2}).ι
  naturality _ _ g := SSet.Subcomplex.lift_ι _ (range_le_componentsSubcomplex θ g)

end FurtherProofs.WittPowers

end
