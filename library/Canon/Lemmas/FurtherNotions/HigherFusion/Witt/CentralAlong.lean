import Canon.Lemmas.DrinfeldCenter.OfIso
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentralMultifusion

/-!
# Central functors along equivalences

A functor to the Drinfeld centre of `C` is carried along a monoidal equivalence from `C` to `D`,
with prescribed values in `D`.

## Main definitions

* `FurtherNotions.MugerFibre.centralAlong`: this functor.
* `FurtherNotions.MugerFibre.centralAlongCentralIso`: its identification with the functor.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FurtherNotions.MugerFibre

variable {B : Type u₁} [Category.{v₁} B] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  (Z : B ⥤ DrinfeldCenter C) (e : C ≌ D) [e.functor.Monoidal] {obj : B → D}
  (i : ∀ b, e.functor.obj ((DrinfeldCenter.forget C).obj (Z.obj b)) ≅ obj b)

/-- The braided functor between the Drinfeld centres along a monoidal equivalence. -/
abbrev centreAlong : DrinfeldCenter C ⥤ DrinfeldCenter D := CenterTransport.centerFunctor e

instance : (centreAlong e).Braided := CenterTransport.centerFunctorBraided e

/-- A functor to the Drinfeld centre of `C` carried along a monoidal equivalence `C ≌ D`, with
given values in `D`. -/
def centralAlong : B ⥤ DrinfeldCenter D :=
  (Z ⋙ centreAlong e).copyObj
    (fun b => (⟨obj b, ((centreAlong e).obj (Z.obj b)).2.ofIso (i b)⟩ : Center D))
    fun b => Center.isoOfIso ((centreAlong e).obj (Z.obj b)) (i b)

/-- The functor carried along a monoidal equivalence, up to isomorphism. -/
def centralAlongIso : Z ⋙ centreAlong e ≅ centralAlong Z e i :=
  Functor.isoCopyObj _ _ _

/-- Carrying along an equivalence preserves that images centralise each other. -/
theorem centralize_centralAlong {B' : Type*} [Category B'] {Z' : B' ⥤ DrinfeldCenter C}
    {obj' : B' → D} (i' : ∀ b, e.functor.obj ((DrinfeldCenter.forget C).obj (Z'.obj b)) ≅ obj' b)
    {b : B} {b' : B'} (h : Centralize (Z.obj b) (Z'.obj b')) :
    Centralize ((centralAlong Z e i).obj b) ((centralAlong Z' e i').obj b') :=
  (centralize_congr ((centralAlongIso Z e i).app b) ((centralAlongIso Z' e i').app b')).1
    (h.map (centreAlong e))

variable [MonoidalCategory B] [Z.Monoidal]

instance : (centralAlong Z e i).Monoidal :=
  Functor.Monoidal.transport (centralAlongIso Z e i)

instance : NatTrans.IsMonoidal (centralAlongIso Z e i).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport _

/-- The identification of a functor to the Drinfeld centre with the one carried along a monoidal
equivalence. -/
def centralAlongCentralIso : CentralIso Z (centralAlong Z e i) (𝟭 B) e.functor where
  iso := Functor.isoWhiskerRight (centralAlongIso Z e i) (DrinfeldCenter.forget D)
  isMonoidal := NatTrans.isMonoidal_of_tensor _ fun a b => by
    have h := congrArg (DrinfeldCenter.forget D).map
      (NatTrans.IsMonoidal.tensor (τ := (centralAlongIso Z e i).hom) a b)
    refine Eq.trans ?_ (h.trans (congrArg (_ ≫ ·) ?_))
    · exact congrArg (fun t => (μ e.functor _ _ ≫ e.functor.map t) ≫ (i (a ⊗ b)).hom)
        (Category.id_comp ((DrinfeldCenter.forget C).map (μ Z a b)))
    · exact ((congrArg₂ (· ≫ ·) (Category.id_comp _)
        (CategoryTheory.Functor.map_id (centralAlong Z e i ⋙ DrinfeldCenter.forget D) _)).trans
          (Category.comp_id _)).symm
  halfBraiding b X := by
    change μ e.functor _ X ≫ e.functor.map (DrinfeldCenter.halfBraiding (Z.obj b) X).hom ≫
      δ e.functor X _ ≫ e.functor.obj X ◁ (i b).hom = (i b).hom ▷ e.functor.obj X ≫
        (i b).inv ▷ _ ≫ (CenterTransport.pushIso e (Z.obj b).2 (e.functor.obj X)).hom ≫
          _ ◁ (i b).hom
    rw [CenterTransport.pushIso_functor_obj, hom_inv_whiskerRight_assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- Carrying along an equivalence preserves linearity. -/
theorem linear_centralAlong {k : Type w} [Semiring k] [Preadditive B] [Linear k B] [Preadditive C]
    [Linear k C] [Preadditive D] [Linear k D] [e.functor.Additive] [e.functor.Linear k]
    [(Z ⋙ DrinfeldCenter.forget C).Additive] [(Z ⋙ DrinfeldCenter.forget C).Linear k] :
    (centralAlong Z e i ⋙ DrinfeldCenter.forget D).Additive ∧
      (centralAlong Z e i ⋙ DrinfeldCenter.forget D).Linear k := by
  let j : (Z ⋙ DrinfeldCenter.forget C) ⋙ e.functor ≅
      centralAlong Z e i ⋙ DrinfeldCenter.forget D := (centralAlongCentralIso Z e i).iso
  have := Functor.additive_of_iso j
  exact ⟨this, Functor.linear_of_iso k j⟩

instance centralAlongBraided [BraidedCategory B] (Z : B ⥤ DrinfeldCenter C) [Z.Braided] (e : C ≌ D)
    [e.functor.Monoidal] {obj : B → D}
    (i : ∀ b, e.functor.obj ((DrinfeldCenter.forget C).obj (Z.obj b)) ≅ obj b) :
    (centralAlong Z e i).Braided where
  braided := (Functor.LaxBraided.ofNatIso (centralAlongIso Z e i)).braided

end FurtherNotions.MugerFibre
