import Canon.Lemmas.Links.TensorCategory.ActionCoend
import Canon.Lemmas.TensorCat.GroupTheoretical.InductionModuleHom
import Canon.Published.TensorCategory.CentralInduction

/-!
# Transposes under induction to the Drinfeld centre, on a module category

Let `C` be a split semisimple rigid category acting on a category `M`, and let `V` be an object of
`C`. A natural transformation from `V ⊙ₗ -` to a module functor `F : M ⥤ M` extends to a morphism of
module functors out of the action of a central object that is induced from `V`. For the constructed
central object `CenterInduction.induction` the extension is written down in
`TensorCat.GroupTheoretical.inductionToEnd`. For every central object that acts by an induced action
`Published.TensorCategory.IsInducedAction.transpose` is defined by the universal property.

## Main results

* `Published.Links.CentralInduction.isInducedAction_induction`: the constructed central object acts
  by an induced action.
* `Published.Links.CentralInduction.inductionToEnd_eq_transpose`: the extension out of it is the
  transpose.
* `Published.Links.CentralInduction.existsUnique_iso_inductionToEnd`: the same for all central
  objects that act by an action induced from `V`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Pivotal TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open CenterInduction TensorCat.GroupTheoretical Published.TensorCategory

universe w v₁ u₁ v₂ u₂ w'

noncomputable section

namespace Published.Links.CentralInduction

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [∀ c : C, PreservesFiniteColimits (actionLeft M c)]
  {V : C}

section Unique

variable {Y Y' : DrinfeldCenter C} {i : V ⟶ (DrinfeldCenter.forget C).obj Y}
  {i' : V ⟶ (DrinfeldCenter.forget C).obj Y'}

variable (k M) in
/-- The action of a morphism from `V` to a central object. -/
def unitAction (i : V ⟶ (DrinfeldCenter.forget C).obj Y) :
    actionLeft M V ⟶ ((DrinfeldCenter.forget _).obj (centralAction k M Y)).toFunctor :=
  (curriedAction C M).map i

/-- The transpose restricts to the given natural transformation along the unit. -/
theorem unitAction_transpose (h : IsInducedAction k M Y i) {F : ModuleEnd k C M}
    (t : actionLeft M V ⟶ F.toFunctor) :
    unitAction k M i ≫ ModuleEnd.natTrans (h.transpose t) = t :=
  (Equiv.ofBijective _ (h F)).apply_symm_apply t

/-- The transpose of the unit is the identity. -/
theorem transpose_unitAction (h : IsInducedAction k M Y i) :
    h.transpose (unitAction k M i) = 𝟙 _ :=
  (Equiv.symm_apply_eq _).2 (Category.comp_id _).symm

/-- The transpose along one unit is the transpose of the other unit followed by the transpose along
the other unit. -/
theorem transpose_eq_comp (h : IsInducedAction k M Y i) (h' : IsInducedAction k M Y' i')
    {F : ModuleEnd k C M} (t : actionLeft M V ⟶ F.toFunctor) :
    h.transpose t = h.transpose (unitAction k M i') ≫ h'.transpose t := by
  refine (Equiv.symm_apply_eq _).2 ((unitAction_transpose h' t).symm.trans ?_)
  exact (congrArg (· ≫ ModuleEnd.natTrans (h'.transpose t)) (unitAction_transpose h _)).symm.trans
    (Category.assoc _ _ _)

/-- The transposes along the units of two central objects that act by actions induced from the same
object correspond under exactly one isomorphism of the two actions. -/
theorem existsUnique_iso (h : IsInducedAction k M Y i) (h' : IsInducedAction k M Y' i') :
    ∃! e : (DrinfeldCenter.forget _).obj (centralAction k M Y) ≅
        (DrinfeldCenter.forget _).obj (centralAction k M Y'),
      ∀ (F : ModuleEnd k C M) (t : actionLeft M V ⟶ F.toFunctor),
        h.transpose t = e.hom ≫ h'.transpose t := by
  refine ⟨⟨h.transpose (unitAction k M i'), h'.transpose (unitAction k M i), ?_, ?_⟩,
    fun F t => transpose_eq_comp h h' t, fun e he => Iso.ext ?_⟩
  · rw [← transpose_eq_comp, transpose_unitAction]
  · rw [← transpose_eq_comp, transpose_unitAction]
  · have := he _ (unitAction k M i')
    rw [transpose_unitAction, Category.comp_id] at this
    exact this.symm

end Unique

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  {ι : Type w'} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

/-- The extension restricts to the given natural transformation along the unit. -/
theorem map_inductionUnit_comp {F : ModuleEnd k C M} (t : actionLeft M V ⟶ F.toFunctor) :
    (curriedAction C M).map (inductionUnit X' V h) ≫
      ModuleEnd.natTrans (inductionToEnd t.app (fun g => t.naturality g) X' h) = t := by
  ext m
  change inductionUnit X' V h ⊵ₗ m ≫ inductionApp t.app X' m = t.app m
  rw [inductionUnit, ← Category.assoc, comp_actionHomLeft, Category.assoc,
    iota_inductionApp t.app (fun g => t.naturality g) X' h]
  exact inductionComp_unit t.app (fun g => t.naturality g) m

/-- A morphism of module functors out of the action of the constructed object of the centre is bent
to its restriction along the unit. -/
theorem coendBend_natTrans {F : ModuleEnd k C M} (s : centerObj k M (induction X' V h) ⟶ F) (Z : C)
    (m : M) : coendBend (conjCoend X' V h) Z ((ModuleEnd.natTrans s).app m) =
      ((curriedAction C M).map (inductionUnit X' V h) ≫ ModuleEnd.natTrans s).app (Z ⊙ₗ m) ≫
        δₗ F.toFunctor Z m := by
  refine (coendBend_eq _ Z _).trans ((congrArg₂ (fun (a : V ⟶ indObj X X' V)
    (b : indObj X X' V ⊗ Z ⟶ Z ⊗ indObj X X' V) => a ⊵ₗ (Z ⊙ₗ m) ≫
      ((αₗ _ Z m).inv ≫ b ⊵ₗ m ≫ (αₗ Z _ m).hom) ≫ Z ⊴ₗ (ModuleEnd.natTrans s).app m)
    (conjCoend_ι X' V h) (conjCoend_β X' V h Z Zᘁ)).trans ?_)
  exact (congrArg (_ ≫ ·) (ModuleEnd.δₗ_natTrans s Z m)).trans (Category.assoc _ _ _).symm

variable (k M) in
/-- The constructed object of the centre acts by an action induced from `V`. -/
theorem isInducedAction_induction :
    IsInducedAction k M (induction X' V h : DrinfeldCenter C) (inductionUnit X' V h) := by
  refine fun F => ⟨fun s s' hs => ModuleEnd.hom_ext fun m => ?_, fun t =>
    ⟨inductionToEnd t.app (fun g => t.naturality g) X' h, map_inductionUnit_comp X' h t⟩⟩
  refine (isActionCoend_conjCoend (M := M) X' V h).hom_ext fun Z => ?_
  exact (coendBend_natTrans X' h s Z m).trans ((congrArg (NatTrans.app · _ ≫ _) hs).trans
    (coendBend_natTrans X' h s' Z m).symm)

/-- The extension `TensorCat.GroupTheoretical.inductionToEnd` is the transpose
`Published.TensorCategory.IsInducedAction.transpose` along the unit of the constructed central
object. -/
theorem inductionToEnd_eq_transpose {F : ModuleEnd k C M} (t : actionLeft M V ⟶ F.toFunctor) :
    inductionToEnd t.app (fun g => t.naturality g) X' h =
      (isInducedAction_induction k M X' h).transpose t :=
  (Equiv.eq_symm_apply _).2 (map_inductionUnit_comp X' h t)

/-- `TensorCat.GroupTheoretical.inductionToEnd` and
`Published.TensorCategory.IsInducedAction.transpose` agree: if the central object `Y` acts on `M` by
an action induced from `V`, then there is exactly one isomorphism from the action of the constructed
central object to that of `Y` which carries, for every natural transformation `t` from `V ⊙ₗ -` to a
module functor, the first extension of `t` to the second. For the constructed central object itself
the two extensions are equal (`inductionToEnd_eq_transpose`). -/
theorem existsUnique_iso_inductionToEnd {Y : DrinfeldCenter C}
    {i : V ⟶ (DrinfeldCenter.forget C).obj Y} (hY : IsInducedAction k M Y i) :
    ∃! e : centerObj k M (induction X' V h) ≅ (DrinfeldCenter.forget _).obj (centralAction k M Y),
      ∀ (F : ModuleEnd k C M) (t : actionLeft M V ⟶ F.toFunctor),
        inductionToEnd t.app (fun g => t.naturality g) X' h = e.hom ≫ hY.transpose t := by
  simp only [inductionToEnd_eq_transpose]
  exact existsUnique_iso (isInducedAction_induction k M X' h) hY

end Published.Links.CentralInduction
