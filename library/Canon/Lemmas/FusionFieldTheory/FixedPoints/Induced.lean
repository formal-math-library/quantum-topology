/-
Coinduction along an action of a subgroup.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.HomotopyFibres

/-!
# Coinduction along an action of a subgroup

Let a simplicial group `H` act on a Kan complex `Y` and freely on a simplicial group `G`,
commuting with right multiplication, as a subgroup does by left multiplication. The
`H`-equivariant maps from `G` to `Y` carry the action of `G` by right translation. A map to `Y`
from a space with an action of `G` that is `H`-equivariant along the orbit maps has an equivariant
adjunct into them.

* `FusionFieldTheory.coinducedModObj`, `FusionFieldTheory.coinducedOrbit`: the coinduced space
  with the action by right translation, and the equivariant adjuncts into it.
* `FusionFieldTheory.kanComplex_equivariantHom_of_free`: equivariant maps from a free space.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

section Kan

variable {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The equivariant maps from a free simplicial set to a Kan complex form a Kan complex. -/
theorem kanComplex_equivariantHom_of_free [SSet.KanComplex Y]
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p) :
    SSet.KanComplex (equivariantHom G P Y).toSSet := by
  have := CobordismLow.isModHom_id (G := G) (P := P)
  have := CobordismLow.isIso_orbitLift (Y := Y) (𝟙 P) hfree
  have := CobordismLow.fibration_orbitFst (Y := Y) hfree
  let q := orbitFst G P Y
  let v : orbitSSet G P ⟶ orbitSSet G P := CobordismLow.orbitMap (𝟙 P)
  let L := CobordismLow.liftSpace q v
  have : SSet.KanComplex (L : SSet.{u}) := by
    rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
    intro A B j hj
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    constructor
    intro a b sq
    have sq' : CommSq (a ≫ L.ι) Λ[n + 1, i].ι ((ihom (orbitSSet G P)).map q)
        (SSet.const (CobordismLow.homVertex v)) := ⟨by
      rw [Category.assoc, CobordismLow.liftSpace_ι_map, SSet.comp_const, SSet.comp_const]⟩
    refine ⟨⟨{ l := SSet.Subcomplex.lift sq'.lift
                (CobordismLow.range_le_liftSpace sq'.fac_right)
               fac_left := ?_
               fac_right := by apply Limits.IsTerminal.hom_ext Limits.terminalIsTerminal }⟩⟩
    rw [← cancel_mono L.ι, Category.assoc, SSet.Subcomplex.lift_ι, sq'.fac_left]
  exact kanComplex_of_isIso (CobordismLow.orbitLift Y (𝟙 P))

end Kan

variable {H G Y : SSet.{u}} [GrpObj H] [GrpObj G] [ModObj H G] [ModObj H Y]

/-- The action of `G` by right translation on the `H`-equivariant maps from `G`, when the action
of `H` on `G` commutes with right multiplication. -/
@[reducible] def coinducedModObj
    (hG : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x g : G.obj c),
      smulApp H G h (mulApp G x g) = mulApp G (smulApp H G h x) g) :
    ModObj G (equivariantHom H G Y).toSSet where
  smul :=
    { app := fun n => ↾fun x =>
        ⟨{ app := fun c b => ↾fun p => x.2.1.app c b (mulApp G p (G.map b x.1))
           naturality := fun {c d} θ b => by
            ext p
            refine Eq.trans ?_ (ihom_app_map x.2.1 b θ (mulApp G p (G.map b x.1)))
            refine congrArg (x.2.1.app d (b ≫ θ)) ?_
            exact (congrArg (mulApp G (G.map θ p)) (Functor.map_comp_apply G b θ x.1)).trans
              (map_mulApp G θ p _).symm },
          fun c b h p => (congrArg (x.2.1.app c b) (hG c h p _).symm).trans
            (x.2.2 c b h (mulApp G p (G.map b x.1)))⟩
      naturality := fun n m θ => by
        ext x
        refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
        ext p
        exact congrArg (fun g => x.2.1.app c (θ ≫ b) (mulApp G p g))
          (Functor.map_comp_apply G θ b x.1).symm }
  one_smul := by
    ext n x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (x.2.1.app c b)
      ((congrArg (mulApp G p) (map_oneApp G b)).trans (mulApp_oneApp G p))
  mul_smul := by
    ext n x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (x.2.1.app c b) ((congrArg (mulApp G p) (map_mulApp G b x.1.1 x.1.2)).trans
      (mulApp_assoc G p _ _).symm)

variable {Z : SSet.{u}} [ModObj G Z] (q : Z ⟶ Y)
  (hq : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x : G.obj c) (z : Z.obj c),
    q.app c (smulApp G Z (smulApp H G h x) z) = smulApp H Y h (q.app c (smulApp G Z x z)))

/-- The map sending a simplex `z` to `x ↦ q (x • z)`, an `H`-equivariant map from `G`: the adjunct
of a map `q` that is `H`-equivariant along the orbit maps. -/
def coinducedOrbit : Z ⟶ (equivariantHom H G Y).toSSet where
  app n := ↾fun z =>
    ⟨{ app := fun c b => ↾fun p => q.app c (smulApp G Z p (Z.map b z))
       naturality := fun {c d} θ b => by
        ext p
        refine Eq.trans ?_ (NatTrans.naturality_apply q θ _)
        exact congrArg (q.app d) ((congrArg (smulApp G Z (G.map θ p))
          (Functor.map_comp_apply Z b θ z)).trans (map_smulApp G Z θ p _).symm) },
      fun c _ h p => hq c h p _⟩
  naturality n m θ := by
    ext z
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (fun z' => q.app c (smulApp G Z p z')) (Functor.map_comp_apply Z θ b z).symm

/-- The adjuncts form an equivariant map into the coinduced space. -/
theorem isModHom_coinducedOrbit
    (hG : ∀ (c : SimplexCategoryᵒᵖ) (h : H.obj c) (x g : G.obj c),
      smulApp H G h (mulApp G x g) = mulApp G (smulApp H G h x) g) :
    letI := coinducedModObj (Y := Y) hG
    IsModHom G (coinducedOrbit q hq) := by
  let _ := coinducedModObj (Y := Y) hG
  refine (isModHom_iff_smulApp G _ _ _).2 fun n g z => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  exact congrArg (q.app c) ((congrArg (smulApp G Z p) (map_smulApp G Z b g z)).trans
    (mulApp_smulApp G Z p _ _).symm)

end FusionFieldTheory
