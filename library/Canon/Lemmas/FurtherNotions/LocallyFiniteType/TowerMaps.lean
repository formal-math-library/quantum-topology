import Canon.Lemmas.DerivedGeometry.Cells.Tower

/-!
# Maps out of a tower of cell extensions

Compatible maps from the stages of a tower of cell extensions to a commutative dg algebra come from
a map from the assembled extension.

* `FurtherNotions.LocallyFiniteType.exists_desc`: the map.
-/

universe v u

open CategoryTheory DerivedGeometry DerivedGeometry.CellExtension

noncomputable section

namespace FurtherNotions.LocallyFiniteType

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : CommDGAlgCat.{u} k} (T : CellTower.{v} B)

/-- **Maps out of the extension of a tower** are compatible maps out of its stages. -/
theorem exists_desc {R : CommDGAlgCat.{u} k} (q : ∀ m, (T.stage m).R ⟶ R)
    (hq : ∀ m, (T.cells m).incl ≫ q (m + 1) = q m) :
    ∃ p : T.extension.total ⟶ R, ∀ m, T.embHom m ≫ p = q m := by
  have hq' : ∀ m a, (q (m + 1)).hom.toAlgHom ((T.cells m).incl.hom.toAlgHom a) =
      (q m).hom.toAlgHom a := fun m a =>
    congrArg (fun f : (T.stage m).R ⟶ R => f.hom.toAlgHom a) (hq m)
  let y : T.extension.Index → R.obj.carrier := fun p =>
    (q (p.1 + 1)).hom.toAlgHom ((T.cells p.1).gen p.2)
  have hy : ∀ p, y p ∈ R.obj.deg (T.extension.degree p : ℤ) := fun p =>
    (q (p.1 + 1)).hom.map_mem ((T.cells p.1).gen_mem p.2)
  let ev : T.target.obj.carrier →ₐ[k] R.obj.carrier := extend (E := T.extension) (q 0) hy
  have hev : ∀ m x, ev (T.emb m x) = (q m).hom.toAlgHom x := fun m => by
    induction m with
    | zero => exact fun x => extend_coeff (E := T.extension) (q 0) hy x
    | succ m ih =>
      refine fun x => DFunLike.congr_fun (algHom_ext (E := T.cells m) (φ := ev.comp (T.emb (m + 1)))
        (ψ := (q (m + 1)).hom.toAlgHom) (fun a => ?_) fun p => ?_) x
      · exact ((congrArg ev (T.emb_succ_incl m a)).trans (ih a)).trans (hq' m a).symm
      · exact (congrArg ev (T.emb_succ_gen m p)).trans
          (extend_gen (E := T.extension) (q 0) hy (⟨m, p⟩ : T.Index))
  refine ⟨lift (E := T.extension) (q 0) hy fun p => ?_, fun m =>
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => hev m x))⟩
  refine Eq.trans ?_ (hev p.1 (T.cycle _ p.2)).symm
  rw [← hq', ← T.d_gen]
  exact ((q (p.1 + 1)).hom.map_d _).symm

end FurtherNotions.LocallyFiniteType
