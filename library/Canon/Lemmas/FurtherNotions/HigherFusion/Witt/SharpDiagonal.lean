import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# Sharp maps on diagonals

* `FurtherNotions.MugerFibre.isSharp_diagTo`: the diagonal of simplicial spaces that are sharp over a
  simplicial set is sharp over it.
-/

universe u

open CategoryTheory Opposite Limits HigherCat Published2.SharpMap AdditionalLemmas.PBordSegal
open CobordismProgram.Bisimplicial (diag isWeakEquivalence_diag_map)

namespace FurtherNotions.MugerFibre

variable {W : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {B A : SSet.{u}}

/-- A map from the diagonal of simplicial spaces over a fixed simplicial set. -/
def diagTo (p : W ⟶ (Functor.const _).obj B) : diag.obj W ⟶ B where
  app n := (p.app n).app n
  naturality n m f := by
    ext x
    exact (NatTrans.naturality_apply (p.app m) f ((W.map f).app n x)).trans
      (congrArg (fun g : W.obj n ⟶ B => B.map f (g.app n x)) (p.naturality f))

theorem isPullback_diagTo {V : SimplexCategoryᵒᵖ ⥤ SSet.{u}} {t : V ⟶ W}
    {π : V ⟶ (Functor.const _).obj A} {p : W ⟶ (Functor.const _).obj B} {a : A ⟶ B}
    (sq : IsPullback t π p ((Functor.const _).map a)) :
    IsPullback (diag.map t) (diagTo π) (diagTo p) a :=
  IsPullback.of_forall_isPullback_app fun n =>
    (sq.map ((evaluation _ _).obj n)).map ((evaluation _ _).obj n)

/-- The diagonal of simplicial spaces that are sharp over a simplicial set is sharp over it. -/
theorem isSharp_diagTo {p : W ⟶ (Functor.const _).obj B} (hp : ∀ n, IsSharp (p.app n)) :
    IsSharp (diagTo p) := by
  intro A' A w hw
  have sq := IsPullback.of_hasPullback p ((Functor.const _).map A.hom)
  have sq₁ := IsPullback.of_hasPullback p ((Functor.const _).map A'.hom)
  let k : pullback p ((Functor.const _).map A'.hom) ⟶ pullback p ((Functor.const _).map A.hom) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (Functor.const _).map w.left) (by
      rw [pullback.condition, Category.assoc, ← Functor.map_comp, Over.w])
  have hk₁ : k ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (Functor.const _).map w.left :=
    pullback.lift_snd _ _ _
  have sq' : IsPullback k (pullback.snd p ((Functor.const _).map A'.hom))
      (pullback.snd p ((Functor.const _).map A.hom)) ((Functor.const _).map w.left) := by
    refine IsPullback.of_right ?_ hk₂ sq
    rw [hk₁, ← Functor.map_comp, Over.w]
    exact sq₁
  refine (isWeakEquivalence_baseChange_iff w (isPullback_diagTo sq) (isPullback_diagTo sq')).2 ?_
  exact isWeakEquivalence_diag_map k fun n => isWeakEquivalence_of_isSharp (hp n) hw
    (sq.map ((evaluation _ _).obj n)) (sq'.map ((evaluation _ _).obj n))

end FurtherNotions.MugerFibre
