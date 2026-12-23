/-
The nerve of a categorical group is a Kan complex.
-/
import Canon.Lemmas.FurtherNotions.CategoricalGroupNerve.Cone
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The nerve of a categorical group is a Kan complex

* `FurtherNotions.CategoricalGroupNerve.kanComplex_classifyingSSet`: every horn in the nerve has a
  filler.
* `FurtherNotions.CategoricalGroupNerve.eq_of_pullback`: a simplex is fixed by what it is on each three
  of its vertices.
* `FurtherNotions.CategoricalGroupNerve.map_yonedaEquiv_eq`: the faces that make up a horn agree on
  every simplex that they share.
-/

noncomputable section

universe v u

namespace FurtherNotions.CategoricalGroupNerve

open CategoryTheory MonoidalCategory IsCategoricalGroup Simplicial SSet
open FurtherTheory.FourthInvariant

/-- The faces that make up a horn agree on every simplex that they share. -/
theorem map_yonedaEquiv_eq {X : SSet.{u}} {n : ℕ} {k : Fin (n + 2)}
    {f : ∀ (j : Fin (n + 2)) (_ : j ≠ k), Δ[n] ⟶ X} (hf : horn.IsCompatible f) {m : ℕ}
    {j j' : Fin (n + 2)} (hj : j ≠ k) (hj' : j' ≠ k) {φ φ' : ⦋m⦌ ⟶ ⦋n⦌}
    (h : φ ≫ SimplexCategory.δ j = φ' ≫ SimplexCategory.δ j') :
    X.map φ.op (yonedaEquiv (f j hj)) = X.map φ'.op (yonedaEquiv (f j' hj')) := by
  have key : SSet.stdSimplex.map φ ≫ horn.ι k j hj = SSet.stdSimplex.map φ' ≫ horn.ι k j' hj' := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
    exact (SSet.stdSimplex.map_comp φ (SimplexCategory.δ j)).symm.trans
      ((congrArg SSet.stdSimplex.map h).trans (SSet.stdSimplex.map_comp φ' (SimplexCategory.δ j')))
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← hf.ι_desc j hj, ← hf.ι_desc j' hj',
    ← Category.assoc, ← Category.assoc, key]

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

/-- Two simplices that agree on each three vertices are equal. -/
theorem eq_of_pullback {ι : Type} [Preorder ι] {x y : Simplex K ι}
    (h : ∀ f : Fin 3 →o ι, x.pullback f = y.pullback f) : x = y := by
  let f {i j l : ι} (p : i ≤ j) (q : j ≤ l) : Fin 3 →o ι :=
    ⟨![i, j, l], Fin.monotone_iff_le_succ.2 fun s => by fin_cases s; exacts [p, q]⟩
  refine Simplex.ext_triangle (funext fun i => funext fun j => funext fun p => ?_) fun p q => ?_
  · exact congrArg (fun z : Simplex K (Fin 3) => z.edge 0 1 (by decide)) (h (f p (le_refl j)))
  · exact congr_arg_heq (fun z : Simplex K (Fin 3) => z.triangle (i := 0) (j := 1) (l := 2)
      (by decide) (by decide)) (h (f p q))

/-- **The nerve of a categorical group is a Kan complex.** -/
theorem kanComplex_classifyingSSet : KanComplex (classifyingSSet K) := by
  refine KanComplex.iff.2 fun n k f hf => ?_
  let e (j : Fin (n + 2)) : Fin (n + 1) →o {i : Fin (n + 2) // i ≠ j} := finSuccAboveOrderIso j
  let e' (j : Fin (n + 2)) : {i : Fin (n + 2) // i ≠ j} →o Fin (n + 1) :=
    (finSuccAboveOrderIso j).symm
  obtain ⟨y, hy⟩ := exists_filler
    (fun j hj => Simplex.pullback (yonedaEquiv (f j hj)) (e' j)) fun j j' hj hj' =>
      eq_of_pullback fun g => map_yonedaEquiv_eq hf hj hj'
        (φ := SimplexCategory.mkHom ((e' j).comp ((SimplexCone.inclLeft j j').comp g)))
        (φ' := SimplexCategory.mkHom ((e' j').comp ((SimplexCone.inclRight j j').comp g))) <| by
          ext s : 3
          exact (congrArg Subtype.val ((finSuccAboveOrderIso j).apply_symm_apply
            ⟨(g s).1, (g s).2.1⟩)).trans (congrArg Subtype.val
              ((finSuccAboveOrderIso j').apply_symm_apply ⟨(g s).1, (g s).2.2⟩)).symm
  refine ⟨yonedaEquiv.symm y, fun j hj => ?_⟩
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := classifyingSSet K) y j).trans
    ((Equiv.symm_apply_eq _).2 ?_)
  have he : (e' j).comp (e j) = OrderHom.id :=
    OrderHom.ext _ _ (funext (finSuccAboveOrderIso j).symm_apply_apply)
  exact (congrArg (fun z : Simplex K {i // i ≠ j} => z.pullback (e j)) (hy j hj)).trans
    (congrArg (Simplex.pullback (yonedaEquiv (f j hj))) he)

end FurtherNotions.CategoricalGroupNerve

end
