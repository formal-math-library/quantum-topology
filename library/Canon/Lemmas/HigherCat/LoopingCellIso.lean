import Canon.Lemmas.HigherCat.LoopingComponentwise
import Canon.Lemmas.HigherCat.LoopingEmptyBoundary
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Loopings of the cells with empty boundary

At a level with a `⦋0⦌` in one of the first directions the simplices with empty boundary are
weakly contractible, and the looping of a full componentwise inclusion is a Segal space when
that of its target is.

## Main results

* `HigherCat.isWeakEquivalence_toUnit_emptyBoundary`
* `HigherCat.isSegalSpace_iteratedLooping_of_isFull`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- A simplicial set contracted to a point along a homotopy is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_homotopy {P : SSet.{u}} (H : Δ[1] ⊗ P ⟶ P) (p : P _⦋0⦌)
    (h₀ : pathSpace.incl P 0 ≫ H = 𝟙 P) (h₁ : pathSpace.incl P 1 ≫ H = SSet.const p) :
    IsWeakEquivalence (toUnit P) := by
  refine isWeakEquivalence_toUnit_of_contraction ((β_ P Δ[1]).hom ≫ H) ?_ (SSet.const p) ?_
  · refine Eq.trans ?_ h₀
    rw [← Category.assoc]
    congr 1
  · refine Eq.trans ?_ ((h₁).trans (SSet.comp_const (toUnit P) p).symm)
    rw [← Category.assoc]
    congr 1

/-- At a level with a `⦋0⦌` in one of the first `k` directions the simplices with empty boundary
have no entries, so form a weakly contractible simplicial set when `A⟨0⟩` contracts. -/
theorem isWeakEquivalence_toUnit_emptyBoundary {n k : ℕ}
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) {e : (A.obj (0 : ℕ)).Obj}
    (P : Contraction (A.obj (0 : ℕ)) e) (m : SegalGamma) (L : Fin (n + k) → SimplexCategory)
    (i : Fin (n + k)) (hi : (i : ℕ) < k) (hL : L i = ⦋0⦌) :
    IsWeakEquivalence (toUnit (((emptyBoundary k A).obj m).obj (op L))) := by
  have hb : ∀ (q : SimplexCategoryᵒᵖ) (p : {p : ((A.obj m).obj (op L)).obj q //
      HasEmptyBoundary k A m (op L) q p}), ((noEntries A m).app (op L)).app q p.1 = p.1 := by
    intro q p
    have h := p.2 (op L) (𝟙 _) i hi fun a b => by
      have : Subsingleton (Fin ((L i).len + 1)) := by
        rw [hL]
        exact inferInstanceAs (Subsingleton (Fin 1))
      exact congrArg _ (Subsingleton.elim a b)
    simpa using h
  let e₁ : (A.obj (0 : ℕ)).obj (op L) ⟶ ((emptyBoundary k A).obj m).obj (op L) :=
    (emptyBoundaryUnit k A m).app (op L)
  let e₂ : ((emptyBoundary k A).obj m).obj (op L) ⟶ (A.obj (0 : ℕ)).obj (op L) :=
    ((emptyBoundaryIncl k A).app m ≫ A.map (SegalGamma.zeroHom m)).app (op L)
  have : IsIso e₂ := ⟨⟨e₁, ?_, ?_⟩⟩
  · rw [← toUnit_unique (e₂ ≫ toUnit _) (toUnit _)]
    exact (isWeakEquivalence_of_isIso e₂).comp
      (isWeakEquivalence_toUnit_of_homotopy (P.homotopy (op L)) _ (P.incl_zero _) (P.incl_one _))
  · exact SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (hb q p)
  · refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun p => ?_
    refine (congrArg (fun t => (t.app (op L)).app q p)
      (A.map_comp (SegalGamma.unitHom m) (SegalGamma.zeroHom m))).symm.trans ?_
    rw [SegalGamma.hom_zero_ext (_ ≫ _) (𝟙 _), A.map_id]
    rfl

/-- The looping of a full componentwise inclusion is a Segal space when that of the target is. -/
theorem isSegalSpace_iteratedLooping_of_isFull {k : ℕ} {X' X : NUpleSimplicialSpace.{u} (1 + k)}
    (g : X' ⟶ X) (hg : ∀ M, IsComponentwiseMono (g.app M)) (hk : IsFull k g) {x' : X'.Obj}
    {x : X.Obj} (hx : objMap g x' = x) (h : IsSegalSpace (iteratedLooping k X x).zeroSlice) :
    IsSegalSpace (iteratedLooping k X' x').zeroSlice := by
  have : ∀ K, IsIso ((iteratedLoopingMap k g hx).app K) := fun K =>
    have : ∀ q, IsIso (((iteratedLoopingMap k g hx).app K).app q) := fun q =>
      (isIso_iff_bijective _).2 (bijective_iteratedLoopingMap_app k g hg hk hx K.unop q.unop)
    NatIso.isIso_of_isIso_app _
  have := NatIso.isIso_of_isIso_app (iteratedLoopingMap k g hx)
  let φ : (iteratedLooping k X' x').zeroSlice ≅ (iteratedLooping k X x).zeroSlice :=
    Functor.isoWhiskerLeft (Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0).op
      (asIso (iteratedLoopingMap k g hx))
  exact IsSegalSpace.of_iso φ.symm h

end HigherCat
