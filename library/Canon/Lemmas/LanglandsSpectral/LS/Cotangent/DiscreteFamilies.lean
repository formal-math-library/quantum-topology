import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ChainFamilies

/-!
# Families in complexes without terms in positive degrees

The families of chains of a complex without terms in positive degrees form a simplicial set with
only constant paths, so one with weakly contractible loops at every point.

## Main results

* `LanglandsSpectral.chainFamilies.hasConstantPaths_of_subsingleton`.
* `LanglandsSpectral.isWeakEquivalence_toUnit_loops_of_hasConstantPaths`.
-/

noncomputable section

universe u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace LanglandsSpectral

/-- A simplicial set with only constant paths has weakly contractible loops. -/
theorem isWeakEquivalence_toUnit_loops_of_hasConstantPaths {Z : SSet.{u}}
    (hZ : HigherCat.HasConstantPaths Z) (x : Δ[0] ⟶ Z) :
    HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)) := by
  have : Mono x := ⟨fun a b _ => SSet.stdSimplex.isTerminalObj₀.hom_ext a b⟩
  refine (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
    ((HigherCat.pullbackIsoHoPullback hZ x x).inv ≫ pullback.fst x x))).2
    HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero

namespace chainFamilies

variable {C : ChainComplex (ModuleCat.{u} ℤ) ℤ}
  (hC : ∀ m : ℕ, Subsingleton (C.X ((m + 1 : ℕ) : ℤ)))
include hC

/-- Without terms in positive degrees a family takes one value on all vertices. -/
theorem value_eq_value {n : ℕ} (φ : familySubgroup C ⦋n⦌) (g g' : ⦋0⦌ ⟶ ⦋n⦌) :
    φ.1 0 g = φ.1 0 g' := by
  have key : ∀ i j : Fin (n + 1), i ≤ j →
      φ.1 0 (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) = φ.1 0 (SimplexCategory.const ⦋0⦌ ⦋n⦌ j) := by
    intro i j hij
    have h := φ.2.2.2 0 (SimplexCategory.mkOfLe i j hij)
    have := hC 0
    rw [Subsingleton.elim (φ.1 (0 + 1) _) 0, map_zero, facesSum, Fin.sum_univ_two] at h
    have e₁ : SimplexCategory.δ 1 ≫ SimplexCategory.mkOfLe i j hij =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by ext a; fin_cases a; rfl
    have e₀ : SimplexCategory.δ 0 ≫ SimplexCategory.mkOfLe i j hij =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ j := by ext a; fin_cases a; rfl
    rw [e₀, e₁] at h
    simp only [faceSign, Fin.val_zero, Fin.val_one] at h
    norm_num at h
    exact (neg_add_eq_zero.1 h.symm).symm
  rw [SimplexCategory.eq_const_of_zero g, SimplexCategory.eq_const_of_zero g']
  rcases le_total (g.toOrderHom 0) (g'.toOrderHom 0) with h | h
  exacts [key _ _ h, (key _ _ h).symm]

/-- Without terms in positive degrees a family is given by one value. -/
theorem family_ext {n : ℕ} {φ ψ : familySubgroup C ⦋n⦌}
    (h : φ.1 0 (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) = ψ.1 0 (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :
    φ = ψ := by
  refine Subtype.ext (funext fun m => funext fun g => ?_)
  cases m with
  | zero => exact ((value_eq_value hC φ g _).trans h).trans (value_eq_value hC ψ g _).symm
  | succ m => exact (hC m).elim _ _

/-- **Without terms in positive degrees the families have only constant paths.** -/
theorem hasConstantPaths_of_subsingleton (F : AddCommGrpCat.{u} ⥤ Type v) [F.ReflectsIsomorphisms] :
    HigherCat.HasConstantPaths (chainFamilies.obj C ⋙ F : SSet.{v}) := by
  have : ∀ n : SimplexCategoryᵒᵖ,
      IsIso ((chainFamilies.obj C).map (SimplexCategory.const ⦋0⦌ n.unop 0).op) := fun ⟨⟨n⟩⟩ => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun φ ψ h => family_ext hC ?_, fun z => ?_⟩
    · exact congrArg (fun ω : familySubgroup C ⦋0⦌ => ω.1 0 (𝟙 _)) h
    · refine ⟨restrictFamily (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) z, ?_⟩
      exact family_ext hC (congrArg (z.1 0) (SimplexCategory.isTerminalZero.hom_ext _ _))
  let e : (chainFamilies.obj C ⋙ F : SSet.{v}) ≅
      HigherCat.discrete.obj (F.obj ((chainFamilies.obj C).obj (op ⦋0⦌))) :=
    NatIso.ofComponents
      (fun n => F.mapIso (asIso ((chainFamilies.obj C).map
        (SimplexCategory.const ⦋0⦌ n.unop 0).op)))
      fun {n n'} θ => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (φ : familySubgroup C n.unop) => ?_)
        refine Subtype.ext (funext fun m => funext fun g => ?_)
        cases m with
        | zero => exact value_eq_value hC φ _ _
        | succ m => exact (hC m).elim _ _
  exact HigherCat.hasConstantPaths_of_iso e

end chainFamilies

end LanglandsSpectral

end
