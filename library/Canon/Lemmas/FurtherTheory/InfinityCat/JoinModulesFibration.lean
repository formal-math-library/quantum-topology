import Canon.Lemmas.InfinityCat.CommutativeModules.SegalOver
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesFibre

/-!
# Modules in a join-semilattice are a coCartesian family

For a partial order with finite joins, with the join as tensor product, a family of elements above
`x` is pushed forward along `x ≤ y` and a map of pointed finite sets by taking joins with `y` over
the fibres of the map.

## Main results

* `InfinityCat.FurtherTheory.isCoCartesianFibration_modules_join`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.FurtherTheory

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The modules over the elements of a partial order with finite joins form a coCartesian fibration
over the elements and the pointed finite sets. -/
theorem isCoCartesianFibration_modules_join :
    IsCoCartesianFibration (commutativeModules.proj (JoinFam.proj L)) := by
  have hq : InnerFibration (JoinFam.proj L) := JoinFam.isCoCartesianFibration_proj.1
  refine ⟨commutativeModules.innerFibration_proj _, fun X f hf => ?_⟩
  obtain ⟨a, t⟩ := f
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective t
  let P := ModFam.pairVertex X
  have ha : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}).δ 1 a =
      (commutativeModules.toAlgebras (JoinFam.proj L)).app _ X := congrArg Prod.fst hf
  have hc : c = (ModFam.index L).obj P := by
    have h := (congrArg Prod.snd hf).trans (ModFam.index_pairVertex X).symm
    exact congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) h
  subst hc
  let y : L := ModFam.algebraValue ((operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}).δ 0 a)
  have hP : P.base = ModFam.algebraValue
      ((operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}).δ 1 a) :=
    (ModFam.base_pairVertex X).trans (congrArg ModFam.algebraValue ha.symm)
  have hy : P.base ≤ y := by
    have h := ModFam.algebraValue_mono (SSet.yonedaEquiv.symm a) (show (0 : Fin 2) ≤ 1 by decide)
    rw [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_one, ← hP] at h
    exact h
  let N : ModFam L := ⟨y, ⟨b.card, fun j => y ⊔ JoinFam.push α P.fam.mem j⟩, fun _ => le_sup_left⟩
  let g : P ⟶ N := ⟨⟨α, fun i j h => le_sup_of_le_right (JoinFam.le_push α P.fam.mem h)⟩, hy⟩
  refine ⟨(ModFam.toModules L).app (op ⦋1⦌) (ComposableArrows.mk₁ g), ?_, Prod.ext ?_ ?_,
    ModFam.isCoCartesianEdge_proj g fun _ => le_rfl⟩
  · exact (SSet.δ_naturality_apply (ModFam.toModules L) 1 _).symm.trans
      ((congrArg _ (ComposableArrows.ext₀ rfl : (nerve (ModFam L)).δ 1 (ComposableArrows.mk₁ g) =
        nerveEquiv.symm P)).trans (ModFam.toModules_pairVertex X))
  · refine (congrArg (fun φ : nerve (ModFam L) ⟶ _ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      ModFam.toModules_toAlgebras).trans (SSet.yonedaEquiv.symm.injective
        (ModFam.hom_ext_algebras fun t => ?_))
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg ModFam.algebraValue ((yonedaEquiv_symm_app_zero _).trans
        (SSet.δ_naturality_apply (ModFam.toAlgebras L) 1 _).symm)).trans
          ((ModFam.algebraValue_toAlgebras _).trans (hP.trans
            (congrArg ModFam.algebraValue (yonedaEquiv_symm_app_zero a)).symm))
    · refine (congrArg ModFam.algebraValue ((yonedaEquiv_symm_app_one _).trans
        (SSet.δ_naturality_apply (ModFam.toAlgebras L) 0 _).symm)).trans
          ((ModFam.algebraValue_toAlgebras _).trans
            (congrArg ModFam.algebraValue (yonedaEquiv_symm_app_one a)).symm)
  · exact (congrArg (fun φ : nerve (ModFam L) ⟶ _ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
      ModFam.toModules_toFinPointed).trans (nerveMap_app_mk₁ _ g)

end InfinityCat.FurtherTheory
