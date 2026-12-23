import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Transport of modules is symmetric monoidal

If the modules over commutative algebras are coCartesian over algebras and pointed finite sets,
every edge of algebras has a transport, and every transport is a symmetric monoidal functor
(Lurie, *Higher algebra*, Theorem 4.5.3.1).

## Main results

* `InfinityCat.commutativeModules.exists_isModuleTransport`
* `InfinityCat.IsModuleTransport.isSymMonFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  (hp : IsCoCartesianFibration (commutativeModules.proj q))
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

include hp

/-- **Transports exist.** -/
theorem commutativeModules.exists_isModuleTransport (f : Edge A B) :
    ∃ T, IsModuleTransport q f T := by
  let M : SSet.{u} := commutativeModulesOver q A
  obtain ⟨G, hG, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy
    (commutativeModulesOver q A).ι
    (lift (snd M Δ[1] ≫ SSet.yonedaEquiv.symm f.edge)
      (fst M Δ[1] ≫ commutativeModulesOver.proj q A))
    (by
      rw [comp_lift, commutativeModules.proj, comp_lift, ι₀_snd_yonedaEquiv_symm, f.src_eq,
        ι₀_fst_assoc]
      exact congrArg (fun a => lift a _) (fibre_ι_comp _ _).symm)
  have h₁ : G ≫ commutativeModules.toAlgebras q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge :=
    (congrArg (G ≫ ·) (lift_fst _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst _ _) hG).trans (lift_fst _ _)))
  have h₂ : G ≫ commutativeModules.toFinPointed q = fst _ _ ≫ commutativeModulesOver.proj q A :=
    (congrArg (G ≫ ·) (lift_snd _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) hG).trans (lift_snd _ _)))
  exact ⟨Subcomplex.lift (ι₁ ≫ G) (range_le_fibre _ _ _ (by
      rw [Category.assoc, h₁, ι₁_snd_yonedaEquiv_symm, f.tgt_eq])), G, h₁, h₂, hG₀,
    (Subcomplex.lift_ι _ _).symm, hGc⟩

/-- **Transports are symmetric monoidal functors.** -/
theorem IsModuleTransport.isSymMonFunctor [InnerFibration q] {f : Edge A B}
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T) :
    IsSymMonFunctor (commutativeModulesOver.proj q A) (commutativeModulesOver.proj q B) T := by
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  obtain ⟨G, -, h₂, hG₀, hG₁, hGc⟩ := hT
  refine ⟨?_, fun e he => hp.isCoCartesianEdge_app_of_transformation hG₀ hG₁ hGc he⟩
  rw [commutativeModulesOver.proj, ← Category.assoc, ← hG₁, Category.assoc, h₂, ι₁_fst_assoc]

end InfinityCat
