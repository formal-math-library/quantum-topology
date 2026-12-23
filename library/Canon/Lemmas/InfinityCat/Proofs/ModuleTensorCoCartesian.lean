import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.ModuleTensorUnique
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorColimit
import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct

/-!
# The tensor product of modules is that of a symmetric monoidal infinity-category

Let the symmetric monoidal infinity-category `C` have geometric realisations, preserved by the
tensor product in each variable.  Then the modules over a commutative algebra object `A` are a
symmetric monoidal infinity-category, and `M ⊗_A N`, defined by an operadic colimit of the bar
construction, is the tensor product there.

## Main results

* `InfinityCat.isModuleTensor_iff_exists_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The end of a coCartesian edge over the fold is equivalent to every tensor product of the members
of its start. -/
theorem IsModuleTensor.exists_isInvertibleEdge_of_isCoCartesianEdge
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    {X : (fibre (proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌}
    {M N Y Y' : (underlying (proj q A) : SSet.{u}) _⦋0⦌} (h : IsModuleTensor q A M N Y')
    {e₀ : Edge X.1 M.1} {e₁ : Edge X.1 N.1} {f : Edge X.1 Y.1}
    (hf : (proj q A).app _ f.edge = (NFin.fold 2).edge) (hfc : IsCoCartesianEdge (proj q A) f.edge)
    (h₀ : (proj q A).app _ e₀.edge = (NFin.rho 2 0).edge)
    (c₀ : IsCoCartesianEdge (proj q A) e₀.edge)
    (h₁ : (proj q A).app _ e₁.edge = (NFin.rho 2 1).edge)
    (c₁ : IsCoCartesianEdge (proj q A) e₁.edge) :
    ∃ v : Edge Y Y', IsInvertibleEdge v := by
  obtain ⟨g, hg, hgc⟩ := h.exists_edge h₀ c₀ h₁ c₁
  have hfo := (isOperadicColimit_cuts_modulePair_iff hf).1
    (isOperadicColimit_of_isCoCartesianEdge hq X Y f hf hfc)
  obtain ⟨t, ht₂, ht₁, ht⟩ := hfc.exists_two_simplex g.edge (g.src_eq.trans f.src_eq.symm)
    (NFin.{u}.σ 1 (NFin.fold 2).edge) ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hf.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hg.symm)
  have ht₀ : (proj q A).app _ ((commutativeModulesOver q A : SSet.{u}).δ 0 t) =
      NFin.{u}.σ 0 (NFin.pt 1) := by
    rw [δ_naturality_apply, ht]
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (NFin.{u}.σ 0) (NFin.fold 2).tgt_eq)
  obtain ⟨v, hv⟩ := exists_fibre_edge_of_app_eq (p := proj q A) (x := Y) (y := Y')
    ((commutativeModulesOver q A : SSet.{u}).δ 0 t)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).symm.trans
      ((congrArg ((commutativeModulesOver q A : SSet.{u}).δ 0) ht₂).trans f.tgt_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans
      ((congrArg ((commutativeModulesOver q A : SSet.{u}).δ 0) ht₁).trans g.tgt_eq)) ht₀
  exact ⟨v, FurtherTheory.isConservative_moduleForget A v
    ((isOperadicColimit_modulePairCocone_iff hf hg (.mk t ht₂ hv.symm ht₁) hfo).1 hgc)⟩

variable (A) in
/-- **The tensor product of modules** is that of the symmetric monoidal infinity-category of
modules.  The module `Y` is `M ⊗_A N` if and only if it is equivalent to the value at `M` and `N`
of the tensor product functor. -/
theorem isModuleTensor_iff_exists_isInvertibleEdge
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) :
    ∃ hA : IsSymmetricMonoidal (proj q A),
      ∀ T, SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, proj q A, hA⟩ T →
        ∀ M N Y : (underlying (proj q A) : SSet.{u}) _⦋0⦌, IsModuleTensor q A M N Y ↔
          ∃ v : Edge (T.app _ (M, N)) Y, IsInvertibleEdge v := by
  have hA := isSymmetricMonoidal_proj q A
    (commutativeModules.isCoCartesianFibration_proj_of_transports
      (commutativeModules.hasTransports hq))
  refine ⟨hA, fun T hT M N Y => ?_⟩
  obtain ⟨X, e₀, e₁, f, hf, hfc, h₀, c₀, h₁, c₁⟩ := exists_foldEdge_of_isTensorProduct hT M N
  exact ⟨fun h => h.exists_isInvertibleEdge_of_isCoCartesianEdge hq hf hfc h₀ c₀ h₁ c₁,
    fun ⟨v, hv⟩ => (isModuleTensor_of_isCoCartesianEdge hq
      ⟨X, e₀, e₁, f, hf, hfc, h₀, c₀, h₁, c₁⟩).of_isInvertibleEdge hv⟩

end InfinityCat
