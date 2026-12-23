import Canon.Lemmas.FurtherTheory.PrLModules.Members
import Canon.Lemmas.InfinityCat.ModuleCategory.ModuleSegal
import Canon.Lemmas.InfinityCat.PrLTensor.MappingObjects

/-!
# The last member of a family of presentable infinity-categories

A family of presentable infinity-categories is the product of the family without its last member and
of the last member.  This is the Segal condition for the infinity-categories of a module, where the
last member is the module and the others are copies of the algebra.

## Main results

* `InfinityCat.PrLTensor.isEquivalence_lift_functor_of_last`: the functor from a family to the
  product of the family without its last member and the last member is an equivalence.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits

open FurtherTheory FurtherTheory.PrLAlgebra

namespace InfinityCat.PrLTensor

open PresentableFamily

/-- A family has coCartesian edges to its members. -/
theorem exists_edge_rho {a : PrLTensor.{w, u} _⦋0⦌} {n : ℕ}
    (ha : proj.{w, u}.app _ a = NFin.pt n) (i : Fin n) :
    ∃ (b : PrLTensor.{w, u} _⦋0⦌) (e : Edge a b), IsCoCartesianEdge proj.{w, u} e.edge ∧
      proj.{w, u}.app _ e.edge = (NFin.rho.{u + 1} n i).edge := by
  obtain ⟨C, rfl⟩ := exists_eq_object ha
  let s : PrLTensor.{w, u} _⦋1⦌ := (CoherentNerve.ofNerve _).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (memberHom C i))
  exact ⟨_, Edge.mk s (δ_one_homEdge _) rfl, isCoCartesianEdge_memberHom C i,
    (proj_homEdge _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))⟩

/-- **The Segal condition for the last member**: a family is the product of the family without its
last member and of the last member. -/
theorem isEquivalence_lift_functor_of_last {n : ℕ} {x a b : PrLTensor.{w, u} _⦋0⦌}
    (hx : proj.{w, u}.app _ x = NFin.pt (n + 1)) (ha : proj.{w, u}.app _ a = NFin.pt n)
    (e : Edge x a) (f : Edge x b) (he : IsCoCartesianEdge proj.{w, u} e.edge)
    (hf : IsCoCartesianEdge proj.{w, u} f.edge)
    {φ : FinPtd.of.{u + 1} (n + 1) ⟶ FinPtd.of n} (hφ : ∀ i : Fin n, φ i.castSucc = some i)
    (hφ' : φ (Fin.last n) = none) (hpe : proj.{w, u}.app _ e.edge = (nerve.edgeMk φ).edge)
    (hpf : proj.{w, u}.app _ f.edge = (NFin.rho.{u + 1} (n + 1) (Fin.last n)).edge) :
    IsEquivalence (lift (CatInfty.functor (e.map opValue)).hom
      (CatInfty.functor (f.map opValue)).hom) := by
  have := quasicategory_prLTensor.{w, u}
  choose c k hk hkp using exists_edge_rho ha
  choose h hc using fun i => exists_compStruct e (k i)
  have hh : ∀ i, IsCoCartesianEdge proj.{w, u} (h i).edge ∧ proj.{w, u}.app _ (h i).edge =
      (NFin.rho.{u + 1} (n + 1) i.castSucc).edge := fun i => by
    obtain ⟨t⟩ := hc i
    constructor
    · rw [← t.d₁]
      refine IsCoCartesianEdge.long_of_triangle innerFibration_proj t.simplex ?_ ?_
      · rwa [t.d₂]
      · rw [t.d₀]
        exact hk i
    · rw [← t.d₁, δ_naturality_apply]
      refine (IsLeftModuleObject.nerve_δ_one_eq
        (φ := φ)
        (ψ := FinPtd.rho.{u + 1} n i) ?_ ?_).trans ?_
      · exact (δ_naturality_apply _ 2 t.simplex).symm.trans ((congrArg _ t.d₂).trans hpe)
      · exact (δ_naturality_apply _ 0 t.simplex).symm.trans ((congrArg _ t.d₀).trans (hkp i))
      · refine congrArg (fun ψ : FinPtd.of.{u + 1} (n + 1) ⟶ FinPtd.of 1 =>
          (nerve.edgeMk ψ).edge) (funext fun j => ?_)
        induction j using Fin.lastCases with
        | last =>
          refine (congrArg (Option.bind · (FinPtd.rho.{u + 1} n i)) hφ').trans ?_
          exact (if_neg (Fin.castSucc_lt_last i).ne').symm
        | cast j =>
          refine (congrArg (Option.bind · (FinPtd.rho.{u + 1} n i)) (hφ j)).trans ?_
          exact if_congr (Fin.castSucc_inj).symm rfl rfl
  let y : Option (Fin n) → PrLTensor.{w, u} _⦋0⦌ := fun o => match o with
    | none => b
    | some i => c i
  let g : ∀ o, Edge x (y o) := fun o => match o with
    | none => f
    | some i => h i
  have hg : ∀ o, IsCoCartesianEdge proj.{w, u} (g o).edge ∧ proj.{w, u}.app _ (g o).edge =
      (NFin.rho.{u + 1} (n + 1) (finSuccEquivLast.symm o)).edge := fun o => match o with
    | none => ⟨hf, by rw [finSuccEquivLast_symm_none]; exact hpf⟩
    | some i => ⟨(hh i).1, by rw [finSuccEquivLast_symm_some]; exact (hh i).2⟩
  have hE := IsLeftModuleObject.isEquivalence_lift_of_option
    (fun o => (CatInfty.functor ((g o).map opValue)).hom)
    (isEquivalence_pi_functor_of_rho finSuccEquivLast.symm hx g
      (fun o => (hg o).1) fun o => (hg o).2)
  have hA := isEquivalence_pi_functor_of_rho (Equiv.refl (Fin n)) ha k hk hkp
  have : Quasicategory (CatInfty.obj (opValue.app _ b)).obj := (CatInfty.obj _).property
  refine (LanglandsTheory.isEquivalence_tensorHom hA (isEquivalence_of_isIso (𝟙 _))).of_comp_right
    (hE.of_areNaturallyEquivalent ?_)
  rw [lift_map, Category.comp_id]
  have key := AreNaturallyEquivalent.pi_lift fun i =>
    CatTransfer.areNaturallyEquivalent_functor_compStruct ((hc i).some.map opValue)
  have hpi : ∀ {X Y : SSet.{u}} {Z : Fin n → SSet.{u}} (g : X ⟶ Y) (f : ∀ j, Y ⟶ Z j),
      (Pi.lift fun j => g ≫ f j) = g ≫ Pi.lift f := fun g f => Pi.hom_ext _ _ fun j => by simp
  exact AreNaturallyEquivalent.lift_left
    ((congrArg (AreNaturallyEquivalent _) (hpi _ _)).mp key) _

end InfinityCat.PrLTensor
