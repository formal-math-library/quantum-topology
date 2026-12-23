import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Functor
import Canon.Lemmas.InfinityCat.CommutativeModules.TrivialForget
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.ModuleCategory.CentreUniqueness

/-!
# Centres over the unit

An algebra as a bimodule over itself, read through a symmetric monoidal functor, is its image as a
bimodule over itself.  The forgetful functor of the presentable infinity-categories that are linear
over the unit of `Pr^L` is symmetric monoidal.  So the centre of an algebra over the unit is that of
the underlying algebra in `Pr^L`.

## Main results

* `FurtherTheory.isHochschildCentre_iff_of_comp`
* `FurtherTheory.isHochschildCentre_iff_of_isTrivial`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace FurtherTheory

section Map

variable {V V' : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {q' : V' ⟶ NFin.{u + 1}} [hq' : IsSymmetricMonoidal q'] {G : V ⟶ V'}
  (hG : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (G.app (op ⦋1⦌) e))
  {A : assNerve.{u + 1} ⟶ V} (hA : IsOperadMap AssociativeCut.forgetMap q A)
  {U' : V' ⟶ PrLTensor.{w, u}} (hU : IsOperadMap q PrLTensor.proj (G ≫ U'))
  (hU' : IsOperadMap q' PrLTensor.proj U')
include hG hA hU hU'

/-- **The centre of an algebra**, read through a symmetric monoidal functor, is the centre of its
image. -/
theorem isHochschildCentre_iff_of_comp {T M Z : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T}
    {F : Z ⟶ (ihom M).obj M} : IsHochschildCentre.Through q (G ≫ U') A p r F ↔
      IsHochschildCentre.Through q' U' (A ≫ G) p r F := by
  have hF : G ≫ q' = q := by rw [← hU'.1, ← Category.assoc, hU.1]
  have hA' : IsOperadMap AssociativeCut.forgetMap q' (A ≫ G) :=
    ⟨by rw [Category.assoc, hF, hA.1], fun e he => ⟨(congrArg (fun φ : V ⟶ NFin.{u + 1} =>
      NFin.IsInertEdge (φ.app _ (A.app _ e))) hF).mpr (hA.2 e he).1, hG _ (hA.2 e he).2⟩⟩
  obtain ⟨N, hN⟩ := FoundationalLemmas.RegularBimodule.exists_regularBimodule q (onIntervals hA)
  obtain ⟨N', hN', h⟩ := hN.exists_map (A' := onIntervals hA') hF hG
    ((onIntervals_comp_fst hA').trans (congrArg (· ≫ G) (onIntervals_comp_fst hA)).symm)
  have e : moduleDiagram q' U' N'.1 = moduleDiagram q (G ≫ U') N.1 := by
    have key := congrArg (· ≫ U' ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) h
    simp only [Category.assoc] at key
    simp only [moduleDiagram, Category.assoc]
    exact congrArg (fun g => _ ≫ _ ≫ _ ≫ g) key
  exact ⟨fun ⟨⟨_, _, _, _, hN₁, hr⟩, hF⟩ =>
      ⟨⟨hq', hU', hA', N', hN', e ▸ hr.of_isRegularBimodule hN₁ hN⟩, hF⟩,
    fun ⟨⟨_, _, _, _, hN₁, hr⟩, hF⟩ =>
      ⟨⟨hq, hU, hA, N, hN, e ▸ hr.of_isRegularBimodule hN₁ hN'⟩, hF⟩⟩

end Map

section Trivial

variable {B : (commutativeAlgebras PrLTensor.proj.{w, u}) _⦋0⦌}
  [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
  [hB : IsSymmetricMonoidal (commutativeModulesOver.proj PrLTensor.proj B)]

/-- **The centre over the unit.**  If `B` is the unit of `Pr^L`, then an algebra over `B` and the
underlying algebra in `Pr^L` have the same centre. -/
theorem isHochschildCentre_iff_of_isTrivial
    (h : ∀ e, IsCoCartesianEdge PrLTensor.proj ((algebraSection PrLTensor.proj B).app (op ⦋1⦌) e))
    {A : assNerve.{u + 1} ⟶ commutativeModulesOver PrLTensor.proj.{w, u} B}
    (hA : IsOperadMap AssociativeCut.forgetMap (commutativeModulesOver.proj PrLTensor.proj B) A)
    {T M Z : SSet.{u}} {p : T ⟶ NDelta.{u} 1} {r : M ⟶ T} {F : Z ⟶ (ihom M).obj M} :
    IsHochschildCentre (commutativeModulesOver.proj _ B) (forgetLinear B) A p r F ↔
      IsHochschildCentre PrLTensor.proj (𝟙 _) (A ≫ forgetLinear B) p r F := by
  have hU := isOperadMap_forgetLinear B
  have h := isHochschildCentre_iff_of_comp (p := p) (r := r) (F := F) (fun _ =>
    commutativeModulesOver.isCoCartesianEdge_forget_of_isTrivial h hB.isCoCartesianFibration) hA
      (by rwa [Category.comp_id]) ⟨Category.id_comp _, fun _ => id⟩
  exact ⟨fun h' => ⟨h.1 h'.1, .inl rfl⟩, fun h' => ⟨h.2 h'.1, .inr ⟨B, rfl⟩⟩⟩

end Trivial

end FurtherTheory
