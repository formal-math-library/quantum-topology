import Canon.Lemmas.FurtherTheory.LinearFunctors.SelfEndofunctors
import Canon.Lemmas.FoundationalLemmas.RegularBimodule.FromHomotopies
import Canon.Lemmas.InfinityCat.ModuleCategory.EquivalentModules
import Canon.Lemmas.InfinityCat.ModuleCategory.SelfAction
import Canon.Lemmas.InfinityCat.PrLTensor.AlgebraSegal

/-!
# The trivial algebra as a bimodule over itself

Let `q` be a symmetric monoidal infinity-category with a symmetric monoidal functor `U` to
presentable infinity-categories.  A section of `q` that carries all edges to coCartesian ones is the
trivial algebra of `q`, which is the unit.  Its enveloping algebra is itself, so as a bimodule over
itself it is the symmetric monoidal infinity-category of the algebra, acting on itself.

## Main results

* `InfinityCat.exists_isRegularBimodule_of_section`
* `InfinityCat.moduleDiagram_eq_of_section`
* `InfinityCat.IsRegularBimodule.isModuleCategory_of_section`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- **The trivial algebra as a bimodule over itself** is constant. -/
theorem exists_isRegularBimodule_of_section {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] {O : NFin.{u} ⟶ V} (hO : O ≫ q = 𝟙 _)
    (hOc : ∀ e, IsCoCartesianEdge q (O.app _ e))
    (A : {A : NDelta.{u} 1 ⟶ pullback q (NDelta.cut.{u} 1) //
      IsDeltaAlg (𝟙 _) (pullback.snd q (NDelta.cut.{u} 1)) A})
    (hA : A.1 ≫ pullback.fst q (NDelta.cut.{u} 1) = NDelta.cut.{u} 1 ≫ O) :
    ∃ N, IsRegularBimodule q A N ∧
      MonoidalClosed.uncurry (N.1 ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u} 1) =
        lift (snd _ _) (fst _ _) ≫ NDelta.skipMarkedCells ≫ O := by
  have hc : ∀ (H : NDelta.{u} 1 ⊗ Δ[1] ⟶ NFin.{u}) (x : (NDelta.{u} 1) _⦋0⦌),
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H ≫ O)) :=
    fun H x => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hOc _
  have hq : ∀ (H : NDelta.{u} 1 ⊗ Δ[1] ⟶ NFin.{u}), (H ≫ O) ≫ q = H := fun H => by
    rw [Category.assoc, hO, Category.comp_id]
  have hend : ∀ {K : SSet.{u}} {ι : K ⟶ NDelta.{u} 1 ⊗ Δ[1]} {H : NDelta.{u} 1 ⊗ Δ[1] ⟶ NFin.{u}}
      {G : K ⟶ NFin.{u}}, ι ≫ H = G → ι ≫ H ≫ O = G ≫ O := fun h => by rw [← Category.assoc, h]
  have hs : ι₀ ≫ NDelta.skipMarkedCells.{u} =
      nerveMap (DeltaN.addMarked.op ⋙ DeltaN.cut.{u} 1) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ NDelta.cut.{u} 1)
      (ι₀_nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _)))
  refine FoundationalLemmas.RegularBimodule.exists_regularBimodule_of_homotopies q A
    (nerveHomotopy DeltaN.pairing ≫ O) (NDelta.skipMarkedCells ≫ O) (hq _) ?_ (hq _) ?_ (hc _)
    (hc _)
  · refine (hend (ι₀_nerveHomotopy DeltaN.pairing)).trans ?_
    exact (Category.assoc (nerveMap DeltaN.double.op) (NDelta.cut.{u} 1) O).trans
      (congrArg (nerveMap DeltaN.double.op ≫ ·) hA.symm)
  · exact (hend hs).trans (hend (ι₁_nerveHomotopy DeltaN.pairing)).symm

/-- The removal of the marked vertex and the sets of cells, in two universes. -/
theorem skipMarked_comp_cut_changeUniverse :
    (𝟭 (Fin 2)).prod (DeltaN.changeUniverse.{u + 1, u} 1) ⋙
        transformationFunctor (NatTrans.op DeltaN.skipMarked.{u + 1} : DeltaN.addMarked.op ⟶ 𝟭 _) ⋙
          DeltaN.cut.{u + 1} 1 =
      transformationFunctor (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _) ⋙
        DeltaN.cut.{u} 1 ⋙ FinPtd.changeUniverse.{u + 1, u} := by
  refine Functor.hext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    have h := leOfHom f
    fin_cases i <;> fin_cases i'
    · exact heq_of_eq rfl
    · exact heq_of_eq rfl
    · exact absurd h (Fin.not_le.2 Fin.zero_lt_one)
    · exact heq_of_eq rfl

/-- The map of the sets of cells in two universes. -/
theorem skipMarkedCells_ofULift :
    (LeftStraighten.Family.uliftTensorIso (NDelta.{u} 1) ⦋1⦌).inv ≫
        liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ NDelta.skipMarkedCells.{u + 1} =
      SSet.uliftFunctor.{u + 1, u}.map NDelta.skipMarkedCells.{u} ≫ NFin.ofULift :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (fun F => ((SimplexCategory.toCat.map
      (stdSimplex.objEquiv x.down.2)).toFunctor.prod' x.down.1) ⋙ F)
        skipMarked_comp_cut_changeUniverse

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {U : V ⟶ PrLTensor.{w, u}}
  {O : NFin.{u + 1} ⟶ V}

/-- The diagram of the constant bimodule is the diagram of the algebra, over the removal of the
marked vertex. -/
theorem moduleDiagram_eq_of_section {N : NDelta.{u + 1} 1 ⟶
      (selfTensored (pullback.snd q (NDelta.cut.{u + 1} 1)) : SSet.{u + 1})}
    (hN : MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u + 1} 1) =
      lift (snd _ _) (fst _ _) ≫ NDelta.skipMarkedCells ≫ O) :
    moduleDiagram q U N =
      SSet.uliftFunctor.{u + 1, u}.map NDelta.skipMarkedCells.{u} ≫ PrLTensor.diagram (O ≫ U) := by
  have h : (β_ (NDelta.{u + 1} 1) (Δ[1] : SSet.{u + 1})).hom ≫
      MonoidalClosed.uncurry (N ≫ Subcomplex.ι _) ≫ pullback.fst q (NDelta.cut.{u + 1} 1) =
        NDelta.skipMarkedCells ≫ O := by
    rw [hN, ← Category.assoc]
    exact (congrArg (· ≫ _) (by ext <;> simp)).trans (Category.id_comp _)
  have key : ∀ {A B C D E : SSet.{u + 1}} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E),
      a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := fun a b c d => by simp only [Category.assoc]
  refine (congrArg (fun r => (LeftStraighten.Family.uliftTensorIso (NDelta.{u} 1) ⦋1⦌).inv ≫
    liftedNerveMap (DeltaN.changeUniverse 1) ▷ Δ[1] ≫ r)
      ((key _ _ _ _).trans (congrArg (· ≫ _) h))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ O ≫ U ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
    skipMarkedCells_ofULift)
  exact (congrArg (fun r => _ ≫ _ ≫ r) (Category.assoc _ _ _)).trans (key _ _ _ _)

/-- The trivial algebra gives an algebra among presentable infinity-categories. -/
theorem isOperadMap_comp_of_section (hU : IsOperadMap q PrLTensor.proj.{w, u} U)
    (hO : O ≫ q = 𝟙 _) (hOc : ∀ e, IsCoCartesianEdge q (O.app _ e)) :
    IsOperadMap (𝟙 _) PrLTensor.proj.{w, u} (O ≫ U) := by
  refine ⟨by rw [Category.assoc, hU.1, hO], fun e he => ?_⟩
  rw [NatTrans.comp_app_apply]
  refine hU.2 _ ⟨?_, hOc e⟩
  rw [← NatTrans.comp_app_apply, hO]
  exact he.1

/-- **The trivial algebra as a bimodule over itself** is the symmetric monoidal infinity-category of
the algebra, acting on itself. -/
theorem IsRegularBimodule.isModuleCategory_of_section [IsSymmetricMonoidal q]
    (hU : IsOperadMap q PrLTensor.proj.{w, u} U) (hO : O ≫ q = 𝟙 _)
    (hOc : ∀ e, IsCoCartesianEdge q (O.app _ e)) {A} {N} (hN : IsRegularBimodule q A N)
    (hA : A.1 ≫ pullback.fst q (NDelta.cut.{u + 1} 1) = NDelta.cut.{u + 1} 1 ≫ O) {D : SSet.{u}}
    {p : D ⟶ NFin.{u}} {c : catElements (PrLTensor.diagram (O ≫ U)) ⟶ D}
    (h : IsClassifyingEquivalence (PrLTensor.diagram (O ≫ U)) p c) :
    IsModuleCategory (moduleDiagram q U N.1) (associativeMonoidal p)
      (selfTensored.toOperad (associativeMonoidal p)) := by
  obtain ⟨N', hN', hN'O⟩ := exists_isRegularBimodule_of_section hO hOc A hA
  have hp : IsSymmetricMonoidal p := PrLTensor.isSymmetricMonoidal_of_isClassifyingEquivalence
    (isOperadMap_comp_of_section hU hO hOc) h
  refine IsModuleCategory.of_isRegularBimodule hN' hN
    ⟨FurtherTheory.LeftTensored.isLeftTensored_selfTensored
      (isDeltaMonoidal_of_isPullback_cut (IsPullback.of_hasPullback _ _) hp), ?_⟩
  rw [moduleDiagram_eq_of_section hN'O]
  exact isAssociatedMap_toOperad_of_isClassifyingEquivalence h

end InfinityCat
