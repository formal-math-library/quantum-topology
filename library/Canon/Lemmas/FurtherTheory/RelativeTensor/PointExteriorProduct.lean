import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.FurtherTheory.RelativeTensor.OneObjectBase
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightMultiplication
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial

/-!
# Exterior products over the point

Every monoidal infinity-category has a monoidal functor from the point, its unit.  For monoidal
functors `hB : B ⟶ E` and `hC : C ⟶ E` the exterior product over the point exhibits `E` as the
tensor product of `B` and `C` over the point exactly when `(b, c) ↦ hB b ⊗ hC c` exhibits `E` as the
tensor product of the two infinity-categories.

## Main results

* `FurtherTheory.exists_isMonoidalFunctor_point`: the monoidal functor from the point.
* `FurtherTheory.isStableRelativeTensor_iff_of_isExteriorProduct`: the tensor product over the
  point.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

section Source

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **The unit.**  Every monoidal infinity-category has a monoidal functor from the point. -/
theorem exists_isMonoidalFunctor_point (hq : IsDeltaMonoidal 1 q) :
    ∃ f : NDelta.{u} 1 ⟶ B, IsMonoidalFunctor (𝟙 (NDelta.{u} 1)) q f := by
  have := quasicategory_nDelta_one.{u}
  have hv : IsStronglyInitial (X := NDelta.{u} 1) (NDelta.pt fun _ => ⦋0⦌) := fun n σ hσ =>
    nerve_boundary_extension_of_isInitial (X := op (DeltaN.of fun _ => ⦋0⦌))
      (initialOpOfTerminal (IsTerminal.ofUniqueHom
        (fun X k => SimplexCategory.isTerminalZero.from (X.shape k))
        fun X m => funext fun k => SimplexCategory.isTerminalZero.hom_ext _ _)) n σ hσ
  obtain ⟨c, h₀, h₁, hc⟩ := hv.exists_contraction
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  obtain ⟨_, -, -, -, G, -, -⟩ := hq.segal fun _ => ⦋0⦌
  obtain ⟨b, hb⟩ := SSet.yonedaEquiv (Limits.Pi.lift isEmptyElim ≫ G : Δ[0] ⟶ _)
  let K : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  let a : NDelta.{u} 1 ⊗ K ⟶ B :=
    { app := fun _ => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim }
  obtain ⟨w, hw, -, -, hwe⟩ := hq.isCoCartesianFibration.exists_family_extension_of_contraction
    h₀ h₁ hc (Subcomplex.ι ⊥ : K ⟶ Δ[0]) (fst _ _) a (SSet.const b)
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.2.elim))
    (by rw [const_comp, lift_fst]; exact congrArg _ ((vertex_mem_fibre_iff _ _ _).1 hb))
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2.elim))
    (fun _ k => k.2.elim)
  refine ⟨lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ w, ?_, fun e _ => ?_⟩
  · rw [Category.assoc, hw, lift_fst]
  · exact hwe e (stdSimplex.obj₀Equiv.symm 0)

/-- The right action of `A` on `B` through a monoidal functor, on the arrows of a subcomplex that
is that of the left action of the reverse of `B`. -/
theorem exists_isEquivalence_source_of_subcomplex_eq (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex} (hS : S = selfTensored (reversedMonoidal q)) :
    IsLeftTensored (reversedMonoidal p) (pullback.fst f (S.ι ≫ arrowEnd B 1)) ∧
      ∃ R : (tensoredUnderlying p (pullback.fst f (S.ι ≫ arrowEnd B 1)) : SSet.{u}) ⟶
          (deltaUnderlying 1 q : SSet.{u}),
        R ≫ (deltaUnderlying 1 q).ι =
            (tensoredUnderlying p _).ι ≫ pullback.snd _ _ ≫ S.ι ≫ arrowEnd B 0 ∧
          InfinityCat.IsEquivalence R := by
  subst hS
  exact ⟨LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
    hq.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hf),
    UnitBar.exists_isEquivalence_rightSource hp hq hf.1⟩

/-- Through a monoidal functor `A` acts on `B` from the right, and the marked objects are those of
`B`. -/
theorem exists_isEquivalence_rightModuleOfFunctor (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f) :
    IsLeftTensored (reversedMonoidal p) (rightModuleOfFunctor.toAlgebra q f) ∧
      ∃ R : (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
          (deltaUnderlying 1 q : SSet.{u}),
        R ≫ (deltaUnderlying 1 q).ι =
            (tensoredUnderlying p _).ι ≫ rightModuleOfFunctor.source q f ∧
          InfinityCat.IsEquivalence R :=
  exists_isEquivalence_source_of_subcomplex_eq hp hq hf
    (ModuleReversal.rightSelfTensored_eq_selfTensored q)

end Source

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} [IsIso p] {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

/-- **The exterior product over the point.**  It exhibits `E` as the tensor product of `B` and `C`
over the point exactly when `(b, c) ↦ hB b ⊗ hC c` exhibits `E` as the tensor product of the
infinity-categories underlying `B` and `C`. -/
theorem isStableRelativeTensor_iff_of_isExteriorProduct (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) (hhB : hB ≫ qE = qB)
    (hhC : hC ≫ qE = qC)
    {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hT : IsMonoidalProduct qE T)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P) :
    IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g) P ↔
      IsStableTensorProduct.{w}
        ((fibreMap hB hhB (NDelta.corolla 1) ⊗ₘ fibreMap hC hhC (NDelta.corolla 1)) ≫ T) := by
  have hp := isDeltaMonoidal_of_isIso p
  have := quasicategory_nDelta_one.{u}
  have := hqE.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla.{u} 1)
  obtain ⟨hr, R, hR, hRe⟩ := exists_isEquivalence_rightModuleOfFunctor hp hqB hP.1
  obtain ⟨L, hL, hLe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hqC hP.2.1.1
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hP.2.1
  have hι (D : SSet.{u}) (qD : D ⟶ NDelta.{u} 1) (d : D ⟶ E) (hd : d ≫ qE = qD) :
      fibreMap d hd (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι = (deltaUnderlying 1 qD).ι ≫ d :=
    Subcomplex.lift_ι _ _
  have h := (ExteriorProduct.value_barEnds hT hP (b := R ≫ fibreMap hB hhB (NDelta.corolla 1))
    (c := L ≫ fibreMap hC hhC (NDelta.corolla 1))
    (by rw [Category.assoc, hι, reassoc_of% hR]) (by rw [Category.assoc, hι, reassoc_of% hL])).symm
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc] at h
  rw [isStableRelativeTensor_iff_isStableTensorProduct hr hl hRe hLe h]
  exact and_iff_right fun e he => ExteriorProduct.isInvertibleEdge_app hqE
    hp.isCoCartesianFibration hqB.isCoCartesianFibration hqC.isCoCartesianFibration hP he

end FurtherTheory
