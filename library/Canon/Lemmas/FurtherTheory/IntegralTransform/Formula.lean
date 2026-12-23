import Canon.Lemmas.FurtherTheory.IntegralTransform.AdjointValues
import Canon.Lemmas.FurtherTheory.IntegralTransform.TensorOutput
import Canon.Lemmas.LanglandsStatement.RightAdjointOn

/-!
# The formula for an integral transform

Let `B`, `C` and `E` be monoidal infinity-categories with monoidal functors `hB : B ⥤ E` and
`hC : C ⥤ E`.  An integral transform takes a kernel `K` of `E` to a linear functor from `B` to `C`,
whose value at `b` is the pullback `hB b`, multiplied with `K`, under the right adjoint of `hC`.
This file proves that formula for the underlying functors, naturally in `b` and `K`, from the
definition by squares.

## Main results

* `exists_lift_transformData`: there is a square for every object and kernel, in families.
* `exists_isRightAdjointOn`: the underlying functor of a transform is right adjoint to `hC` along
  `(b, K) ↦ hB b ⊗ K`.
* `areNaturallyEquivalent_formula`: the formula, for a right adjoint of `hC`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open MonoidalClosed (uncurry uncurry_curry uncurry_natural_left)

namespace FurtherTheory.IntegralTransform

variable {A B C E X : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}

/-- A family of objects and kernels lifts to the data of a transform. -/
theorem exists_lift_transformData (hE : IsDeltaMonoidal 1 qE) (hBE : IsMonoidalFunctor qB qE hB)
    (m : X ⟶ leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) :
    ∃ d : X ⟶ transformData qB f hB qE, d ≫ pullback.fst _ _ = m := by
  have := trivialFibrations_transformData (f := f) hE hBE (initial.to X)
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to X) (pullback.fst _ _ :
      transformData qB f hB qE ⟶ _) m := ⟨initial.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- The underlying functor of a family of colimit-preserving linear functors. -/
noncomputable abbrev underlyingFunctor {M N K : SSet.{u}} {r : M ⟶ A} {r' : N ⟶ A}
    (Φ : K ⟶ cocontinuousLinearFunctors.{w} p r r') :
    (tensoredUnderlying p r : SSet.{u}) ⊗ K ⟶ (tensoredUnderlying p r' : SSet.{u}) :=
  uncurry (Φ ≫ Subcomplex.homOfLE
    (inf_le_left : cocontinuousLinearFunctors.{w} p r r' ≤ linearFunctors p r r') ≫
      linearFunctorsForget p r r')

/-- The underlying functor is the restriction to the objects over the empty family. -/
theorem underlyingFunctor_ι {M N K : SSet.{u}} {r : M ⟶ A} {r' : N ⟶ A}
    (Φ : K ⟶ cocontinuousLinearFunctors.{w} p r r') :
    underlyingFunctor Φ ≫ (tensoredUnderlying p r').ι =
      (tensoredUnderlying p r).ι ▷ K ≫ uncurry (Φ ≫ Subcomplex.ι _) := by
  rw [underlyingFunctor, uncurry_natural_left, uncurry_natural_left, linearFunctorsForget,
    uncurry_curry, Category.assoc, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
    whisker_exchange_assoc, ← uncurry_natural_left, ← uncurry_natural_left]
  rfl

/-- An object of `B`, as tensored over `A`, lies over the base with its algebra. -/
theorem arrow_arrowEnd_comp (hf : f ≫ qB = p) :
    leftModuleOfFunctor.arrow qB f ≫ arrowEnd B 1 ≫ qB =
      leftModuleOfFunctor.toAlgebra qB f ≫ p := by
  rw [← hf, leftModuleOfFunctor.toAlgebra, pullback.condition_assoc, leftModuleOfFunctor.arrow,
    Category.assoc]
  rfl

/-- The output of a square lies over the base with its object. -/
theorem inputs_comp : transformSquares.inputs qE ≫ fst _ _ ≫ arrowEnd E 1 ≫ qE =
    transformSquares.output qE ≫ selfTensored.toBase qE := by
  rw [transformSquares.inputs, lift_fst_assoc, Category.assoc, Category.assoc,
    reassoc_of% map_arrowEnd (selfTensored.toOperad qE) 1]
  rfl

/-- The output of the data of a transform lies over the base with the object. -/
theorem output_toBase (hf : f ≫ qB = p) (hBE : hB ≫ qE = qB) :
    (pullback.snd _ _ : transformData qB f hB qE ⟶ _) ≫ transformSquares.output qE ≫
        selfTensored.toBase qE =
      pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ≫ p := by
  rw [← inputs_comp, ← pullback.condition_assoc, tensorHom_fst_assoc, Category.assoc,
    reassoc_of% map_arrowEnd hB 1, hBE, arrow_arrowEnd_comp hf]

variable {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} p
    (leftModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g)}
  {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
    (deltaUnderlying 1 qE : SSet.{u})}
  {SB : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
    (deltaUnderlying 1 qB : SSet.{u})}
  {SC : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g) : SSet.{u}) ⟶
    (deltaUnderlying 1 qC : SSet.{u})}

/-- The underlying functors of a transform are right adjoint to `hC` on `(b, K) ↦ hB b ⊗ K`. -/
theorem exists_isRightAdjointOn (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (hT : IsMonoidalProduct qE T)
    (hSB : SB ≫ (deltaUnderlying 1 qB).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qB f)
    (hSC : SC ≫ (deltaUnderlying 1 qC).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC g) :
    ∃ t, AreNaturallyEquivalent ((SB ≫ fibreMap hB hΦ.2.2.1.1 (NDelta.corolla 1)) ▷ _ ≫ T) t ∧
      LanglandsStatement.IsRightAdjointOn (fibreMap hC h (NDelta.corolla 1)) t
        (underlyingFunctor Φ ≫ SC) := by
  obtain ⟨hf, hg, hBE, hCE, hfg, ε, hε₀, hε₁, hεo, hv⟩ := id hΦ
  obtain ⟨d, hd⟩ := exists_lift_transformData (f := f) hT.1 hBE
    ((tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qB f)).ι ▷
      (deltaUnderlying 1 qE : SSet.{u}))
  have hdb : d ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toBase qE =
      SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [output_toBase hf.1 hBE.1, reassoc_of% hd, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  have hεb : ε ≫ selfTensored.source qE ≫ qE =
      fst _ _ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toBase qE ≫
        NDelta.addMarked := by
    rw [selfTensored.source_comp, selfTensored.toBase, Category.assoc, reassoc_of% hεo]
  have hH : (d ▷ Δ[1] ≫ ε ≫ selfTensored.source qE) ≫ qE = SSet.const (NDelta.corolla 1) := by
    rw [Category.assoc, Category.assoc, hεb, whiskerRight_fst_assoc, reassoc_of% hdb,
      SSet.const_comp, LanglandsTheory.RankOne.addMarked_app_pt, comp_const]
    rfl
  let H : _ ⊗ Δ[1] ⟶ (deltaUnderlying 1 qE : SSet.{u}) :=
    Subcomplex.lift _ (range_le_fibre qE _ _ hH)
  have hHι : H ≫ (deltaUnderlying 1 qE).ι = d ▷ Δ[1] ≫ ε ≫ selfTensored.source qE :=
    Subcomplex.lift_ι _ _
  refine ⟨ι₁ ≫ H, ?_, isRightAdjointOn_of_values H ?_ fun x => ?_⟩
  · have e : (SB ≫ fibreMap hB hBE.1 (NDelta.corolla 1)) ▷ (deltaUnderlying 1 qE : SSet.{u}) =
        lift (fst _ _ ≫ SB ≫ fibreMap hB hBE.1 _) (snd _ _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [whiskerRight_fst, lift_fst])
        (by rw [whiskerRight_snd, lift_snd])
    rw [e]
    refine areNaturallyEquivalent_output hT (d ≫ pullback.snd _ _) (by rw [Category.assoc, hdb])
      ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, fibreMap, Subcomplex.lift_ι, reassoc_of% hSB,
        Category.assoc, ← pullback.condition_assoc, tensorHom_fst_assoc, reassoc_of% hd,
        whiskerRight_fst_assoc, Category.assoc, map_arrowEnd]
      rfl
    · rw [Category.assoc, ← pullback.condition_assoc, tensorHom_snd, reassoc_of% hd,
        whiskerRight_snd_assoc]
    · rw [Category.assoc, hHι, ι₁_comp_assoc, reassoc_of% hε₁, Category.assoc]
  · rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, hHι, ι₀_comp_assoc,
      selfTensored.source, reassoc_of% hε₀, reassoc_of% hd, map_arrowEnd, Category.assoc,
      Category.assoc, fibreMap, Subcomplex.lift_ι, reassoc_of% hSC, reassoc_of% underlyingFunctor_ι]
    rfl
  · have e₁ : (underlyingFunctor Φ ≫ SC) ≫ (deltaUnderlying 1 qC).ι = d ≫ pullback.fst _ _ ≫
        uncurry (Φ ≫ Subcomplex.ι _) ≫ leftModuleOfFunctor.source qC g := by
      rw [Category.assoc, hSC, reassoc_of% underlyingFunctor_ι, reassoc_of% hd]
    have e₂ : lift (SSet.const x) (𝟙 Δ[1]) ≫ H ≫ (deltaUnderlying 1 qE).ι =
        lift (SSet.const (d.app _ x)) (𝟙 Δ[1]) ≫ ε ≫ selfTensored.source qE := by
      rw [hHι, lift_whiskerRight_assoc, SSet.const_comp]
    rw [e₂]
    have := hv (d.app _ x) ((congrArg (fun φ => φ.app _ x) hdb).trans
      (InfinityCat.const_app_vertex _ _))
    exact (congrArg (IsRightAdjointValue hC h · _) (congrArg (fun φ => φ.app _ x) e₁)).mpr this

/-- **The formula for an integral transform.**  Over monoidal infinity-categories the underlying
functors of a transform are `(b, K) ↦ R (hB b ⊗ K)`, for a right adjoint `R` of `hC`. -/
theorem areNaturallyEquivalent_formula (hΦ : IsIntegralTransform p qB f g hB hC h Φ)
    (hT : IsMonoidalProduct qE T)
    (hSB : SB ≫ (deltaUnderlying 1 qB).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qB f)
    (hSC : SC ≫ (deltaUnderlying 1 qC).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC g)
    [Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    [Quasicategory (deltaUnderlying 1 qE : SSet.{u})]
    {R : (⟨(deltaUnderlying 1 qE : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(deltaUnderlying 1 qC : SSet.{u}), inferInstance⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC h (NDelta.corolla 1))) R) :
    AreNaturallyEquivalent (underlyingFunctor Φ ≫ SC)
      ((SB ≫ fibreMap hB hΦ.2.2.1.1 (NDelta.corolla 1)) ▷ _ ≫ T ≫ R.hom) := by
  obtain ⟨t, ht, hR⟩ := exists_isRightAdjointOn hΦ hT hSB hSC
  rw [← Category.assoc]
  exact ((LanglandsStatement.isRightAdjointOn_iff adj t _).1 hR).trans (ht.symm.comp_right R.hom)

end FurtherTheory.IntegralTransform
