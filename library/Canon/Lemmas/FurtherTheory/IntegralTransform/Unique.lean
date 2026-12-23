import Canon.Lemmas.FurtherTheory.IntegralTransform.FinalArrows
import Canon.Lemmas.FurtherTheory.IntegralTransform.Formula
import Canon.Lemmas.FurtherTheory.IntegralTransform.OutputEdges
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointFinal
import Canon.Lemmas.InfinityCat.LinearTransform.Sections

/-!
# Integral transforms are unique

Over the tensored infinity-categories an integral transform is a family of arrows over `A`, from
values of the functor that `hC` induces to the tensor products with the kernels.  At the empty
family these arrows exhibit values of a right adjoint of `hC`.  A family over `[n]` has a
coCartesian edge to its last entry, which is an object over the empty family, and both ends of the
arrows are linear; so all the arrows are final over their targets.  Hence two transforms are
naturally equivalent, as maps to the colimit-preserving linear functors.

## Main results

* `isFinalOver_of_edge`: finality is decided at the empty family.
* `areNaturallyEquivalent_of_isIntegralTransform`: **uniqueness**.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheory.IntegralTransform

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}
  {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}

/-- With a marked vertex added, the inclusion of the last vertex keeps the last entry. -/
theorem addMarked_lastVertexEdge (n : ℕ) :
    NDelta.addMarked.{u}.app _ (NDelta.lastVertexEdge n).edge = lastEntry n :=
  ModuleAlong.addMarked_edge (g' := SimplexCategory.mkOfSucc (Fin.last n)) fun i => by
    fin_cases i <;> rfl

open leftModuleOfFunctor in
/-- **Finality from the empty family.**  An arrow over `A` from a value of `φ` is final over its
target as soon as an edge over the inclusion of the last vertex, with coCartesian ends, joins it
to an arrow that exhibits a value of a right adjoint of `hC`. -/
theorem isFinalOver_of_edge {Y : SSet.{u}} {T : Y ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hp : IsCoCartesianFibration p) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    (hg : IsMonoidalFunctor p qC g) (hh : IsMonoidalFunctor qC qE hC)
    (hφ : φ ≫ toAlgebra qE (g ≫ hC) = toAlgebra qC g)
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    (ζ : Δ[1] ⟶ vertArrows (toAlgebra qE (g ≫ hC)) φ T) {n : ℕ}
    (hn : (toAlgebra qC g ≫ p).app _ (SSet.yonedaEquiv (ζ ≫ vertArrows.π₀ _ φ T)) =
      (NDelta.lastVertexEdge n).edge)
    (h₀ : IsCoCartesianEdge (toAlgebra qC g ≫ p) (SSet.yonedaEquiv (ζ ≫ vertArrows.π₀ _ φ T)))
    (h₁ : IsCoCartesianEdge qE
      (SSet.yonedaEquiv (ζ ≫ vertArrows.π₁ _ φ T ≫ T ≫ source qE (g ≫ hC))))
    (hv : IsRightAdjointValue hC hh.1
      ((ζ ≫ vertArrows.π₀ _ φ T ≫ source qC g).app _ (stdSimplex.obj₀Equiv.symm 1))
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        vertArrows.arrow ζ ≫ source qE (g ≫ hC)))) :
    IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ T)
      (ζ.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  have := quasicategory_nDelta_one.{u}
  have hCc := hqC.isCoCartesianFibration
  have := hCc.1
  have := hqE.isCoCartesianFibration.1
  let N := leftModuleOfFunctor qE (g ≫ hC)
  let V := ζ ≫ vertArrows.π₀ _ φ T
  have hV : V ≫ toAlgebra qC g ≫ p = SSet.yonedaEquiv.symm (NDelta.lastVertexEdge n).edge := by
    rw [← hn, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  have hVC : V ≫ source qC g =
      SSet.yonedaEquiv.symm ((source qC g).app _ (SSet.yonedaEquiv V)) := by
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
  -- the same arrow among those into all objects
  let z := ζ.app _ (stdSimplex.obj₀Equiv.symm 0)
  let y := (vertArrows.π₁ _ φ T).app _ z
  obtain ⟨z', hz'₀, hz'₁, hz'a⟩ := vertArrows.exists_lift
    (q := toAlgebra qE (g ≫ hC)) (f₀ := φ) (f₁ := 𝟙 N)
    (SSet.const ((vertArrows.π₀ _ φ T).app _ z)) (SSet.const (T.app _ y))
    (vertArrows.arrow (SSet.const (X := Δ[0]) z))
    (by rw [vertArrows.endIncl_zero_arrow, ← Category.assoc, const_comp])
    (by rw [vertArrows.endIncl_one_arrow, reassoc_of% const_comp, const_comp, Category.comp_id])
    (by rw [vertArrows.arrow_comp_proj, ← Category.assoc (SSet.const z), const_comp])
  let z₁ := SSet.yonedaEquiv z'
  have hz₁c : SSet.const (X := Δ[0]) z₁ = z' := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have hz₀ : (vertArrows.π₀ _ φ (𝟙 N)).app _ z₁ = (vertArrows.π₀ _ φ T).app _ z := by
    rw [← SSet.yonedaEquiv_comp, hz'₀, SSet.yonedaEquiv_const]
  have hz₁ : (vertArrows.π₁ _ φ (𝟙 N)).app _ z₁ = T.app _ y := by
    rw [← SSet.yonedaEquiv_comp, hz'₁, SSet.yonedaEquiv_const]
  suffices h : IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ (𝟙 N)) z₁ by
    have h' : ∀ (f₁ : _ ⟶ N) (hf₁ : f₁ = T ≫ 𝟙 N)
        (x : (vertArrows (toAlgebra qE (g ≫ hC)) φ f₁) _⦋0⦌),
        (vertArrows.π₀ _ φ f₁).app _ x = (vertArrows.π₀ _ φ T).app _ z →
        (vertArrows.π₁ _ φ f₁).app _ x = y →
        vertArrows.arrow (SSet.const (X := Δ[0]) x) =
          vertArrows.arrow (SSet.const (X := Δ[0]) z) →
        IsFinalOver (vertArrows.π₁ (toAlgebra qE (g ≫ hC)) φ f₁) x := by
      intro f₁ hf₁ x h₀ h₁ ha
      subst hf₁
      exact vertArrows.isFinalOver_of_comp T x z₁ (hz₀.trans h₀.symm) (by rw [hz₁, h₁])
        (by rw [hz₁c, hz'a, ha]) h
    exact h' T (Category.comp_id T).symm z rfl rfl rfl
  -- the square of marked families
  let c : C _⦋1⦌ := (source qC g).app _ (SSet.yonedaEquiv V)
  let R : Δ[1] ⊗ Δ[1] ⟶ E :=
    lift (snd _ _) (fst _ _) ≫ vertArrows.arrow ζ ≫ source qE (g ≫ hC)
  have hR : ∀ (i : Δ[1] ⟶ Δ[1]), lift i (𝟙 Δ[1]) ≫ R =
      lift (𝟙 Δ[1]) i ≫ vertArrows.arrow ζ ≫ source qE (g ≫ hC) := fun i => by
    simp only [R, comp_lift_assoc, lift_snd, lift_fst]
  have hside : ∀ j : Fin 2, lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ R =
      endIncl j _ ≫ vertArrows.arrow ζ ≫ source qE (g ≫ hC) := fun j => by
    simp only [R, comp_lift_assoc, lift_snd, lift_fst]
  have hside₀ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ R =
      SSet.yonedaEquiv.symm c ≫ hC := by
    rw [hside, reassoc_of% vertArrows.endIncl_zero_arrow, IsMonoidalFunctor.moduleMap_source hφa]
    simp only [c, V, ← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc]
  obtain ⟨mA, hmA₀, hmAe, hmAf⟩ := hv.exists_isFinalOver
  have hgm := ((hg.isCoCartesianEdge_module_iff hp hCc _).1 h₀).2
  refine isFinalOver_moduleMap hp hqC hqE hg hh hφ hφa z₁ n ?_ c hgm ?_ ?_ R ?_ ?_ hside₀ ?_ mA
    ?_ ?_ hmAf
  · rw [hz₁]
    have := congrArg (fun F => F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hV
    rw [yonedaEquiv_symm_app_zero] at this
    refine Eq.trans ?_ (this.trans (NDelta.lastVertexEdge n).src_eq)
    exact congrArg (fun F => p.app (op ⦋0⦌) (F.app (op ⦋0⦌) z))
      (vertArrows.π₁_comp_eq.trans (congrArg (vertArrows.π₀ _ φ T ≫ ·) hφ))
  · rw [← NatTrans.comp_app_apply, ModuleAlong.source_comp hg.1, NatTrans.comp_app_apply, hn,
      addMarked_lastVertexEdge]
  · rw [hz₀, ← yonedaEquiv_symm_app_zero, ← hVC]
    rfl
  · simp only [R, Category.assoc, ModuleAlong.source_comp (isMonoidalFunctor_comp hg hh).1]
    rw [reassoc_of% vertArrows.arrow_comp_proj, lift_snd_assoc, reassoc_of% hφ]
    have := congrArg (· ≫ NDelta.addMarked) hV
    simp only [V, Category.assoc, SSet.yonedaEquiv_symm_comp, addMarked_lastVertexEdge] at this
    rw [this]
  · intro i
    rw [hside]
    fin_cases i
    · have := hside₀
      rw [hside] at this
      exact (congrArg (fun F => IsCoCartesianEdge qE (SSet.yonedaEquiv F)) this).mpr (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hh.2 _ hgm)
    · exact (congrArg (fun F => IsCoCartesianEdge qE (SSet.yonedaEquiv F)) (by
        rw [← Category.assoc]
        exact (congrArg (· ≫ source qE (g ≫ hC)) (vertArrows.endIncl_one_arrow ζ)).trans
          (by simp only [Category.assoc]))).mpr h₁
  · rw [hR, hz₁c, hz'a, ← const_comp (X := Δ[0]) _ ζ, vertArrows.arrow_comp, Category.assoc,
      lift_whiskerLeft_assoc, comp_const]
  · rw [hmA₀, ← yonedaEquiv_symm_app_one, ← hVC]
    rfl
  · apply SSet.yonedaEquiv.injective.comp
      (show Function.Injective (fun r : Δ[0] ⊗ Δ[1] ⟶ E =>
          lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ r) from fun r r' hr => by
        have hs : snd (Δ[0] : SSet.{u}) Δ[1] ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) = 𝟙 _ :=
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
        simpa only [reassoc_of% hs] using congrArg (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ·) hr)
    refine hmAe.trans (congrArg SSet.yonedaEquiv ?_)
    beta_reduce
    rw [lift_snd_assoc, Category.id_comp, hR]

variable {σ : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
    transformData qB f hB qE}

/-- The target of the output of a square is the image of the object of `A`. -/
theorem output_toOperad (hfg : f ≫ hB = g ≫ hC) :
    (pullback.snd _ _ : transformData qB f hB qE ⟶ _) ≫ transformSquares.output qE ≫
        selfTensored.toOperad qE =
      pullback.fst _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ≫ g ≫ hC := by
  have h : transformSquares.output qE ≫ selfTensored.toOperad qE =
      transformSquares.inputs qE ≫ fst _ _ ≫ arrowEnd E 1 := by
    simp only [transformSquares.inputs, lift_fst_assoc, Category.assoc]
    rw [map_arrowEnd]
    rfl
  rw [h, ← pullback.condition_assoc, tensorHom_fst_assoc, Category.assoc, map_arrowEnd, ← hfg]
  refine congrArg (pullback.fst _ _ ≫ fst _ _ ≫ ·) ?_
  rw [leftModuleOfFunctor.arrow, leftModuleOfFunctor.toAlgebra, pullback.condition_assoc,
    Category.assoc]
  rfl

/-- The transformation of a transform is a family of arrows over `A` from values of `φ` to the
tensor products with the kernels. -/
theorem exists_arrows (hσ : σ ≫ pullback.fst _ _ = 𝟙 _) (hfg : f ≫ hB = g ≫ hC)
    (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) = leftModuleOfFunctor.toAlgebra qC g)
    (hφa : φ ≫ leftModuleOfFunctor.arrow qE (g ≫ hC) =
      leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      leftModuleOfFunctor qE (g ≫ hC)}
    (hT : T ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) =
      fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
    (hTs : T ≫ pullback.snd _ _ = σ ≫ pullback.snd _ _ ≫ transformSquares.output qE)
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)}
    {ε : transformData qB f hB qE ⊗ Δ[1] ⟶ (selfTensored qE : SSet.{u})}
    (hε₀ : ι₀ ≫ ε ≫ (selfTensored qE).ι = pullback.fst _ _ ≫
      MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ leftModuleOfFunctor.arrow qC g ≫
        (ihom (Δ[1] : SSet.{u})).map hC)
    (hε₁ : ι₁ ≫ ε = pullback.snd _ _ ≫ transformSquares.output qE)
    (hεo : ε ≫ selfTensored.toOperad qE =
      fst _ _ ≫ pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toOperad qE) :
    ∃ m : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
        vertArrows (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ T,
      m ≫ vertArrows.π₁ _ φ T = 𝟙 _ ∧
        m ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ∧
        vertArrows.arrow m ≫ pullback.snd _ _ = lift (snd _ _) (fst _ _) ≫ (σ ▷ Δ[1]) ≫ ε := by
  have hΦ : MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ leftModuleOfFunctor.toAlgebra qC g =
      fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f :=
    uncurry_sections_comp (Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  let H : Δ[1] ⊗ (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) ⟶
      leftModuleOfFunctor qE (g ≫ hC) :=
    pullback.lift (snd _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
      (lift (snd _ _) (fst _ _) ≫ (σ ▷ Δ[1]) ≫ ε) (by
        simp only [Category.assoc, hεo, whiskerRight_fst_assoc, output_toOperad hfg,
          lift_fst_assoc, reassoc_of% hσ])
  have hH₁ : H ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) =
      snd _ _ ≫ fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f := pullback.lift_fst _ _ _
  have hH₂ : H ≫ pullback.snd _ _ = lift (snd _ _) (fst _ _) ≫ (σ ▷ Δ[1]) ≫ ε :=
    pullback.lift_snd _ _ _
  have h₀ : endIncl 0 (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) ≫
      lift (snd _ _) (fst _ _) = ι₀ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h₁ : endIncl 1 (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u})) ≫
      lift (snd _ _) (fst _ _) = ι₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨m, hm₀, hm₁, hma⟩ := vertArrows.exists_lift
    (q := leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) (f₀ := φ) (f₁ := T)
    (MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)) (𝟙 _) H
    (by
      refine pullback.hom_ext ?_ ((cancel_mono (selfTensored qE).ι).1 ?_)
      · refine (Category.assoc _ _ _).trans ((congrArg (endIncl 0 _ ≫ ·) hH₁).trans ?_)
        refine Eq.trans ?_ (((congrArg (_ ≫ ·) hφ).trans hΦ).symm.trans (Category.assoc _ _ _).symm)
        rw [lift_snd_assoc, Category.id_comp]
      · rw [Category.assoc, Category.assoc, reassoc_of% hH₂, reassoc_of% h₀, ι₀_comp_assoc, hε₀,
          reassoc_of% hσ, ← hφa, Category.assoc]
        rfl)
    (by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (endIncl 1 _ ≫ ·) hH₁).trans ?_)
        rw [lift_snd_assoc, Category.id_comp, Category.id_comp]
        exact hT.symm
      · rw [Category.assoc, hH₂, reassoc_of% h₁, ι₁_comp_assoc, hε₁, Category.id_comp, hTs])
    (by rw [hH₁, hφ, hΦ])
  exact ⟨m, hm₁, hm₀, by rw [hma, hH₂]⟩

/-- The arrows of a transform are final over their targets. -/
theorem isFinalOver_arrows (hp : IsCoCartesianFibration p) (hqB : IsCoCartesianFibration qB)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hσ : σ ≫ pullback.fst _ _ = 𝟙 _)
    (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) = leftModuleOfFunctor.toAlgebra qC g)
    (hφa : φ ≫ leftModuleOfFunctor.arrow qE (g ≫ hC) =
      leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      leftModuleOfFunctor qE (g ≫ hC)}
    (hTs : T ≫ pullback.snd _ _ = σ ≫ pullback.snd _ _ ≫ transformSquares.output qE)
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)}
    {ε : transformData qB f hB qE ⊗ Δ[1] ⟶ (selfTensored qE : SSet.{u})}
    (hεv : ∀ z : (transformData qB f hB qE) _⦋0⦌,
      (selfTensored.toBase qE).app _ ((transformSquares.output qE).app _ ((pullback.snd _ _ :
          transformData qB f hB qE ⟶ transformSquares qE).app _ z)) = NDelta.pt (fun _ => ⦋0⦌) →
        IsRightAdjointValue hC hhC.1
          ((leftModuleOfFunctor.source qC g).app _
            ((MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app _
              ((pullback.fst _ _ : transformData qB f hB qE ⟶ _).app _ z)))
          (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ ε ≫ selfTensored.source qE)))
    {m : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      vertArrows (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ T}
    (hm₁ : m ≫ vertArrows.π₁ _ φ T = 𝟙 _)
    (hm₀ : m ≫ vertArrows.π₀ _ φ T = MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _))
    (hma : vertArrows.arrow m ≫ pullback.snd _ _ = lift (snd _ _) (fst _ _) ≫ (σ ▷ Δ[1]) ≫ ε)
    (k : (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) : SSet.{u}) _⦋0⦌) :
    IsFinalOver (vertArrows.π₁ (leftModuleOfFunctor.toAlgebra qE (g ≫ hC)) φ T) (m.app _ k) := by
  have := quasicategory_nDelta_one.{u}
  have hr := hf.isCoCartesianFibration_module hp hqB
  have hV : MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _) ≫ leftModuleOfFunctor.toAlgebra qC g =
      fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f :=
    uncurry_sections_comp (Φ ≫ Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  obtain ⟨n, hn⟩ := NDelta.exists_pt_eq ((leftModuleOfFunctor.toAlgebra qB f ≫ p).app _ k.1)
  obtain ⟨e, he₁, heq, hec⟩ := hr.2 k.1 (NDelta.lastVertexEdge n).edge
    ((NDelta.lastVertexEdge n).src_eq.trans hn)
  let η : Δ[1] ⟶ leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) :=
    lift (SSet.yonedaEquiv.symm e) (SSet.const k.2)
  have hη : ∀ i : Fin 2, η.app _ (stdSimplex.obj₀Equiv.symm i) =
      ((SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm i), k.2) := fun i =>
    Prod.ext rfl (InfinityCat.const_app_vertex (X := Δ[1]) k.2 (stdSimplex.obj₀Equiv.symm i))
  have hη₀ : η.app _ (stdSimplex.obj₀Equiv.symm 0) = k :=
    (hη 0).trans (Prod.ext ((yonedaEquiv_symm_app_zero e).trans he₁) rfl)
  have key := isFinalOver_of_edge hp hqC hqE hg hhC hφ hφa (η ≫ m) (n := n) ?_ ?_ ?_ ?_
  · rwa [NatTrans.comp_app_apply, hη₀] at key
  · rw [Category.assoc, hm₀, ← SSet.yonedaEquiv_comp, Category.assoc, reassoc_of% hV,
      lift_fst_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, heq]
  · have hlin := ((vertex_mem_fullSubcomplex_iff _).1 (Φ.app _ k.2).2.1.2).2 e hec
    rw [Category.assoc, hm₀]
    refine (congrArg (IsCoCartesianEdge _) ?_).mp hlin
    refine (congrArg (fun F : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qC g =>
      F.app (op ⦋1⦌) e) (homVertexEquiv_symm_family (Φ ≫ Subcomplex.ι _) k.2)).trans ?_
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e, ← SSet.yonedaEquiv_comp, comp_lift_assoc,
      Category.comp_id, comp_const]
  · rw [Category.assoc, reassoc_of% hm₁, leftModuleOfFunctor.source, reassoc_of% hTs]
    rw [SSet.yonedaEquiv_comp, NatTrans.comp_app_apply]
    refine isCoCartesianEdge_output hp hqB hqE hf hhB ?_ ?_
    · rw [← NatTrans.comp_app_apply, reassoc_of% hσ, ← SSet.yonedaEquiv_comp, lift_fst,
        Equiv.apply_symm_apply]
      exact hec
    · rw [← NatTrans.comp_app_apply, reassoc_of% hσ, ← SSet.yonedaEquiv_comp, lift_snd_assoc,
        const_comp]
      exact (congrArg (IsCoCartesianEdge qE)
        (const_app_one_eq_σ _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))).mpr
          (isCoCartesianEdge_σ_zero' hqE.isCoCartesianFibration.1 _)
  · have hσk : ∀ x, (pullback.fst _ _ : transformData qB f hB qE ⟶ _).app (op ⦋0⦌)
        (σ.app _ x) = x := fun x => congrArg (fun F => F.app (op ⦋0⦌) x) hσ
    let k₁ := η.app _ (stdSimplex.obj₀Equiv.symm 1)
    have hv := hεv (σ.app _ k₁) ?_
    · refine (congrArg₂ (IsRightAdjointValue hC hhC.1) ?_ (congrArg SSet.yonedaEquiv ?_)).mpr hv
      · rw [Category.assoc, reassoc_of% hm₀]
        exact congrArg (fun x => (leftModuleOfFunctor.source qC g).app (op ⦋0⦌)
          ((MonoidalClosed.uncurry (Φ ≫ Subcomplex.ι _)).app (op ⦋0⦌) x)) (hσk k₁).symm
      · rw [vertArrows.arrow_comp, Category.assoc, lift_whiskerLeft_assoc, const_comp,
          leftModuleOfFunctor.source, reassoc_of% hma, comp_lift_assoc, lift_snd, lift_fst,
          lift_whiskerRight_assoc, const_comp]
    · have := congrArg (fun F => F.app (op ⦋0⦌) (σ.app _ k₁)) (output_toBase hf.1 hhB.1)
      refine this.trans ((congrArg (fun x => (leftModuleOfFunctor.toAlgebra qB f ≫ p).app (op ⦋0⦌)
        (Prod.fst x)) (hσk k₁)).trans ?_)
      rw [show k₁.1 = (SSet.yonedaEquiv.symm e).app _ (stdSimplex.obj₀Equiv.symm 1) from
        congrArg Prod.fst (hη 1), yonedaEquiv_symm_app_one, SSet.δ_naturality_apply, heq]
      exact (NDelta.lastVertexEdge n).tgt_eq

/-- **Integral transforms are unique.**  Between monoidal infinity-categories two transforms are
naturally equivalent, as maps to the colimit-preserving linear functors. -/
theorem areNaturallyEquivalent_of_isIntegralTransform (hp : IsDeltaMonoidal 1 p)
    (hqB : IsCoCartesianFibration qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    {h : hC ≫ qE = qC} {Φ Φ' : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g)}
    (hΦ : IsIntegralTransform p qB f g hB hC h Φ) (hΦ' : IsIntegralTransform p qB f g hB hC h Φ') :
    AreNaturallyEquivalent Φ Φ' := by
  obtain ⟨hf, hg, hhB, hhC, hfg, ε, hε₀, hε₁, hεo, hεv⟩ := hΦ
  obtain ⟨-, -, -, -, -, ε', hε'₀, hε'₁, hε'o, hε'v⟩ := hΦ'
  have hpc := hp.isCoCartesianFibration
  have := (leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hpc
    hqC.isCoCartesianFibration).2.2.1
  obtain ⟨σ, hσ⟩ := exists_lift_transformData (f := f) hqE hhB (𝟙 _)
  obtain ⟨φ, hφ, hφa⟩ := hhC.exists_moduleMap g
  obtain ⟨T, hT, hTs⟩ : ∃ T : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      leftModuleOfFunctor qE (g ≫ hC), T ≫ leftModuleOfFunctor.toAlgebra qE (g ≫ hC) =
        fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f ∧
      T ≫ pullback.snd _ _ = σ ≫ pullback.snd _ _ ≫ transformSquares.output qE :=
    ⟨pullback.lift (fst _ _ ≫ leftModuleOfFunctor.toAlgebra qB f)
      (σ ≫ pullback.snd _ _ ≫ transformSquares.output qE)
      (by simp only [Category.assoc, output_toOperad hfg, reassoc_of% hσ]),
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨m, hm₁, hm₀, hma⟩ := exists_arrows hσ hfg hφ hφa hT hTs hε₀ hε₁ hεo
  obtain ⟨m', hm'₁, hm'₀, hm'a⟩ := exists_arrows hσ hfg hφ hφa hT hTs hε'₀ hε'₁ hε'o
  have hfin := isFinalOver_arrows hpc hqB hqC hqE hf hg hhB hhC hσ hφ hφa hTs hεv hm₁ hm₀ hma
  have hfin' := isFinalOver_arrows hpc hqB hqC hqE hf hg hhB hhC hσ hφ hφa hTs hε'v hm'₁ hm'₀
    hm'a
  refine areNaturallyEquivalent_of_vertArrows_sections
    (P := fun F => ∃ hF : IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g) F, SSet.PreservesSmallColimits.{w} hF.underlying)
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hg)
    (hf.isCoCartesianFibration_module hpc hqB) hφ hT hm₁ hm'₁ hm₀ hm'₀ hfin'
    fun k x γ hγ hγ₀ hγ₁ => ?_
  let e : Edge (m.app _ (k.1, x)) (m'.app _ (k.1, x)) := Edge.mk (SSet.yonedaEquiv γ)
    (by rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, hγ₀])
    (by rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply, hγ₁])
  have he := (hfin (k.1, x)).isInvertibleEdge (hfin' (k.1, x)) e (by
    have h₁ := congrArg (fun F => F.app (op ⦋0⦌) (k.1, x)) hm₁
    refine (SSet.yonedaEquiv_comp γ _).symm.trans ((congrArg SSet.yonedaEquiv hγ).trans ?_)
    exact (const_app_one_eq_σ _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).trans
      (congrArg (fun y => (leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) :
        SSet.{u}).σ 0 y) h₁.symm))
  exact isInvertibleEdge_of_edge_eq (f := e.map _) (SSet.yonedaEquiv_comp _ _).symm (he.map _)

end FurtherTheory.IntegralTransform
