import Canon.Lemmas.FurtherTheory.ExternalProduct.ModuleEquivalence
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Balanced
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.EquivalentBars

/-!
# Exterior products and equivalent factors

Let `γ : D ⟶ C` be a monoidal equivalence.  If an exterior product exhibits `E` as the tensor
product over `A` of `B` and `D`, then `E` is also the tensor product of `B` and `C`.

## Main results

* `FurtherTheory.ExteriorProduct.exists_isStableRelativeTensor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.ExteriorProduct

variable {A B C D E E' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qD : D ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {qE' : E' ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ D} {g' : A ⟶ C} {γ : D ⟶ C} {hB : B ⟶ E} {hD : D ⟶ E} {kB : B ⟶ E'}
  {kC : C ⟶ E'}

/-- A monoidal functor out of the second factor, as a map of bar constructions. -/
theorem exists_barMap (f : A ⟶ B) (hγ : IsMonoidalFunctor qD qC γ) (hg : g ≫ γ = g') :
    ∃ (S : leftModuleOfFunctor qD g ⟶ leftModuleOfFunctor qC g')
      (J : functorBar qB qD f g ⟶ functorBar qB qC f g'),
      S ≫ leftModuleOfFunctor.toAlgebra qC g' = leftModuleOfFunctor.toAlgebra qD g ∧
        S ≫ leftModuleOfFunctor.arrow qC g' =
          leftModuleOfFunctor.arrow qD g ≫ (ihom (Δ[1] : SSet.{u})).map γ ∧
        S ≫ leftModuleOfFunctor.source qC g' = leftModuleOfFunctor.source qD g ≫ γ ∧
        J ≫ pullback.fst _ _ = pullback.fst _ _ ∧ J ≫ pullback.snd _ _ = pullback.snd _ _ ≫ S := by
  subst hg
  obtain ⟨S, hS, hSa⟩ := hγ.exists_moduleMap g
  exact ⟨S, pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ S) (by
    rw [Category.assoc, hS, pullback.condition]), hS, hSa,
    IsMonoidalFunctor.moduleMap_source hSa, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- A map of bar constructions that keeps the two sides keeps exterior products. -/
theorem areNaturallyEquivalent_comp_value {X Y : SSet.{u}} {J : X ⟶ Y}
    {s : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj E ⊗ (ihom (Δ[1] : SSet.{u})).obj E}
    {s' : X ⟶ (ihom (Δ[1] : SSet.{u})).obj E ⊗ (ihom (Δ[1] : SSet.{u})).obj E} (hs : J ≫ s = s')
    {P : Y ⟶ E} (h : AreNaturallyEquivalent (pullback.fst s (exteriorSquares.sides qE) ≫ P)
      (pullback.snd s (exteriorSquares.sides qE) ≫ exteriorSquares.value qE)) :
    AreNaturallyEquivalent (pullback.fst s' (exteriorSquares.sides qE) ≫ J ≫ P)
      (pullback.snd s' (exteriorSquares.sides qE) ≫ exteriorSquares.value qE) := by
  have e := h.comp_left (pullback.map s' (exteriorSquares.sides qE) s (exteriorSquares.sides qE) J
    (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hs]) (by rw [Category.comp_id, Category.id_comp]))
  simpa only [pullback.map, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc,
    Category.id_comp] using e

/-- **Equivalent second factors.**  Let an exterior product exhibit `E` as the tensor product of `B`
and `D`, and let `γ : D ⟶ C` be a monoidal equivalence.  Then `E` is the tensor product of `B` and
`C`, by a functor that is on pairs the tensor product of functors equivalent to the given ones. -/
theorem exists_isStableRelativeTensor (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hqD : IsDeltaMonoidal 1 qD) (hqE : IsDeltaMonoidal 1 qE)
    (hγ : IsMonoidalFunctor qD qC γ) (hγe : InfinityCat.IsEquivalence γ) (hg : g ≫ γ = g')
    {P : functorBar qB qD f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qD qE f g hB hD p P)
    (hPu : IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qD g) P) :
    ∃ Q : functorBar qB qC f g' ⟶ (deltaUnderlying 1 qE : SSet.{u}),
      IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g') Q ∧
      (∀ {T : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
          (deltaUnderlying 1 qE : SSet.{u})} (_ : IsMonoidalProduct qE T)
        {R : (tensoredUnderlying p (rightModuleOfFunctor.toAlgebra qB f) : SSet.{u}) ⟶
          (deltaUnderlying 1 qB : SSet.{u})}
        {L : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qC g') : SSet.{u}) ⟶
          (deltaUnderlying 1 qC : SSet.{u})}
        (_ : R ≫ (deltaUnderlying 1 qB).ι =
          (tensoredUnderlying p _).ι ≫ rightModuleOfFunctor.source qB f)
        (_ : L ≫ (deltaUnderlying 1 qC).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source qC g')
        {b : (deltaUnderlying 1 qB : SSet.{u}) ⟶ (deltaUnderlying 1 qE : SSet.{u})}
        {c : (deltaUnderlying 1 qC : SSet.{u}) ⟶ (deltaUnderlying 1 qE : SSet.{u})}
        (_ : AreNaturallyEquivalent (fibreMap hB hP.2.2.1.1 (NDelta.corolla 1)) b)
        (_ : AreNaturallyEquivalent (fibreMap hD hP.2.2.2.1.1 (NDelta.corolla 1))
          (fibreMap γ hγ.1 (NDelta.corolla 1) ≫ c)),
        AreNaturallyEquivalent ((fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
            (leftModuleOfFunctor.toAlgebra qC g')) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ Q)
          (barEnds p _ _ ≫ (R ⊗ₘ L) ≫ (b ⊗ₘ c) ≫ T)) ∧
      ∀ {E' : SSet.{u}} {qE' : E' ⟶ NDelta.{u} 1} (_ : IsDeltaMonoidal 1 qE') {kB : B ⟶ E'}
        {kC : C ⟶ E'} (_ : IsMonoidalFunctor qC qE' kC)
        {φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶ (deltaUnderlying 1 qE' : SSet.{u})}
        (_ : IsExteriorProduct qB qD qE' f g kB (γ ≫ kC) p (P ≫ φ)),
        IsExteriorProduct qB qC qE' f g' kB kC p (Q ≫ φ) := by
  obtain ⟨S, J, hS, hSa, hSs, hJ₁, hJ₂⟩ := exists_barMap (qB := qB) f hγ hg
  obtain ⟨hr, R₀, hR₀, hRe⟩ := exists_isEquivalence_rightModuleOfFunctor hp hqB hP.1
  have hg' : IsMonoidalFunctor p qC g' := by
    subst hg
    exact ⟨by rw [Category.assoc, hγ.1, hP.2.1.1], fun x hx => hγ.2 _ (hP.2.1.2 x hx)⟩
  have hlD := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqD hP.2.1
  have hlC := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hg'
  have hSe := isEquivalence_moduleMap hp hqD hqC hP.2.1 hγ hγe hg hS hSa
  have hJ := isEquivalence_barMap hr.isIsofibration hSe hS hJ₁ hJ₂
  have hJp : J ≫ barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g') = barToBase p _ _ := by
    rw [barToBase, barToBase, reassoc_of% hJ₁]
  have := quasicategory_nDelta_one.{u}
  have hSp : S ≫ leftModuleOfFunctor.toAlgebra qC g' ≫ p = leftModuleOfFunctor.toAlgebra qD g ≫ p :=
    by rw [reassoc_of% hS]
  have := hlD.isCoCartesianFibration.1
  have := hlC.isCoCartesianFibration.1
  have hβ := (hSe.isEquivalenceOver hlD.isCoCartesianFibration hlC.isCoCartesianFibration
    hSp).isEquivalence_fibreMap (NDelta.pt fun _ => ⦋0⦌)
  have he : fibreMap J hJp (NDelta.pt fun _ => ⦋0⦌) ≫
      barEnds p (rightModuleOfFunctor.toAlgebra qB f) (leftModuleOfFunctor.toAlgebra qC g') =
        barEnds p _ _ ≫ (𝟙 _ ⊗ₘ fibreMap S hSp _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (fibre _ _).ι).1 ?_)
      ((cancel_mono (fibre _ _).ι).1 ?_)
    · exact congrArg ((fibre (barToBase p _ _) _).ι ≫ ·) hJ₁
    · exact congrArg ((fibre (barToBase p _ _) _).ι ≫ ·) hJ₂
  have hc := fun {N : SSet.{u}} {l : N ⟶ A} (hl : IsLeftTensored p l) =>
    (StableRelativeTensor.isCoCartesianFibration_and_components hp.isCoCartesianFibration
      (RightTensored.isCoCartesianFibration hr) hl.isCoCartesianFibration
      (RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map hl.isIsofibration).1
  obtain ⟨_, _, K, hK, -⟩ := id hJ
  obtain ⟨_, _, -⟩ := id hRe
  have hQ := hK.comp_right P
  rw [Category.id_comp, Category.assoc] at hQ
  have := hqE.isCoCartesianFibration.1
  have := quasicategory_fibre qE (NDelta.corolla.{u} 1)
  refine ⟨K ≫ P, isStableRelativeTensor_of_comp hJ hJp (he ▸ areNaturallyEquivalent_refl _)
    (hc hlD) (hc hlC) (isEquivalence_of_isIso (𝟙 _)) hβ (hPu.of_areNaturallyEquivalent hQ),
    fun {T} hT {R L} hR hL {b c} hb hc' => ?_, fun {E' qE'} hE' {kB kC} hkC {φ} hφ => ?_⟩
  · have := (hc hlD).1
    have := (hc hlC).1
    obtain ⟨L₀, hL₀, -⟩ := exists_isEquivalence_tensoredUnderlying_source hp hqD hP.2.1.1
    have hι {V W : SSet.{u}} {q : V ⟶ NDelta.{u} 1} {q' : W ⟶ NDelta.{u} 1} {d : V ⟶ W}
        (hd : d ≫ q' = q) : fibreMap d hd (NDelta.corolla 1) ≫ (deltaUnderlying 1 q').ι =
          (deltaUnderlying 1 q).ι ≫ d := Subcomplex.lift_ι _ _
    have h := value_barEnds hT hP (b := R ≫ fibreMap hB hP.2.2.1.1 (NDelta.corolla 1))
      (c := L₀ ≫ fibreMap hD hP.2.2.2.1.1 (NDelta.corolla 1))
      (by rw [Category.assoc, hι, reassoc_of% hR]) (by rw [Category.assoc, hι, reassoc_of% hL₀])
    have hL' : L₀ ≫ fibreMap γ hγ.1 (NDelta.corolla 1) =
        fibreMap S hSp (NDelta.pt fun _ => ⦋0⦌) ≫ L := by
      rw [← cancel_mono (deltaUnderlying 1 qC).ι, Category.assoc, Category.assoc, hι, hL,
        reassoc_of% hL₀, ← hSs]
      rfl
    refine areNaturallyEquivalent_of_comp_left
      ((hJ.isEquivalenceOver (hc hlD) (hc hlC) hJp).isEquivalence_fibreMap _) ?_
    have h₁ := hQ.symm.comp_left (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qD g)) (NDelta.pt fun _ => ⦋0⦌)).ι
    have h₂ := (((hb.comp_left R).tensorHom (hc'.comp_left L₀)).comp_left
      (barEnds p _ _)).comp_right T
    rw [reassoc_of% hL', Category.assoc, Category.assoc] at h₂
    rw [reassoc_of% he, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.assoc]
    exact h₁.trans (h.symm.trans h₂)
  · have := hE'.isCoCartesianFibration.1
    have := quasicategory_fibre qE' (NDelta.corolla.{u} 1)
    obtain ⟨hf, hg₀, hkB, hkD, hfg, -⟩ := id hφ
    obtain ⟨P', hP'⟩ := exists_isExteriorProduct hE' hf hg' hkB hkC
      (by rw [hfg, ← hg, Category.assoc])
    have hs : J ≫ functorBar.sides qB qC f g' kB kC = functorBar.sides qB qD f g kB (γ ≫ kC) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [functorBar.sides, functorBar.sides, Category.assoc, lift_fst, lift_fst,
          reassoc_of% hJ₁]
      · rw [functorBar.sides, functorBar.sides, Category.assoc, lift_snd, lift_snd,
          reassoc_of% hJ₂, reassoc_of% hSa, Functor.map_comp]
    have hJP : IsExteriorProduct qB qD qE' f g kB (γ ≫ kC) p (J ≫ P') :=
      ⟨hf, hg₀, hkB, hkD, hfg, areNaturallyEquivalent_comp_value hs hP'.2.2.2.2.2⟩
    exact (isExteriorProduct_iff hE' hP').2 (areNaturallyEquivalent_of_comp_left hJ
      (((isExteriorProduct_iff hE' hJP).1 hφ).trans (hQ.comp_right φ)))

end FurtherTheory.ExteriorProduct
