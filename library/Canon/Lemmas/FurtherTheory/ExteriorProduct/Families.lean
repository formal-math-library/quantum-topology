import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.FurtherTheory.PowerTensor.ModuleFamily
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Exterior products of a family of monoidal functors

A family `Φ : E' ⊗ K ⟶ E` of monoidal functors, with parameters in a simplicial set, carries the
squares that define exterior products to such squares.  So it carries exterior products to exterior
products, naturally in the parameter.

## Main results

* `FurtherTheory.exists_exteriorSquaresFamily`: the images of the squares.
* `FurtherTheory.areNaturallyEquivalent_exteriorFamily`: the images of exterior products.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

namespace FurtherTheory

section ValueFamily

variable {M M' E E' K K' X : SSet.{u}} (G : M ⊗ X ⟶ E)

/-- A map after a family of maps may be applied to the images. -/
theorem valueFamily_comp_map (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M) (h : E ⟶ E') :
    valueFamily G e ≫ (ihom (Δ[1] : SSet.{u})).map h = valueFamily (G ≫ h) e := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, valueFamily, valueFamily, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, Category.assoc]

/-- The images of a restricted family of edges. -/
theorem whiskerRight_valueFamily (a : K' ⟶ K) (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M) :
    a ▷ X ≫ valueFamily G e = valueFamily G (a ≫ e) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, valueFamily, valueFamily, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left, ← Category.assoc]
  rfl

/-- A map before a family of maps may be applied to the edges. -/
theorem valueFamily_map (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M') (h : M' ⟶ M) :
    valueFamily G (e ≫ (ihom (Δ[1] : SSet.{u})).map h) = valueFamily (h ▷ X ≫ G) e := by
  rw [valueFamily, valueFamily, MonoidalClosed.uncurry_natural_right, ← Category.assoc]
  rfl

/-- A constant family of maps. -/
theorem valueFamily_fst (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M) (h : M ⟶ E) :
    valueFamily (fst M X ≫ h) e = fst K X ≫ e ≫ (ihom (Δ[1] : SSet.{u})).map h := by
  have := valueFamily.map (s := 𝟙 E) (fst M X ≫ h) e (Category.comp_id _)
  rwa [CategoryTheory.Functor.map_id, Category.comp_id] at this

/-- The images at one parameter. -/
theorem lift_const_valueFamily (e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj M) (x : X _⦋0⦌) :
    lift (𝟙 K) (SSet.const x) ≫ valueFamily G e =
      e ≫ (ihom (Δ[1] : SSet.{u})).map (lift (𝟙 M) (SSet.const x) ≫ G) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right, valueFamily,
    MonoidalClosed.uncurry_curry, ← Category.assoc, ← Category.assoc]
  rfl

end ValueFamily

section Squares

variable {E E' K : SSet.{u}} {qE : E ⟶ NDelta.{u} 1} {qE' : E' ⟶ NDelta.{u} 1} {Φ : E' ⊗ K ⟶ E}

/-- The base of the ends of the images of edges. -/
theorem valueFamily_arrowEnd_base {A M X Y : SSet.{u}} {s : Y ⟶ A} {r : M ⟶ A} {G : M ⊗ K ⟶ Y}
    (hG : G ≫ s = fst M K ≫ r) (e : X ⟶ (ihom (Δ[1] : SSet.{u})).obj M) (i : Fin 2) :
    valueFamily G e ≫ arrowEnd Y i ≫ s = fst X K ≫ e ≫ arrowEnd M i ≫ r := by
  rw [← Category.assoc, valueFamily.arrowEnd, Category.assoc, hG, whiskerRight_fst_assoc,
    Category.assoc]

/-- A family of monoidal functors maps the action from the left on the source to that on the
target, as a family of monoidal functors. -/
theorem exists_selfTensoredFamily (hE : IsCoCartesianFibration qE)
    (hE' : IsCoCartesianFibration qE') (hΦq : Φ ≫ qE = fst E' K ≫ qE')
    (hΦ : ∀ k, IsMonoidalFunctor qE' qE (lift (𝟙 E') (SSet.const k) ≫ Φ)) :
    ∃ S : (selfTensored qE' : SSet.{u}) ⊗ K ⟶ selfTensored qE,
      S ≫ (selfTensored qE).ι = valueFamily Φ (selfTensored qE').ι ∧
        S ≫ selfTensored.toBase qE = fst _ _ ≫ selfTensored.toBase qE' ∧
          ∀ k, IsMonoidalFunctor (selfTensored.toBase qE') (selfTensored.toBase qE)
            (lift (𝟙 _) (SSet.const k) ≫ S) := by
  have hr : Subcomplex.range (valueFamily Φ (selfTensored qE').ι) ≤ selfTensored qE := by
    refine selfTensored.range_le _ ?_ ?_
    · rw [valueFamily.map _ _ hΦq, selfTensored.ι_map, valueFamily_arrowEnd_base hΦq]
      rfl
    · rintro ⟨y, k⟩
      rw [valueFamily.ihomEdge_app]
      exact (hΦ k).2 _ (selfTensored.isCoCartesianEdge_vertex y)
  refine ⟨Subcomplex.lift _ hr, Subcomplex.lift_ι _ _, ?_, fun k => ?_⟩
  · rw [selfTensored.toBase, selfTensored.toOperad, Category.assoc, Subcomplex.lift_ι_assoc,
      valueFamily_arrowEnd_base hΦq]
    rfl
  · obtain ⟨S, hS, -, hSm⟩ := ExteriorProduct.exists_selfTensoredMap (hΦ k) hE' hE
    convert hSm using 1
    rw [← cancel_mono (selfTensored qE).ι, hS, Category.assoc, Subcomplex.lift_ι,
      lift_const_valueFamily]

/-- **A family of monoidal functors carries the squares of exterior products to squares**, with
their sides and values. -/
theorem exists_exteriorSquaresFamily (hE : IsCoCartesianFibration qE)
    (hE' : IsCoCartesianFibration qE') (hΦq : Φ ≫ qE = fst E' K ≫ qE')
    (hΦ : ∀ k, IsMonoidalFunctor qE' qE (lift (𝟙 E') (SSet.const k) ≫ Φ)) :
    ∃ N : exteriorSquares qE' ⊗ K ⟶ exteriorSquares qE,
      N ≫ exteriorSquares.sides qE =
        lift (valueFamily Φ (exteriorSquares.sides qE' ≫ fst _ _))
          (valueFamily Φ (exteriorSquares.sides qE' ≫ snd _ _)) ∧
      N ≫ exteriorSquares.value qE = exteriorSquares.value qE' ▷ K ≫ Φ := by
  obtain ⟨S, hS, hSq, hSm⟩ := exists_selfTensoredFamily hE hE' hΦq hΦ
  have hr : Subcomplex.range (valueFamily S (rightSelfTensored (selfTensored.toBase qE')).ι) ≤
      rightSelfTensored (selfTensored.toBase qE) := by
    refine rightSelfTensored.range_le _ ?_ ?_
    · rw [valueFamily.map _ _ hSq, rightSelfTensored.ι_map, valueFamily_arrowEnd_base hSq]
      rfl
    · rintro ⟨y, k⟩
      rw [valueFamily.ihomEdge_app]
      exact (hSm k).2 _ (rightSelfTensored.isCoCartesianEdge_vertex y)
  have hc : Subcomplex.range (valueFamily Φ (coCartesianArrows qE').ι) ≤ coCartesianArrows qE :=
    range_le_fullSubcomplex _ (by
      rintro ⟨y, k⟩
      rw [Set.mem_ofPred_eq, valueFamily.ihomEdge_app]
      exact (hΦ k).2 _ ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  have hS₀ : S ≫ selfTensored.source qE = selfTensored.source qE' ▷ K ≫ Φ := by
    rw [selfTensored.source, reassoc_of% hS, valueFamily.arrowEnd]
    rfl
  have hS₁ : S ≫ selfTensored.toOperad qE = selfTensored.toOperad qE' ▷ K ≫ Φ := by
    rw [selfTensored.toOperad, reassoc_of% hS, valueFamily.arrowEnd]
    rfl
  let R := Subcomplex.lift _ hr
  have hR₀ : R ≫ rightSelfTensored.source (selfTensored.toBase qE) =
      rightSelfTensored.source (selfTensored.toBase qE') ▷ K ≫ S := by
    rw [rightSelfTensored.source, Subcomplex.lift_ι_assoc, valueFamily.arrowEnd]
    rfl
  have hR₁ : R ≫ rightSelfTensored.toOperad (selfTensored.toBase qE) =
      rightSelfTensored.toOperad (selfTensored.toBase qE') ▷ K ≫ S := by
    rw [rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc, valueFamily.arrowEnd]
    rfl
  have hRq : R ≫ rightSelfTensored.toBase (selfTensored.toBase qE) =
      fst _ _ ≫ rightSelfTensored.toBase (selfTensored.toBase qE') := by
    change R ≫ rightSelfTensored.toOperad _ ≫ _ = fst _ _ ≫ rightSelfTensored.toOperad _ ≫ _
    rw [reassoc_of% hR₁, hSq, whiskerRight_fst_assoc]
  have h₀ := congrArg (· ≫ fst _ _) (pullback.condition :
    pullback.fst _ _ ≫ _ = (pullback.snd _ _ : exteriorSquares qE' ⟶ _) ≫ _)
  have h₁ := congrArg (· ≫ snd _ _) (pullback.condition :
    pullback.fst _ _ ≫ _ = (pullback.snd _ _ : exteriorSquares qE' ⟶ _) ≫ _)
  simp only [Category.assoc, lift_fst, lift_snd] at h₀ h₁
  let N : exteriorSquares qE' ⊗ K ⟶ exteriorSquares qE :=
    pullback.lift (pullback.fst _ _ ▷ K ≫ Subcomplex.lift _ hc) (pullback.snd _ _ ▷ K ≫ R) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [Subcomplex.lift_ι_assoc, valueFamily.arrowEnd, reassoc_of% hR₀, hS₀,
          ← comp_whiskerRight_assoc, h₀]
        simp only [comp_whiskerRight, Category.assoc]
      · simp only [Category.assoc, lift_snd]
        rw [Subcomplex.lift_ι_assoc, valueFamily.map _ _ hΦq, reassoc_of% hRq,
          whiskerRight_fst_assoc, h₁, whiskerRight_fst_assoc])
  refine ⟨N, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [exteriorSquares.sides, Category.assoc, lift_fst]
      rw [pullback.lift_snd_assoc, Category.assoc, Subcomplex.lift_ι_assoc, valueFamily_comp_map,
        hS₁, whiskerRight_valueFamily, ← valueFamily_map, Category.assoc]
    · simp only [exteriorSquares.sides, Category.assoc, lift_snd]
      rw [pullback.lift_snd_assoc, Category.assoc, reassoc_of% hR₁, hS, whiskerRight_valueFamily,
        whiskerRight_valueFamily]
  · rw [exteriorSquares.value, exteriorSquares.value, pullback.lift_fst_assoc, Category.assoc,
      Subcomplex.lift_ι_assoc, valueFamily.arrowEnd]
    simp only [comp_whiskerRight, Category.assoc]

end Squares

variable {A B C C' E E' K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qC' : C' ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {qE' : E' ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {g' : A ⟶ C'} {hB : B ⟶ E} {hC : C ⟶ E}
  {hB' : B ⟶ E'} {hC' : C' ⟶ E'} {Ψ : C' ⊗ K ⟶ C} {Φ : E' ⊗ K ⟶ E}

/-- **Exterior products and a family of monoidal functors**: the exterior product in `E'` followed
by the family `Φ` is, naturally in the parameter, the exterior product in `E` of the first factor
and of the images under the family `Ψ` of the second. -/
theorem areNaturallyEquivalent_exteriorFamily (hE : IsDeltaMonoidal 1 qE)
    (hE' : IsDeltaMonoidal 1 qE')
    (hΦq : Φ ≫ qE = fst E' K ≫ qE')
    (hΦ : ∀ k, IsMonoidalFunctor qE' qE (lift (𝟙 E') (SSet.const k) ≫ Φ))
    (hΦB : hB' ▷ K ≫ Φ = fst B K ≫ hB) (hΦC : hC' ▷ K ≫ Φ = Ψ ≫ hC)
    {S : leftModuleOfFunctor qC' g' ⊗ K ⟶ leftModuleOfFunctor qC g}
    (hS : S ≫ leftModuleOfFunctor.arrow qC g = valueFamily Ψ (leftModuleOfFunctor.arrow qC' g'))
    {P' : functorBar qB qC' f g' ⟶ (deltaUnderlying 1 qE' : SSet.{u})}
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP' : IsExteriorProduct qB qC' qE' f g' hB' hC' p P')
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    {R : functorBar qB qC' f g' ⊗ K ⟶ functorBar qB qC f g}
    (hR : R ≫ pullback.fst _ _ = fst _ _ ≫ pullback.fst _ _)
    (hR' : R ≫ pullback.snd _ _ = pullback.snd _ _ ▷ K ≫ S)
    {Φ₁ : (deltaUnderlying 1 qE' : SSet.{u}) ⊗ K ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hΦ₁ : Φ₁ ≫ (deltaUnderlying 1 qE).ι = (deltaUnderlying 1 qE').ι ▷ K ≫ Φ) :
    AreNaturallyEquivalent (P' ▷ K ≫ Φ₁) (R ≫ P) := by
  have := hE.isCoCartesianFibration.1
  have := hE'.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_of_innerFibration qE
  have := quasicategory_of_innerFibration qE'
  obtain ⟨N, hN, hNv⟩ := exists_exteriorSquaresFamily hE.isCoCartesianFibration
    hE'.isCoCartesianFibration hΦq hΦ
  obtain ⟨-, -, hhB', hhC', hfg', h'⟩ := hP'
  obtain ⟨-, -, hhB, hhC, hfg, h⟩ := hP
  have ht := ExteriorProduct.trivialFibrations_fst hE hhB hhC hfg
  obtain ⟨x', hx', hn'⟩ := (ExteriorProduct.areNaturallyEquivalent_iff_exists
    (ExteriorProduct.trivialFibrations_fst hE' hhB' hhC' hfg')).1 h'
  obtain ⟨x, hx, hn⟩ := (ExteriorProduct.areNaturallyEquivalent_iff_exists ht).1 h
  have hsides : (x' ▷ K ≫ N) ≫ exteriorSquares.sides qE =
      R ≫ functorBar.sides qB qC f g hB hC := by
    rw [Category.assoc, hN, comp_lift, whiskerRight_valueFamily, whiskerRight_valueFamily,
      reassoc_of% hx', reassoc_of% hx', functorBar.sides, functorBar.sides, lift_fst, lift_snd,
      comp_lift]
    congr 1
    · rw [← Category.assoc, valueFamily_map, hΦB, valueFamily_fst, reassoc_of% hR, Category.assoc]
    · rw [← Category.assoc, valueFamily_map, hΦC, reassoc_of% hR', reassoc_of% hS,
        valueFamily_comp_map, whiskerRight_valueFamily]
  have key := (areNaturallyEquivalent_of_comp_eq ht (f := pullback.lift R (x' ▷ K ≫ N) hsides.symm)
    (g := pullback.lift R (R ≫ x) (by rw [Category.assoc, hx]))
    (by rw [pullback.lift_fst, pullback.lift_fst])).comp_right
      (pullback.snd _ _ ≫ exteriorSquares.value qE)
  refine ExteriorProduct.areNaturallyEquivalent_of_comp_ι ?_
  simp only [pullback.lift_snd_assoc, Category.assoc, hNv] at key
  have h₁ := ((hn'.whiskerRight K).comp_right Φ).symm
  simp only [comp_whiskerRight, Category.assoc] at h₁
  simp only [Category.assoc, hΦ₁]
  exact (h₁.trans key).trans (hn.comp_left R)

end FurtherTheory
