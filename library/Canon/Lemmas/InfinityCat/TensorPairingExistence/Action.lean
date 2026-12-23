import Canon.Lemmas.InfinityCat.TensorPairingExistence.ValueFamily

/-!
# The object underlying the pairing is the action on the underlying object

For a pairing `P` of the left `A`-modules in `q` with a module `(s, r)` and an action `act` of `q`
on it, the underlying object of `P (N, m)` is naturally equivalent, over both bases, to
`act (N, m)`, the first `N` standing for its underlying object: both are ends of coCartesian edges
over the same maps, starting from equivalent objects, and the equivalence commutes with those
edges (Lurie, *Higher algebra*, Theorem 4.8.4.6).

## Main results

* `InfinityCat.pairingPairs.IsTensor.exists_action_transformation`
* `InfinityCat.pairingPairs.IsTensor.areNaturallyEquivalentOver_action`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry uncurry_natural_left uncurry_natural_right)
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

open leftModuleFamily (atZero valueAtZero coefficientHomotopy)

namespace pairingPairs

/-- At `[0]` the sets with steps are the sets. -/
theorem atZero_stepSets : atZero _ ≫ stepSets q s r A = set q s r A := by
  refine (leftModuleFamily.atZero_whiskerLeft_assoc _ _).trans ?_
  refine Eq.trans (congrArg (set q s r A ≫ ·) ?_) (Category.comp_id _)
  refine (lift_const_nervePairMap (MarkedFin.addSteps.{u} (0 : Fin 2)) MarkedFin.noSteps).trans ?_
  rw [MarkedFin.prod'_addSteps_zero]
  rfl

/-- Forgetting the steps of `[0]` is constant. -/
theorem forgetStepsRight_zero :
    nerveHomotopy (Functor.whiskerLeft
        (Functor.prod' (𝟭 (MarkedFin.{u} (Fin 2))) ((Functor.const _).obj MarkedFin.noSteps))
        MarkedFin.forgetStepsRight) =
      fst _ _ ≫ NMarked.relabel.{u} NMarked.keepSnd := by
  have key : ∀ {F G : MarkedFin.{u} (Fin 2) ⥤ MarkedFin.{u} Unit} (β : F ⟶ G),
      F = MarkedFin.relabel NMarked.keepSnd → G = MarkedFin.relabel NMarked.keepSnd →
        (∀ x, HEq (β.app x) (𝟙 ((MarkedFin.relabel NMarked.keepSnd).obj x))) →
          nerveHomotopy β = fst _ _ ≫ nerveMap (MarkedFin.relabel.{u} NMarked.keepSnd) := by
    rintro _ _ β rfl rfl hβ
    rw [← nerveHomotopy_id]
    exact congrArg nerveHomotopy (NatTrans.ext (funext fun x => eq_of_heq (hβ x)))
  exact key _ (congrArg (· ⋙ MarkedFin.relabel NMarked.keepSnd)
    (MarkedFin.prod'_addSteps_zero (0 : Fin 2))) rfl fun x =>
      heq_of_eq (funext fun (i : Fin x.card) => by
        change (Fin.addCases MarkedPos.elem (fun _ : Fin 0 => MarkedPos.base) (Fin.castAdd 0 i) :
          MarkedPos Unit x.card) = MarkedPos.elem i
        rw [Fin.addCases_left])

end pairingPairs

/-- A homotopy read off a family of edges, at `[0]`. -/
theorem whiskerRight_atZero_swap_uncurry {K X : SSet.{u}}
    (φ : NDelta.{u} 1 ⊗ K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    atZero K ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) ≫ uncurry φ =
      lift (snd _ _) (fst _ _) ≫ uncurry (atZero K ≫ φ) := by
  rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ uncurry φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- **The underlying object of the pairing.**  Given a natural equivalence `Θ` from the action on
the family `Z` of values to those of the pairing, there are a path `b` of pairs from the values at
`[0]` to the underlying objects and a natural equivalence over both bases from the action on these
to the underlying object of the pairing, that commutes with the paths and `Θ`. -/
theorem pairingPairs.IsTensor.exists_action_transformation [Quasicategory M]
    (h : IsCommutativeModule q s r)
    {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A} (hP : pairingPairs.IsTensor h P)
    {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
    {HU : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M}
    (hUs : HU ≫ s = fst _ _ ≫ leftModuleFamily.toBase q s r A)
    (hUr : HU ≫ r = coefficientHomotopy q s r A) (hU₀ : ι₀ ≫ HU = valueAtZero q s r A)
    (hUc : ∀ x, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ HU)))
    {HV : algebraModules q A ⊗ Δ[1] ⟶ selfModule q}
    (hVs : HV ≫ selfModule.toBase q =
      fst _ _ ≫ leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (hVr : HV ≫ selfModule.toAlgebra q =
      coefficientHomotopy q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (hV₀ : ι₀ ≫ HV = valueAtZero q (selfModule.toBase q) (selfModule.toAlgebra q) A)
    (hVc : ∀ x, IsCoCartesianEdge (selfModule.toBase q)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ HV)))
    {J' : pairingPairs q s r A ⟶ selfDomain q s r}
    (hJ₁ : J' ≫ selfDomain.fstVar q s r = pairingPairs.module q s r A ≫ ι₁ ≫ HV)
    (hJ₂ : J' ≫ selfDomain.sndVar q s r = pairingPairs.object q s r A)
    (hJ₃ : J' ≫ selfDomain.toBase q s r = pairingPairs.set q s r A)
    {Z : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfDomain q s r}
    {H : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M}
    (hZ : Z ≫ selfDomain.toBase q s r = pairingPairs.stepSets q s r A)
    (hZ₁ : Z ≫ selfDomain.fstVar q s r = (NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫
      algebraModules.evaluation q A ≫ fst _ _)
    (hH₀ : ι₀ ≫ H = Z ≫ selfDomain.sndVar q s r)
    (hH₁ : ι₁ ≫ H = snd _ _ ≫ pairingPairs.object q s r A)
    (hHs : H ≫ s = lift (snd _ _) (fst _ _) ≫ uncurry ((NDelta.{u} 1 ◁ pairingPairs.set q s r A) ≫
      nervePairArrow MarkedFin.forgetStepsRight))
    (hHr : H ≫ r = lift (snd _ _) (fst _ _) ≫ uncurry ((NDelta.{u} 1 ◁
      pairingPairs.module q s r A) ≫ algebraModules.coefficientEdge q A))
    (hHc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    {Θ : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M} (hΘ₀ : ι₀ ≫ Θ = Z ≫ act)
    (hΘ₁ : ι₁ ≫ Θ = (NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _)
    (hΘ : Θ ≫ h.toAlgebraOver = fst _ _ ≫ Z ≫ act ≫ h.toAlgebraOver)
    (hΘi : IsInvertibleTransformation Θ) :
    ∃ (b : pairingPairs q s r A ⊗ Δ[1] ⟶ selfDomain q s r)
      (θ : pairingPairs q s r A ⊗ Δ[1] ⟶ M)
      (hb₀ : ι₀ ≫ b = atZero _ ≫ Z) (hb₁ : ι₁ ≫ b = J')
      (hθ₀ : ι₀ ≫ θ = J' ≫ act) (hθ₁ : ι₁ ≫ θ = P ≫ ι₁ ≫ HU),
      b ≫ selfDomain.fstVar q s r = pairingPairs.module q s r A ▷ Δ[1] ≫ HV ∧
      b ≫ selfDomain.sndVar q s r = atZero _ ▷ Δ[1] ≫ H ∧
      b ≫ selfDomain.toBase q s r = fst _ _ ≫ pairingPairs.set q s r A ∧
      θ ≫ h.toAlgebraOver = fst _ _ ≫ J' ≫ act ≫ h.toAlgebraOver ∧
      IsInvertibleTransformation θ ∧
      ∀ k : (pairingPairs q s r A : SSet.{u}) _⦋0⦌,
        HomotopyCategory.homMk (component (b ≫ act) (f := atZero _ ≫ Z ≫ act) (g := J' ≫ act)
            (by rw [reassoc_of% hb₀]) (by rw [reassoc_of% hb₁]) k).toTruncated ≫
          HomotopyCategory.homMk (component θ hθ₀ hθ₁ k).toTruncated =
        HomotopyCategory.homMk (component (atZero _ ▷ Δ[1] ≫ Θ) (f := atZero _ ≫ Z ≫ act)
            (g := P ≫ valueAtZero q s r A) (by rw [ι₀_comp_assoc, hΘ₀])
            (by rw [ι₁_comp_assoc, hΘ₁, leftModuleFamily.atZero_whiskerLeft_assoc]; rfl)
            k).toTruncated ≫
          HomotopyCategory.homMk (component (P ▷ Δ[1] ≫ HU) (f := P ≫ valueAtZero q s r A)
            (g := P ≫ ι₁ ≫ HU) (by rw [ι₀_comp_assoc, hU₀]) (ι₁_comp_assoc _ _) k).toTruncated := by
  obtain ⟨⟨hPs, -, hPe⟩, -⟩ := hP
  let n := pairingPairs.module q s r A
  have hHs₀ : atZero _ ▷ Δ[1] ≫ H ≫ s =
      fst _ _ ≫ pairingPairs.set q s r A ≫ NMarked.relabel NMarked.keepSnd := by
    rw [hHs]
    refine (whiskerRight_atZero_swap_uncurry _).trans ?_
    refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ uncurry φ)
      (leftModuleFamily.atZero_whiskerLeft_assoc _ _)).trans ?_
    refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ uncurry (pairingPairs.set q s r A ≫ φ))
      (lift_const_nervePairArrow MarkedFin.forgetStepsRight.{u} MarkedFin.noSteps)).trans ?_
    refine (swap_uncurry_transformationArrow _ _).trans ?_
    rw [pairingPairs.forgetStepsRight_zero]
    exact whiskerRight_fst_assoc _ _ _
  have hHr₀ : atZero _ ▷ Δ[1] ≫ H ≫ r =
      n ▷ Δ[1] ≫ coefficientHomotopy q (selfModule.toBase q) (selfModule.toAlgebra q) A := by
    rw [hHr]
    refine (whiskerRight_atZero_swap_uncurry _).trans ?_
    refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ uncurry φ)
      (leftModuleFamily.atZero_whiskerLeft_assoc _ _)).trans ?_
    rw [uncurry_natural_left, coefficientHomotopy]
    exact (reassoc_of% (show n ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
      lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ n from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))) _ |>.symm
  obtain ⟨b, hb₁, hb₂, hb₃⟩ : ∃ b : pairingPairs q s r A ⊗ Δ[1] ⟶ selfDomain q s r,
      b ≫ selfDomain.fstVar q s r = n ▷ Δ[1] ≫ HV ∧
        b ≫ selfDomain.sndVar q s r = atZero _ ▷ Δ[1] ≫ H ∧
          b ≫ selfDomain.toBase q s r = fst _ _ ≫ pairingPairs.set q s r A :=
    ⟨bilinearDomain.pair (n ▷ Δ[1] ≫ HV) (atZero _ ▷ Δ[1] ≫ H)
      (fst _ _ ≫ pairingPairs.set q s r A)
      (by rw [Category.assoc, hVs, whiskerRight_fst_assoc, pairingPairs.module_toBase,
        Category.assoc])
      (by rw [Category.assoc, hHs₀, Category.assoc])
      (by rw [Category.assoc, hVr, Category.assoc, hHr₀]),
    bilinearDomain.pair_fstVar, bilinearDomain.pair_sndVar, bilinearDomain.pair_toBase⟩
  have hb0 : ι₀ ≫ b = atZero _ ≫ Z := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, Category.assoc, hb₁, ι₀_comp_assoc, hV₀, hZ₁,
        leftModuleFamily.atZero_whiskerLeft_assoc]
      rfl
    · rw [Category.assoc, Category.assoc, hb₂, ι₀_comp_assoc, hH₀]
    · rw [Category.assoc, Category.assoc, hb₃, ι₀_fst_assoc, hZ, pairingPairs.atZero_stepSets]
  have hb1 : ι₁ ≫ b = J' := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hb₁, ι₁_comp_assoc, hJ₁]
    · rw [Category.assoc, hb₂, ι₁_comp_assoc, hH₁, hJ₂, ← Category.assoc, lift_snd,
        Category.id_comp]
    · rw [Category.assoc, hb₃, ι₁_fst_assoc, hJ₃]
  have hcong : ∀ {K X : SSet.{u}} [Quasicategory X] {φ : K ⊗ Δ[1] ⟶ X} {f f' g g' : K ⟶ X}
      (h₀ : ι₀ ≫ φ = f) (h₁ : ι₁ ≫ φ = g) (h₀' : ι₀ ≫ φ = f') (h₁' : ι₁ ≫ φ = g') (k : K _⦋0⦌),
      (component φ h₀ h₁ k).edge = (component φ h₀' h₁' k).edge := fun _ _ _ _ _ => rfl
  have hc : ∀ k, IsCoCartesianEdge s
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b ≫ act)) := fun k => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine ha.isCoCartesianEdge_map _ (selfDomain.isCoCartesianEdge h ?_ ?_)
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hb₁, lift_whiskerRight_assoc, const_comp]
      exact hVc _
    · rw [← SSet.yonedaEquiv_comp, Category.assoc, hb₂, lift_whiskerRight_assoc, const_comp]
      exact hHc _
  have hc' : ∀ k, IsCoCartesianEdge s
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ P ▷ Δ[1] ≫ HU)) := fun k => by
    rw [lift_whiskerRight_assoc, const_comp]
    exact hUc _
  have hs : (b ≫ act) ≫ s = (P ▷ Δ[1] ≫ HU) ≫ s := by
    rw [Category.assoc, ha.comp_base, reassoc_of% hb₃, Category.assoc, hUs, whiskerRight_fst_assoc,
      hPs]
  have hr : (b ≫ act) ≫ r = (P ▷ Δ[1] ≫ HU) ≫ r := by
    rw [Category.assoc, ha.comp_algebra, Category.assoc, hUr]
    refine (congrArg (b ≫ ·) (bilinearDomain.sndVar_comp_algebra (selfModule.toBase q)
      (selfModule.toAlgebra q) s r).symm).trans ?_
    rw [reassoc_of% hb₂, hHr₀]
    have key : ∀ {K T : SSet.{u}} (f : K ⟶ T) (φ : T ⟶ (ihom (Δ[1] : SSet.{u})).obj V),
        f ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) ≫ uncurry φ =
          lift (snd _ _) (fst _ _) ≫ uncurry (f ≫ φ) := fun f φ => by
      rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ uncurry φ)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [coefficientHomotopy, coefficientHomotopy, key, key,
      ← leftModuleFamily.atZero_whiskerLeft_assoc, ← leftModuleFamily.atZero_whiskerLeft_assoc]
    have h' := congrArg (fun φ => atZero _ ≫ φ ≫ snd _ _) hPe
    simp only [Category.assoc] at h'
    exact congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ uncurry φ) h'.symm
  obtain ⟨θ, hθ₀, hθ₁, hθ, hθi, hsq⟩ := h.exists_transformation_ends
    (H := b ≫ act) (H' := P ▷ Δ[1] ≫ HU) (θ := atZero _ ▷ Δ[1] ≫ Θ)
    hc hc' hs hr (by rw [ι₀_comp_assoc, hΘ₀, reassoc_of% hb0])
    (by rw [ι₁_comp_assoc, hΘ₁, leftModuleFamily.atZero_whiskerLeft_assoc, ι₀_comp_assoc, hU₀]; rfl)
    (by rw [Category.assoc, hΘ, whiskerRight_fst_assoc, Category.assoc, reassoc_of% hb0])
    (fun k => isInvertibleEdge_of_edge_eq
      (congrArg SSet.yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp]))
      (hΘi ((atZero (pairingPairs q s r A)).app _ k)))
  refine ⟨b, θ, hb0, hb1, hθ₀.trans (by rw [reassoc_of% hb1]),
    hθ₁.trans (ι₁_comp_assoc _ _), hb₁, hb₂, hb₃, ?_, hθi, fun k => ?_⟩
  · rw [hθ, Category.assoc, reassoc_of% hb1]
  · exact homMk_comp_eq_of_edge_eq (hsq k) (hcong ..) (hcong ..) (hcong ..) (hcong ..)

/-- The underlying object of the value of a pairing is naturally equivalent over both bases to
the value of an action at the underlying object of the left module and the object. -/
theorem pairingPairs.IsTensor.areNaturallyEquivalentOver_action (h : IsCommutativeModule q s r)
    {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A} (hP : pairingPairs.IsTensor h P)
    {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
    {U : leftModuleFamily q s r A ⟶ M} (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U)
    {U₁ : algebraModules q A ⟶ selfModule q}
    (hU₁ : leftModuleFamily.IsUnderlyingFunctor q (selfModule.toBase q) (selfModule.toAlgebra q) A
      U₁)
    {J' : pairingPairs q s r A ⟶ selfDomain q s r}
    (hJ₁ : J' ≫ selfDomain.fstVar q s r = pairingPairs.module q s r A ≫ U₁)
    (hJ₂ : J' ≫ selfDomain.sndVar q s r = pairingPairs.object q s r A)
    (hJ₃ : J' ≫ selfDomain.toBase q s r = pairingPairs.set q s r A) :
    AreNaturallyEquivalentOver h.toAlgebraOver (J' ≫ act) (P ≫ U) := by
  have := h.isIsofibration.2.2.1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory M := quasicategory_of_innerFibration s
  obtain ⟨HU, hUs, hUr, hU₀, hUc, rfl⟩ := hU
  obtain ⟨HV, hVs, hVr, hV₀, hVc, rfl⟩ := hU₁
  obtain ⟨Z, H, hZ, hZ₁, hH₀, hH₁, hHs, hHr, hHc, e⟩ := hP.exists_valueFamily h ha
  obtain ⟨Θ, hΘ₀, hΘ₁, hΘ, hΘi⟩ := e.exists_invertibleTransformation
  obtain ⟨b, θ, -, -, hθ₀, hθ₁, -, -, -, hθ, hθi, -⟩ := hP.exists_action_transformation h ha hUs
    hUr hU₀ hUc hVs hVr hV₀ hVc hJ₁ hJ₂ hJ₃ hZ hZ₁ hH₀ hH₁ hHs hHr hHc hΘ₀ hΘ₁
    (by simpa using hΘ) hΘi
  exact areNaturallyEquivalentOver_of_transformation θ hθ₀ hθ₁ (by simpa using hθ) hθi

end InfinityCat
