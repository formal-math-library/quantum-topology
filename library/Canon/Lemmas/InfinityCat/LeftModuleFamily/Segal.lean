import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic
import Canon.Lemmas.InfinityCat.LeftModuleFamily.SegalLift

/-!
# Left modules in a module form a module

For a module over a symmetric monoidal infinity-category and an algebra in it, the left modules in
the module are again a module.  The Segal condition is read off the infinity-category of
coCartesian arrows of left modules over the map that forgets `{1, …, n}`: it maps by trivial
fibrations to the left modules over `{1, …, n}` and to the pairs of an object of `q` and a left
module over the set without points.

See more: Lurie, *Higher algebra*, Section 4.3.2 and Proposition 4.5.1.4.

## Main results

* `InfinityCat.leftModuleFamily.rlp_forgetArrowsPair`
* `InfinityCat.leftModuleFamily.isCommutativeModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat.HomInitial (endMap)

namespace InfinityCat

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌) (n : ℕ)

variable (q s r) in
/-- The coCartesian arrows of left modules over the map that forgets `{1, …, n}`. -/
noncomputable abbrev forgetArrows : SSet.{u} :=
  coCartesianArrowsOver (toBase q s r A) (curry (fst Δ[1] Δ[0] ≫ forgetMap n))

/-- The arrows start over `{1, …, n}`. -/
theorem forgetArrows_start_comp :
    coCartesianArrowsOver.start (toBase q s r A) (curry (fst Δ[1] Δ[0] ≫ forgetMap n)) ≫
      toBase q s r A = SSet.const (NMarked.pt n) := by
  rw [coCartesianArrowsOver.start_comp, curry_arrowEnd, endMap_zero_forgetMap, comp_const]

/-- The arrows end over the set without points. -/
theorem forgetArrows_finish_comp :
    coCartesianArrowsOver.finish (toBase q s r A) (curry (fst Δ[1] Δ[0] ≫ forgetMap n)) ≫
      toBase q s r A = SSet.const (NMarked.pt 0) := by
  rw [coCartesianArrowsOver.finish_comp, curry_arrowEnd, endMap_one_forgetMap, comp_const]

variable (q s r) in
/-- The start of an arrow. -/
noncomputable def forgetArrowsStart :
    forgetArrows q s r A n ⟶ (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) :=
  Subcomplex.lift _ (range_le_fibre _ _ _ (forgetArrows_start_comp A n))

variable (q s r) in
/-- The end of an arrow. -/
noncomputable def forgetArrowsFinish :
    forgetArrows q s r A n ⟶ (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) :=
  Subcomplex.lift _ (range_le_fibre _ _ _ (forgetArrows_finish_comp A n))

/-- The start, in the left modules. -/
theorem forgetArrowsStart_ι :
    forgetArrowsStart q s r A n ≫ (fibre (toBase q s r A) (NMarked.pt n)).ι =
      coCartesianArrowsOver.start (toBase q s r A) (curry (fst Δ[1] Δ[0] ≫ forgetMap n)) :=
  Subcomplex.lift_ι _ _

/-- The end, in the left modules. -/
theorem forgetArrowsFinish_ι :
    forgetArrowsFinish q s r A n ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι =
      coCartesianArrowsOver.finish (toBase q s r A) (curry (fst Δ[1] Δ[0] ≫ forgetMap n)) :=
  Subcomplex.lift_ι _ _

/-- A cylinder on the arrows lies over the map that forgets a set. -/
theorem uncurry_forgetMap {K : SSet.{u}} (τ : K ⟶ Δ[0]) :
    uncurry (τ ≫ curry (fst Δ[1] Δ[0] ≫ forgetMap n)) = fst _ _ ≫ forgetMap n := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_fst_assoc]

variable (h : IsCommutativeModule q s r)

include h

/-- The start is a trivial fibration. -/
theorem rlp_forgetArrowsStart :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forgetArrowsStart q s r A n) := by
  intro X Y i hi
  have : Mono i := hi
  refine ⟨fun {σ b} sq => ?_⟩
  obtain ⟨σ', h₁, -, h₃⟩ := coCartesianArrowsOver.exists_extension
    (isCoCartesianFibration_toBase A h) i σ (stdSimplex.isTerminalObj₀.from Y)
    (b ≫ (fibre (toBase q s r A) (NMarked.pt n)).ι) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, curry_arrowEnd, endMap_zero_forgetMap,
      comp_const])
    (by rw [← forgetArrowsStart_ι, sq.w_assoc])
  refine ⟨⟨⟨σ', h₁, ?_⟩⟩⟩
  rw [← cancel_mono (fibre (toBase q s r A) (NMarked.pt n)).ι, Category.assoc,
    forgetArrowsStart_ι, h₃]

variable (q s r) in
/-- An arrow goes to the object of `q` of its start and to its end. -/
noncomputable def forgetArrowsPair :
    forgetArrows q s r A n ⟶
      (fibre q (NMarked.collapse.app _ (NMarked.pt (ι := Unit) n)) : SSet.{u}) ⊗
        (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) :=
  lift (forgetArrowsStart q s r A n ≫
      fibreMapOver NMarked.collapse (toAlgebra q s r A) (toAlgebra_comp q s r A) (NMarked.pt n))
    (forgetArrowsFinish q s r A n)

/-- **The object of `q` of the start and the end form a trivial fibration.** -/
theorem rlp_forgetArrowsPair :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (forgetArrowsPair q s r A n) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {σ b} sq => ?_⟩
  let hA : Δ[1] ⊗ (∂Δ[m] : SSet.{u}) ⟶ leftModuleFamily q s r A :=
    uncurry (σ ≫ coCartesianArrowsOver.arrow _ _)
  have hAend : ∀ j, endMap j _ ≫ hA = σ ≫ coCartesianArrowsOver.arrow _ _ ≫ arrowEnd _ j :=
    fun j => (lift_const_uncurry (σ ≫ coCartesianArrowsOver.arrow _ _) j).trans
      (Category.assoc _ _ _)
  have hw₁ := (sq.w =≫ fst _ _) =≫ (fibre q _).ι
  have hw₂ := (sq.w =≫ snd _ _) =≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι
  simp only [forgetArrowsPair, Category.assoc, lift_fst, lift_snd, lift_fst_assoc,
    lift_snd_assoc, forgetArrowsFinish_ι] at hw₁ hw₂
  rw [fibreMapOver, Subcomplex.lift_ι, reassoc_of% (forgetArrowsStart_ι (q := q) (s := s)
    (r := r) A n)] at hw₁
  let c₀ : Δ[m] ⟶ V := b ≫ fst _ _ ≫ Subcomplex.ι _
  let b₁ : Δ[m] ⟶ leftModuleFamily q s r A :=
    b ≫ snd _ _ ≫ (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have hpt : NMarked.collapse.{u}.app (op ⦋0⦌) (NMarked.pt (ι := Unit) n) = NFin.pt n :=
    ComposableArrows.ext₀ rfl
  obtain ⟨l, hlb, hlA, hl₀, hl₁, hlc⟩ := exists_forget_lift A h
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) n hA
    (by
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc,
        coCartesianArrowsOver.arrow_map, ← Category.assoc, uncurry_forgetMap])
    (fun x => by
      rw [← ihomEdge_app]
      exact coCartesianArrowsOver.isCoCartesianEdge_arrow (σ.app _ x))
    c₀ (by simp only [c₀, Category.assoc, fibre_ι_comp, comp_const, hpt])
    b₁ (by simp only [b₁, Category.assoc, fibre_ι_comp, comp_const])
    (by
      rw [reassoc_of% (hAend 0)]
      exact hw₁)
    (by
      rw [hAend 1]
      exact hw₂)
  obtain ⟨σ', -, hσ'⟩ := coCartesianArrowsOver.exists_lift (p := toBase q s r A)
    (g := curry (fst Δ[1] Δ[0] ≫ forgetMap n)) (stdSimplex.isTerminalObj₀.from Δ[m]) l
    (by rw [hlb, uncurry_forgetMap]) hlc
  refine ⟨⟨⟨σ', ?_, ?_⟩⟩⟩
  · refine pullback.hom_ext ((cancel_mono (coCartesianArrows (toBase q s r A)).ι).1 ?_)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc]
    rw [hσ', ← MonoidalClosed.curry_natural_left, hlA, MonoidalClosed.curry_uncurry]
  · have hend : ∀ j, σ' ≫ coCartesianArrowsOver.arrow _ _ ≫ arrowEnd _ j = endMap j _ ≫ l :=
      fun j => by rw [← Category.assoc, hσ', curry_arrowEnd]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (fibre q _).ι]
      simp only [forgetArrowsPair, Category.assoc, lift_fst_assoc, fibreMapOver, Subcomplex.lift_ι]
      rw [reassoc_of% (forgetArrowsStart_ι (q := q) (s := s) (r := r) A n),
        reassoc_of% (hend 0)]
      exact hl₀
    · rw [← cancel_mono (fibre (toBase q s r A) (NMarked.pt 0)).ι]
      simp only [forgetArrowsPair, Category.assoc, lift_snd_assoc, forgetArrowsFinish_ι]
      exact (hend 1).trans hl₁

/-- **The Segal condition for left modules in a module.** -/
theorem segal : ∃ F : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) ⟶
      fibre (toBase q s r A) (NMarked.pt 0),
    IsAssociatedFunctor (toBase q s r A) (NMarked.forgetEdge Unit n) F ∧
      IsEquivalence (lift (fibreMapOver NMarked.collapse (toAlgebra q s r A)
        (toAlgebra_comp q s r A) (NMarked.pt n)) F) := by
  have hb := isCoCartesianFibration_toBase A h
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have := hb.1
  have := hq.1
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt n)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  have := quasicategory_fibre q (NMarked.collapse.app _ (NMarked.pt (ι := Unit) n))
  have := quasicategory_tensorObj
    (fibre q (NMarked.collapse.app _ (NMarked.pt (ι := Unit) n)) : SSet.{u})
    (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})
  have := HomInitial.quasicategory_point.{u}
  have := (coCartesianArrowsOver.isCoCartesianFibration_proj
    (g := curry (fst Δ[1] Δ[0] ≫ forgetMap n)) hb).1
  have : Quasicategory (forgetArrows q s r A n) :=
    quasicategory_of_innerFibration (coCartesianArrowsOver.proj _ _)
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono (rlp_forgetArrowsStart A n h)
    (⊥ : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}).Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to _) (𝟙 _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  let arrow : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj (leftModuleFamily q s r A : SSet.{u}) :=
    σ ≫ coCartesianArrowsOver.arrow _ _
  refine ⟨σ ≫ forgetArrowsFinish q s r A n,
    ⟨lift (snd _ _) (fst _ _) ≫ uncurry arrow, ⟨?_, fun x => ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc,
      coCartesianArrowsOver.arrow_map, ← Category.assoc σ, uncurry_forgetMap, lift_fst_assoc]
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
    exact coCartesianArrowsOver.isCoCartesianEdge_arrow (σ.app _ x)
  · rw [← Category.assoc, comp_lift, ι₀_snd, ι₀_fst]
    refine (lift_const_uncurry arrow 0).trans ?_
    rw [Category.assoc]
    refine (congrArg (σ ≫ ·) (forgetArrowsStart_ι A n).symm).trans ?_
    rw [reassoc_of% hσ]
  · rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
    refine (lift_const_uncurry arrow 1).trans ?_
    exact (congrArg (σ ≫ ·) (forgetArrowsFinish_ι A n).symm).trans (Category.assoc _ _ _).symm
  · have htriv : ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y},
        (MorphismProperty.monomorphisms SSet.{u}).rlp f → IsEquivalence f := fun hf =>
      isEquivalence_of_trivialFibration _ fun _ =>
        hf _ (MorphismProperty.monomorphisms.infer_property _)
    have hσ' : IsEquivalence σ := (htriv (rlp_forgetArrowsStart A n h)).of_comp_right
      (hσ.symm ▸ isEquivalence_of_isIso (𝟙 _))
    refine (congrArg IsEquivalence ?_).mp (hσ'.comp (htriv (rlp_forgetArrowsPair A n h)))
    rw [forgetArrowsPair, comp_lift, reassoc_of% hσ]

omit n in
/-- **The left modules in a module form a module.**  For a module `(s, r)` over a symmetric
monoidal infinity-category `q` and an associative algebra `A` in `q`, the left `A`-modules in the
module are a module over `q`. -/
theorem isCommutativeModule :
    IsCommutativeModule q (toBase q s r A) (toAlgebra q s r A) where
  isSymmetricMonoidal := h.isSymmetricMonoidal
  comp_eq := toAlgebra_comp q s r A
  isIsofibration := isIsofibration_toProduct A h
  isCoCartesianFibration := isCoCartesianFibration_toBase A h
  isCoCartesianEdge_map := isCoCartesianEdge_toAlgebra A h
  segal := fun n => segal A n h

end leftModuleFamily

end InfinityCat
