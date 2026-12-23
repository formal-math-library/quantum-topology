import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.RightResolution
import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Acyclic resolutions and derived functors

The derived functors of a left exact functor at an object are the cohomology of the image of a
resolution by acyclic objects.

## Main definitions

* `EtaleCohomology.RightResolution.complex`: the complex of the objects of a resolution.

## Main results

* `EtaleCohomology.RightResolution.nonempty_homology_iso`
-/

open CategoryTheory DerivedCategory Limits

noncomputable section

namespace StatementNotions.EtaleCohomology.RightResolution

variable {C : Type*} [Category* C] [Abelian C] {L : C} (K : RightResolution L)

/-- The complex of the objects of a resolution. -/
def complex : CochainComplex C ℕ :=
  .of K.X K.d K.d_d

theorem complex_d (n : ℕ) : K.complex.d n (n + 1) = K.d n :=
  CochainComplex.of_d ..

/-- The map from the resolved object to the complex. -/
def toComplex : (CochainComplex.single₀ C).obj L ⟶ K.complex :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨K.ι, (congrArg _ (K.complex_d 0)).trans K.ι_d⟩

theorem toComplex_f_zero : K.toComplex.f 0 = K.ι :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := K.complex) K.ι _

instance : QuasiIso K.toComplex where
  quasiIsoAt n := by
    have h {A B : C} {f g : A ⟶ B} (h : f = g) : 𝟙 A ≫ g = f ≫ 𝟙 B := by
      rw [h, Category.id_comp, Category.comp_id]
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso (S₂ := .mk _ _ K.ι_d) ?_).2
          ⟨K.exact_ι, K.mono_ι⟩
        exact ShortComplex.isoMk (.refl L) (.refl (K.X 0)) (.refl (K.X 1)) (h K.toComplex_f_zero)
          (h (K.complex_d 0))
      all_goals rfl
    | succ n =>
      refine (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj ..)).2 ?_
      rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
      refine (ShortComplex.exact_iff_of_iso (S₂ := .mk _ _ (K.d_d n)) ?_).2 (K.exact_d n)
      exact ShortComplex.isoMk (.refl (K.X n)) (.refl (K.X (n + 1))) (.refl (K.X (n + 1 + 1)))
        (h (K.complex_d n)) (h (K.complex_d (n + 1)))

variable {D : Type*} [Category* D] [Abelian D] {V : C ⥤ D} [V.Additive] [PreservesFiniteLimits V]
  [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D] {P : ObjectProperty C}

/-- The derived functors of a left exact functor are the cohomology of the image of an acyclic
resolution. -/
theorem nonempty_homology_iso (hP : V.IsAcyclicClass P) (hK : ∀ n, P (K.X n)) (n : ℕ) :
    Nonempty ((Plus.homologyFunctor D n).obj
        (V.rightDerivedFunctorPlus.obj ((Plus.singleFunctor C 0).obj L)) ≅
          ((V.mapHomologicalComplex _).obj K.complex).homology n) := by
  let X := K.complex.extend ComplexShape.embeddingUpNat
  let M : CochainComplex.Plus C := ⟨X, 0, inferInstance⟩
  have hX (n : ℤ) : P (M.obj.X n) := by
    by_cases hn : ∃ m : ℕ, (m : ℤ) = n
    · obtain ⟨m, hm⟩ := hn
      exact hP.of_iso (K.complex.extendXIso ComplexShape.embeddingUpNat hm).symm (hK m)
    · exact hP.of_isZero (K.complex.isZero_extend_X _ _ fun m hm ↦ hn ⟨m, hm⟩)
  have := hP.isIso_rightDerivedFunctorPlusUnit_app M hX
  let j : (CochainComplex.singleFunctor C 0).obj L ≅
      ((CochainComplex.single₀ C).obj L).extend ComplexShape.embeddingUpNat :=
    (HomologicalComplex.extendSingleIso _ _ _ _ (by simp)).symm
  let f := HomologicalComplex.extendMap K.toComplex ComplexShape.embeddingUpNat
  let i : (Plus.singleFunctor C 0).obj L ≅ Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj M) :=
    Plus.ι.preimageIso ((Plus.singleFunctorιIso C 0).app L ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).app L ≪≫ DerivedCategory.Q.mapIso j ≪≫
        asIso (DerivedCategory.Q.map f) ≪≫
        ((DerivedCategory.quotientCompQhIso C).app X).symm)
  let η := V.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient _).obj M)
  exact ⟨(Plus.homologyFunctor D n).mapIso (V.rightDerivedFunctorPlus.mapIso i ≪≫
      (asIso η).symm) ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso ((DerivedCategory.quotientCompQhIso D).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _ ≪≫
    (HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso V K.complex
      ComplexShape.embeddingUpNat) _) ≪≫
    HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl⟩

end StatementNotions.EtaleCohomology.RightResolution
