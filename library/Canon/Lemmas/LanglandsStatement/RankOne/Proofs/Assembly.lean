import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.ClassifyingStack.Proofs
import Canon.LanglandsStatement.RankOne.Statements
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiMapExists
import Canon.Lemmas.LanglandsStatement.RankOne.ImageExists
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.AffineDiagonalPoints
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratingLineBundle
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.TransformExists
import Canon.ClassicalLanglands.Curve
import Canon.InfinityCat.TStructure
import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps
import Canon.SatakeTheory.CanonicalSquareRoot
import Canon.SatakeTheory.DualObject
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Fourier transform in rank one from its open inputs

The classifying stack of `𝔾ₘ` has a generating line bundle, transforms are linear, and they send
skyscrapers to eigen line bundles.  So the whole statement follows from four inputs: the local
systems form a perfect Artin stack, the crystals on the Picard stack form a presentable category,
a Poincaré bundle exists, and a transform with a Poincaré bundle as kernel is an equivalence.

## Main results

* `LanglandsStatement.exists_classifyingStack_generatingLineBundle`: the first clause.
* `LanglandsStatement.fourierTransform_rankOne_of_inputs`: the statement from the inputs.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsStatement

open ClassicalLanglands

/-- **The classifying stack of `𝔾ₘ` exists and has a generating line bundle.** -/
theorem exists_classifyingStack_generatingLineBundle (k : Type u) [Field k] [CharZero k] :
    ∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        ∃ L, Prestack.IsGeneratingLineBundle Z L := by
  obtain ⟨⟨Z, η, π, hη, hπ⟩, ⟨L, p, l, hp, hl, h⟩, ⟨L₀, p₀, l₀, hp₀, hl₀, h₀⟩, hall⟩ :=
    qcoh_classifyingStack_equiv_representations_proved k (AddMonoidAlgebra k ℤ)
  obtain ⟨F, Φ, T, J, ⟨hΦ, hlΦ⟩, -, ⟨-, -, hlJ⟩, hF, hFe, hFΦ, -⟩ :=
    hall Z η π hη hπ L p l L₀ p₀ l₀ hp hl h hp₀ hl₀ h₀
  exact ⟨Z, η, hη, exists_isGeneratingLineBundle_of_equivalence (isEquivalence_toAnimated k) hη hπ
    hp hl h h₀ hΦ.1 hlΦ hlJ hF.1 hFe hFΦ⟩

/-- **The Fourier transform in rank one from its inputs**: a perfect stack of local systems,
presentable crystals on the Picard stack, a Poincaré bundle, and the equivalence. -/
theorem fourierTransform_rankOne_of_inputs (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (hLS : ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
        Prestack.IsPerfectArtinStack (localSystems X Z))
    (hD : ∃ h : Quasicategory (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u}
        (Prestack.QCoh (picardPrestack X).deRham : SSet.{u + 1}) h)
    (hP : ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
      ∀ L, Prestack.IsGeneratingLineBundle Z L →
      ∀ a, HasPointValues (X := X) a → ∀ m, HasTensorValues (X := X) m →
        ∃ P, HasPoincareLaws L a m P)
    (hequiv : ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
      ∀ L, Prestack.IsGeneratingLineBundle Z L →
      ∀ a, HasPointValues (X := X) a → ∀ m, HasTensorValues (X := X) m →
      ∀ F (hF : HasPoincareKernel L a m F),
        InfinityCat.IsEquivalence hF.isLinearFunctor.underlying) :
    (∃ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η ∧
        ∃ L, Prestack.IsGeneratingLineBundle Z L) ∧
    (∃ a, HasPointValues (X := X) a) ∧ (∃ m, HasTensorValues (X := X) m) ∧
    ∀ (Z : Prestack k) (η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) η →
    ∀ L, Prestack.IsGeneratingLineBundle Z L →
    ∀ a, HasPointValues (X := X) a → ∀ m, HasTensorValues (X := X) m →
      (∃ F, HasPoincareKernel L a m F) ∧
      ∀ F, HasPoincareKernel L a m F →
        ∃ hF : IsLinearFunctor (associativeMonoidal (Prestack.pointMonoidal k))
            (Prestack.tensoredQCohAlgebra (localSystems X Z))
            (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F,
          InfinityCat.IsEquivalence hF.underlying ∧
          ∀ σ : Prestack.point k ⟶ localSystems X Z,
            (∃ s, Prestack.IsSkyscraper σ s) ∧
            ∀ s, Prestack.IsSkyscraper σ s →
              (∃ d, Prestack.IsImageOf F s d) ∧
              ∀ d, Prestack.IsImageOf F s d → IsEigenLineBundle L a m σ d := by
  -- pullback along an identity changes nothing
  have key (R) (M : (MonoidalCategoryStruct.tensorObj X
        ((algSpec (CommRingCat.of k)).obj (op R))).left.Modules) (h : R = R) :
      Nonempty (M ≅ (Scheme.Modules.pullback (MonoidalCategoryStruct.whiskerLeft X
        ((algSpec (CommRingCat.of k)).map (eqToHom h).op)).left).obj M) := by
    have e : (MonoidalCategoryStruct.whiskerLeft X
        ((algSpec (CommRingCat.of k)).map (eqToHom h).op)).left = 𝟙 _ := by simp
    rw [e]
    exact ⟨((Scheme.Modules.pullbackId (X := _)).app M).symm⟩
  set_option backward.isDefEq.respectTransparency false in
  have hT : ∃ m, HasTensorValues (X := X) m := by
    refine ⟨FurtherTheory.picardTensor X, fun x => ?_⟩
    first
      | (refine ⟨Scheme.Modules.tensorMapIso ?_ ?_⟩ <;>
          first
            | exact Iso.refl _
            | exact (key _ _ rfl).some)
      | exact ⟨Iso.refl _⟩
  refine ⟨exists_classifyingStack_generatingLineBundle k, exists_hasPointValues X,
    hT, fun Z η hη L hL a ha m hm => ?_⟩
  have hperf := hLS Z η hη
  refine ⟨?_, fun F hF => ⟨hF.isLinearFunctor, hequiv Z η hη L hL a ha m hm F hF, fun σ => ?_⟩⟩
  · have := quasicategory_dgAlgebra k
    obtain ⟨hD₀, hD⟩ := hD
    obtain ⟨P, hP⟩ := hP Z η hη L hL a ha m hm
    exact exists_hasPoincareKernel_of_isPerfectArtinStack hperf hP hD
  · exact ⟨Prestack.exists_isSkyscraper_of_hasAffineDiagonal hperf.1.2.1 σ, fun s hs =>
      ⟨Prestack.exists_isImageOf hF.isLinearFunctor s,
        fun d hd => hF.isEigenLineBundle_of_hasAffineDiagonal hperf.1.2.1 hs hd⟩⟩

end LanglandsStatement

end
