import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.BraidedProduct
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.HalfDimension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.NondegenerateTarget
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Condensable

/-!
# A condensable algebra that leaves at most two dimensions

Let `B` be a braided fusion category and `M` the nondegenerate category of
`exists_braided_nondegenerate`, with its braided functor from `B`. In the product `P` of `M`, with
the reversed braiding, and `B` the canonical algebra `L` has dimension `FPdim B`. A braided functor
from `P` to the centre of a fusion category of dimension at most `FPdim P / FPdim L = FPdim M`
embeds the first factor, and the image of `B` in the centralizer of this factor has at least half
the dimension of the centralizer. So at most two dimensions centralize both images. If the Müger
centre of `B` is Tannakian, the image has the dimension of the centralizer, and only sums of the
unit centralize both images.

## Main results

* `FurtherProofs.EmergentFermions.exists_stable_algebra`: the category `P` with the algebra `L`.
-/

universe u₂ u₁ u

open CategoryTheory Limits MonoidalCategory TensorCat

namespace FurtherProofs.EmergentFermions

/-- **A stable algebra.** Every braided fusion category `B` is the centralizer of a nondegenerate
subcategory in a braided fusion category `P` with a condensable algebra `L`, such that a braided
functor from `P` to the centre of a fusion category no larger than the `L`-modules leaves at most
two dimensions that centralize its image, and only sums of the unit if the Müger centre of `B` is
Tannakian. -/
theorem exists_stable_algebra {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsFusion ℂ B] :
    ∃ (P : Type u) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P) (ι : B ⥤ P)
      (_ : ι.Braided) (N : ObjectProperty P) (_ : IsFusionSubcategory ℂ N) (L : P)
      (_ : MonObj L), ι.Full ∧ ι.Faithful ∧ ι.Additive ∧ ι.Linear ℂ ∧
      HasTrivialMugerCenter N.FullSubcategory ∧ centralizer N = ι.essImage ∧ IsCondensable ℂ L ∧
      ∀ (E : Type u₁) [Category.{0} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
        [IsFusion ℂ E] (Φ : P ⥤ DrinfeldCenter E) [Φ.Braided],
        (Φ ⋙ DrinfeldCenter.forget E).Additive → (Φ ⋙ DrinfeldCenter.forget E).Linear ℂ →
        FPdimCat ℂ E * FPdim L ≤ FPdimCat ℂ P →
        ∀ (W : Type u₂) [Category.{0} W] [Preadditive W] [Linear ℂ W] [MonoidalCategory W]
          [IsFusion ℂ W] (G : W ⥤ DrinfeldCenter E) [G.Monoidal] [G.Full] [G.Faithful],
          (G ⋙ DrinfeldCenter.forget E).Additive → (G ⋙ DrinfeldCenter.forget E).Linear ℂ →
          (∀ p w, Centralize (Φ.obj p) (G.obj w)) → FPdimCat ℂ W ≤ 2 ∧
            (IsTannakian ℂ (mugerCenter B).FullSubcategory →
              ∀ w : W, Simple w → Nonempty (w ≅ 𝟙_ W)) := by
  obtain ⟨M, iM, iMP, iML, iMM, iMB, hM, F, hFb, hFa, hFl, hMt, hmax⟩ :=
    exists_braided_nondegenerate.{u₁, u} (B := B)
  have hMt' : HasTrivialMugerCenter (RevBraided M) := RevBraided.hasTrivialMugerCenter_iff.2 hMt
  obtain ⟨P, iP, iPP, iPL, iPM, iPB, hP, T, hTm, hT, hb⟩ :=
    exists_isDeligneProduct ℂ (RevBraided M) B
  obtain ⟨L, hLm, hL, hLd, -⟩ :=
    CanonicalAlgebra.exists_isCondensable_FPdim_eq ℂ F (𝟭 B) T hT hb
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := hT.additive_fstFunctor
  have := hT.linear_fstFunctor
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  obtain ⟨hN, hNF, hNt, -⟩ := hasTrivialMugerCenter_essImage (k := ℂ) (fstFunctor T) hMt'
  refine ⟨P, iP, iPP, iPL, iPM, iPB, hP, sndFunctor T, inferInstance, (fstFunctor T).essImage,
    IsThickMonoidal.isFusionSubcategory ℂ _, L, hLm, hT.full_sndFunctor, hT.faithful_sndFunctor,
    inferInstance, inferInstance, hNt, centralizer_essImage_fstFunctor hT hb hMt', hL, ?_⟩
  intro E _ _ _ _ _ Φ _ hΦa hΦl hdim W _ _ _ _ _ G _ _ _ hGa hGl hGc
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E)
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  have hZ : IsFusion ℂ (DrinfeldCenter E) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have hZt : HasTrivialMugerCenter (DrinfeldCenter E) :=
    DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance
  have : Φ.Additive := Functor.additive_of_comp_faithful Φ (DrinfeldCenter.forget E)
  have : G.Additive := Functor.additive_of_comp_faithful G (DrinfeldCenter.forget E)
  have : Φ.Linear ℂ := ⟨fun f r => (DrinfeldCenter.forget E).map_injective (by
    rw [(DrinfeldCenter.forget E).map_smul]
    exact hΦl.map_smul f r)⟩
  obtain ⟨hQ, hQt, hQd⟩ :=
    exists_isFusion_centralizer_essImage (k := ℂ) (fstFunctor T ⋙ Φ) hMt' hZt
  let Q := centralizer (fstFunctor T ⋙ Φ).essImage
  have hβ : ∀ b, Q ((sndFunctor T ⋙ Φ).obj b) := by
    rintro b Y ⟨X, ⟨e⟩⟩
    exact ((hb.centralize_map_prod (centralize_unit_left X) (centralize_unit_right b)).map
      Φ).of_iso_right e
  have hγ : ∀ w, Q (G.obj w) := by
    rintro w Y ⟨X, ⟨e⟩⟩
    exact (hGc _ w).symm.of_iso_right e
  let β : B ⥤ Q.FullSubcategory := Q.lift (sndFunctor T ⋙ Φ) hβ
  let γ : W ⥤ Q.FullSubcategory := Q.lift G hγ
  let hβm : β.Monoidal := SubcategoryLift.monoidal Q _ hβ
  let _ : β.Braided := { hβm with
    braided := fun X Y => by
      ext
      exact Functor.Braided.braided (F := sndFunctor T ⋙ Φ) X Y }
  have : β.Additive := SubcategoryLift.additive Q _ hβ
  have : β.Linear ℂ := SubcategoryLift.linear Q _ hβ
  let _ : γ.Monoidal := SubcategoryLift.monoidal Q _ hγ
  have : γ.Additive := SubcategoryLift.additive Q _ hγ
  have : G.Linear ℂ := ⟨fun f r => (DrinfeldCenter.forget E).map_injective (by
    rw [(DrinfeldCenter.forget E).map_smul]
    exact hGl.map_smul f r)⟩
  have : γ.Linear ℂ := SubcategoryLift.linear Q _ hγ
  let S := centralizer γ.essImage
  have hS : IsFusionSubcategory ℂ S := IsThickMonoidal.isFusionSubcategory ℂ _
  have hSF : IsFusion ℂ S.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory ℂ _
  have h1 := hmax Q.FullSubcategory β S (by
    rintro b Y ⟨w, ⟨e⟩⟩
    have h : Centralize (β.obj b) (γ.obj w) := Centralize.of_map Q.ι (hGc _ w)
    exact h.of_iso_right e)
  have h2 (w) : centralizer S (γ.obj w) := fun Y hY => (hY _ (γ.obj_mem_essImage w)).symm
  have hM0 : 0 < FPdimCat ℂ (RevBraided M) := FPdimCat_pos ℂ _
  rw [hLd, hT.FPdimCat_eq_mul] at hdim
  have hE : FPdimCat ℂ E ≤ FPdimCat ℂ (RevBraided M) :=
    le_of_mul_le_mul_right hdim (FPdimCat_pos ℂ _)
  rw [DrinfeldCenter.FPdimCat_eq_sq] at hQd
  have hQM : FPdimCat ℂ Q.FullSubcategory ≤ FPdimCat ℂ (RevBraided M) := by
    refine le_of_mul_le_mul_left ?_ hM0
    rw [← hQd, ← pow_two]
    exact pow_le_pow_left₀ (FPdimCat_pos ℂ _).le hE 2
  exact ⟨FPdimCat_le_two_of_centralizer ℂ S γ hQt (hQM.trans h1.1) h2, fun hB w _ =>
    nonempty_iso_unit_of_centralizer ℂ S γ hQt (hQM.trans (h1.2 hB)) h2 w⟩

end FurtherProofs.EmergentFermions
