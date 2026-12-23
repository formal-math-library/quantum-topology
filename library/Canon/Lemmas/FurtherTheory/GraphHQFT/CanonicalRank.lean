/-
The canonical rank does not depend on the representatives.
-/
import Canon.FurtherTheory.GraphHQFT.AnomalyFree
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour

/-!
# The canonical rank of an anomaly free modular category

## Main results

* `FurtherTheory.neutralGaussSum_congr`: the Gauss sums are the same for all representatives.
* `FurtherTheory.IsAnomalyFree.neutralGaussSum_eq_canonicalRank`: all of them are the canonical
  rank.
-/

universe w w' v u

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarTrace_comp_comm scalarDim_eq_of_iso)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}

/-- The self-braidings of isomorphic objects of degree `1` are conjugate. -/
theorem trivialBraiding_eq_conj {A B : C} (hA : S.grading.component 1 A)
    (hB : S.grading.component 1 B) (e : A ≅ B) :
    S.trivialBraiding A hA A = (e ⊗ᵢ e) ≪≫ S.trivialBraiding B hB B ≪≫ (e ⊗ᵢ e).symm := by
  ext
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, Iso.symm_hom, Iso.eq_comp_inv]
  change _ ≫ (e.hom ⊗ₘ e.hom) = (e.hom ⊗ₘ e.hom) ≫ _
  rw [MonoidalCategory.tensorHom_def,
    ← reassoc_of% BraidedGCrossed.trivialBraiding_naturality_right S A hA e.hom,
    ← BraidedGCrossed.trivialBraiding_naturality_left S hA hB, whisker_exchange_assoc,
    Category.assoc]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The Gauss sums of the neutral component do not depend on the representatives. -/
theorem neutralGaussSum_congr {m n : ℕ} {I : Fin m → C} {J : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) (hJ : S.grading.IsRepresentativeSimples k 1 J)
    (positive : Bool) :
    neutralGaussSum S I hI.mem positive = neutralGaussSum S J hJ.mem positive := by
  obtain ⟨e, he⟩ := KirbyColour.exists_equiv hI hJ
  have hconj : ∀ {X Y : C} (f : X ≅ Y) (g : Y ⟶ Y),
      scalarTrace k (f.hom ≫ g ≫ f.inv) = scalarTrace k g := fun f g => by
    rw [scalarTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  obtain ⟨f⟩ := he i
  rw [scalarDim_eq_of_iso k f, trivialBraiding_eq_conj (hI.mem i) (hJ.mem (e i)) f]
  refine congrArg (_ * ·) ?_
  cases positive
  · simpa using hconj (f ⊗ᵢ f) (S.trivialBraiding _ (hJ.mem (e i)) _).inv
  · exact hconj (f ⊗ᵢ f) _

/-- In an anomaly free category all Gauss sums are the canonical rank. -/
theorem IsAnomalyFree.neutralGaussSum_eq_canonicalRank (hS : IsAnomalyFree S) {n : ℕ}
    {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I) (positive : Bool) :
    neutralGaussSum S I hI.mem positive = hS.canonicalRank := by
  have h := hS.isModularGraded.isFusionGraded.exists_representativeSet.choose_spec.choose_spec
  refine Eq.trans ?_ (neutralGaussSum_congr hI (h.isRepresentativeSimples 1) true)
  cases positive
  · exact (hS.neutralGaussSum_eq hI).symm
  · rfl

end FurtherTheory
