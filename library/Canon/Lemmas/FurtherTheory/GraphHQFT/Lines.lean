/-
The lines of a group as an anomaly free category.
-/
import Canon.FurtherTheory.GraphHQFT.AnomalyFree
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.CanonicalRank

/-!
# The lines of a group as an anomaly free category

The one-dimensional spaces labelled by a group `G`, graded by the group and permuted by conjugation,
cross each other with the scalar `1`.

## Main definitions

* `FurtherTheory.conjLines`: the crossed category of these lines.

## Main results

* `FurtherTheory.isAnomalyFree_conjLines`: it is anomaly free.
* `FurtherTheory.canonicalRank_conjLines`: its canonical rank is `1`.
-/

universe w w'

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim)

variable (k : Type w) [Field k] (G : Type w') [Group G]

/-- **The lines of a group**, graded by the group and permuted by conjugation. -/
def conjLines : BraidedGCrossed k G (PointedSkel k G) :=
  PointedSkel.crossed (MonoidHom.id G) MulAut.conj (fun _ _ => 1) (fun _ _ => rfl)
    (fun _ _ => inv_mul_cancel_right _ _) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm) fun _ _ _ => rfl

/-- The pivotal structure for which all lines have dimension one. -/
@[reducible] def linesPivotal : PivotalCategoryB (PointedSkel k G) :=
  PointedSkel.charPivotal 1

attribute [local instance] linesPivotal

variable {k G}

/-- The trace of a scalar on a line is the scalar. -/
theorem scalarTrace_line {X : PointedSkel k G} (f : X ⟶ X) : scalarTrace k f = f.1 := by
  have h : PivotalCategoryB.leftTrace f = f.1 • 𝟙 _ := PointedSkel.hom_ext (by
    rw [PointedSkel.leftTrace_val, PointedSkel.charPivotal_inv_val, PointedSkel.smul_val,
      PointedSkel.id_val]
    simp)
  rw [scalarTrace, h, endScalar_smul_id k (PointedSkel.id_ne_zero _)]

/-- Two lines of degree `1` cross with the scalar `1`. -/
theorem trivialBraiding_conjLines (X : PointedSkel k G) (hX) (Y : PointedSkel k G) :
    ((conjLines k G).trivialBraiding X hX Y).hom.1 = 1 ∧
      ((conjLines k G).trivialBraiding X hX Y).inv.1 = 1 := by
  have hu : ∀ Y, ((conjLines k G).action.unitIso.hom.app Y).1 = 1 := fun Y => by
    have h := congrArg Subtype.val ((conjLines k G).action.map_unitIso_hom_app Y)
    have hγ : ∀ X, (((conjLines k G).action.γ 1 1).hom.app X).1 = 1 := fun _ => rfl
    have hmap : ∀ {X Y : PointedSkel k G} (f : X ⟶ Y),
        (((conjLines k G).action.F 1).map f).1 = f.1 := fun {_ _} _ => rfl
    rw [hmap, NatTrans.comp_app, PointedSkel.comp_val, hγ, one_mul, GroupAction.congrIso_hom_app,
      PointedSkel.eqToHom_val] at h
    exact h
  have h₁ : ((conjLines k G).trivialBraiding X hX Y).hom.1 = 1 := by
    have h₀ : ((conjLines k G).braiding 1 X hX Y).hom.1 = 1 := rfl
    simp [BraidedGCrossed.trivialBraiding_hom, h₀, hu]
  have h := congrArg Subtype.val ((conjLines k G).trivialBraiding X hX Y).hom_inv_id
  rw [PointedSkel.comp_val, h₁, one_mul, PointedSkel.id_val] at h
  exact ⟨h₁, h⟩

/-- There is one line of degree `1` in a representative family. -/
theorem eq_one_of_conjLines {n : ℕ} {I : Fin n → PointedSkel k G}
    (hI : (conjLines k G).grading.IsRepresentativeSimples k 1 I) : n = 1 := by
  obtain ⟨e, -⟩ := exists_equiv_fibre_lines hI
  have : Unique {a : G // (MonoidHom.id G) a = 1} := ⟨⟨⟨1, rfl⟩⟩, fun a => Subtype.ext a.2⟩
  simpa using Fintype.card_congr e

/-- Both Gauss sums of the lines are `1`. -/
theorem neutralGaussSum_conjLines {n : ℕ} {I : Fin n → PointedSkel k G}
    (hI : (conjLines k G).grading.IsRepresentativeSimples k 1 I) (positive : Bool) :
    neutralGaussSum (conjLines k G) I hI.mem positive = 1 := by
  obtain rfl := eq_one_of_conjLines hI
  have hd : ∀ i, scalarDim k (I i) = 1 := fun i => scalarTrace_line (𝟙 (I i))
  rw [neutralGaussSum, Fin.sum_univ_one, hd, one_mul, scalarTrace_line]
  cases positive
  exacts [(trivialBraiding_conjLines _ _ _).2, (trivialBraiding_conjLines _ _ _).1]

variable (k G) in
/-- **The lines of a group are an anomaly free category.** -/
theorem isAnomalyFree_conjLines : IsAnomalyFree (conjLines k G) where
  isModularGraded :=
    { isFusionGraded :=
        have : Subsingleton (MonoidHom.id G).ker := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
        isFusionGraded_lines_iff.2 ⟨Function.surjective_id, inferInstance⟩
      isGRibbon := (CrossedRibbon.isGRibbon_pointed_iff _ _ _ _ _ _ _ _ _).2
        ⟨fun _ _ => rfl, fun _ => mul_one 1⟩
      isUnit_det_sMatrix := fun n I hI => by
        obtain rfl := eq_one_of_conjLines hI
        rw [Matrix.det_fin_one, gradedSMatrix, Matrix.of_apply, scalarTrace_line,
          PointedSkel.comp_val, (trivialBraiding_conjLines _ _ _).1, mul_one]
        exact isUnit_one }
  neutralGaussSum_eq hI :=
    (neutralGaussSum_conjLines hI true).trans (neutralGaussSum_conjLines hI false).symm

/-- **The canonical rank of the lines of a group is `1`.** -/
theorem canonicalRank_conjLines (h : IsAnomalyFree (conjLines k G)) : h.canonicalRank = 1 := by
  obtain ⟨n, I, hI⟩ := h.isModularGraded.isFusionGraded.exists_representativeSet
  exact (h.neutralGaussSum_eq_canonicalRank (hI.isRepresentativeSimples 1) true).symm.trans
    (neutralGaussSum_conjLines (hI.isRepresentativeSimples 1) true)

end FurtherTheory

end
