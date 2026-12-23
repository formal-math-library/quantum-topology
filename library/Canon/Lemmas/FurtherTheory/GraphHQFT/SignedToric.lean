/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.AnomalyFree
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Lines
import Canon.Lemmas.FurtherTheory.GraphHQFT.CanonicalRank

/-!
# The toric code with signs as dimensions

The toric code has four lines, labelled by pairs of signs.  With another pivotal structure the
dimension of a line is the product of its two signs.

## Main results

* `FurtherTheory.SignedToric.isAnomalyFree`: it is anomaly free.
* `FurtherTheory.SignedToric.canonicalRank_eq`: its canonical rank is `-2`.
-/

noncomputable section

namespace FurtherTheory.SignedToric

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim pivotalIso)

/-- The crossing scalar of two lines. -/
def cross (a b : ℤˣ × ℤˣ) : ℚˣ :=
  PointedSkel.signTwist ℚ (-1) a.1 b.2

/-- The dimension of a line. -/
def sign : ℤˣ × ℤˣ →* ℚˣ :=
  (Units.map (Int.castRingHom ℚ : ℤ →* ℚ)).comp (MonoidHom.fst ℤˣ ℤˣ * MonoidHom.snd ℤˣ ℤˣ)

/-- The pivotal structure with these dimensions. -/
@[reducible] def pivotal : PivotalCategoryB (PointedSkel ℚ (ℤˣ × ℤˣ)) :=
  PointedSkel.charPivotal sign

attribute [local instance] pivotal

theorem cross_mul_right (a b b' : ℤˣ × ℤˣ) : cross a (b * b') = cross a b * cross a b' :=
  PointedSkel.signTwist_mul_right ℚ (-1) a.1 b.2 b'.2

theorem cross_mul_left (a a' b : ℤˣ × ℤˣ) : cross (a * a') b = cross a b * cross a' b :=
  PointedSkel.signTwist_mul_left ℚ (-1) a.1 a'.1 b.2

/-- The lines of the toric code, with trivial grading. -/
def lines : BraidedGCrossed ℚ Unit (PointedSkel ℚ (ℤˣ × ℤˣ)) :=
  PointedSkel.crossed 1 1 cross (fun _ _ => Subsingleton.elim _ _) (fun a b => mul_comm b a)
    cross_mul_right cross_mul_left fun _ _ _ => rfl

theorem sign_mul_self (a : ℤˣ × ℤˣ) : sign a * sign a = 1 := by
  rw [← map_mul, Prod.mul_def, Int.units_mul_self, Int.units_mul_self]
  exact map_one sign

/-- The trace of a scalar on a line. -/
theorem scalarTrace_line {X : PointedSkel ℚ (ℤˣ × ℤˣ)} (f : X ⟶ X) :
    scalarTrace ℚ f = (sign X.as : ℚ) * f.1 := by
  have h : PivotalCategoryB.leftTrace f = ((sign X.as : ℚ) * f.1) • 𝟙 _ := PointedSkel.hom_ext (by
    rw [PointedSkel.leftTrace_val, PointedSkel.charPivotal_inv_val,
      inv_eq_of_mul_eq_one_left (sign_mul_self _), PointedSkel.smul_val, PointedSkel.id_val, mul_one])
  rw [scalarTrace, h, endScalar_smul_id ℚ (PointedSkel.id_ne_zero _)]

/-- The scalars of the braiding of two lines and of its inverse. -/
theorem trivialBraiding_val (X : PointedSkel ℚ (ℤˣ × ℤˣ)) (hX) (Y : PointedSkel ℚ (ℤˣ × ℤˣ)) :
    (lines.trivialBraiding X hX Y).hom.1 = cross X.as Y.as ∧
      (lines.trivialBraiding X hX Y).inv.1 = ((cross X.as Y.as)⁻¹ : ℚˣ) := by
  have hu : ∀ Y, (lines.action.unitIso.hom.app Y).1 = 1 := fun Y => by
    have h := congrArg Subtype.val (lines.action.map_unitIso_hom_app Y)
    have hγ : ∀ X, ((lines.action.γ 1 1).hom.app X).1 = 1 := fun _ => rfl
    have hmap : ∀ {X Y : PointedSkel ℚ (ℤˣ × ℤˣ)} (f : X ⟶ Y),
        ((lines.action.F 1).map f).1 = f.1 := fun {_ _} _ => rfl
    rw [hmap, NatTrans.comp_app, PointedSkel.comp_val, hγ, one_mul, GroupAction.congrIso_hom_app,
      PointedSkel.eqToHom_val] at h
    exact h
  have h₁ : (lines.trivialBraiding X hX Y).hom.1 = cross X.as Y.as := by
    have h₀ : (lines.braiding 1 X hX Y).hom.1 = cross X.as Y.as := rfl
    simp [BraidedGCrossed.trivialBraiding_hom, h₀, hu]
  have h := congrArg Subtype.val (lines.trivialBraiding X hX Y).hom_inv_id
  rw [PointedSkel.comp_val, h₁, PointedSkel.id_val] at h
  exact ⟨h₁, by rw [Units.val_inv_eq_inv_val, eq_inv_of_mul_eq_one_right h]⟩

theorem cross_inv (a b : ℤˣ × ℤˣ) : (cross a b)⁻¹ = cross a b := by
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← cross_mul_right, Prod.mul_def, Int.units_mul_self, Int.units_mul_self]
  change cross a 1 = 1
  simpa using cross_mul_right a 1 1

/-- The traces of the self-braiding of a line and of its inverse. -/
theorem scalarTrace_trivialBraiding (X : PointedSkel ℚ (ℤˣ × ℤˣ)) (hX) :
    scalarTrace ℚ (lines.trivialBraiding X hX X).hom = cross X.as X.as ∧
      scalarTrace ℚ (lines.trivialBraiding X hX X).inv = cross X.as X.as := by
  have hs : (sign (X ⊗ X).as : ℚ) = 1 :=
    congrArg Units.val ((map_mul sign X.as X.as).trans (sign_mul_self _))
  rw [scalarTrace_line, scalarTrace_line, hs, one_mul, one_mul, (trivialBraiding_val _ _ _).1,
    (trivialBraiding_val _ _ _).2, cross_inv]
  exact ⟨rfl, rfl⟩

/-- Sums over the objects of a representative family are sums over the lines. -/
theorem sum_eq {n : ℕ} {I : Fin n → PointedSkel ℚ (ℤˣ × ℤˣ)}
    (hI : lines.grading.IsRepresentativeSimples ℚ 1 I) (f : ℤˣ × ℤˣ → ℚ) :
    ∑ i, f (I i).as = f (1, 1) + f (1, -1) + (f (-1, 1) + f (-1, -1)) := by
  obtain ⟨e, he⟩ := exists_equiv_fibre_lines hI
  have h := Fintype.sum_equiv (e.trans (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _))
    (fun i => f (I i).as) f fun i => congrArg f (he i)
  rw [h, Fintype.sum_prod_type]
  simp [UnitsInt.univ]

/-- Both Gauss sums are `-2`. -/
theorem neutralGaussSum_eq {n : ℕ} {I : Fin n → PointedSkel ℚ (ℤˣ × ℤˣ)}
    (hI : lines.grading.IsRepresentativeSimples ℚ 1 I) (positive : Bool) :
    neutralGaussSum lines I hI.mem positive = -2 := by
  have h : neutralGaussSum lines I hI.mem positive =
      ∑ i, (sign (I i).as : ℚ) * (cross (I i).as (I i).as : ℚ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine congrArg₂ (· * ·) ((scalarTrace_line (𝟙 (I i))).trans (mul_one _)) ?_
    cases positive
    exacts [(scalarTrace_trivialBraiding _ _).2, (scalarTrace_trivialBraiding _ _).1]
  rw [h, sum_eq hI fun a => (sign a : ℚ) * (cross a a : ℚ)]
  norm_num [sign, cross, PointedSkel.signTwist, PointedSkel.signTwistInt]

/-- The entries of the S-matrix. -/
def entry (a b : ℤˣ × ℤˣ) : ℚ :=
  sign a * sign b * (cross a b * cross b a)

theorem gradedSMatrix_apply {n : ℕ} {I : Fin n → PointedSkel ℚ (ℤˣ × ℤˣ)}
    (hI : lines.grading.IsRepresentativeSimples ℚ 1 I) (i j : Fin n) :
    gradedSMatrix lines I hI.mem i j = entry (I i).as (I j).as := by
  rw [gradedSMatrix, Matrix.of_apply, scalarTrace_line, PointedSkel.comp_val,
    (trivialBraiding_val _ _ _).1, (trivialBraiding_val _ _ _).1]
  exact congrArg (· * _) ((congrArg Units.val (map_mul sign _ _)).trans (Units.val_mul _ _))

/-- The S-matrix is invertible: its square is four times the identity. -/
theorem isUnit_det_gradedSMatrix {n : ℕ} {I : Fin n → PointedSkel ℚ (ℤˣ × ℤˣ)}
    (hI : lines.grading.IsRepresentativeSimples ℚ 1 I) :
    IsUnit (gradedSMatrix lines I hI.mem).det := by
  have key : ∀ {a b : ℤˣ × ℤˣ} {p : Prop} [Decidable p], (p ↔ a = b) →
      entry a (1, 1) * entry (1, 1) b + entry a (1, -1) * entry (1, -1) b +
        (entry a (-1, 1) * entry (-1, 1) b + entry a (-1, -1) * entry (-1, -1) b) =
      (4 : ℚ) • if p then 1 else 0 := by
    rintro ⟨a, a'⟩ ⟨b, b'⟩ p _ hp
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or a' with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;>
          rcases Int.units_eq_one_or b' with rfl | rfl <;>
            norm_num [hp, entry, sign, cross, PointedSkel.signTwist, PointedSkel.signTwistInt]
  have h : gradedSMatrix lines I hI.mem * gradedSMatrix lines I hI.mem = (4 : ℚ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [gradedSMatrix_apply hI]
    rw [sum_eq hI fun a => entry (I i).as a * entry a (I j).as]
    exact key ⟨fun h => congrArg _ (congrArg I h), fun h =>
      DefectTQFT.KirbyColour.eq_of_iso hI (PointedSkel.scalarIso h 1)⟩
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  exact isUnit_iff_ne_zero.2 fun h0 => pow_ne_zero n (by norm_num : (4 : ℚ) ≠ 0) (by
    rw [← Fintype.card_fin n, ← hd, h0, mul_zero])

/-- **The toric code with these dimensions is anomaly free.** -/
theorem isAnomalyFree : IsAnomalyFree lines where
  isModularGraded :=
    { isFusionGraded := isFusionGraded_lines_iff.2
        ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, inferInstance⟩
      isGRibbon := (CrossedRibbon.isGRibbon_pointed_iff _ _ _ _ _ _ _ _ _).2
        ⟨fun _ _ => rfl, sign_mul_self⟩
      isUnit_det_sMatrix := fun _ _ hI => isUnit_det_gradedSMatrix hI }
  neutralGaussSum_eq hI := (neutralGaussSum_eq hI true).trans (neutralGaussSum_eq hI false).symm

/-- **Its canonical rank is `-2`.** -/
theorem canonicalRank_eq (h : IsAnomalyFree lines) : h.canonicalRank = -2 := by
  obtain ⟨n, I, hI⟩ := h.isModularGraded.isFusionGraded.exists_representativeSet
  exact (h.neutralGaussSum_eq_canonicalRank (hI.isRepresentativeSimples 1) true).symm.trans
    (neutralGaussSum_eq (hI.isRepresentativeSimples 1) true)

end FurtherTheory.SignedToric

end
