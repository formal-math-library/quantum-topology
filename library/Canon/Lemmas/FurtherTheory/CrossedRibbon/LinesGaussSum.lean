/-
The Gauss sums of the lines of a group.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Lines
import Canon.Lemmas.TensorCat.PointedSkelGCrossed

/-!
# The Gauss sums of the lines of a group

The lines labelled by a group, graded along a homomorphism, with crossing scalars `c` and the
pivotal structure of a character `χ`.

## Main result

* `FurtherTheory.neutralGaussSum_lines`: the sums `Δ₊` and `Δ₋` over the kernel of the grading.
-/

universe w w' u

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
  (hP : ∀ a b : A, Φ (d a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (χ : A →* kˣ)

/-- **The Gauss sums of the lines**: the crossing scalars `c(a, a)`, or their inverses, each with the
cube of the dimension `χ(a)⁻¹`, which is a sign in a ribbon category. -/
theorem neutralGaussSum_lines [Fintype {a : A // d a = 1}] {n : ℕ} {I : Fin n → PointedSkel k A}
    (hI : (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).grading.IsRepresentativeSimples k 1 I)
    (positive : Bool) :
    letI := PointedSkel.charPivotal χ
    neutralGaussSum (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃) I hI.mem positive =
      ∑ a : {a : A // d a = 1}, (((χ a.1 ^ 3)⁻¹ : kˣ) : k) *
        ((bif positive then c a.1 a.1 else (c a.1 a.1)⁻¹ : kˣ) : k) := by
  let := PointedSkel.charPivotal χ
  let S := PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃
  have hu : ∀ Y, (S.action.unitIso.hom.app Y).1 = 1 := fun Y => by
    have h := congrArg Subtype.val (S.action.map_unitIso_hom_app Y)
    have hγ : ∀ X, ((S.action.γ 1 1).hom.app X).1 = 1 := fun _ => rfl
    have hmap : ∀ {X Y : PointedSkel k A} (f : X ⟶ Y), ((S.action.F 1).map f).1 = f.1 :=
      fun {_ _} _ => rfl
    rw [hmap, NatTrans.comp_app, PointedSkel.comp_val, hγ, one_mul, GroupAction.congrIso_hom_app,
      PointedSkel.eqToHom_val] at h
    exact h
  have hb : ∀ X (hX : S.grading.component 1 X),
      (S.trivialBraiding X hX X).hom.1 = (c X.as X.as : k) := fun X hX => by
    have h0 : (S.braiding 1 X hX X).hom.1 = (c X.as X.as : k) := rfl
    simp [BraidedGCrossed.trivialBraiding_hom, h0, hu]
  have hb' : ∀ X (hX : S.grading.component 1 X),
      (S.trivialBraiding X hX X).inv.1 = ((c X.as X.as)⁻¹ : kˣ) := fun X hX => by
    have h := congrArg Subtype.val (S.trivialBraiding X hX X).hom_inv_id
    rw [PointedSkel.comp_val, hb, PointedSkel.id_val] at h
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_right h
  have hs : ∀ {X : PointedSkel k A} (f : X ⟶ X),
      PivotalCategoryB.scalarTrace k f = ((χ X.as)⁻¹ : kˣ) * f.1 := fun {X} f => by
    have h : PivotalCategoryB.leftTrace f = (((χ X.as)⁻¹ : kˣ) * f.1) • 𝟙 _ :=
      PointedSkel.hom_ext (by
        rw [PointedSkel.leftTrace_val, PointedSkel.charPivotal_inv_val, PointedSkel.smul_val,
          PointedSkel.id_val, mul_one])
    rw [PivotalCategoryB.scalarTrace, h, endScalar_smul_id k (PointedSkel.id_ne_zero _)]
  obtain ⟨e, he⟩ := exists_equiv_fibre_lines hI
  rw [neutralGaussSum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : PivotalCategoryB.scalarDim k (I i) = ((χ (I i).as)⁻¹ : kˣ) :=
    (hs (𝟙 (I i))).trans (mul_one _)
  rw [h₁, hs, PointedSkel.tensorObj_as, ← he i]
  have h₂ : (bif positive then (S.trivialBraiding (I i) (hI.mem i) (I i)).hom
      else (S.trivialBraiding (I i) (hI.mem i) (I i)).inv).1 =
        ((bif positive then c (I i).as (I i).as else (c (I i).as (I i).as)⁻¹ : kˣ) : k) := by
    cases positive
    exacts [hb' _ _, hb _ _]
  rw [h₂, map_mul, mul_inv, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  ring

end FurtherTheory

end
