import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedVecG
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily

/-!
# The Gauss sums of graded vector spaces

* `FurtherTheory.neutralGaussSum_vecG`: the Gauss sums of vector spaces graded by an abelian group,
  with the braiding scalars `c(a, b)`, are the sums of the `c(a, a)` and of their inverses over the
  elements of degree `1`.
-/

universe w w' u

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG DefectTQFT groupCohomology
  groupCohomology.mulAbelianCocycles₃
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim)

variable {k : Type w} [Field k] {A : Type u} [CommGroup A] (ζ : mulAbelianCocycles₃ A kˣ)
  {Z : Type w'} [CommGroup Z] (φ : A →* Z)

/-- The simple objects of a representative set have dimension `1`. -/
theorem scalarDim_vecG {z : Z} {n : ℕ} {I : Fin n → VecG k (toCocycle ζ)}
    (hI : (gradingOfHom (k := k) (ω := toCocycle ζ) φ).IsRepresentativeSimples k z I) (i : Fin n) :
    scalarDim k (I i) = 1 := by
  obtain ⟨e, he⟩ := exists_equiv_fibre φ z hI
  obtain ⟨⟨a, ha⟩, -⟩ := he i
  have : Unique (I i).ι := ⟨⟨a⟩, ha⟩
  rw [VecG.scalarDim_eq, Fintype.card_unique, Nat.cast_one]

/-- The traces of the self-braiding of a line and of its inverse. -/
theorem scalarTrace_trivialBraiding_vecG (X : VecG k (toCocycle ζ))
    (hX : (crossedOfHom ζ φ).grading.component 1 X) (a : X.ι) (ha : ∀ b, b = a) :
    scalarTrace k ((crossedOfHom ζ φ).trivialBraiding X hX X).hom = ζ.1.2 (X.deg a) (X.deg a) ∧
      scalarTrace k ((crossedOfHom ζ φ).trivialBraiding X hX X).inv =
        ((ζ.1.2 (X.deg a) (X.deg a))⁻¹ : kˣ) := by
  have hb : ((crossedOfHom ζ φ).trivialBraiding X hX X).hom = (β_ X X).hom := by
    have hu : ((crossedOfHom ζ φ).action.unitIso.hom.app X : X ⟶ X) = 𝟙 X :=
      BraidedGCrossed.ofBraided_unitIso_hom_app (gradingOfHom φ) _ X
    rw [BraidedGCrossed.trivialBraiding_hom, hu]
    change (β_ X X).hom ≫ 𝟙 X ▷ X = _
    rw [id_whiskerRight, Category.comp_id]
  have hb' : ((crossedOfHom ζ φ).trivialBraiding X hX X).inv = (β_ X X).inv := by
    rw [← cancel_epi ((crossedOfHom ζ φ).trivialBraiding X hX X).hom, Iso.hom_inv_id, hb,
      Iso.hom_inv_id]
  have hs : ∀ p : X.ι × X.ι, p = (a, a) := fun p => Prod.ext (ha _) (ha _)
  rw [hb, hb', VecG.scalarTrace_eq, VecG.scalarTrace_eq, Matrix.trace, Matrix.trace]
  constructor
  · refine (Fintype.sum_eq_single (a, a) fun p hp => absurd (hs p) hp).trans ?_
    rw [Matrix.diag_apply, mat_braiding_hom]
    exact if_pos rfl
  · refine (Fintype.sum_eq_single (a, a) fun p hp => absurd (hs p) hp).trans ?_
    rw [Matrix.diag_apply, braiding_inv_eq, mat_mono_apply]
    exact if_pos rfl

/-- **The Gauss sums of graded vector spaces.** -/
theorem neutralGaussSum_vecG {n : ℕ} {I : Fin n → VecG k (toCocycle ζ)}
    (hI : (crossedOfHom ζ φ).grading.IsRepresentativeSimples k 1 I)
    [Fintype {g : A // φ g = 1}] :
    neutralGaussSum (crossedOfHom ζ φ) I hI.mem true =
        ∑ a : {g : A // φ g = 1}, (ζ.1.2 a.1 a.1 : k) ∧
      neutralGaussSum (crossedOfHom ζ φ) I hI.mem false =
        ∑ a : {g : A // φ g = 1}, (((ζ.1.2 a.1 a.1)⁻¹ : kˣ) : k) := by
  obtain ⟨e, he⟩ := exists_equiv_fibre φ 1 hI
  constructor
  · rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨⟨a, ha⟩, hd⟩ := he i
    rw [scalarDim_vecG ζ φ hI, one_mul, cond_true,
      (scalarTrace_trivialBraiding_vecG ζ φ _ _ a ha).1, hd]
  · rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨⟨a, ha⟩, hd⟩ := he i
    rw [scalarDim_vecG ζ φ hI, one_mul, cond_false,
      (scalarTrace_trivialBraiding_vecG ζ φ _ _ a ha).2, hd]

/-- With the trivial grading all elements have degree `1`. -/
theorem sum_degree_one [Fintype A] [Fintype {g : A // (1 : A →* Unit) g = 1}] (f : A → k) :
    ∑ a : {g : A // (1 : A →* Unit) g = 1}, f a.1 = ∑ a, f a :=
  Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun _ => rfl) _ _ fun _ => rfl

end FurtherTheory
