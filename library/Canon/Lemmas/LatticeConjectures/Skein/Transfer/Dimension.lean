import Canon.Lemmas.LatticeConjectures.Skein.Loop.Units
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Dimensions in a category with coordinates

In a premodular category with the coordinates of a braided fusion theory the dimension of the
object of a label is the quantum dimension of the label: the trace of the identity is the cup of
a pair followed by the quantum dimension times the cap of the same pair.

## Main results

* `LatticeConjectures.Skein.ribbonDim_eq_qdim`, `LatticeConjectures.Skein.ribbonScalarDim_eq_qdim`.
* `LatticeConjectures.Skein.exists_ribbonScalarDim_eq_qdim`: every simple object.
* `LatticeConjectures.Skein.sum_ribbonScalarDim_sq_ne_zero`: the dimension of the category.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace LatticeConjectures.Skein

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- **The dimension of a label is its quantum dimension.** -/
theorem ribbonDim_eq_qdim (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S) (a : M) :
    ribbonDim θ (S a) = (T.qdim a : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨σ⟩ := exists_splittings hC hS
  have hone := Coordinates.nonempty_vacuum_iso hS
  obtain ⟨ν⟩ := σ.exists_vacuum hone
  obtain ⟨j, hη, -, he⟩ := ν.exists_rightDual_iso (T.cup a) (T.cupRev a)
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp, hη, he,
    Category.assoc, whiskerLeft_hom_inv_assoc, Linear.comp_smul, ν.pairCup_pairCap]

/-- The dimension of a label, as a scalar, is its quantum dimension. -/
theorem ribbonScalarDim_eq_qdim (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S) (a : M) :
    ribbonScalarDim ℂ θ (S a) = (T.qdim a : ℂ) := by
  have := hC.1
  rw [ribbonScalarDim, ribbonDim_eq_qdim hC hS]
  exact endScalar_smul_id ℂ
    (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := ℂ) (C := C))) _

/-- The dimension of any simple object is the quantum dimension of its label. -/
theorem exists_ribbonScalarDim_eq_qdim (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (X : C) [Simple X] : ∃ a, Nonempty (X ≅ S a) ∧ ribbonScalarDim ℂ θ X = (T.qdim a : ℂ) := by
  obtain ⟨a, ⟨e⟩⟩ := Coordinates.exists_label_iso hS X inferInstance
  exact ⟨a, ⟨e⟩, (ribbonScalarDim_eq_of_iso ℂ θ e).trans (ribbonScalarDim_eq_qdim hC hS a)⟩

/-- The dimension of the category is a sum of positive squares, so it does not vanish. -/
theorem sum_ribbonScalarDim_sq_ne_zero [Fintype (SimpleClass C)] (hC : IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) :
    (∑ i : SimpleClass C, ribbonScalarDim ℂ θ i.out ^ 2) ≠ 0 := by
  have h : ∀ i : SimpleClass C, ∃ a, ribbonScalarDim ℂ θ i.out = (T.qdim a : ℂ) := fun i =>
    have := SimpleClass.simple_out i
    (exists_ribbonScalarDim_eq_qdim hC hS i.out).imp fun a h => h.2
  choose a ha using h
  have := hC.1
  simp only [ha, ← Complex.ofReal_pow, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
  exact (Finset.sum_pos (fun i _ => pow_pos (T.qdim_pos (a i)) 2)
    ⟨SimpleClass.unit ℂ C, Finset.mem_univ _⟩).ne'

end LatticeConjectures.Skein
