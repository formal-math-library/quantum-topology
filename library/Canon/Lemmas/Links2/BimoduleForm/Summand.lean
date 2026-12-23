import Canon.Published2.BimoduleForm.Adjoint
import Canon.Published2.BimoduleForm.Frame

/-!
# The inner product of a direct summand

Let `Y` be a direct summand of a bimodule `X` with an inner product, by maps `i : Y ⟶ X` and
`p : X ⟶ Y`, for which the projection `i ∘ p` of `X` onto the summand is self-adjoint.  The images
under `p` of a frame of `X` are a frame of `Y` for the restricted inner product.
-/

open CategoryTheory TensorProduct MulOpposite Subfactor

universe u

namespace Published2.BimoduleForm

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}
  (φ : BimodPairing X) {i : Y ⟶ X} {p : X ⟶ Y}

/-- The images of a frame under a self-adjoint projection are a frame of the summand. -/
theorem sum_smul_summand (hi : i ≫ p = 𝟙 Y) (hp : adjoint φ φ (p ≫ i) = p ≫ i) {ι : Type*} [Fintype ι]
    {u : ι → X} (hu : IsFrame φ u) (y : Y) :
    ∑ j, ((1 : A) ⊗ₜ[ℂ] op (φ (i.hom (p.hom (u j))) (i.hom y))) • p.hom (u j) = y := by
  have hiy : ∀ y, p.hom (i.hom y) = y := fun y => congrArg (fun f => f.hom y) hi
  have hself : ∀ x x', φ (i.hom (p.hom x)) x' = φ x (i.hom (p.hom x')) := fun x x' => by
    have := (existsUnique_adjoint φ φ (p ≫ i)).choose_spec.1 x x'
    rw [← adjoint, hp] at this
    exact this
  simp only [hself, hiy, ← map_smul, ← map_sum]
  rw [hu, hiy]

/-- The restriction of an inner product to a direct summand has the laws of an inner product. -/
theorem isBimodPairing_summand (hi : i ≫ p = 𝟙 Y) (hp : adjoint φ φ (p ≫ i) = p ≫ i) :
    IsBimodPairing Y fun y y' => φ (i.hom y) (i.hom y') := by
  obtain ⟨ι, _, u, hu⟩ := exists_frame φ
  exact ⟨fun x y z => (congrArg (φ (i.hom x)) (map_add i.hom y z)).trans (map_add_right φ _ _ _),
    fun x y a => (congrArg (φ (i.hom x)) (map_smul i.hom _ y)).trans (φ.2.2.1 _ _ a),
    fun _ _ => star_apply φ _ _,
    fun a x y => (congrArg (fun z => φ z (i.hom y)) (map_smul i.hom _ x)).trans
      ((φ.2.2.2.2.1 a _ _).trans (congrArg (φ (i.hom x)) (map_smul i.hom _ y).symm)),
    ι, inferInstance, fun j => p.hom (u j), sum_smul_summand φ hi hp hu⟩

end Published2.BimoduleForm
