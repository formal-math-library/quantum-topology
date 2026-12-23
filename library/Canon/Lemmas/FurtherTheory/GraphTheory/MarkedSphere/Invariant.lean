/-
The surgery invariant of the product of a marked sphere with the circle.
-/
import Canon.Lemmas.CGP.Keychain.Deformation
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.LoopSum
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Loops
import Canon.Lemmas.Semisimple.Fusion
import Canon.ReshetikhinTuraev.GraphTQFT

/-!
# The invariant of the product of a marked sphere with the circle

For a modular category, `S² × S¹` with the circles over three marked points with the colours `X`,
`Y`, `Z` and the signs `+`, `+`, `-` is the surgery on the round circle with framing `0`, and its
invariant is the dimension of `Hom(Z, X ⊗ Y)`.

## Main results

* `FurtherTheory.GraphTheory.MarkedSphere.isSurgeryPresentation_drawing`
* `FurtherTheory.GraphTheory.MarkedSphere.isGraphInvariant_drawing`
-/

open scoped Manifold
open CategoryTheory MonoidalCategory TensorCat RibbonGraphB CGP.Keychain ReshetikhinTuraev

noncomputable section

universe w v u

namespace FurtherTheory.GraphTheory.MarkedSphere

section Presentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The round circle with the three loops is a surgery presentation of `S² × S¹` with the circles
over the marked points. -/
theorem isSurgeryPresentation_drawing (U : C) (A : Fin 3 → C) :
    CGP.IsSurgeryPresentation CGP.Keychain.tube surgeryMap (diagram U A)
      (fun _ : Fin 1 => (0 : Fin 4)) (drawing A).graph :=
  ⟨isSurgeryMap_surgeryMap, Function.injective_of_subsingleton _,
    fun i => ⟨rfl, rfl, by rw [Subsingleton.elim i 0]; exact isAnnulusOf_diagram U A⟩,
    ((drawing A).figure_graph).trans (congrArg (Figure.image (𝓡∂ 3) (surgeryMap ∘ CGP.sphereChart))
      (Diagram.figure_ofLoops_tail loops.isLoopSystem
        (Fin.cons (α := fun _ : Fin 4 => C) U A)).symm)⟩

/-- The round circle with the three loops is presented by the closure of a strand with three loops
around it, the last of which runs the other way. -/
theorem isPresentedBy_diagram (U : C) (A : Fin 3 → C) :
    (diagram U A).IsPresentedBy (RibbonDiagramB.HopfRing.threeLinks U A).closure := by
  obtain ⟨δ₀, hδ₀, hlinks⟩ := RibbonDiagramB.HopfRing.exists_isPresentedBy_threeLinks
    (C := C) (θ := loopAngle)
    (fun a b h => by fin_cases a <;> fin_cases b <;> simp [loopAngle] at h ⊢ <;> norm_num)
    (fun j k => by fin_cases j <;> fin_cases k <;> simp [loopAngle] <;> norm_num)
  have hδ : 0 < min δ₀ (1 / 8) := lt_min hδ₀ (by norm_num)
  have hδ' : min δ₀ (1 / 8) < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨h, E, hE, hdef⟩ := hlinks (min δ₀ (1 / 8)) ⟨hδ, min_le_left _ _⟩ U A
  exact ⟨E, hE, Relation.EqvGen.trans _ _ _ hdef (Relation.EqvGen.symm _ _
    (loops.isDeformableTo_meridians hδ hδ' (μ := fun _ => 1) (fun _ => one_ne_zero) _))⟩

end Presentation

section Invariant

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable (k) in
/-- Morphisms from the unit to `W ⊗ Zᘁ` are those from `Z` to `W`. -/
theorem finrank_unit_hom_tensor_rightDual [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] (W Z : C) :
    Module.finrank k (𝟙_ C ⟶ W ⊗ (Zᘁ : C)) = Module.finrank k (Z ⟶ W) :=
  ((Semisimple.tensorRightHomLinearEquiv (k := k) (𝟙_ C) Z Zᘁ W).symm.trans
    (Linear.homCongr k (λ_ Z) (Iso.refl W))).finrank_eq

variable [IsAlgClosed k] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The invariant of the product.**  `S² × S¹` with the circles over the three marked points has
the dimension of `Hom(Z, X ⊗ Y)` as its invariant. -/
theorem isGraphInvariant_drawing (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0) (A : Fin 3 → C) :
    IsGraphInvariant k θ D (drawing A).graph 0 (Module.finrank k (A 2 ⟶ A 0 ⊗ A 1) : k) := by
  have := hθ.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := hθ.2.1
  let : Fintype (SimpleClass C) := Fintype.ofFinite _
  set W : C := (A 0 ⊗ A 1) ⊗ ((A 2)ᘁ : C)
  refine ⟨⟨hθ, hS⟩, hD, inferInstance, 1, _, CGP.Keychain.tube, surgeryMap, diagram (𝟙_ C) A,
    fun _ => (0 : Fin 4), fun col => endScalar k (sPairing θ (col 0).out W),
    isSurgeryPresentation_drawing _ A,
    fun col => ⟨diagram (col 0).out A, _, ?_, isPresentedBy_diagram _ A, ?_⟩, ?_⟩
  · rw [funext fun j => congrArg (fun c => (col c).out) (Subsingleton.elim j 0)]
    exact Diagram.isRecolouring_ofLoops_cons loops.isLoopSystem _ _ A
  · rw [eval_closure_threeLinks k hθ.1.2]
    exact (endScalar_smul_id_eq hθ.1.1.unit_end _).symm
  have hlink : ((CGP.roundLink.linkingMatrix fun j =>
      (CGP.Keychain.tube.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)) =
      Matrix.diagonal fun _ => (0 : ℝ) := Matrix.ext fun i j => by
    simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Knot.Link.linkingMatrix,
      CGP.Keychain.sphereLinkingNumber_corePair_tube]
  have hsum : ∑ col : Fin 1 → SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
      endScalar k (sPairing θ (col 0).out W) =
        D ^ 2 * (Module.finrank k (A 2 ⟶ A 0 ⊗ A 1) : k) := by
    rw [hD, ← finrank_unit_hom_tensor_rightDual k, ← sum_dim_mul_sPairing k hθ]
    exact Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun col => by rw [Fin.prod_univ_one]; rfl
  rw [anomalyFactor, zpow_zero, one_mul, hsum, hlink, surgeryFactor, Matrix.signature,
    Matrix.posInertia_diagonal, Matrix.negInertia_diagonal]
  simp
  field_simp

end Invariant

end FurtherTheory.GraphTheory.MarkedSphere

end
