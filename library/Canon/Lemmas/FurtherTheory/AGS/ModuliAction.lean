import Canon.Lemmas.FurtherTheory.AGS.InducedComparison
import Canon.Lemmas.FurtherTheory.AGS.LoopAlgebraAction
import Canon.Lemmas.Supplements.AGS.ModuliProjection

/-!
# Moduli projections and the action on the loop algebra

Without marked points the element that cuts out the moduli algebra is the sum of the q-traces of
`κ` times the monodromy around the cilium.  The action of the mapping classes on the loop algebra
carries monodromies to those of the images.

## Main results

* `DefectTQFT.AGS.isModuliProjection_iff`: moduli projections without marked points.
* `DefectTQFT.AGS.isMonodromyEndomorphism_loopAction`: the action on the loop algebra.
* `DefectTQFT.AGS.quantumCharacter_loopAction`, `DefectTQFT.AGS.quantumTrace_loopAction`: the action
  on quantum characters and on q-traces.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace DefectTQFT.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} {g m : ℕ}

/-- Without marked points the element that cuts out the moduli algebra is the sum of the q-traces
of `κ` times the monodromy around the cilium. -/
theorem isModuliProjection_iff [Linear ℂ C] {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
    {π : (𝟙_ C ⟶ (_root_.AGS.graphAlgebra F g).X) →ₗ[ℂ] 𝔸} :
    IsModuliProjection ℂ θ F g Fin.elim0 π ↔ TensorCat.IsModular ℂ θ ∧
      ∃ (κ : 𝟭 C ≅ 𝟭 C) (M : _root_.AGS.Monodromy (_root_.AGS.graphAlgebra F g).X),
        κ ≪≫ κ = θ.symm ∧ _root_.AGS.IsBoundaryMonodromy κ F g 0 M ∧
          _root_.AGS.IsCornerMap ℂ
            (_root_.AGS.traceProjection ℂ θ (_root_.AGS.Monodromy.scale κ 1 M)) π := by
  constructor
  · rintro ⟨h, -, κ, M, hκ, hM, hπ, -⟩
    exact ⟨h, κ, M, hκ, hM, _root_.AGS.flatnessProjection_eq_traceProjection ℂ hκ M ▸ hπ⟩
  · rintro ⟨h, κ, M, hκ, hM, hπ⟩
    rw [← _root_.AGS.flatnessProjection_eq_traceProjection ℂ hκ] at hπ
    exact Supplements.AGS.isModuliProjection h hκ hM hπ

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C]

/-- An element of the mapping class group without the disc carries the monodromy of every element of
the fundamental group to that of its image. -/
theorem isMonodromyEndomorphism_loopAction (hθ : TensorCat.IsModular k θ) (ρ : boundaryMod g m) :
    FurtherTheory.AGS.IsMonodromyEndomorphism θ (_root_.AGS.graphPattern g m) F ρ.1.toMonoidHom
      (loopAction hθ F g m ρ).hom :=
  (existsUnique_loopAction hθ F g m).choose_spec.1 ρ

/-- It carries the quantum character of the monodromy of an element to that of its image. -/
theorem quantumCharacter_loopAction (hθ : TensorCat.IsModular k θ) (ρ : boundaryMod g m)
    {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) {w : FreeGroup (Fin (2 * g + m))}
    {M M' : _root_.AGS.Monodromy (_root_.AGS.graphAlgebra F g m).X}
    (hM : FurtherTheory.AGS.IsPathMonodromy κ (_root_.AGS.graphPattern g m) F w M)
    (hM' : FurtherTheory.AGS.IsPathMonodromy κ (_root_.AGS.graphPattern g m) F (ρ.1 w) M') (V : C) :
    _root_.AGS.quantumCharacter κ M V ≫ (loopAction hθ F g m ρ).hom.hom =
      _root_.AGS.quantumCharacter κ M' V := by
  have h := (isMonodromyEndomorphism_loopAction (F := F) hθ ρ).root hκ
    (M' := fun v => _root_.AGS.Monodromy.scale κ (turnSum (_root_.AGS.graphPattern g m) v.toWord)
      (FreeGroup.lift (FurtherTheory.AGS.loopUnit κ (_root_.AGS.graphPattern g m) F) v).1)
    (fun v => ⟨hM.1, rfl⟩) w
  rw [hM.2, hM'.2]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (FurtherTheory.AGS.scale_comp κ 1 _ _ V).trans
    (congrFun (congrArg (_root_.AGS.Monodromy.scale κ 1) (funext h)) V)

/-- Without marked points it carries the q-trace of the holonomy of an element to that of its
image. -/
theorem quantumTrace_loopAction (hθ : TensorCat.IsModular k θ) (ρ : boundaryMod g 0)
    {w : FreeGroup (Fin (2 * g))} {M M' : _root_.AGS.Monodromy (_root_.AGS.graphAlgebra F g).X}
    (hM : IsCurveMonodromy θ (standardPattern g) F w M)
    (hM' : IsCurveMonodromy θ (standardPattern g) F (ρ.1 w) M') (V : C) :
    _root_.AGS.quantumTrace θ M V ≫ (loopAction hθ F g 0 ρ).hom.hom =
      _root_.AGS.quantumTrace θ M' V := by
  obtain ⟨N, hN, hN'⟩ := isInducedEndomorphism_iff.1
    ((FurtherTheory.AGS.isMonodromyEndomorphism_iff θ ρ.1 ρ.2.1 _).1
      (isMonodromyEndomorphism_loopAction (F := F) hθ ρ)).2.2 w
  obtain rfl := FurtherTheory.AGS.isCurveMonodromy_unique hM hN
  obtain rfl := FurtherTheory.AGS.isCurveMonodromy_unique hM' hN'
  exact Category.assoc _ _ _

end DefectTQFT.AGS
