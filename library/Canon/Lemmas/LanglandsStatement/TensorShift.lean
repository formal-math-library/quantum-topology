import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Canon.Lemmas.LanglandsStatement.TensorWith
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit

/-!
# A shift is the tensor product with the shifted unit

In a stable category of sheaves whose tensor product preserves colimits in each variable, the
functor `F ↦ Q F ⊗ 1[n]` is the shift by `n` of `Q` in the category of functors.

## Main results

* `LanglandsStatement.IsTensorWith.isShift`: the shift of a functor.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}
  {Q T : X ⟶ Prestack.QCoh Z} {e w : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- **Tensoring with the shifted unit is the shift.** -/
theorem IsTensorWith.isShift (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    (hC : IsStableCategory (Prestack.QCoh Z : SSet.{u + 1}))
    (hten : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (Prestack.qcohProj Z))
    (he : IsUnitVertex (Prestack.qcohProj Z) e.1) {n : ℤ}
    (hw : IsShift (Prestack.QCoh Z : SSet.{u + 1}) n e w) (hT : IsTensorWith w Q T) :
    IsShift ((ihom X).obj (Prestack.QCoh Z : SSet.{u + 1})) n
      (homVertexEquiv _ _ Q) (homVertexEquiv _ _ T) := by
  have hq := hZ.isCoCartesianFibration
  have := hq.1
  have := hC.quasicategory
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, -⟩ := id hT
  have hG : ∀ i, IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho.{u + 1} 2 i) (![G₀, G₁] i) :=
    fun i => by fin_cases i <;> assumption
  obtain ⟨W₀, hW₀⟩ := hZ.exists_family_of_members hG
    ![fst X (Prestack.QCoh Z : SSet.{u + 1}) ≫ Q, snd X (Prestack.QCoh Z : SSet.{u + 1})]
  let Φ := MonoidalClosed.curry (W₀ ≫ F)
  let σ := fun v : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ =>
    lift (𝟙 X) (SSet.const v) ≫ W₀ ≫ F
  have hσ : ∀ v, IsTensorWith v Q (σ v) := fun v => by
    refine ⟨lift (𝟙 X) (SSet.const v) ≫ W₀, F, G₀, G₁, hF, hG₀, hG₁, ?_, ?_, ?_⟩
    · simpa using (hW₀ 0).comp_left (lift (𝟙 X) (SSet.const v))
    · simpa using (hW₀ 1).comp_left (lift (𝟙 X) (SSet.const v))
    · exact areNaturallyEquivalent_refl _
  have hΦv : ∀ v, Φ.app _ v = homVertexEquiv _ _ (σ v) := fun v =>
    (Equiv.symm_apply_eq _).1 (homVertexEquiv_symm_app_curry (W₀ ≫ F) v)
  have hpres : ∀ z, SSet.PreservesSmallColimits.{u}
      (Φ ≫ SSet.evalAt (Prestack.QCoh Z : SSet.{u + 1}) z) := fun z => by
    refine (preservesSmallColimits_iff _).2 fun K hK => ?_
    rw [SSet.curry_comp_evalAt]
    refine ((isCompatibleWithColimitsOfShape_id_iff K _).1 (hten K hK)).2 2 1
      (fun _ => Q.app _ z) _ ⟨![G₀, G₁], F, lift (SSet.const z) (𝟙 _) ≫ W₀, hG, hF,
        (Category.assoc _ _ _).symm, ?_, fun j => ?_⟩
    · simpa using (hW₀ 1).comp_left (lift (SSet.const z) (𝟙 _))
    · obtain ⟨j, hj⟩ := j
      obtain rfl : j = 0 := by omega
      simpa [const_comp] using (hW₀ 0).comp_left (lift (SSet.const z) (𝟙 _))
  have hsusp : ∀ a b, InfinityCat.IsSuspension (Prestack.QCoh Z : SSet.{u + 1}) a b →
      InfinityCat.IsSuspension ((ihom X).obj (Prestack.QCoh Z : SSet.{u + 1})) (Φ.app _ a) (Φ.app _ b) :=
    fun a b h => isSuspension_map_ihom hC
      (fun z => (preservesSmallColimits_iff _).1 (hpres z) _ fun m => by
        have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
        exact Countable.toSmall _)
      (fun z _ hv => isZeroVertex_app_of_preservesSmallColimits (hpres z) hC.exists_zero hv) h
  have h := hw.map hsusp
  rw [hΦv, hΦv] at h
  exact h.of_iso (isStableCategory_ihom X hC)
    (areNaturallyEquivalent_iff_vertexIso.1 ((hσ e).unit hZ he)).some
    (areNaturallyEquivalent_iff_vertexIso.1
      ((hσ w).unique hZ hT (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _))).some

end LanglandsStatement

end
