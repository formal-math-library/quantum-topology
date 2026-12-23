/-
The pipe functor is adjoint to forgetting on both sides.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Semisimple
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Adjoint
import Canon.Lemmas.FurtherTheory.Orbifold.Pipe.Adjunction
import Canon.Lemmas.FurtherTheory.TraceAdjoint
import Canon.Lemmas.TensorCat.RibbonTracePairing

/-!
# The pipe functor

The pipes around the objects of `C` form a functor `C ⥤ C_A`, right adjoint to the functor that
forgets the bimodule and the crossings.  In a fusion category the trace `tr (f ω²)` of `C_A`, with
`ω` the two actions of `ψ`, pairs the morphisms of `C_A` without kernel, so the same functor is
left adjoint too.

## Main definitions

* `FurtherTheory.Orbifold.pipeFunctor D`: the functor of the pipes.
* `FurtherTheory.Orbifold.forgetPipeAdjunction D`: it is right adjoint to forgetting.

## Main results

* `FurtherTheory.Orbifold.isNondegenerateTrace_weightedForm`: the weighted trace of `C_A`.
* `FurtherTheory.Orbifold.nonempty_pipe_forget`: the pipe functor is left adjoint to forgetting.
-/

universe w v u

noncomputable section

namespace FurtherTheory.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Forgetting the bimodule and the crossings is additive. -/
theorem additive_forget : (forget D).Additive where
  map_add := rfl

/-- Forgetting the bimodule and the crossings is linear. -/
theorem linear_forget : (forget D).Linear k where
  map_smul _ _ := rfl

section Functor

variable [IsIdempotentComplete C]

/-- The functor that sends an object of `C` to the pipe around it. -/
def pipeFunctor : C ⥤ D.CrossingObject :=
  Adjunction.rightAdjointOfEquiv (F := forget D)
    (fun X S => (pipeHomEquiv D S X).symm.toEquiv) fun X' X S f g =>
      (pipeHomEquiv D S X').symm_apply_eq.2 (by
        rw [pipeHomEquiv_naturality]
        exact congrArg (f.1 ≫ ·) ((pipeHomEquiv D S X).apply_symm_apply g).symm)

/-- The pipe functor is right adjoint to forgetting. -/
def forgetPipeAdjunction : forget D ⊣ pipeFunctor D :=
  Adjunction.adjunctionOfEquivRight _ _

end Functor

variable {D}

/-- The weight of an object has a left inverse. -/
theorem exists_comp_weightSq (X : D.CrossingObject) : ∃ w : X.X ⟶ X.X, w ≫ X.weightSq = 𝟙 X.X := by
  have hb := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  refine ⟨actRightBy X.bimodule.actRight (D.psi.inv ≫ D.psi.inv) ≫
    actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv), ?_⟩
  simp only [weightSq, Category.assoc]
  rw [reassoc_of% actLeftBy_comp X.bimodule.mul_actLeft _ hb.mul_right]
  simp [actLeftBy_id X.bimodule.one_actLeft,
    actRightBy_comp X.bimodule.actRight_mul _ hb.mul_left, actRightBy_id X.bimodule.actRight_one]

variable [TensorCat.IsFusion k C]

/-- The scalar of the trace of an endomorphism, as a linear form. -/
def traceForm (θ : 𝟭 C ≅ 𝟭 C) (X : C) : (X ⟶ X) →ₗ[k] k where
  toFun f := TensorCat.endScalar k (TensorCat.ribbonTrace θ f)
  map_add' f g := by
    rw [TensorCat.ribbonTrace_add, TensorCat.endScalar_add TensorCat.IsFusion.unit_end]
  map_smul' c f := by
    rw [TensorCat.ribbonTrace_smul, TensorCat.endScalar_smul TensorCat.IsFusion.unit_end]
    rfl

/-- The trace form vanishes only where the trace does. -/
theorem traceForm_eq_zero {θ : 𝟭 C ≅ 𝟭 C} {X : C} {f : X ⟶ X} :
    traceForm (k := k) θ X f = 0 ↔ TensorCat.ribbonTrace θ f = 0 :=
  TensorCat.endScalar_eq_zero_iff TensorCat.IsFusion.unit_end _

variable [IsAlgClosed k]

/-- The trace of a fusion category is nondegenerate. -/
theorem isNondegenerateTrace_traceForm (θ : 𝟭 C ≅ 𝟭 C) :
    IsNondegenerateTrace (traceForm (k := k) θ) where
  comm f g := congrArg (TensorCat.endScalar k) (TensorCat.ribbonTrace_comm θ f g)
  eq_zero h := by
    by_contra hf
    obtain ⟨g, hg⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero k θ hf
    exact hg (traceForm_eq_zero.1 (h g))

variable (D) in
/-- The trace of `C_A` with the weights of `ψ`. -/
def weightedForm (X : D.CrossingObject) : (X ⟶ X) →ₗ[k] k where
  toFun f := traceForm θ X.X (f.1 ≫ X.weightSq)
  map_add' f g := by
    rw [← map_add, ← Preadditive.add_comp]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul, ← Linear.smul_comp]
    rfl

/-- The weighted trace of `C_A` is nondegenerate. -/
theorem isNondegenerateTrace_weightedForm : IsNondegenerateTrace (weightedForm (k := k) D) where
  comm {X Y} f g := by
    change traceForm θ X.X ((f.1 ≫ g.1) ≫ X.weightSq) = traceForm θ Y.X ((g.1 ≫ f.1) ≫ Y.weightSq)
    rw [Category.assoc, (isNondegenerateTrace_traceForm θ).comm, Category.assoc, Category.assoc,
      weightSq_naturality X f]
  eq_zero {X Y f} h := by
    refine Subtype.ext ((isNondegenerateTrace_traceForm (k := k) θ).eq_zero fun q => ?_)
    obtain ⟨w, hw⟩ := exists_comp_weightSq X
    have e : f ≫ averageMap (q ≫ w) = averageMap (f.1 ≫ q ≫ w) := by
      have n := averageMap_naturality f (q ≫ w) (𝟙 X)
      rw [Category.comp_id] at n
      exact n.symm.trans (congrArg (fun z => averageMap (f.1 ≫ z)) (Category.comp_id _))
    have e' := (traceForm_eq_zero (k := k)).1 (h (averageMap (q ≫ w)))
    rw [e, ribbonTrace_averageMap, Category.assoc, Category.assoc, hw, Category.comp_id] at e'
    exact traceForm_eq_zero.2 e'

variable (D) in
/-- **The pipe functor is left adjoint to forgetting.** -/
theorem nonempty_pipe_forget [IsIdempotentComplete C] : Nonempty (pipeFunctor D ⊣ forget D) :=
  have := additive_forget D
  have := linear_forget D
  nonempty_adjunction_of_trace (forgetPipeAdjunction D) (isNondegenerateTrace_traceForm θ)
    (isNondegenerateTrace_weightedForm (D := D))
    (fun X Y => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y) finite_hom

end FurtherTheory.Orbifold

end
