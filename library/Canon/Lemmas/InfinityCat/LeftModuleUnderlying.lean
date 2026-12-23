import Canon.Lemmas.InfinityCat.LeftModuleFamilyLift
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows
import Canon.Lemmas.InfinityCat.NervePairArrow

/-!
# The underlying object of a left module in a module, over the two bases

The value at `[0]` of the family of a left module in a module `(s, r)` lies over its set, but its
image in `q` is only linked to the object of `q` of the module by the edge that forgets the steps,
which is an equivalence at `[0]`.  The end of a coCartesian lift of that edge from the value is
the underlying object, as a map over both bases (Lurie, *Higher algebra*, Corollary 4.2.3.2).

## Main definitions and results

* `InfinityCat.leftModuleFamily.valueAtZero`, `InfinityCat.leftModuleFamily.coefficientHomotopy`.
* `InfinityCat.leftModuleFamily.IsUnderlyingFunctor`: the underlying object as a map over both
  bases.
* `InfinityCat.leftModuleFamily.exists_underlyingFunctor`: there is one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry uncurry_natural_left uncurry_natural_right)

namespace InfinityCat

variable {C D E : Type u} [Category.{0} C] [Category.{0} D] [Category.{0} E]

/-- A functor of two variables at an object of the second one. -/
theorem lift_const_nervePairMap (F : C × D ⥤ E) (d : D) :
    lift (SSet.const (nerveEquiv.symm d)) (𝟙 (nerve C)) ≫ nervePairMap F =
      nerveMap (Functor.prod' (𝟭 C) ((Functor.const C).obj d) ⋙ F) := by
  rfl

/-- The edges of a transformation of functors of two variables at an object of the second one. -/
theorem lift_const_nervePairArrow {F G : C × D ⥤ E} (α : F ⟶ G) (d : D) :
    lift (SSet.const (nerveEquiv.symm d)) (𝟙 (nerve C)) ≫ nervePairArrow α =
      transformationArrow
        (Functor.whiskerLeft (Functor.prod' (𝟭 C) ((Functor.const C).obj d)) α) := by
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg curry ?_)
  rw [← whiskerRight_nerveMap_comp_nerveHomotopy]
  rfl

/-- The edges of a transformation, read as a homotopy. -/
theorem swap_uncurry_transformationArrow {F G : C ⥤ E} (α : F ⟶ G) {K : SSet.{u}}
    (g : K ⟶ nerve C) :
    lift (snd K Δ[1]) (fst K Δ[1]) ≫ uncurry (g ≫ transformationArrow α) =
      g ▷ Δ[1] ≫ nerveHomotopy α := by
  rw [uncurry_natural_left, transformationArrow, MonoidalClosed.uncurry_curry,
    lift_whiskerLeft_assoc, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  exact congrArg (· ≫ nerveHomotopy α)
    (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- A disjoint union with a set without points does nothing. -/
theorem MarkedPos.sumMap_zero {ι : Type} (a : ι) {m n : ℕ} (f : Fin m → MarkedPos ι n)
    (g : Fin 0 → MarkedPos Unit 0) (i : Fin m) :
    MarkedPos.sumMap a f g (Fin.castAdd 0 i) = f i := by
  rw [MarkedPos.sumMap, Fin.addCases_left]
  rcases f i with _ | b | l <;> rfl

namespace MarkedFin

/-- The interval `[0]`, which has no steps. -/
abbrev noSteps : (DeltaN.{u} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => ⦋0⦌)

variable {ι : Type}

/-- Adding the steps of `[0]` does nothing. -/
theorem prod'_addSteps_zero (a : ι) :
    Functor.prod' (𝟭 (MarkedFin.{u} ι)) ((Functor.const _).obj noSteps) ⋙ addSteps a = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f =>
    heq_of_eq (funext fun (i : Fin x.card) => ?_)
  exact MarkedPos.sumMap_zero a f (cut.map (𝟙 noSteps)) i

/-- Forgetting the steps of `[0]` is the identity. -/
theorem forgetSteps_zero (x : MarkedFin.{u} ι) (a : ι) :
    (forgetSteps.{u} a).app (x, noSteps) = 𝟙 (FinPtd.of.{u} x.card) :=
  funext fun (i : Fin x.card) => by
    change (Fin.addCases (fun j => some j) (fun _ : Fin 0 => none) (Fin.castAdd 0 i) :
      Option (Fin x.card)) = some i
    rw [Fin.addCases_left]

end MarkedFin

namespace leftModuleFamily

variable {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The vertex `[0]` with each object. -/
noncomputable abbrev atZero (X : SSet.{u}) : X ⟶ NDelta.{u} 1 ⊗ X :=
  lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 X)

/-- The vertex `[0]` with each object, after a map. -/
@[reassoc]
theorem atZero_whiskerLeft {X Y : SSet.{u}} (f : X ⟶ Y) :
    atZero X ≫ (NDelta.{u} 1 ◁ f) = f ≫ atZero Y :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The value of a left module at `[0]`. -/
noncomputable def valueAtZero : leftModuleFamily q s r A ⟶ M :=
  atZero _ ≫ evaluation q s r A ≫ fst _ _

/-- The edge to the objects of `q` of a left module at `[0]`, as a homotopy. -/
noncomputable def coefficientHomotopy : leftModuleFamily q s r A ⊗ Δ[1] ⟶ V :=
  lift (snd _ _) (fst _ _) ≫ uncurry (atZero _ ≫ evaluation q s r A ≫ snd _ _ ≫ snd _ _)

variable {q s r A}

/-- The value at `[0]` lies over the set of the left module. -/
theorem valueAtZero_comp : valueAtZero q s r A ≫ s = toBase q s r A := by
  rw [valueAtZero, Category.assoc, Category.assoc, evaluation_fst_comp, atZero_whiskerLeft_assoc,
    uncurry_addSteps]
  refine Eq.trans (congrArg (toBase q s r A ≫ ·) ?_) (Category.comp_id _)
  refine (lift_const_nervePairMap (MarkedFin.addSteps.{u} ()) MarkedFin.noSteps).trans ?_
  rw [MarkedFin.prod'_addSteps_zero]
  rfl

/-- The edge at `[0]` starts at the image of the value. -/
theorem ι₀_coefficientHomotopy :
    ι₀ ≫ coefficientHomotopy q s r A = valueAtZero q s r A ≫ r := by
  have h := (congrArg (· ≫ snd _ _) (evaluation_edges (q := q) (s := s) (r := r) (A := A))).trans
    (lift_snd _ _)
  simp only [Category.assoc, tensorHom_snd] at h
  have h₀ := (congrArg (· ≫ fst _ _) h).trans (lift_fst _ _)
  simp only [Category.assoc, lift_fst] at h₀
  rw [coefficientHomotopy, ← Category.assoc, comp_lift, ι₀_snd, ι₀_fst, lift_const_uncurry,
    Category.assoc, Category.assoc, Category.assoc, h₀, valueAtZero]
  simp only [Category.assoc]

/-- The edge at `[0]` ends at the object of `q` of the left module. -/
theorem ι₁_coefficientHomotopy :
    ι₁ ≫ coefficientHomotopy q s r A = toAlgebra q s r A := by
  have h := (congrArg (· ≫ snd _ _) (evaluation_edges (q := q) (s := s) (r := r) (A := A))).trans
    (lift_snd _ _)
  simp only [Category.assoc, tensorHom_snd] at h
  have h₁ := (congrArg (· ≫ snd _ _ ≫ snd _ _) h).trans
    ((lift_snd_assoc _ _ _).trans (lift_snd _ _))
  simp only [Category.assoc, lift_snd_assoc, lift_snd] at h₁
  rw [coefficientHomotopy, ← Category.assoc, comp_lift, ι₁_snd, ι₁_fst, lift_const_uncurry,
    Category.assoc, Category.assoc, Category.assoc, h₁, lift_snd_assoc, Category.id_comp]

/-- The edge at `[0]` lies over the identity of the set. -/
theorem coefficientHomotopy_comp :
    coefficientHomotopy q s r A ≫ q = fst _ _ ≫ toBase q s r A ≫ NMarked.collapse := by
  have h := (congrArg (· ≫ snd _ _) (evaluation_edges (q := q) (s := s) (r := r) (A := A))).trans
    (lift_snd _ _)
  simp only [Category.assoc, tensorHom_snd] at h
  have h₁ := (congrArg (· ≫ snd _ _ ≫ fst _ _) h).trans
    ((lift_snd_assoc _ _ _).trans (lift_fst _ _))
  simp only [Category.assoc, lift_snd_assoc, lift_fst] at h₁
  rw [coefficientHomotopy, Category.assoc, ← uncurry_natural_right, Category.assoc,
    Category.assoc, Category.assoc, h₁]
  refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ uncurry φ)
    (atZero_whiskerLeft_assoc (toBase q s r A) _)).trans ?_
  refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ uncurry (toBase q s r A ≫ φ))
    (lift_const_nervePairArrow (MarkedFin.forgetSteps.{u} ()) MarkedFin.noSteps)).trans ?_
  refine (swap_uncurry_transformationArrow _ _).trans ?_
  let α := Functor.whiskerLeft (Functor.prod' (𝟭 (MarkedFin.{u} Unit))
    ((Functor.const _).obj MarkedFin.noSteps)) (MarkedFin.forgetSteps.{u} ())
  have hF : Functor.prod' (𝟭 (MarkedFin.{u} Unit)) ((Functor.const _).obj MarkedFin.noSteps) ⋙
      MarkedFin.addSteps () ⋙ MarkedFin.collapse = MarkedFin.collapse :=
    congrArg (· ⋙ MarkedFin.collapse) (MarkedFin.prod'_addSteps_zero ())
  have hα : nerveHomotopy α = fst _ _ ≫ nerveMap MarkedFin.collapse := by
    have key : ∀ {F G : MarkedFin.{u} Unit ⥤ FinPtd.{u}} (β : F ⟶ G),
        F = MarkedFin.collapse → G = MarkedFin.collapse →
          (∀ x, HEq (β.app x) (𝟙 (MarkedFin.collapse.obj x))) →
            nerveHomotopy β = fst _ _ ≫ nerveMap MarkedFin.collapse := by
      rintro _ _ β rfl rfl hβ
      rw [← nerveHomotopy_id]
      exact congrArg nerveHomotopy (NatTrans.ext (funext fun x => eq_of_heq (hβ x)))
    exact key α hF rfl fun x => heq_of_eq (MarkedFin.forgetSteps_zero x ())
  rw [hα]
  exact whiskerRight_fst_assoc _ _ _

/-- The components of the edge at `[0]` are coCartesian. -/
theorem isCoCartesianEdge_coefficientHomotopy (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ coefficientHomotopy q s r A)) := by
  rw [coefficientHomotopy, ← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
  exact (vertex_mem_fullSubcomplex_iff _).1
    (((uncurry (leftModuleData.edges q s r A)).app _ ((NDelta.{u} 1 ◁
      (leftModuleVertices q s r A).ι).app _
        ((atZero (leftModuleFamily q s r A)).app _ x))).2).2

variable (q s r A) in
/-- A map out of the left modules is their underlying object if it is the end of a coCartesian
lift, from the value at `[0]`, of the edge to the objects of `q`. -/
def IsUnderlyingFunctor (U : leftModuleFamily q s r A ⟶ M) : Prop :=
  ∃ H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M, H ≫ s = fst _ _ ≫ toBase q s r A ∧
    H ≫ r = coefficientHomotopy q s r A ∧ ι₀ ≫ H = valueAtZero q s r A ∧
      (∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))) ∧
        ι₁ ≫ H = U

/-- There is an underlying object over both bases. -/
theorem exists_underlyingFunctor (h : IsCommutativeModule q s r) :
    ∃ U : leftModuleFamily q s r A ⟶ M, IsUnderlyingFunctor q s r A U := by
  obtain ⟨H, h₁, h₂, h₃, h₄⟩ := h.exists_homotopy_lift (valueAtZero q s r A)
    (fst _ _ ≫ toBase q s r A) (coefficientHomotopy q s r A)
    (by rw [coefficientHomotopy_comp, Category.assoc])
    (by rw [ι₀_fst_assoc, valueAtZero_comp]) ι₀_coefficientHomotopy
    isCoCartesianEdge_coefficientHomotopy
  exact ⟨ι₁ ≫ H, H, h₁, h₂, h₃, h₄, rfl⟩

/-- The underlying object lies over the sets. -/
theorem IsUnderlyingFunctor.comp_base {U : leftModuleFamily q s r A ⟶ M}
    (hU : IsUnderlyingFunctor q s r A U) : U ≫ s = toBase q s r A := by
  obtain ⟨H, h₁, -, -, -, rfl⟩ := hU
  rw [Category.assoc, h₁, ι₁_fst_assoc]

/-- The underlying object lies over `q`. -/
theorem IsUnderlyingFunctor.comp_algebra {U : leftModuleFamily q s r A ⟶ M}
    (hU : IsUnderlyingFunctor q s r A U) : U ≫ r = toAlgebra q s r A := by
  obtain ⟨H, -, h₂, -, -, rfl⟩ := hU
  rw [Category.assoc, h₂, ι₁_coefficientHomotopy]

end leftModuleFamily

end InfinityCat
