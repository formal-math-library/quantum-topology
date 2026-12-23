/-
The action from the right is the action from the left of the reversed monoidal infinity-category.
-/
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.ReversedMonoidal
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.MonoidNerveEdges

/-!
# The action from the right is that of the reverse from the left

Reversing linear orders exchanges the vertex adjoined first with the vertex adjoined last.  Hence
the action of a monoidal infinity-category on itself from the right is, as a subcomplex of the
edges, the action of its reverse on itself from the left, and through a monoidal functor
`f : A ⟶ B` the right action of `A` on `B` has the fibrations of the left one.

## Main results

* `FurtherTheory.ModuleReversal.rightSelfTensored_eq_selfTensored`: the two subcomplexes agree.
* `FurtherTheory.ModuleReversal.isMonoidalFunctor_reversed`: monoidal functors can be reversed.
* `FurtherTheory.ModuleReversal.isIsofibration_toAlgebra`,
  `FurtherTheory.ModuleReversal.isCoCartesianFibration_module`,
  `FurtherTheory.ModuleReversal.isCoCartesianEdge_module_iff`: the fibrations of the right action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace FurtherTheory.ModuleReversal

open InfinityCat

/-- Reversal turns adjoining a first vertex into adjoining a last one. -/
theorem rev_addBottom_map {a b : SimplexCategory} (f : a ⟶ b) :
    SimplexCategory.rev.map (SimplexCategory.addBottom.map f) =
      SimplexCategory.addTop.map (SimplexCategory.rev.map f) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change ((SimplexCategory.addBottom.map f).toOrderHom i.rev).rev =
    (SimplexCategory.addTop.map (SimplexCategory.rev.map f)).toOrderHom i
  induction i using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (SimplexCategory.addTop_map_apply_last (SimplexCategory.rev.map f)).symm
    rw [Fin.rev_last]
    exact (congrArg Fin.rev (SimplexCategory.addBottom_map_apply_zero f)).trans (Fin.rev_zero _)
  | cast i =>
    refine Eq.trans ?_ (SimplexCategory.addTop_map_apply_castSucc
      (SimplexCategory.rev.map f) i).symm
    rw [Fin.rev_castSucc]
    refine (congrArg Fin.rev (SimplexCategory.addBottom_map_apply_succ f i.rev)).trans ?_
    exact Fin.rev_succ _

/-- Reversal turns the inclusion that leaves out the first vertex into the one that leaves out
the last. -/
theorem reverse_map_skipMarkedFirst (X : DeltaN.{u} 1) :
    (DeltaN.reverse 1).map (DeltaN.skipMarkedFirst.app X) =
      DeltaN.skipMarked.app ((DeltaN.reverse.{u} 1).obj X) := by
  funext k
  change SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin ((X.shape k).len + 2))) =
    SimplexCategory.δ (Fin.last ((X.shape k).len + 1))
  rw [SimplexCategory.rev_map_δ, Fin.rev_zero]

/-- The edges that forget the first vertex reverse to those that forget the last. -/
theorem markedFirstArrow_map_reverse :
    NDelta.markedFirstArrow.{u} ≫ (ihom (Δ[1] : SSet.{u})).map (NDelta.reverse 1) =
      NDelta.reverse 1 ≫ NDelta.markedArrow := by
  unfold NDelta.markedFirstArrow NDelta.markedArrow NDelta.reverse
  refine (curry_natural_right _ _).symm.trans (Eq.trans (congrArg curry ?_)
      (curry_natural_left _ _))
  have hsw : (Δ[1] : SSet.{u}) ◁ nerveMap (DeltaN.reverse.{u} 1).op ≫ lift (snd _ _) (fst _ _) =
      lift (snd _ _) (fst _ _) ≫ nerveMap (DeltaN.reverse.{u} 1).op ▷ Δ[1] := by ext1 <;> simp
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
    (congrArg (fun t => t ≫ InfinityCat.nerveHomotopy
      (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _)) hsw)).trans
    (Category.assoc _ _ _)).symm)
  refine congrArg (lift (snd _ _) (fst _ _) ≫ ·) ?_
  ext n σt
  refine congrArg (fun Φ : Fin 2 × (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ =>
    (SimplexCategory.toCat.map (stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1 ⋙ Φ)
    (?_ : transformationFunctor
        (NatTrans.op DeltaN.skipMarkedFirst : DeltaN.addMarkedFirst.op ⟶ 𝟭 _) ⋙
          (DeltaN.reverse.{u} 1).op =
      Functor.prod (𝟭 (Fin 2)) (DeltaN.reverse.{u} 1).op ⋙
        transformationFunctor (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _))
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨h, g⟩
    have hle : i ≤ j := leOfHom h
    have hR : (DeltaN.reverse.{u} 1).op.map g = ((DeltaN.reverse 1).map g.unop).op := rfl
    match i, j with
    | 0, 0 =>
      refine heq_of_eq ?_
      change (DeltaN.reverse.{u} 1).op.map (𝟙 _ ≫ DeltaN.addMarkedFirst.op.map g) =
        𝟙 _ ≫ DeltaN.addMarked.op.map ((DeltaN.reverse 1).op.map g)
      rw [Category.id_comp, Category.id_comp]
      exact congrArg Quiver.Hom.op (funext fun k => rev_addBottom_map (g.unop k))
    | 0, 1 =>
      refine heq_of_eq ?_
      change (DeltaN.reverse.{u} 1).op.map ((DeltaN.skipMarkedFirst.app X.unop).op ≫ g) =
        (DeltaN.skipMarked.app ((DeltaN.reverse 1).obj X.unop)).op ≫ (DeltaN.reverse 1).op.map g
      rw [Functor.map_comp, ← reverse_map_skipMarkedFirst]
      rfl
    | 1, 0 => exact absurd hle (by decide)
    | 1, 1 =>
      refine heq_of_eq ?_
      change (DeltaN.reverse.{u} 1).op.map (𝟙 _ ≫ g) = 𝟙 _ ≫ (DeltaN.reverse 1).op.map g
      rw [Category.id_comp, Category.id_comp]

variable {A B C : SSet.{u}}

/-- The edges of `C` over the reversed base are those over the base. -/
theorem isCoCartesianEdge_reversedMonoidal_iff (p : C ⟶ NDelta.{u} 1) (e : C _⦋1⦌) :
    IsCoCartesianEdge (reversedMonoidal p) e ↔ IsCoCartesianEdge p e := by
  constructor
  · intro h n σ τ w hσ
    obtain ⟨l, h₁, h₂⟩ := h n σ (τ ≫ NDelta.reverse 1)
      (by rw [reversedMonoidal, ← Category.assoc, w, Category.assoc]) hσ
    exact ⟨l, h₁, (cancel_mono (NDelta.reverse 1)).1 ((Category.assoc _ _ _).trans h₂)⟩
  · intro h n σ τ w hσ
    obtain ⟨l, h₁, h₂⟩ := h n σ (τ ≫ NDelta.reverse 1) (by
      rw [← Category.assoc _ τ, ← w, reversedMonoidal, Category.assoc, Category.assoc,
        NDelta.reverse_reverse, Category.comp_id]) hσ
    exact ⟨l, h₁, by
      rw [reversedMonoidal, ← Category.assoc, h₂, Category.assoc, NDelta.reverse_reverse,
        Category.comp_id]⟩

/-- **The action from the right is the action of the reverse from the left.** -/
theorem rightSelfTensored_eq_selfTensored (p : C ⟶ NDelta.{u} 1) :
    rightSelfTensored p = selfTensored (reversedMonoidal p) := by
  have hc : coCartesianArrows (reversedMonoidal p) = coCartesianArrows p := by
    simp only [coCartesianArrows, isCoCartesianEdge_reversedMonoidal_iff]
  have hrev := markedFirstArrow_map_reverse.{u}
  unfold rightSelfTensored selfTensored
  rw [hc]
  refine congrArg (coCartesianArrows p ⊓ ·) (Subfunctor.ext (funext fun Δ => Set.ext fun h => ?_))
  change ((ihom (Δ[1] : SSet.{u})).map p).app Δ h =
      (arrowEnd C 1 ≫ p ≫ NDelta.markedFirstArrow).app Δ h ↔
    ((ihom (Δ[1] : SSet.{u})).map (p ≫ NDelta.reverse 1)).app Δ h =
      (arrowEnd C 1 ≫ (p ≫ NDelta.reverse 1) ≫ NDelta.markedArrow).app Δ h
  rw [CategoryTheory.Functor.map_comp, Category.assoc, ← hrev]
  constructor
  · intro hh
    exact congrArg (((ihom (Δ[1] : SSet.{u})).map (NDelta.reverse.{u} 1)).app Δ) hh
  · intro hh
    exact (mono_iff_injective (((ihom (Δ[1] : SSet.{u})).map (NDelta.reverse.{u} 1)).app Δ)).1
      inferInstance hh

/-- A monoidal functor stays one on passing to the reverses. -/
theorem isMonoidalFunctor_reversed {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
    (hf : IsMonoidalFunctor p q f) :
    IsMonoidalFunctor (reversedMonoidal p) (reversedMonoidal q) f :=
  ⟨by rw [reversedMonoidal, ← Category.assoc, hf.1]; rfl, fun e he =>
    (isCoCartesianEdge_reversedMonoidal_iff q _).2
      (hf.2 e ((isCoCartesianEdge_reversedMonoidal_iff p e).1 he))⟩

/-- The reverse of a coCartesian fibration is one. -/
theorem isCoCartesianFibration_reversedMonoidal {p : C ⟶ NDelta.{u} 1}
    (hp : IsCoCartesianFibration p) : IsCoCartesianFibration (reversedMonoidal p) := by
  refine ⟨⟨MorphismProperty.of_isPullback (isPullback_reversedMonoidal p) hp.1.mem⟩,
      fun x g hg => ?_⟩
  obtain ⟨e, he₁, he₂, he₃⟩ := hp.2 x ((NDelta.reverse 1).app _ g) (by
    rw [← δ_naturality_apply, hg, reversedMonoidal, ← NatTrans.comp_app_apply, Category.assoc,
      NDelta.reverse_reverse, Category.comp_id])
  refine ⟨e, he₁, ?_, (isCoCartesianEdge_reversedMonoidal_iff p e).2 he₃⟩
  rw [reversedMonoidal, NatTrans.comp_app_apply, he₂, ← NatTrans.comp_app_apply,
    NDelta.reverse_reverse]
  rfl

section transfer

variable {S : ((ihom (Δ[1] : SSet.{u})).obj B).Subcomplex} {p : A ⟶ NDelta.{u} 1}
  {q : B ⟶ NDelta.{u} 1} (f : A ⟶ B)

/-- The fibrations of a pullback along a monoidal functor of a subcomplex of edges equal to the
action from the left. -/
theorem fibrations_of_eq (hS : S = selfTensored q) (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    InfinityCat.IsIsofibration (pullback.fst f (S.ι ≫ arrowEnd B 1)) ∧
      IsCoCartesianFibration (pullback.fst f (S.ι ≫ arrowEnd B 1) ≫ p) ∧
      ∀ e, IsCoCartesianEdge (pullback.fst f (S.ι ≫ arrowEnd B 1) ≫ p) e ↔
        IsCoCartesianEdge p ((pullback.fst f (S.ι ≫ arrowEnd B 1)).app _ e) ∧
          IsCoCartesianEdge q
              ((pullback.snd f (S.ι ≫ arrowEnd B 1) ≫ S.ι ≫ arrowEnd B 0).app _ e) := by
  subst hS
  exact ⟨leftModuleOfFunctor.isIsofibration_toAlgebra hp hq,
    hf.isCoCartesianFibration_module hp hq, hf.isCoCartesianEdge_module_iff hp hq⟩

end transfer

variable {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- Through a monoidal functor the right action of `A` on `B` has an isofibration to `A`. -/
theorem isIsofibration_toAlgebra (hf : IsMonoidalFunctor p q f) (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) :
        InfinityCat.IsIsofibration (rightModuleOfFunctor.toAlgebra q f) :=
  (fibrations_of_eq f (rightSelfTensored_eq_selfTensored q) (isMonoidalFunctor_reversed hf)
    (isCoCartesianFibration_reversedMonoidal hp) (isCoCartesianFibration_reversedMonoidal hq)).1

/-- Through a monoidal functor `B` is right tensored over `A`: it is a coCartesian fibration over
`N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_module (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (rightModuleOfFunctor.toAlgebra q f ≫ p) := by
  have h : IsCoCartesianFibration (reversedMonoidal (rightModuleOfFunctor.toAlgebra q f ≫ p)) := by
    rw [reversedMonoidal, Category.assoc]
    exact (fibrations_of_eq f (rightSelfTensored_eq_selfTensored q) (isMonoidalFunctor_reversed hf)
      (isCoCartesianFibration_reversedMonoidal hp) (isCoCartesianFibration_reversedMonoidal hq)).2.1
  have h' := isCoCartesianFibration_reversedMonoidal h
  rwa [reversedMonoidal, reversedMonoidal, Category.assoc, NDelta.reverse_reverse,
    Category.comp_id] at h'

/-- An edge of the right action is coCartesian exactly when its image in `A` and its marked
source are. -/
theorem isCoCartesianEdge_module_iff (hf : IsMonoidalFunctor p q f)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (e : (rightModuleOfFunctor q f) _⦋1⦌) :
    IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f ≫ p) e ↔
      IsCoCartesianEdge p ((rightModuleOfFunctor.toAlgebra q f).app _ e) ∧
        IsCoCartesianEdge q ((rightModuleOfFunctor.source q f).app _ e) := by
  rw [← isCoCartesianEdge_reversedMonoidal_iff (rightModuleOfFunctor.toAlgebra q f ≫ p),
    ← isCoCartesianEdge_reversedMonoidal_iff p, ← isCoCartesianEdge_reversedMonoidal_iff q,
    reversedMonoidal, Category.assoc]
  exact (fibrations_of_eq f (rightSelfTensored_eq_selfTensored q) (isMonoidalFunctor_reversed hf)
    (isCoCartesianFibration_reversedMonoidal hp) (isCoCartesianFibration_reversedMonoidal hq)).2.2 e

end FurtherTheory.ModuleReversal
