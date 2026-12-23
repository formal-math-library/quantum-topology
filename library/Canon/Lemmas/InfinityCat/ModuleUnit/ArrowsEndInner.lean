import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.ModuleUnit.TransformationArrows

/-!
# The ends of coCartesian edges over a natural transformation form an inner fibration

For a coCartesian fibration `p : X ⟶ N(D)` and a natural transformation `α : F ⟶ G` of functors
`C ⥤ D`, the coCartesian edges of `X` over the components of `α` map to the base change of `p`
along `G` by their ends, and this map is an inner fibration.

## Main results

* `InfinityCat.TransformationArrows.finish`: the end, with the object of `C`.
* `InfinityCat.TransformationArrows.innerFibration_finish`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

namespace TransformationArrows

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}
  {X : SSet.{u}} (p : X ⟶ nerve D) (α : F ⟶ G)

/-- The target of the edge, with the object of `C`. -/
noncomputable def finish : TransformationArrows p α ⟶ pullback p (nerveMap G) :=
  pullback.lift (arrow p α ≫ arrowEnd X 1) (toBase p α) (by
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrow_comp, Category.assoc,
      transformationArrow_arrowEnd_one])

/-- The target of the edge. -/
@[reassoc (attr := simp)]
theorem finish_fst : finish p α ≫ pullback.fst _ _ = arrow p α ≫ arrowEnd X 1 :=
  pullback.lift_fst _ _ _

/-- The object of `C`. -/
@[reassoc (attr := simp)]
theorem finish_snd : finish p α ≫ pullback.snd _ _ = toBase p α :=
  pullback.lift_snd _ _ _

variable {p α}

/-- The edges over the components form a quasicategory. -/
theorem quasicategory (hp : IsCoCartesianFibration p) :
    Quasicategory (TransformationArrows p α) := by
  have := (isCoCartesianFibration_toBase (α := α) hp).1
  exact quasicategory_of_innerFibration (toBase p α)

/-- The end is an inner fibration. -/
theorem innerFibration_finish (hp : IsCoCartesianFibration p) :
    InnerFibration (finish p α) := by
  have := hp.1
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {g t} sq => ?_⟩
  have h₁ := congrArg (· ≫ pullback.fst p (nerveMap G)) sq.w
  have h₂ := congrArg (· ≫ pullback.snd p (nerveMap G)) sq.w
  simp only [Category.assoc, finish_fst, finish_snd] at h₁ h₂
  let b := t ≫ pullback.snd p (nerveMap G)
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_arrows_inner (q := p) _
    (innerAnodyneExtensions.horn_ι h0 hn) (uncurry (g ≫ arrow p α)) (t ≫ pullback.fst _ _)
    (uncurry (b ≫ transformationArrow α))
    (by rw [lift_const_uncurry, Category.assoc, h₁])
    (by
        rw [← uncurry_natural_right, Category.assoc, arrow_comp, reassoc_of% h₂,
      uncurry_natural_left]
        simp only [b, Category.assoc])
    (by rw [lift_const_uncurry, Category.assoc, Category.assoc, transformationArrow_arrowEnd_one,
      Category.assoc, pullback.condition])
  let h := lift (snd _ Δ[1]) (fst _ _) ≫ l
  have hh : h ≫ p = b ▷ Δ[1] ≫ nerveHomotopy α := by
    rw [Category.assoc, hl₃, uncurry_natural_left, transformationArrow, uncurry_curry,
      lift_whiskerLeft_assoc, ← Category.assoc, comp_lift, lift_snd, lift_fst]
    exact congrArg (· ≫ nerveHomotopy α)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have hc : ∀ y : (Δ[_] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ h)) := by
    intro y
    have hy : y ∈ (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [horn_obj_zero]; trivial
    have e : lift (SSet.const y) (𝟙 Δ[1]) ≫ h =
        lift (SSet.const (⟨y, hy⟩ :
          (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).toSSet _⦋0⦌)) (𝟙 Δ[1]) ≫ g ▷ Δ[1] ≫ homotopy p α := by
      rw [homotopy, ← Category.assoc (g ▷ Δ[1]), show g ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ g from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
        Category.assoc, ← uncurry_natural_left, ← hl₁]
      simp only [h, ← Category.assoc]
      refine congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp only [lift_fst, Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc,
        lift_fst_assoc]
      refine Eq.trans ?_ (SSet.const_comp _ _).symm
      rfl
    rw [e, lift_whiskerRight_assoc]
    erw [SSet.const_comp]
    exact isCoCartesianEdge_homotopy p α _
  refine ⟨⟨⟨mk h b hh hc, hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, mk_homotopy, homotopy,
      show g ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) ≫ uncurry (arrow p α) =
        lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ g ≫ uncurry (arrow p α) by
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ uncurry (arrow p α))
          (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)),
      ← uncurry_natural_left, ← hl₁]
    simp only [h, ← Category.assoc]
    exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [Category.assoc, mk_toBase, h₂]
  · rw [Category.assoc, finish_fst, reassoc_of% (mk_arrow h b hh hc), curry_arrowEnd, ← hl₂]
    simp only [h, ← Category.assoc]
    exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [Category.assoc, finish_snd, mk_toBase]

end TransformationArrows

end InfinityCat
