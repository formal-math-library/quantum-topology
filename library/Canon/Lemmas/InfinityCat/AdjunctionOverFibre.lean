import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# The adjunctions between fibres of an adjunction over a base

An adjunction over a base restricts to an adjunction between the fibres over each vertex.  So on
fibres the left adjoint preserves small colimits and gives universal arrows to the right adjoint
(compare Lurie, *Higher algebra*, Proposition 7.3.2.5).

## Main results

* `InfinityCat.Adjunction.IsOver.exists_fibreAdjunction_unit`,
  `InfinityCat.Adjunction.IsOver.exists_fibreAdjunction`
* `InfinityCat.Adjunction.IsOver.preservesSmallColimits_fibreMap`
* `InfinityCat.Adjunction.IsOver.exists_isUniversalArrow_fibreMap_unit`,
  `InfinityCat.Adjunction.IsOver.exists_isUniversalArrow_fibreMap`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Adjunction.IsOver

variable {B : SSet.{u}} {M₀ N₀ : SSet.QCat.{u}} {m₀ : M₀.obj ⟶ B}
  {n₀ : N₀.obj ⟶ B} [InnerFibration m₀] [InnerFibration n₀] {F : M₀ ⟶ N₀} {G : N₀ ⟶ M₀}
  {adj : Adjunction F G} (hadj : adj.IsOver m₀ n₀) (b : B _⦋0⦌)

include hadj

/-- An adjunction over a base restricts to the fibres over a vertex, unit and counit included. -/
theorem exists_fibreAdjunction_unit :
    ∃ a : InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap F.hom hadj.1 b) :
        (⟨_, quasicategory_fibre m₀ b⟩ : SSet.QCat.{u}) ⟶ ⟨_, quasicategory_fibre n₀ b⟩)
      (ObjectProperty.homMk (fibreMap G.hom hadj.2.1 b)),
      a.unit ≫ (fibre m₀ b).ι = (fibre m₀ b).ι ▷ Δ[1] ≫ adj.unit ∧
      a.counit ≫ (fibre n₀ b).ι = (fibre n₀ b).ι ▷ Δ[1] ≫ adj.counit := by
  obtain ⟨hF, hG, hu, hc, ⟨σ, hσ, hσ₂, hσ₀, hσ₁⟩, τ, hτ, hτ₂, hτ₀, hτ₁⟩ := id hadj
  have hι : ∀ {X Y : SSet.{u}} {π : X ⟶ B} {π' : Y ⟶ B} (f : X ⟶ Y) (h : f ≫ π' = π),
      fibreMap f h b ≫ (fibre π' b).ι = (fibre π b).ι ≫ f := fun _ _ => Subcomplex.lift_ι _ _
  have over : ∀ {X Y S : SSet.{u}} {π : X ⟶ B} {π' : Y ⟶ B} (f : X ⊗ S ⟶ Y),
      f ≫ π' = fst X S ≫ π → ((fibre π b).ι ▷ S ≫ f) ≫ π' = SSet.const b := fun f h => by
    rw [Category.assoc, h, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  refine ⟨{
    unit := Subcomplex.lift ((fibre m₀ b).ι ▷ Δ[1] ≫ adj.unit) (range_le_fibre _ _ _ (over _ hu))
    counit := Subcomplex.lift ((fibre n₀ b).ι ▷ Δ[1] ≫ adj.counit)
      (range_le_fibre _ _ _ (over _ hc))
    ι₀_unit := ?_
    ι₁_unit := ?_
    ι₀_counit := ?_
    ι₁_counit := ?_
    left_triangle := ⟨Subcomplex.lift ((fibre m₀ b).ι ▷ Δ[2] ≫ σ)
      (range_le_fibre _ _ _ (over _ hσ)), ?_, ?_, ?_⟩
    right_triangle := ⟨Subcomplex.lift ((fibre n₀ b).ι ▷ Δ[2] ≫ τ)
      (range_le_fibre _ _ _ (over _ hτ)), ?_, ?_, ?_⟩ }, ?_, ?_⟩
  · rw [← cancel_mono (fibre m₀ b).ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc,
      adj.ι₀_unit, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (fibre m₀ b).ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc,
      adj.ι₁_unit]
    change _ = (fibreMap F.hom hadj.1 b ≫ fibreMap G.hom hadj.2.1 b) ≫ _
    rw [Category.assoc, hι, reassoc_of% (hι F.hom hadj.1)]
  · rw [← cancel_mono (fibre n₀ b).ι, Category.assoc, Subcomplex.lift_ι, ι₀_comp_assoc,
      adj.ι₀_counit]
    change _ = (fibreMap G.hom hadj.2.1 b ≫ fibreMap F.hom hadj.1 b) ≫ _
    rw [Category.assoc, hι, reassoc_of% (hι G.hom hadj.2.1)]
  · rw [← cancel_mono (fibre n₀ b).ι, Category.assoc, Subcomplex.lift_ι, ι₁_comp_assoc,
      adj.ι₁_counit, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (fibre n₀ b).ι, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      hσ₂]
    change _ = (Subcomplex.lift _ _ ≫ fibreMap F.hom hadj.1 b) ≫ _
    rw [Category.assoc, hι, Subcomplex.lift_ι_assoc]
    exact (Category.assoc _ _ _).symm
  · rw [← cancel_mono (fibre n₀ b).ι, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      hσ₀]
    change _ = (fibreMap F.hom hadj.1 b ▷ _ ≫ Subcomplex.lift _ _) ≫ _
    rw [Category.assoc, Subcomplex.lift_ι, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      hι]
  · rw [← cancel_mono (fibre n₀ b).ι, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      hσ₁, whiskerRight_fst_assoc]
    change _ = (fst _ _ ≫ fibreMap F.hom hadj.1 b) ≫ _
    rw [Category.assoc, hι]
  · rw [← cancel_mono (fibre m₀ b).ι, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      hτ₂]
    change _ = (fibreMap G.hom hadj.2.1 b ▷ _ ≫ Subcomplex.lift _ _) ≫ _
    rw [Category.assoc, Subcomplex.lift_ι, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      hι]
  · rw [← cancel_mono (fibre m₀ b).ι, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      hτ₀]
    change _ = (Subcomplex.lift _ _ ≫ fibreMap G.hom hadj.2.1 b) ≫ _
    rw [Category.assoc, hι, Subcomplex.lift_ι_assoc]
    exact (Category.assoc _ _ _).symm
  · rw [← cancel_mono (fibre m₀ b).ι, Category.assoc, Subcomplex.lift_ι, whisker_exchange_assoc,
      hτ₁, whiskerRight_fst_assoc]
    change _ = (fst _ _ ≫ fibreMap G.hom hadj.2.1 b) ≫ _
    rw [Category.assoc, hι]
  · exact Subcomplex.lift_ι ((fibre m₀ b).ι ▷ Δ[1] ≫ adj.unit)
      (range_le_fibre _ _ _ (over _ hu))
  · exact Subcomplex.lift_ι ((fibre n₀ b).ι ▷ Δ[1] ≫ adj.counit)
      (range_le_fibre _ _ _ (over _ hc))

/-- An adjunction over a base restricts to the fibres over a vertex. -/
theorem exists_fibreAdjunction :
    Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap F.hom hadj.1 b) :
        (⟨_, quasicategory_fibre m₀ b⟩ : SSet.QCat.{u}) ⟶ ⟨_, quasicategory_fibre n₀ b⟩)
      (ObjectProperty.homMk (fibreMap G.hom hadj.2.1 b))) :=
  let ⟨a, _⟩ := hadj.exists_fibreAdjunction_unit b
  ⟨a⟩

/-- **On fibres a left adjoint over a base preserves small colimits.** -/
theorem preservesSmallColimits_fibreMap :
    SSet.PreservesSmallColimits.{w} (fibreMap F.hom hadj.1 b) := by
  have := quasicategory_fibre m₀ b
  have := quasicategory_fibre n₀ b
  obtain ⟨a⟩ := hadj.exists_fibreAdjunction b
  exact preservesSmallColimits_of_adjunction (C := (fibre m₀ b : SSet.{u}))
    (D := (fibre n₀ b : SSet.{u})) a

/-- **On fibres the components of the unit are universal arrows to the right adjoint.** -/
theorem exists_isUniversalArrow_fibreMap_unit (x : (fibre m₀ b : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x ((fibreMap G.hom hadj.2.1 b).app _ ((fibreMap F.hom hadj.1 b).app _ x)),
      e.edge.1 = SSet.yonedaEquiv (lift (SSet.const x.1) (𝟙 Δ[1]) ≫ adj.unit) ∧
        IsUniversalArrow (fibreMap G.hom hadj.2.1 b) e := by
  obtain ⟨a, ha, -⟩ := hadj.exists_fibreAdjunction_unit b
  obtain ⟨-, -, h⟩ := isUnitTransformation a
  obtain ⟨e, he, hu⟩ := h x
  refine ⟨e, ?_, hu⟩
  rw [he, show SSet.const x.1 = SSet.const x ≫ (fibre m₀ b).ι by rw [const_comp]; rfl,
    ← lift_whiskerRight_assoc, ← ha, ← Category.assoc, SSet.yonedaEquiv_comp]
  rfl

/-- **On fibres a left adjoint over a base gives universal arrows to the right adjoint.** -/
theorem exists_isUniversalArrow_fibreMap (x : (fibre m₀ b : SSet.{u}) _⦋0⦌) :
    ∃ e : Edge x ((fibreMap G.hom hadj.2.1 b).app _ ((fibreMap F.hom hadj.1 b).app _ x)),
      IsUniversalArrow (fibreMap G.hom hadj.2.1 b) e := by
  obtain ⟨e, -, he⟩ := hadj.exists_isUniversalArrow_fibreMap_unit b x
  exact ⟨e, he⟩

end InfinityCat.Adjunction.IsOver
