import Canon.InfinityCat.StableTensorProduct
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.OrderBifunctors
import Canon.Lemmas.InfinityCat.StableBilinear

/-!
# The zero stable infinity-category

A terminal simplicial set is a stable infinity-category.  The nerve of the one-point order is one;
it is presentable, and it is its own tensor product.

## Main results

* `InfinityCat.isStableCategory_of_isTerminal`: terminal simplicial sets are stable.
* `InfinityCat.ZeroCategory.isStableTensorProduct`: the zero category is its own tensor product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

/-- A pullback of terminal simplicial sets is terminal. -/
private noncomputable def isTerminalPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsTerminal X) (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T => pullback.lift (hX.from T) (hY.from T) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- A product of terminal simplicial sets is terminal. -/
private def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
private def isTerminalIhom (A : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

/-- Mapping spaces of a terminal simplicial set are terminal. -/
private noncomputable def isTerminalHom {Q : SSet.{u}} (hQ : IsTerminal Q) (a b : Q _⦋0⦌) :
    IsTerminal (homSpace Q a b) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) stdSimplex.isTerminalObj₀
    (isTerminalTensor hQ hQ)

/-- The spaces of cones and of cocones in a terminal simplicial set are terminal. -/
private noncomputable def isTerminalLegs {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) × IsTerminal (coconeSpace p) :=
  ⟨isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX))),
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX)))⟩

private theorem trivialFibrations_toUnit_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) :=
    ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is a zero object. -/
theorem isZeroVertex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (z : X _⦋0⦌) :
    IsZeroVertex X z :=
  ⟨fun w => trivialFibrations_toUnit_isTerminal (isTerminalHom hX z w),
    fun w => trivialFibrations_toUnit_isTerminal (isTerminalHom hX w z)⟩

/-- A terminal simplicial set is a stable infinity-category. -/
theorem isStableCategory_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    IsStableCategory X := by
  have heq : ∀ {n : ℕ} (a b : X _⦋n⦌), a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective (hX.hom_ext _ _)
  have hback : ∀ {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
      {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h), IsPullbackSquare τ₁ τ₂ ∧ IsPushoutSquare τ₁ τ₂ :=
    fun τ₁ τ₂ =>
      ⟨⟨SSet.yonedaEquiv ((isTerminalLegs hX _).1.from Δ[0]), heq _ _, heq _ _, heq _ _, heq _ _,
        fun w => trivialFibrations_toUnit_isTerminal (isTerminalHom (isTerminalLegs hX _).1 w _)⟩,
      ⟨SSet.yonedaEquiv ((isTerminalLegs hX _).2.from Δ[0]), heq _ _, heq _ _, heq _ _, heq _ _,
        fun w => trivialFibrations_toUnit_isTerminal (isTerminalHom (isTerminalLegs hX _).2 _ w)⟩⟩
  exact
    { quasicategory := ⟨fun _ _ _ _ _ => ⟨hX.from _, hX.hom_ext _ _⟩⟩
      exists_zero := ⟨SSet.yonedaEquiv (hX.from Δ[0]), isZeroVertex_of_isTerminal hX _⟩
      exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
        isZeroVertex_of_isTerminal hX _, (hback _ _).1⟩
      exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
        .compId g'', isZeroVertex_of_isTerminal hX _, (hback _ _).2⟩
      pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
        iff_of_true (hback τ₁ τ₂).1 (hback τ₁ τ₂).2 }

namespace ZeroCategory

/-- The nerve of the one-point order is terminal. -/
def isTerminalPoint : IsTerminal (nerve PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ => SSet.const (nerveEquiv.symm PUnit.unit))
    fun _ _ => nerve_hom_ext_of_vertices fun _ => nerveEquiv.injective rfl

/-- The zero category is stable. -/
theorem isStableCategory : IsStableCategory (nerve PUnit.{u + 1}) :=
  isStableCategory_of_isTerminal isTerminalPoint

/-- The zero category is presentable. -/
theorem isPresentable : IsPresentable.{w} (nerve PUnit.{u + 1}) :=
  isPresentable_nerve_of_forall_exists_le
    (fun _ => ⟨PUnit.unit, fun _ _ => le_rfl, fun _ _ => le_rfl⟩)
    fun _ _ _ hne _ _ => ⟨hne.choose, hne.choose_spec, le_rfl⟩

/-- Every functor into the zero category preserves small colimits. -/
theorem preservesSmallColimits {X : SSet.{u}} (f : X ⟶ nerve PUnit.{u + 1}) :
    PreservesSmallColimits.{w} f := by
  rw [isTerminalPoint.hom_ext f (SSet.const (nerveEquiv.symm PUnit.unit))]
  exact preservesSmallColimits_const_of_isHomInitial
    (isZeroVertex_of_isTerminal isTerminalPoint _).1

/-- Every functor of two variables into the zero category preserves colimits in each. -/
theorem preservesColimitsInEachVariable {X Y : SSet.{u}} (f : X ⊗ Y ⟶ nerve PUnit.{u + 1}) :
    PreservesColimitsInEachVariable.{w} f :=
  ⟨fun _ => preservesSmallColimits _, fun _ => preservesSmallColimits _⟩

/-- The zero category is the tensor product of two copies of itself. -/
theorem isStableTensorProduct :
    IsStableTensorProduct.{w} (fst (nerve PUnit.{u + 1}) (nerve PUnit.{u + 1})) :=
  ⟨⟨inferInstance, isPresentable⟩, isStableCategory, preservesColimitsInEachVariable _,
    fun _ _ _ hE => exists_restriction_of_preorder (preservesColimitsInEachVariable _) hE
      fun _ hg _ => isHomInitial_app_of_preservesSmallColimits hg
        (isZeroVertex_of_isTerminal isTerminalPoint _).1⟩

end ZeroCategory

end InfinityCat
