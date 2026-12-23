import Canon.AlgebraicTopology.Quasicategory.Stable

/-!
# The zero stable infinity-category

A terminal simplicial set is a stable infinity-category: its one vertex is a zero object and all
squares in it are pullback and pushout squares.

## Main results

* `SSet.ZeroCategory.isStableCategory_of_isTerminal`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet.ZeroCategory

/-- All simplices of a terminal simplicial set agree. -/
theorem simplex_eq {X : SSet.{u}} (hX : IsTerminal X) {n : ℕ} (a b : X _⦋n⦌) :
    a = b :=
  SSet.yonedaEquiv.symm.injective (hX.hom_ext _ _)

/-- A pullback of terminal simplicial sets is terminal. -/
def isTerminalPullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsTerminal X) (hY : IsTerminal Y) (hZ : IsTerminal Z) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun T => pullback.lift (hX.from T) (hY.from T) (hZ.hom_ext _ _))
    (fun _ _ => pullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- A product of terminal simplicial sets is terminal. -/
def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun T => lift (hX.from T) (hY.from T))
    (fun _ _ => CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _))

/-- An exponential of a terminal simplicial set is terminal. -/
def isTerminalIhom (A : SSet.{u}) {X : SSet.{u}} (hX : IsTerminal X) :
    IsTerminal ((ihom A).obj X) :=
  IsTerminal.ofUniqueHom (fun _ => curry (hX.from _))
    (fun _ _ => uncurry_injective (hX.hom_ext _ _))

/-- Mapping spaces of a terminal simplicial set are terminal. -/
def isTerminalHomSpace {Q : SSet.{u}} (hQ : IsTerminal Q) (a b : Q _⦋0⦌) :
    IsTerminal (homSpace Q a b) :=
  isTerminalPullback _ _ (isTerminalIhom Δ[1] hQ) stdSimplex.isTerminalObj₀
    (isTerminalTensor hQ hQ)

/-- Cone spaces in a terminal simplicial set are terminal. -/
def isTerminalConeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coneSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX)))

/-- Cocone spaces in a terminal simplicial set are terminal. -/
def isTerminalCoconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminalPullback _ _ (isTerminalIhom K (isTerminalIhom Δ[1] hX)) hX
    (isTerminalTensor (isTerminalIhom K (isTerminalIhom Δ[0] hX))
      (isTerminalIhom K (isTerminalIhom Δ[0] hX)))

/-- The map from a terminal simplicial set to the point is a trivial fibration. -/
theorem trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) :=
    ⟨⟨hY.from _, hY.hom_ext _ _, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- Every vertex of a terminal simplicial set is a zero object. -/
theorem isZeroVertex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) (z : X _⦋0⦌) :
    IsZeroVertex X z :=
  ⟨fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX z w),
    fun w => trivialFibrations_toUnit_of_isTerminal (isTerminalHomSpace hX w z)⟩

/-- Every square in a terminal simplicial set is a pullback square. -/
theorem isPullbackSquare_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X)
    {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPullbackSquare τ₁ τ₂ :=
  ⟨SSet.yonedaEquiv ((isTerminalConeSpace hX _).from Δ[0]), simplex_eq hX _ _,
    simplex_eq hX _ _, simplex_eq hX _ _,
    simplex_eq hX _ _, fun w => trivialFibrations_toUnit_of_isTerminal
      (isTerminalHomSpace (isTerminalConeSpace hX _) w _)⟩

/-- Every square in a terminal simplicial set is a pushout square. -/
theorem isPushoutSquare_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X)
    {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y} {g'' : Edge x'' x}
    {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) : IsPushoutSquare τ₁ τ₂ :=
  ⟨SSet.yonedaEquiv ((isTerminalCoconeSpace hX _).from Δ[0]), simplex_eq hX _ _,
    simplex_eq hX _ _, simplex_eq hX _ _,
    simplex_eq hX _ _, fun w => trivialFibrations_toUnit_of_isTerminal
      (isTerminalHomSpace (isTerminalCoconeSpace hX _) _ w)⟩

/-- A terminal simplicial set (the zero ∞-category) is stable. -/
theorem isStableCategory_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    IsStableCategory X where
  quasicategory := ⟨fun _ _ _ _ _ => ⟨hX.from _, hX.hom_ext _ _⟩⟩
  exists_zero := ⟨SSet.yonedaEquiv (hX.from Δ[0]), isZeroVertex_of_isTerminal hX _⟩
  exists_fiber := fun ⦃x _⦄ f => ⟨x, x, .id x, f, .id x, f, .idComp f, .idComp f,
    isZeroVertex_of_isTerminal hX _, isPullbackSquare_of_isTerminal hX _ _⟩
  exists_cofiber := fun ⦃x'' x⦄ g'' => ⟨x'', x, .id x'', g'', .id x, g'', .idComp g'',
    .compId g'', isZeroVertex_of_isTerminal hX _, isPushoutSquare_of_isTerminal hX _ _⟩
  pullback_iff_pushout := fun ⦃_ _ _ _⦄ ⦃_ _ _ _ _⦄ τ₁ τ₂ _ =>
    iff_of_true (isPullbackSquare_of_isTerminal hX τ₁ τ₂) (isPushoutSquare_of_isTerminal hX τ₁ τ₂)

end SSet.ZeroCategory

end
