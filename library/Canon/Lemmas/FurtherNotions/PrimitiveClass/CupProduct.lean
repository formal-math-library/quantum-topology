import Canon.SatakeTheory.GrassmannianClass

/-!
# The cup product of classes on the affine Grassmannian

Classes on a closed subset multiply by composition. Restrictions multiply, so the classes on the
affine Grassmannian multiply level by level, and a product acts on the cohomology of the Satake
category as one factor after the other.

## Main definitions

* `FurtherNotions.PrimitiveClass.cup`: the cup product `H^a(Gr) × H^b(Gr) → H^{a + b}(Gr)`.

## Main results

* `FurtherNotions.PrimitiveClass.isActionOf_cup`: it acts by composition.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement DerivedCategory SatakeTheory

noncomputable section

namespace FurtherNotions.PrimitiveClass

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt HasDerivedCategory.standard

section Generic

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]

/-- If `r` carries `x` to `y` and `x'` to `y'`, it carries the composites to each other. -/
theorem comp_comp_eq (G : C ⥤ D) [G.CommShift ℤ] {K : C} {K' : D} {a b c d : ℤ}
    {x : ShiftedHom K' K' a} {x' : ShiftedHom K' K' b} {y : ShiftedHom K K a}
    {y' : ShiftedHom K K b} {r : ShiftedHom K' (G.obj K) d}
    (h : x.comp r rfl = r.comp (y.map G) (add_comm _ _))
    (h' : x'.comp r rfl = r.comp (y'.map G) (add_comm _ _)) (hc : b + a = c) :
    (x.comp x' hc).comp r rfl = r.comp ((y.comp y' hc).map G) (add_comm _ _) := by
  subst hc
  rw [ShiftedHom.comp_assoc x x' r rfl rfl (by omega), h',
    ← ShiftedHom.comp_assoc x r (y'.map G) rfl (add_comm _ _) (by omega), h,
    ShiftedHom.comp_assoc r (y.map G) (y'.map G) (add_comm _ _) rfl (by omega), ShiftedHom.map_comp]

end Generic

section Closed

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z} {a b : ℕ}

/-- The cup product of two classes on a closed subset. -/
def closedMul (x : closedCohomology X hZ a) (y : closedCohomology X hZ b) :
    closedCohomology X hZ (a + b) :=
  closedCup x y _ ((add_comm _ _).trans (Nat.cast_add a b).symm)

/-- Restrictions multiply. -/
theorem isRestriction_closedMul {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsProper Y.hom] {i : Y ⟶ X} [PreservesFiniteLimits (pushforwardDModule i)]
    [PreservesFiniteColimits (pushforwardDModule i)] {W : Set Y.left} {hW : IsClosed W} {d : ℕ}
    {γ : Ext (structureModule X) ((pushforwardDModule i).obj (structureModule Y)) d}
    {x : closedCohomology X hZ a} {x' : closedCohomology X hZ b} {y : closedCohomology Y hW a}
    {y' : closedCohomology Y hW b} (h : IsRestriction γ x y) (h' : IsRestriction γ x' y') :
    IsRestriction γ (closedMul x x') (closedMul y y') := fun r hr =>
  comp_comp_eq (C := DerivedCategory _) (D := DerivedCategory _)
    (pushforwardDModule i).mapDerivedCategory (h r hr) (h' r hr) _

variable {x : closedCohomology X hZ a} {y : closedCohomology X hZ b}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The product of two classes acts as one after the other, in a degree written in two ways. -/
theorem ambientClass_closedCup_closedMul {n : ℕ} {i c₀ c c' : ℤ}
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i) (h₀ : i + b = c₀)
    (h : c₀ + a = c) (h' : i + (a + b : ℕ) = c') (m : { m : ℕ // (m : ℤ) = c' }) :
    ambientClass n (closedCup (closedMul x y) g c' h') m =
      ambientClass n (closedCup x (closedCup y g c₀ h₀) c h) ⟨m.1, m.2.trans (by omega)⟩ := by
  obtain rfl : c = c' := by omega
  refine congrFun (congrArg (ambientClass n) ?_) m
  exact ShiftedHom.comp_assoc (C := DerivedCategory _) x y g _ h₀ (by omega)

/-- **Cup products with the factors, one after the other, are the cup product with the product.** -/
theorem isCupProduct_closedMul {e : ℤ} {h : (pointPushforward X e).obj M}
    {h₁ : (pointPushforward X (e + b)).obj M} {h₂ : (pointPushforward X (e + b + a)).obj M}
    (hy : IsCupProduct y h h₁) (hx : IsCupProduct x h₁ h₂) :
    IsCupProduct (closedMul x y) h fun n m => h₂ n ⟨m.1, m.2.trans (by push_cast; ring)⟩ := by
  intro n
  refine ⟨(hy n).1, fun g hg => funext fun m => ?_⟩
  have h₂' := (hx n).2 _ ((hy n).2 g hg)
  rw [ambientClass_closedCup_closedMul g (add_assoc _ _ _) (add_assoc _ _ _), h₂']

end Closed

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {a b : ℕ}

/-- **The cup product** of classes on the affine Grassmannian, taken on every level. -/
def cup (x : grassmannianCohomology ρ γ a) (y : grassmannianCohomology ρ γ b) :
    grassmannianCohomology ρ γ (a + b) :=
  ⟨fun n => closedMul (x.1 n) (y.1 n), fun n => isRestriction_closedMul (x.2 n) (y.2 n)⟩

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}

/-- The class of an element of a level, in a degree written in two ways. -/
theorem levelClass_congr (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n)
    {e e' : ℤ} (he : e = e')
    (h : (pointPushforward (ρ.latticeAmbient n k) e).obj (StableSystem.obj A.obj n)) :
    levelClass ρ γ P A hn e h =
      levelClass ρ γ P A hn e' fun p m => h p ⟨m.1, m.2.trans (congrArg _ he.symm)⟩ := by
  subst he
  rfl

/-- **The cup product acts as one factor after the other.** -/
theorem isActionOf_cup {x : grassmannianCohomology ρ γ a} {y : grassmannianCohomology ρ γ b}
    {η θ : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hx : IsActionOf ρ γ P x.1 η)
    (hy : IsActionOf ρ γ P y.1 θ) : IsActionOf ρ γ P (cup x y).1 (θ ≫ η) := by
  intro A n hn hM e h
  obtain ⟨h₁, hc₁, h₁'⟩ := hy A n hn hM e h
  obtain ⟨h₂, hc₂, h₂'⟩ := hx A n hn hM _ h₁
  refine ⟨_, isCupProduct_closedMul hc₁ hc₂, ?_⟩
  exact ((congrArg (η.app A).hom h₁').trans h₂').trans
    (levelClass_congr A hn (by push_cast; ring) h₂)

end FurtherNotions.PrimitiveClass

end
