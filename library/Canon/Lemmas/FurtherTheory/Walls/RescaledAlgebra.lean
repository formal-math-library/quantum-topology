/-
Rescaling the product and the coproduct of an algebra over a pair by invertible scalars.
-/
import Canon.TensorCat.SurfaceDefects.AlgebraOver

/-!
# Rescaled algebras over a pair

An endomorphism of the unit acts on every object.  Multiplying the product of a Frobenius algebra
over a pair by an invertible scalar and the coproduct by another gives again one.

* `DefectTQFT.Walls.Rescale.rescaleOver`: the rescaled algebra over the pair.
-/

universe v u

namespace DefectTQFT.Walls.Rescale

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {A B : E} [FrobeniusObj A] [FrobeniusObj B]

/-- An endomorphism of the unit acting on an object. -/
def unitScalar (c : 𝟙_ E ⟶ 𝟙_ E) (X : E) : X ⟶ X :=
  (λ_ X).inv ≫ c ▷ X ≫ (λ_ X).hom

omit [BraidedCategory E] in
theorem unitScalar_nat (c : 𝟙_ E ⟶ 𝟙_ E) {X Y : E} (f : X ⟶ Y) :
    f ≫ unitScalar c Y = unitScalar c X ≫ f := by
  simp only [unitScalar, Category.assoc, ← leftUnitor_naturality, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

omit [BraidedCategory E] in
theorem unitScalar_tensor (c : 𝟙_ E ⟶ 𝟙_ E) (X Y : E) :
    unitScalar c (X ⊗ Y) = unitScalar c X ▷ Y := by
  unfold unitScalar
  monoidal

theorem unitScalar_tensor' (c : 𝟙_ E ⟶ 𝟙_ E) (X Y : E) :
    unitScalar c (X ⊗ Y) = X ◁ unitScalar c Y := by
  have h : c ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ c := by
    simpa [braiding_tensorUnit_left] using BraidedCategory.braiding_naturality_left c X
  have h' : (λ_ X).inv ≫ c ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ c ≫ (ρ_ X).hom := by
    have := congrArg (fun t => (λ_ X).inv ≫ t ≫ (ρ_ X).hom) h
    simpa using this
  rw [unitScalar_tensor, unitScalar, h']
  unfold unitScalar
  monoidal

omit [BraidedCategory E] in
theorem unitScalar_comp {c d : 𝟙_ E ⟶ 𝟙_ E} (h : c ≫ d = 𝟙 _) (X : E) :
    unitScalar c X ≫ unitScalar d X = 𝟙 X := by
  simp [unitScalar, ← comp_whiskerRight_assoc, h]

omit [BraidedCategory E] in
theorem whiskerRight_unitScalar (c : 𝟙_ E ⟶ 𝟙_ E) {X Y Z : E} (f : X ⟶ Y) :
    (f ≫ unitScalar c Y) ▷ Z = f ▷ Z ≫ unitScalar c (Y ⊗ Z) := by
  rw [comp_whiskerRight, unitScalar_tensor]

theorem whiskerLeft_unitScalar (c : 𝟙_ E ⟶ 𝟙_ E) {X Y Z : E} (f : X ⟶ Y) :
    Z ◁ (f ≫ unitScalar c Y) = Z ◁ f ≫ unitScalar c (Z ⊗ Y) := by
  rw [MonoidalCategory.whiskerLeft_comp, unitScalar_tensor']

omit [BraidedCategory E] in
theorem unitScalar_move (c : 𝟙_ E ⟶ 𝟙_ E) {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ unitScalar c Y) ≫ g = f ≫ g ≫ unitScalar c Z := by
  rw [Category.assoc, unitScalar_nat]

/-- A Frobenius algebra with product `s` times and coproduct `t` times the given ones. -/
@[instance_reducible]
def rescaleFrobenius (s s' t t' : 𝟙_ E ⟶ 𝟙_ E) (hs : s ≫ s' = 𝟙 _)
    (ht' : t' ≫ t = 𝟙 _) (X : E) [FrobeniusObj X] : FrobeniusObj X where
  one := η[X] ≫ unitScalar s' X
  mul := μ[X] ≫ unitScalar s X
  one_mul := by
    rw [whiskerRight_unitScalar, unitScalar_move, Category.assoc, unitScalar_comp hs,
      Category.comp_id, MonObj.one_mul]
  mul_one := by
    rw [whiskerLeft_unitScalar, unitScalar_move, Category.assoc, unitScalar_comp hs,
      Category.comp_id, MonObj.mul_one]
  mul_assoc := by
    simp only [whiskerRight_unitScalar, whiskerLeft_unitScalar, Category.assoc]
    rw [← reassoc_of% (unitScalar_nat s μ[X]),
      MonObj.mul_assoc_assoc]
  counit := ε[X] ≫ unitScalar t' (𝟙_ E)
  comul := Δ[X] ≫ unitScalar t (X ⊗ X)
  counit_comul := by
    rw [whiskerRight_unitScalar, unitScalar_move, Category.assoc, unitScalar_comp ht',
      Category.comp_id, ComonObj.counit_comul]
  comul_counit := by
    rw [whiskerLeft_unitScalar, unitScalar_move, Category.assoc, unitScalar_comp ht',
      Category.comp_id, ComonObj.comul_counit]
  comul_assoc := by
    simp only [whiskerRight_unitScalar, whiskerLeft_unitScalar, Category.assoc]
    rw [← reassoc_of% (unitScalar_nat t (X ◁ Δ[X])), ← reassoc_of% (unitScalar_nat t (Δ[X] ▷ X)),
      ← unitScalar_nat t (α_ X X X).hom, ← reassoc_of% (unitScalar_nat t (α_ X X X).hom),
      ComonObj.comul_assoc_assoc]
  mul_comul := by
    simp only [whiskerRight_unitScalar, whiskerLeft_unitScalar, Category.assoc]
    rw [← reassoc_of% (unitScalar_nat s Δ[X]), ← reassoc_of% (unitScalar_nat t (α_ X X X).hom),
      ← reassoc_of% (unitScalar_nat t (X ◁ μ[X])), ← Category.assoc μ[X],
      FrobeniusObj.mul_comul, unitScalar_nat t (unitScalar s (X ⊗ X))]
    simp only [Category.assoc]
  mul_comul' := by
    simp only [whiskerRight_unitScalar, whiskerLeft_unitScalar, Category.assoc]
    rw [← reassoc_of% (unitScalar_nat s Δ[X]), ← reassoc_of% (unitScalar_nat t (α_ X X X).inv),
      ← reassoc_of% (unitScalar_nat t (μ[X] ▷ X)), ← Category.assoc μ[X],
      FrobeniusObj.mul_comul', unitScalar_nat t (unitScalar s (X ⊗ X))]
    simp only [Category.assoc]

/-- An algebra over the pair with product and coproduct rescaled. -/
def rescaleOver (s s' t t' : 𝟙_ E ⟶ 𝟙_ E) (hs : s ≫ s' = 𝟙 _)
    (ht' : t' ≫ t = 𝟙 _) (F : FrobeniusAlgebraOver A B) :
    FrobeniusAlgebraOver A B where
  obj := F.obj
  frobenius := rescaleFrobenius s s' t t' hs ht' F.obj
  bimodule := F.bimodule
  actLeft_mul := by
    change A ◁ (μ[F.obj] ≫ unitScalar s F.obj) ≫ _ = _ ≫ _ ≫ μ[F.obj] ≫ unitScalar s F.obj
    rw [whiskerLeft_unitScalar, unitScalar_move, reassoc_of% F.actLeft_mul]
  actLeft_mul_braiding := by
    change _ ≫ μ[F.obj] ≫ unitScalar s F.obj = _ ≫ _ ≫ _ ≫ μ[F.obj] ≫ unitScalar s F.obj
    rw [reassoc_of% F.actLeft_mul_braiding]
  actRight_mul := by
    change (μ[F.obj] ≫ unitScalar s F.obj) ▷ B ≫ _ = _ ≫ _ ≫ μ[F.obj] ≫ unitScalar s F.obj
    rw [whiskerRight_unitScalar, unitScalar_move, reassoc_of% F.actRight_mul]
  actRight_mul_braiding := by
    change _ ≫ μ[F.obj] ≫ unitScalar s F.obj = _ ≫ _ ≫ μ[F.obj] ≫ unitScalar s F.obj
    rw [reassoc_of% F.actRight_mul_braiding]

open Classical in
/-- The scalar `c` where it is invertible, and one elsewhere. -/
noncomputable def unitNormalisation (c : 𝟙_ E ⟶ 𝟙_ E) : 𝟙_ E ≅ 𝟙_ E :=
  if h : IsIso c then @asIso _ _ _ _ c h else Iso.refl _

end DefectTQFT.Walls.Rescale
