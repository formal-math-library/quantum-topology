/-
Universal characters from numberings of the simple summands of the units.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Even
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Functions
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Summands
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Tannaka

/-!
# Universal characters from numberings

Let `π : E ⥤ F` be a dominant functor of symmetric multifusion categories, with a universal
character of an algebra `A` of `E`, and let the simple summands of the units in a cone of base
changes be the points of `Spec F`.  Then `A` has a universal character along the central functor of
the source of the cone.

Some algebra `B` has a universal character.  The simple summands are coordinates on the values of
`B` at the points of `Spec E`, and so are the points of `Spec F` on those of `A`.  By Tannaka
duality there is a morphism from `A` to `B` that respects the coordinates, and it is an isomorphism
of algebras.

## Main results

* `FurtherProofs.MultifusionClassification.BaseChangeCone.Corresponds.eq_character`: the character
  is unique.
* `FurtherProofs.MultifusionClassification.BaseChangeCone.exists_corresponds`: it exists.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory HigherFusion TensorCat

open scoped MonObj Obj

namespace FurtherProofs.MultifusionClassification

/-- Universal characters are moved along isomorphisms of algebras. -/
def UniversalCharacter.comp {E : Type u} [Category.{v} E] [MonoidalCategory E] {D : Type u₁}
    [Category.{v₁} D] [MonoidalCategory D] {J : E ⥤ D} [J.Monoidal] {A B : E} [MonObj A] [MonObj B]
    (ε : UniversalCharacter J B) (θ : A ⟶ B) [IsMonHom θ] [IsIso θ] : UniversalCharacter J A where
  hom := J.map θ ≫ ε.hom
  one := by rw [← J.map_comp_assoc, IsMonHom.one_hom, ε.one]
  mul := by
    rw [← J.map_comp_assoc, IsMonHom.mul_hom, J.map_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, ε.mul, tensorHom_comp_tensorHom_assoc]
  bijective X := by
    have h : (fun g : X ⟶ A => J.map g ≫ J.map θ ≫ ε.hom) =
        (fun g : X ⟶ B => J.map g ≫ ε.hom) ∘ (asIso θ).homToEquiv := by
      funext g
      simp
    exact h ▸ (ε.bijective X).comp (Equiv.bijective _)

variable {k : Type u} [Field k] [IsAlgClosed k] {E F : Type (u + 1)} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F]
  [Preadditive F] [Linear k F] [MonoidalCategory F] [SymmetricCategory F] {π : E ⥤ F} [π.Braided]
  [π.Additive] [π.Linear k] {P : FreeModel k E} {N : Numbering π P}

/-- The endomorphisms of the identities of the units are determined by the values at the numbered
simple summands, which are arbitrary. -/
theorem PointNumbering.bijective_toFun {D : P.Obj ⥤ SuperMultifusion k} (σ : PointNumbering N D)
    (p : P.Obj) : Function.Bijective fun (a : (D.obj p).Unit) i => (σ.equiv p i).toFun a :=
  ((σ.equiv p).arrowCongr (Equiv.refl k)).symm.bijective.comp (D.obj p).bijective_toFun

/-! ### Separation by the points -/

section

variable [CharZero k] [IsMultifusion k F]

/-- Morphisms with the same values under all super fibre functors are equal. -/
theorem SuperFiberFunctor.hom_ext {Y Z : F} {f g : Y ⟶ Z}
    (h : ∀ s : SuperFiberFunctor k F, s.functor.map f = s.functor.map g) : f = g := by
  obtain ⟨P, -⟩ := exists_freeModel_mono (k := k) F
  have := P.full_faithful_evaluation.2
  exact P.evaluation.map_injective (NatTrans.ext (funext fun p => h _))

variable (N)

/-- Morphisms with the same values at all numbered points are equal. -/
theorem Numbering.hom_ext {Y Z : F} {f g : Y ⟶ Z} (h : ∀ p i,
    (N.point (p := p) i).left.functor.map f = (N.point i).left.functor.map g) : f = g :=
  SuperFiberFunctor.hom_ext (k := k) fun s => by
    obtain ⟨x, -⟩ := P.contracts ((SuperFiberFunctor.restrict (k := k) π).obj s)
    obtain ⟨i, ⟨a⟩⟩ := N.exists_hom (CostructuredArrow.mk (Y := s) (Groupoid.inv x.hom))
    have h1 := a.left.iso.hom.naturality f
    rw [h, ← a.left.iso.hom.naturality g] at h1
    exact (cancel_mono _).1 h1

/-- Morphisms to the algebra are determined by the characters of the points. -/
theorem Numbering.hom_ext_of_character {A : E} [MonObj A] (e : UniversalCharacter π A) {Y : E}
    {g g' : Y ⟶ A} (h : ∀ p i, (P.fiber.obj p).functor.map g ≫ pointCharacter e (N.point i) =
      (P.fiber.obj p).functor.map g' ≫ pointCharacter e (N.point i)) : g = g' := by
  refine (e.bijective Y).1 (N.hom_ext fun p i => ?_)
  have h1 := h p i
  have h2 (g : Y ⟶ A) : (P.fiber.obj p).functor.map g ≫ pointCharacter e (N.point i) =
      push (J := π) (N.point i).left.functor (N.point i).hom.iso (π.map g ≫ e.hom) :=
    map_comp_push _ _ _ _
  rw [h2, h2, ← cancel_epi ((N.point i).hom.iso.hom.app Y)] at h1
  have h3 (f : π.obj Y ⟶ 𝟙_ F) := hom_comp_push (J := π) (N.point i).left.functor
    (N.point i).hom.iso f
  exact (cancel_mono _).1 ((h3 _).symm.trans (h1.trans (h3 _)))

end

namespace BaseChangeCone

variable {X : BaseChangeCone P} {A : E} [MonObj A] (e : UniversalCharacter π A)
  {σ : PointNumbering N X.target}

/-- The universal character that corresponds to a numbering is unique. -/
theorem Corresponds.eq_character [CharZero k] [IsMultifusion k F]
    {χ χ' : UniversalCharacter X.base A} (h : X.Corresponds e χ σ)
    (h' : X.Corresponds e χ' σ) : χ = χ' := by
  obtain ⟨θ, hθ⟩ := (χ.bijective A).2 χ'.hom
  have h1 : θ = 𝟙 A := N.hom_ext_of_character e fun p i => hom_ext_of_simple k fun a =>
    (unitScalar k (SuperVec k).1).injective <| by
      rw [CategoryTheory.Functor.map_id, Category.id_comp, ← h' p i a, ← hθ, ← Category.assoc, ← h,
        unitValue_comp, X.map_comp_pushLeg]
  subst h1
  exact UniversalCharacter.ext (by simpa using hθ)

/-! ### Coordinates -/

variable {B : E} [MonObj B] (ε : UniversalCharacter X.base B)
  {ζ : ∀ p, Fin ((N.sheets.obj p).last + 1) →
    ((P.fiber.obj p).functor.obj B ⟶ 𝟙_ (SuperVec k).1)}
  (hζ : ∀ p i b, (σ.equiv p i).toFun (unitValue (X.target.obj p).central (X.pushLeg ε.hom p) b) =
    unitScalar k (SuperVec k).1 (b ≫ ζ p i))

include hζ

/-- The coordinates are natural. -/
private theorem map_coordinates {p q : P.Obj} (g : p ⟶ q)
    (i : Fin ((N.sheets.obj p).last + 1)) :
    (P.fiber.map g).iso.hom.app B ≫ ζ q (Equiv.toFun (N.sheets.map g) i) = ζ p i := by
  refine hom_ext_of_simple k fun b => (unitScalar k (SuperVec k).1).injective ?_
  rw [← Category.assoc, ← hζ, ← X.unitMap_unitValue, σ.equiv_map, hζ]

variable [IsMultifusion k E]

/-- The elements are determined by the coordinates, which are arbitrary. -/
private theorem bijective_coordinates (p : P.Obj) : Function.Bijective
    fun (b : 𝟙_ _ ⟶ (P.fiber.obj p).functor.obj B) i => unitScalar k _ (b ≫ ζ p i) := by
  have h1 : (fun (b : 𝟙_ _ ⟶ (P.fiber.obj p).functor.obj B) i => unitScalar k _ (b ≫ ζ p i)) =
      (fun (a : (X.target.obj p).Unit) i => (σ.equiv p i).toFun a) ∘
        unitValue (X.target.obj p).central (X.pushLeg ε.hom p) :=
    funext fun b => funext fun i => (hζ p i b).symm
  exact h1 ▸ (σ.bijective_toFun p).comp (X.bijective_unitValue ε.bijective p)

variable [CharZero k]

/-- Morphisms between values at a point of `Spec E` are determined by the coordinates. -/
private theorem hom_ext_of_coordinates {p : P.Obj} {Y : E}
    {h h' : (P.fiber.obj p).functor.obj Y ⟶ (P.fiber.obj p).functor.obj B}
    (H : ∀ i, h ≫ ζ p i = h' ≫ ζ p i) : h = h' := by
  let K := (X.target.obj p).central
  have : K.Additive := ((X.target.obj p).toCentralCat.central.linear 0).1
  have := isMultifusion_endUnit (X.target.obj p).isMultifusion
  refine (X.bijective_pushLeg ε.bijective p Y).1 (eq_of_even k two_ne_zero K fun a => ?_)
  have h1 : a ≫ h = a ≫ h' := (bijective_coordinates ε hζ p).1 (funext fun i => by
    simp only [Category.assoc, H])
  rw [← K.map_comp_assoc, ← K.map_comp_assoc, h1]

/-- Morphisms to `B` are determined by the coordinates. -/
private theorem hom_ext_of_map_coordinates {Y : E} {h h' : Y ⟶ B} (H : ∀ p i,
    (P.fiber.obj p).functor.map h ≫ ζ p i = (P.fiber.obj p).functor.map h' ≫ ζ p i) : h = h' := by
  have := P.full_faithful_evaluation.2
  exact P.evaluation.map_injective (NatTrans.ext (funext fun p =>
    hom_ext_of_coordinates ε hζ (H p)))

/-- A morphism that respects the coordinates. -/
private theorem exists_hom_of_coordinates : ∃ θ : A ⟶ B, ∀ p i,
    (P.fiber.obj p).functor.map θ ≫ ζ p i = pointCharacter e (N.point i) := by
  choose f hf using fun p (i : Fin ((N.sheets.obj p).last + 1)) =>
    (bijective_coordinates ε hζ p).2 (Pi.single i 1)
  have hf' (p i j) : f p i ≫ ζ p j = (Pi.single i 1 : _ → k) j • 𝟙 (𝟙_ (SuperVec k).1) :=
    (unitScalar k (SuperVec k).1).injective
      ((congrFun (hf p i) j).trans (unitScalar_smul k _).symm)
  let θ (p : P.Obj) : (P.fiber.obj p).functor.obj A ⟶ (P.fiber.obj p).functor.obj B :=
    ∑ i, pointCharacter e (N.point i) ≫ f p i
  have hθ (p i) : θ p ≫ ζ p i = pointCharacter e (N.point i) := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single i]
    · rw [Category.assoc, hf', Pi.single_eq_same, one_smul, Category.comp_id]
    · intro j _ hj
      rw [Category.assoc, hf', Pi.single_eq_of_ne hj.symm, zero_smul, Limits.comp_zero]
    · simp
  have hθ' {p q : P.Obj} (g : p ⟶ q) :
      (P.fiber.map g).iso.hom.app A ≫ θ q = θ p ≫ (P.fiber.map g).iso.hom.app B := by
    let φ := (P.fiber.map g).iso.app A
    refine (cancel_epi φ.inv).1 ((φ.inv_hom_id_assoc _).trans ?_)
    refine hom_ext_of_coordinates ε hζ fun i => ?_
    obtain ⟨i, (rfl : Equiv.toFun (N.sheets.map g) i = _)⟩ := Equiv.surjective (N.sheets.map g) i
    rw [hθ, Category.assoc, Category.assoc, map_coordinates ε hζ, hθ,
      ← pointCharacter_map e (P.fiber.map g) (N.nonempty_map g i).some]
    exact (φ.inv_hom_id_assoc _).symm
  have := P.full_faithful_evaluation.1
  obtain ⟨t, ht⟩ := P.evaluation.map_surjective (X := A) (Y := B)
    { app := θ
      naturality := fun _ _ g => hθ' g }
  exact ⟨t, fun p i => (congrArg (fun s => s.app p ≫ ζ p i) ht).trans (hθ p i)⟩

variable {θ : A ⟶ B}
  (hθ : ∀ p i, (P.fiber.obj p).functor.map θ ≫ ζ p i = pointCharacter e (N.point i))

include hθ

/-- The morphism that respects the coordinates is a morphism of algebras. -/
private theorem isMonHom_of_coordinates (hζ₁ : ∀ p i, η[_] ≫ ζ p i = 𝟙 _)
    (hζ₂ : ∀ p i, μ[_] ≫ ζ p i = (ζ p i ⊗ₘ ζ p i) ≫ (λ_ _).hom) : IsMonHom θ where
  one_hom := hom_ext_of_map_coordinates ε hζ fun p i => by
    refine (cancel_epi (Functor.LaxMonoidal.ε (P.fiber.obj p).functor)).1 ?_
    have h1 := one_comp_pointCharacter e (N.point i)
    have h2 := hζ₁ p i
    rw [Functor.obj.η_def, Category.assoc] at h1 h2
    rw [Functor.map_comp_assoc, hθ, h1, h2]
  mul_hom := hom_ext_of_map_coordinates ε hζ fun p i => by
    refine (cancel_epi (Functor.LaxMonoidal.μ (P.fiber.obj p).functor A A)).1 ?_
    have h1 := mul_comp_pointCharacter e (N.point i)
    have h2 := hζ₂ p i
    rw [Functor.obj.μ_def, Category.assoc] at h1 h2
    rw [Functor.map_comp_assoc, hθ, h1, Functor.map_comp_assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, h2, tensorHom_comp_tensorHom_assoc, hθ]

variable [IsMultifusion k F]

/-- The morphism that respects the coordinates is an isomorphism. -/
private theorem isIso_of_coordinates (hπ : IsDominant π) : IsIso θ := by
  have : Mono θ := ⟨fun {Y} g g' h => N.hom_ext_of_character e fun p i => by
    rw [← hθ, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]⟩
  obtain ⟨r, hr⟩ := exists_retraction k θ
  refine ⟨r, hr, hom_ext_of_map_coordinates ε hζ fun p i => hom_ext_of_simple k fun b => ?_⟩
  let t := (P.fiber.obj p).functor
  -- the characters of the points take arbitrary values
  let c (i : Fin ((N.sheets.obj p).last + 1)) : {χ : t.obj A ⟶ 𝟙_ (SuperVec k).1 //
      η[t.obj A] ≫ χ = 𝟙 _ ∧ μ[t.obj A] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ _).hom} :=
    ⟨pointCharacter e (N.point i), one_comp_pointCharacter e _, mul_comp_pointCharacter e _⟩
  have hc : Function.Injective c := fun i j hij => by
    obtain ⟨f⟩ := nonempty_iso_of_evaluation k π hπ e.bijective (congrArg Subtype.val hij)
    exact N.eq_of_hom f.hom
  obtain ⟨a, ha⟩ := surjective_of_linearIndependent
    ((linearIndependent_character k (t.obj A)).comp c hc)
      fun i => unitScalar k (SuperVec k).1 (b ≫ ζ p i)
  have h1 : a ≫ t.map θ = b := (bijective_coordinates ε hζ p).1 (funext fun i =>
    (congrArg (unitScalar k (SuperVec k).1) ((Category.assoc _ _ _).trans
      (congrArg (a ≫ ·) (hθ p i)))).trans (congrFun ha i))
  rw [← h1, Category.assoc, Category.assoc, ← t.map_comp_assoc, ← t.map_comp_assoc, reassoc_of% hr,
    Category.comp_id]

omit hζ hθ in
/-- **Every numbering corresponds to a universal character.** -/
theorem exists_corresponds (hπ : IsDominant π) (σ : PointNumbering N X.target) :
    ∃ χ : UniversalCharacter X.base A, X.Corresponds e χ σ := by
  have := isMultifusion_endUnit X.source.isMultifusion
  have := (X.source.toCentralCat.central.linear 0).1
  have := (X.source.toCentralCat.central.linear 0).2
  obtain ⟨B, _, _, ε, hε, hε₁, hε₂⟩ := exists_unit_algebra k X.base
  let ε' : UniversalCharacter X.base B := ⟨ε, hε₁, hε₂, hε⟩
  choose ζ hζ₁ hζ₂ hζ using fun p i => (X.target.obj p).exists_character_of_point
    (X.one_pushLeg hε₁ p) (X.mul_pushLeg hε₂ p) two_ne_zero (σ.equiv p i)
  obtain ⟨θ, hθ⟩ := exists_hom_of_coordinates e ε' hζ
  have := isMonHom_of_coordinates e ε' hζ hθ hζ₁ hζ₂
  have := isIso_of_coordinates e ε' hζ hθ hπ
  refine ⟨ε'.comp θ, fun p i a => ?_⟩
  rw [← hθ, ← Category.assoc, ← hζ, unitValue_comp, X.map_comp_pushLeg]
  rfl

end BaseChangeCone

end FurtherProofs.MultifusionClassification
