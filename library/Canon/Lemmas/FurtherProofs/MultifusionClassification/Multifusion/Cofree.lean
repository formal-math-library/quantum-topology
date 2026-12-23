import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EtaleDegree

/-!
# Semisimplicity along a faithful symmetric functor

Let `U : S ⥤ T` be a faithful braided functor from a rigid symmetric category to a finite
semisimple category, and let `c : U A ⟶ 𝟙` be universal among maps from images of objects of `S`
to the unit.  Then `A` is a commutative algebra and `c` a homomorphism.  If `c` has a section that
is linear over `U A`, then `A` is separable, so in characteristic zero its unit splits, and a
section of the unit averages morphisms of `T` to morphisms of `S`: thus `S` is multifusion.

## Main definitions

* `IsCofree U c`: maps to `A` are the same as maps from images to the unit.
* `IsCofree.monObj`: the algebra structure.

## Main results

* `IsCofree.slice_bijective`: maps `w ⟶ A ⊗ y` are the same as maps `U w ⟶ U y`.
* `IsCofree.isMultifusion`: the criterion.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory MonObj Functor

namespace FurtherProofs.MultifusionClassification.Etale

variable {S : Type u₁} [Category.{v₁} S] [MonoidalCategory S] {T : Type u₂} [Category.{v₂} T]
  [MonoidalCategory T] (U : S ⥤ T)

section Product

variable {U} [U.Monoidal] {x y z x' y' : S}

/-- The product of two maps to the unit. -/
def prod (φ : U.obj x ⟶ 𝟙_ T) (ψ : U.obj y ⟶ 𝟙_ T) : U.obj (x ⊗ y) ⟶ 𝟙_ T :=
  OplaxMonoidal.δ U x y ≫ (φ ⊗ₘ ψ) ≫ (λ_ _).hom

/-- The product, one factor after the other. -/
theorem prod_eq (φ : U.obj x ⟶ 𝟙_ T) (ψ : U.obj y ⟶ 𝟙_ T) :
    prod φ ψ = OplaxMonoidal.δ U x y ≫ φ ▷ U.obj y ≫ (λ_ _).hom ≫ ψ := by
  rw [prod, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]

/-- A map into the first factor may be moved into the product. -/
theorem map_whiskerRight_prod (f : x' ⟶ x) (φ : U.obj x ⟶ 𝟙_ T) (ψ : U.obj y ⟶ 𝟙_ T) :
    U.map (f ▷ y) ≫ prod φ ψ = prod (U.map f ≫ φ) ψ := by
  simp [prod, MonoidalCategory.tensorHom_def]

/-- A map into the second factor may be moved into the product. -/
theorem map_whiskerLeft_prod (f : y' ⟶ y) (φ : U.obj x ⟶ 𝟙_ T) (ψ : U.obj y ⟶ 𝟙_ T) :
    U.map (x ◁ f) ≫ prod φ ψ = prod φ (U.map f ≫ ψ) := by
  simp [prod, MonoidalCategory.tensorHom_def']

/-- The unit is neutral on the left. -/
theorem prod_unit_left (φ : U.obj x ⟶ 𝟙_ T) :
    prod (OplaxMonoidal.η U) φ = U.map (λ_ x).hom ≫ φ := by
  simp [prod, MonoidalCategory.tensorHom_def]

/-- The unit is neutral on the right. -/
theorem prod_unit_right (φ : U.obj x ⟶ 𝟙_ T) :
    prod φ (OplaxMonoidal.η U) = U.map (ρ_ x).hom ≫ φ := by
  simp [prod, MonoidalCategory.tensorHom_def', unitors_equal]

/-- Products of maps to the unit are associative. -/
theorem prod_assoc (φ : U.obj x ⟶ 𝟙_ T) (ψ : U.obj y ⟶ 𝟙_ T) (χ : U.obj z ⟶ 𝟙_ T) :
    prod (prod φ ψ) χ = U.map (α_ x y z).hom ≫ prod φ (prod ψ χ) := by
  have h₁ : (prod φ ψ ⊗ₘ χ) = OplaxMonoidal.δ U x y ▷ _ ≫ ((φ ⊗ₘ ψ) ⊗ₘ χ) ≫ (λ_ _).hom ▷ _ := by
    simp only [prod, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  have h₂ : (φ ⊗ₘ prod ψ χ) = _ ◁ OplaxMonoidal.δ U y z ≫ (φ ⊗ₘ ψ ⊗ₘ χ) ≫ _ ◁ (λ_ _).hom := by
    simp only [prod, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  have h₃ : (λ_ (𝟙_ T)).hom ▷ 𝟙_ T ≫ (λ_ _).hom = (α_ _ _ _).hom ≫ _ ◁ (λ_ _).hom ≫ (λ_ _).hom := by
    monoidal
  change _ ≫ (prod φ ψ ⊗ₘ χ) ≫ _ = _ ≫ _ ≫ (φ ⊗ₘ prod ψ χ) ≫ _
  rw [h₁, h₂]
  simp only [Category.assoc]
  rw [h₃, associator_naturality_assoc, OplaxMonoidal.associativity_assoc]

end Product

variable {A : S} (c : U.obj A ⟶ 𝟙_ T)

/-- Maps from the image of an object to the unit are the same as maps from the object to `A`. -/
def IsCofree : Prop := ∀ z : S, Function.Bijective fun f : z ⟶ A => U.map f ≫ c

namespace IsCofree

variable {U c} (h : IsCofree U c) {z : S}

omit [MonoidalCategory S] in
include h in
/-- Maps to `A` with the same composite with `c` are equal. -/
theorem hom_ext {f g : z ⟶ A} (hfg : U.map f ≫ c = U.map g ≫ c) : f = g := (h z).1 hfg

/-- The map to `A` given by a map to the unit. -/
noncomputable def lift (φ : U.obj z ⟶ 𝟙_ T) : z ⟶ A := ((h z).2 φ).choose

omit [MonoidalCategory S] in
/-- The property of the map to `A`. -/
@[simp]
theorem map_lift (φ : U.obj z ⟶ 𝟙_ T) : U.map (h.lift φ) ≫ c = φ := ((h z).2 φ).choose_spec

variable [U.Monoidal]

/-- The algebra structure. -/
@[reducible]
noncomputable def monObj : MonObj A where
  one := h.lift (OplaxMonoidal.η U)
  mul := h.lift (prod c c)
  one_mul := h.hom_ext <| by
    rw [U.map_comp, Category.assoc, map_lift, map_whiskerRight_prod, map_lift, prod_unit_left]
  mul_one := h.hom_ext <| by
    rw [U.map_comp, Category.assoc, map_lift, map_whiskerLeft_prod, map_lift, prod_unit_right]
  mul_assoc := h.hom_ext <| by
    simp only [U.map_comp, Category.assoc, map_lift, map_whiskerLeft_prod, map_whiskerRight_prod,
      prod_assoc]

/-- The map to `y` given by a map to `A ⊗ y`. -/
def slice (c : U.obj A ⟶ 𝟙_ T) {w y : S} (f : w ⟶ A ⊗ y) : U.obj w ⟶ U.obj y :=
  U.map f ≫ OplaxMonoidal.δ U A y ≫ c ▷ U.obj y ≫ (λ_ _).hom

/-- Slices are natural in the source. -/
theorem map_comp_slice {w w' y : S} (g : w' ⟶ w) (f : w ⟶ A ⊗ y) :
    slice c (g ≫ f) = U.map g ≫ slice c f := by
  simp [slice]

/-- Slices are natural in the target. -/
theorem slice_comp_map {w y y' : S} (f : w ⟶ A ⊗ y) (g : y ⟶ y') :
    slice c (f ≫ A ◁ g) = slice c f ≫ U.map g := by
  simp only [slice, U.map_comp, Category.assoc]
  rw [← OplaxMonoidal.δ_natural_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- Slices through a dual. -/
theorem slice_homEquiv {w y y' : S} [ExactPairing y' y] (g : w ⊗ y' ⟶ A) :
    slice c (tensorRightHomEquiv w y' y A g) =
      @tensorRightHomEquiv _ _ _ (U.obj w) (U.obj y') (U.obj y) (𝟙_ T)
        (Functor.Monoidal.mapExactPairing U y' y) (LaxMonoidal.μ U w y' ≫ U.map g ≫ c) ≫
          (λ_ _).hom := by
  let _ := Functor.Monoidal.mapExactPairing U y' y
  change U.map ((ρ_ w).inv ≫ w ◁ η_ y' y ≫ (α_ _ _ _).inv ≫ g ▷ y) ≫ _ =
    ((ρ_ (U.obj w)).inv ≫ _ ◁ (LaxMonoidal.ε U ≫ U.map (η_ y' y) ≫ OplaxMonoidal.δ U y' y) ≫
      (α_ _ _ _).inv ≫ (LaxMonoidal.μ U w y' ≫ U.map g ≫ c) ▷ _) ≫ _
  simp only [U.map_comp, Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.μ_δ_assoc]

include h in
/-- Maps to `A ⊗ y` are the same as maps from the image to the image of `y`. -/
theorem slice_bijective {w y : S} (y' : S) [ExactPairing y' y] :
    Function.Bijective fun f : w ⟶ A ⊗ y => slice c f := by
  let _ := Functor.Monoidal.mapExactPairing U y' y
  have h' : (fun f : w ⟶ A ⊗ y => slice c f) =
      (λ_ (U.obj y)).homToEquiv ∘ tensorRightHomEquiv (U.obj w) (U.obj y') (U.obj y) (𝟙_ T) ∘
        (Functor.Monoidal.μIso U w y').symm.homFromEquiv ∘ (fun g => U.map g ≫ c) ∘
          (tensorRightHomEquiv w y' y A).symm := by
    funext f
    obtain ⟨g, rfl⟩ := (tensorRightHomEquiv w y' y A).surjective f
    simpa using slice_homEquiv (c := c) (y := y) g
  rw [h']
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp ((Equiv.bijective _).comp
    ((h _).comp (Equiv.bijective _))))

/-- The slice of the unit is the identity. -/
theorem slice_unit (y : S) :
    let _ := h.monObj
    slice c ((λ_ y).inv ≫ η[A] ▷ y) = 𝟙 (U.obj y) := by
  have h₁ : U.map (h.lift (OplaxMonoidal.η U)) ≫ c = _ := h.map_lift _
  change slice c ((λ_ y).inv ≫ h.lift (OplaxMonoidal.η U) ▷ y) = _
  simp only [slice, U.map_comp, Category.assoc]
  rw [← OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight_assoc, h₁]
  simp

/-- The copairing given by a splitting of the map to the unit. -/
noncomputable def copairing (A' : S) [ExactPairing A' A] (s : 𝟙_ T ⟶ U.obj A) : 𝟙_ S ⟶ A ⊗ A :=
  ((h.slice_bijective A').2 (OplaxMonoidal.η U ≫ s)).choose

/-- The slice of the copairing. -/
theorem slice_copairing (A' : S) [ExactPairing A' A] (s : 𝟙_ T ⟶ U.obj A) :
    slice c (h.copairing A' s) = OplaxMonoidal.η U ≫ s :=
  ((h.slice_bijective A').2 (OplaxMonoidal.η U ≫ s)).choose_spec

/-- A product of maps to the unit, along a slice. -/
theorem map_comp_prod {w y : S} (f : w ⟶ A ⊗ y) (φ : U.obj y ⟶ 𝟙_ T) :
    U.map f ≫ prod c φ = slice c f ≫ φ := by
  simp [slice, prod, MonoidalCategory.tensorHom_def]

/-- The product carries the copairing to the unit. -/
theorem copairing_mul (A' : S) [ExactPairing A' A] {s : 𝟙_ T ⟶ U.obj A} (hs : s ≫ c = 𝟙 _) :
    let _ := h.monObj
    h.copairing A' s ≫ μ[A] = η[A] := by
  refine h.hom_ext ?_
  change U.map (h.copairing A' s ≫ h.lift (prod c c)) ≫ c = U.map (h.lift _) ≫ c
  rw [U.map_comp, Category.assoc, map_lift, map_lift, map_comp_prod, slice_copairing,
    Category.assoc, hs, Category.comp_id]

/-- The slice of a right whiskering. -/
theorem slice_whiskerRight {w y y' : S} (f : w ⟶ A ⊗ y') :
    slice c (f ▷ y ≫ (α_ A y' y).hom) =
      OplaxMonoidal.δ U w y ≫ slice c f ▷ U.obj y ≫ LaxMonoidal.μ U y' y := by
  simp only [slice, U.map_comp, Category.assoc, comp_whiskerRight,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator, Functor.Monoidal.μ_δ_assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  simp [-LaxMonoidal.left_unitality]

/-- The slice of a left whiskering. -/
theorem slice_whiskerLeft {w x y : S} (f : w ⟶ A ⊗ y) (φ : U.obj x ⟶ 𝟙_ T) (g : x ⊗ A ⟶ A)
    (hg : U.map g ≫ c = prod φ c) :
    slice c (x ◁ f ≫ (α_ x A y).inv ≫ g ▷ y) =
      OplaxMonoidal.δ U x w ≫ (φ ⊗ₘ slice c f) ≫ (λ_ _).hom := by
  simp only [slice, U.map_comp, Category.assoc]
  rw [← OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight_assoc, hg]
  simp only [prod, comp_whiskerRight, Category.assoc, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, MonoidalCategory.tensorHom_def',
    MonoidalCategory.whiskerLeft_comp]
  simp [-LaxMonoidal.left_unitality, -LaxMonoidal.right_unitality]

/-- The copairing is central. -/
theorem copairing_comm (A' : S) [ExactPairing A' A] {s : 𝟙_ T ⟶ U.obj A}
    (hs : (λ_ (U.obj A)).inv ≫ s ▷ U.obj A ≫ LaxMonoidal.μ U A A ≫ U.map (h.lift (prod c c)) =
      c ≫ s) :
    let _ := h.monObj
    (λ_ A).inv ≫ h.copairing A' s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      (ρ_ A).inv ≫ A ◁ h.copairing A' s ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
  refine (h.slice_bijective A').1 ?_
  change slice c ((λ_ A).inv ≫ h.copairing A' s ▷ A ≫ (α_ A A A).hom ≫ A ◁ h.lift (prod c c)) =
    slice c ((ρ_ A).inv ≫ A ◁ h.copairing A' s ≫ (α_ A A A).inv ≫ h.lift (prod c c) ▷ A)
  rw [map_comp_slice, map_comp_slice (ρ_ A).inv, slice_whiskerLeft _ c _ (h.map_lift _),
    slice_copairing, ← Category.assoc (h.copairing A' s ▷ A), slice_comp_map, slice_whiskerRight,
    slice_copairing]
  have h₁ : U.map (ρ_ A).inv ≫ OplaxMonoidal.δ U A (𝟙_ S) ≫ (c ⊗ₘ OplaxMonoidal.η U ≫ s) ≫
      (λ_ (U.obj A)).hom = c ≫ s := by
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← OplaxMonoidal.right_unitality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      unitors_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [h₁, ← hs, OplaxMonoidal.left_unitality]
  simp only [comp_whiskerRight, Category.assoc]

end IsCofree

section Braided

variable {U c}

/-- Products of maps to the unit are commutative. -/
theorem map_braiding_prod [BraidedCategory S] [BraidedCategory T] [U.Braided] {x y : S}
    (φ : U.obj x ⟶ 𝟙_ T) (ψ : U.obj y ⟶ 𝟙_ T) :
    U.map (β_ x y).hom ≫ prod ψ φ = prod φ ψ := by
  rw [prod, prod, Functor.map_braiding, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, ← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor,
    unitors_equal]

/-- The algebra is commutative. -/
theorem IsCofree.isCommMonObj [BraidedCategory S] [BraidedCategory T] [U.Braided]
    (h : IsCofree U c) :
    let _ := h.monObj
    IsCommMonObj A :=
  let _ := h.monObj
  { mul_comm := h.hom_ext <| by
      change U.map ((β_ A A).hom ≫ h.lift (prod c c)) ≫ c = U.map (h.lift (prod c c)) ≫ c
      rw [U.map_comp, Category.assoc, h.map_lift, map_braiding_prod] }

/-- A retraction onto the unit gives generalised inverses. -/
theorem IsCofree.exists_regular [U.Monoidal] (h : IsCofree U c) {r : A ⟶ 𝟙_ S}
    (hr : h.lift (OplaxMonoidal.η U) ≫ r = 𝟙 _)
    {z z' : S} (y : S) [ExactPairing y z] (y' : S) [ExactPairing y' z']
    (f : z ⟶ z') {g : U.obj z' ⟶ U.obj z} (hg : U.map f ≫ g ≫ U.map f = U.map f) :
    ∃ g' : z' ⟶ z, f ≫ g' ≫ f = f := by
  obtain ⟨g, rfl⟩ := (h.slice_bijective (w := z') y).2 g
  refine ⟨g ≫ r ▷ z ≫ (λ_ z).hom, ?_⟩
  have hf : f ≫ g ≫ A ◁ f = f ≫ (λ_ z').inv ≫ h.lift (OplaxMonoidal.η U) ▷ z' := by
    refine (h.slice_bijective y').1 ?_
    have h₁ : slice c ((λ_ z').inv ≫ h.lift (OplaxMonoidal.η U) ▷ z') = 𝟙 _ := h.slice_unit z'
    change slice c _ = slice c _
    rw [map_comp_slice, slice_comp_map, hg, map_comp_slice, h₁, Category.comp_id]
  simp only [Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, reassoc_of% hf, ← comp_whiskerRight_assoc,
    hr, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

variable {k : Type w} [Field k] [Preadditive S] [MonoidalPreadditive S] [Preadditive T]
  [MonoidalPreadditive T] [Linear k S] [MonoidalLinear k S] [Linear k T]

/-- **A rigid linear symmetric category with a faithful braided functor to a finite semisimple
category is multifusion** as soon as maps to the unit there are represented by an algebra whose
augmentation splits. -/
theorem IsCofree.isMultifusion [CharZero k] [SymmetricCategory S] [BraidedCategory T]
    [RigidCategory S] [HasFiniteBiproducts S] [IsIdempotentComplete S] [U.Braided] [U.Additive]
    [U.Linear k] [U.Faithful] (hT : Linear.IsFiniteSemisimple k T) (h : IsCofree U c)
    {s : 𝟙_ T ⟶ U.obj A} (hs : s ≫ c = 𝟙 _)
    (hs' : (λ_ (U.obj A)).inv ≫ s ▷ U.obj A ≫ LaxMonoidal.μ U A A ≫ U.map (h.lift (prod c c)) =
      c ≫ s) : TensorCat.IsMultifusion k S := by
  obtain ⟨r, hr⟩ : ∃ r : A ⟶ 𝟙_ S, h.lift (OplaxMonoidal.η U) ≫ r = 𝟙 _ := by
    let _ := h.monObj
    have := h.isCommMonObj
    refine exists_one_comp_eq_id (k := k) (A := A) (e := h.copairing (ᘁA) s)
      (h.copairing_comm _ hs') (h.copairing_mul _ hs) Aᘁ hT U fun t ht => ?_
    have h₁ : U.map (t ≫ h.lift (OplaxMonoidal.η U)) ≫ c = U.map 0 ≫ c :=
      congrArg (fun f => U.map f ≫ c) ht
    rw [U.map_comp, Category.assoc, h.map_lift, U.map_zero, zero_comp] at h₁
    refine (U.map_eq_zero_iff).1 ?_
    rw [← cancel_mono (OplaxMonoidal.η U), h₁, zero_comp]
  have hreg {X Y : S} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
    obtain ⟨g, hg⟩ := Linear.IsFiniteSemisimple.exists_regular hT (U.map f)
    exact h.exists_regular hr (ᘁX) (ᘁY) f hg
  have hfin (X Y : S) : Module.Finite k (X ⟶ Y) := by
    have := hT.2.1 (U.obj X) (U.obj Y)
    exact Module.Finite.of_injective (U.mapLinearMap k : (X ⟶ Y) →ₗ[k] _) U.map_injective
  obtain ⟨t, ht⟩ := hT.2.2
  let J := {j : t // ∃ (z : S) (p : U.obj z ⟶ j.1), p ≠ 0}
  choose z p hp using fun j : J => j.2
  have hG (X : S) (hX : 𝟙 X ≠ 0) : ∃ (j : J) (f : Aᘁ ⊗ z j ⟶ X), f ≠ 0 := by
    obtain ⟨n, V, i, q, hV, hsum⟩ := Linear.IsFiniteSemisimple.exists_cover hT (U.obj X)
    obtain ⟨a, ha⟩ : ∃ a, q a ≫ i a ≠ 0 := by
      by_contra! hcon
      refine hX ((U.map_eq_zero_iff).1 ?_)
      rw [U.map_id, ← hsum, Finset.sum_eq_zero fun a _ => hcon a]
    obtain ⟨W, hW, ⟨e⟩⟩ := ht (V a) (hV a)
    have := hV a
    have : Simple W := Simple.of_iso e.symm
    have hq : q a ≫ e.hom ≠ 0 := fun h0 => ha (by
      rw [← Category.comp_id (q a), ← e.hom_inv_id, ← Category.assoc (q a), h0, zero_comp,
        zero_comp])
    let j : J := ⟨⟨W, hW⟩, X, q a ≫ e.hom, hq⟩
    obtain ⟨g, hg⟩ := Linear.IsFiniteSemisimple.exists_regular hT (p j)
    have hiso : IsIso (g ≫ p j) := by
      refine hT.isIso_of_ne_zero (S := W) (T := W) fun h0 => hp j ?_
      rw [← hg, h0, comp_zero]
    obtain ⟨f, hf⟩ := (h.slice_bijective (w := z j) (ᘁX)).2 (p j ≫ e.inv ≫ i a)
    refine ⟨j, (tensorLeftHomEquiv (z j) A Aᘁ X).symm f, fun h0 => ha ?_⟩
    have hf0 : f = 0 := by
      rw [Equiv.symm_apply_eq] at h0
      simpa [tensorLeftHomEquiv] using h0
    have h1 : p j ≫ e.inv ≫ i a = 0 := by
      rw [← hf, hf0]
      simp [slice]
    have h2 : (g ≫ p j) ≫ e.inv ≫ i a = 0 := by rw [Category.assoc, h1, comp_zero]
    have h3 : i a = 0 := by
      rw [← cancel_epi e.inv, ← cancel_epi (g ≫ p j), h2, comp_zero, comp_zero]
    rw [h3, comp_zero]
  exact SemisimpleAbelian.isMultifusion_of_regular k hreg hfin (fun j : J => Aᘁ ⊗ z j) hG
    ⟨inferInstance⟩ inferInstance inferInstance

end Braided

end FurtherProofs.MultifusionClassification.Etale
