/-
How far the bimonoid of an oplax braided functor is from being cocommutative.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.CoinvariantsBimonoid

/-!
# The cobracket of a bimonoid of coinvariants

Let `F` be a linear oplax braided functor and `M` a cocommutative comonoid whose double braiding is
`1 + h • p`.  The opposite comultiplication of the comonoid `F (M ⊗ M)` minus the comultiplication
is `h` times the image of the comultiplication of `M ⊗ M` with `p` inserted between the two middle
copies.  For the functor of coinvariants of modules over a Hopf monoid `B` and the comonoid `B` this
is the given cobracket of `B`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.twistedComul`: the comultiplication with an endomorphism inserted.
* `FurtherTheorems.EtingofKazhdan.coinvariantCobracket`: the cobracket.

## Main results

* `FurtherTheorems.EtingofKazhdan.smul_coinvariantCobracket`: the opposite comultiplication minus the
  comultiplication.
* `FurtherTheorems.EtingofKazhdan.toCoinvariants_coinvariantCobracket`: the cobracket of `B`.
-/

noncomputable section

universe v v' u u' w

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of two factors, applied to the two middle ones of four. -/
def middle {X : C} (f : X ⊗ X ⟶ X ⊗ X) : (X ⊗ X) ⊗ X ⊗ X ⟶ (X ⊗ X) ⊗ X ⊗ X :=
  (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫ X ◁ f ▷ X ≫ X ◁ (α_ X X X).hom ≫
    (α_ X X (X ⊗ X)).inv

/-- Endomorphisms of the two middle factors compose. -/
@[reassoc]
theorem middle_comp {X : C} (f g : X ⊗ X ⟶ X ⊗ X) : middle f ≫ middle g = middle (f ≫ g) := by
  simp [middle]

/-- The identity of the two middle factors. -/
theorem middle_id (X : C) : middle (𝟙 (X ⊗ X)) = 𝟙 _ := by
  simp [middle]

variable [BraidedCategory C]

/-- The braiding of two products of two objects. -/
theorem braiding_tensor_tensor (X₁ X₂ Y₁ Y₂ : C) : (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom =
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) ≫ tensorμ Y₁ X₁ Y₂ X₂ := by
  simp [tensorμ, MonoidalCategory.tensorHom_def]

variable (M : C) [ComonObj M]

/-- The comultiplication of two factors, followed by an endomorphism of the two middle copies and
the exchange of the factors. -/
def twistedComul (f : M ⊗ M ⟶ M ⊗ M) : M ⊗ M ⟶ (M ⊗ M) ⊗ M ⊗ M :=
  (Δ[M] ⊗ₘ Δ[M]) ≫ middle f ≫ ((β_ M M).hom ⊗ₘ (β_ M M).hom) ≫ tensorμ M M M M

/-- The comultiplication of `M ⊗ M`, without an endomorphism inserted. -/
theorem twistedComul_id [IsCommComonObj M] : twistedComul M (𝟙 _) = Δ[M ⊗ M] := by
  rw [twistedComul, middle_id, Category.id_comp, tensorHom_comp_tensorHom_assoc,
    IsCommComonObj.comul_comm, Comon.tensorObj_comul]

/-- The opposite comultiplication of `M ⊗ M` inserts the double braiding. -/
theorem comul_braiding : Δ[M ⊗ M] ≫ (β_ (M ⊗ M) (M ⊗ M)).hom =
    twistedComul M ((β_ M M).hom ≫ (β_ M M).hom) := by
  rw [Comon.tensorObj_comul, braiding_tensor_tensor, twistedComul, ← middle_comp]
  simp only [Category.assoc]
  rfl

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {R : Type w} [CommRing R] [Linear R C]
  [MonoidalLinear R C] {h : R}

omit [BraidedCategory C] in
/-- Endomorphisms of the two middle factors are linear in the given one. -/
theorem middle_add_smul {X : C} (f p : X ⊗ X ⟶ X ⊗ X) :
    middle (f + h • p) = middle f + h • middle p := by
  simp [middle]

/-- The comultiplication with an endomorphism inserted is linear in it. -/
theorem twistedComul_add_smul (f p : M ⊗ M ⟶ M ⊗ M) :
    twistedComul M (f + h • p) = twistedComul M f + h • twistedComul M p := by
  simp [twistedComul, middle_add_smul, Preadditive.add_comp, Preadditive.comp_add]

attribute [local instance] Functor.obj.instComonObj

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] [Preadditive D]
  [Linear R D] (F : C ⥤ D) [F.OplaxMonoidal] [F.Additive] [F.Linear R]

/-- The cobracket on `F (M ⊗ M)`: the image of the comultiplication of `M ⊗ M` with an endomorphism
inserted. -/
def coinvariantCobracket (p : M ⊗ M ⟶ M ⊗ M) :
    F.obj (M ⊗ M) ⟶ F.obj (M ⊗ M) ⊗ F.obj (M ⊗ M) :=
  F.map (twistedComul M p) ≫ δ F (M ⊗ M) (M ⊗ M)

/-- The opposite comultiplication minus the comultiplication is `h` times the cobracket. -/
theorem smul_coinvariantCobracket (hF : Quantization.IsBraidedOplax F) [IsCommComonObj M]
    {p : M ⊗ M ⟶ M ⊗ M} (hp : (β_ M M).hom ≫ (β_ M M).hom = 𝟙 _ + h • p) :
    h • coinvariantCobracket M F p = Δ[F.obj (M ⊗ M)] ≫ (β_ _ _).hom - Δ[F.obj (M ⊗ M)] := by
  have h₁ : Δ[M ⊗ M] ≫ (β_ (M ⊗ M) (M ⊗ M)).hom = Δ[M ⊗ M] + h • twistedComul M p := by
    rw [comul_braiding, hp, twistedComul_add_smul, twistedComul_id]
  rw [Functor.obj.Δ_def, Category.assoc, ← hF, ← Functor.map_comp_assoc, h₁, F.map_add,
    F.map_smul, Preadditive.add_comp, Linear.smul_comp, add_sub_cancel_left, coinvariantCobracket]

end Linear

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [MonoidalPreadditive C] {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C] {h : R}
  {B : C} [HopfObj B] [IsIso 𝒮[B]]

open CentreWord

attribute [local instance] Functor.obj.instComonObj

/-- The cobracket of the bimonoid of coinvariants is that of the given Hopf monoid. -/
theorem toCoinvariants_coinvariantCobracket (hh : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0)
    {d : B ⟶ B ⊗ B} (hd : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B])
    {p : letter B ⊗ letter B ⟶ letter B ⊗ letter B}
    (hp : (β_ (letter B) (letter B)).hom ≫ (β_ (letter B) (letter B)).hom = 𝟙 _ + h • p) :
    toCoinvariants B ≫ coinvariantCobracket (letter B) (coinvariants B) p =
      d ≫ (toCoinvariants B ⊗ₘ toCoinvariants B) := by
  refine sub_eq_zero.1 (hh ?_)
  rw [smul_sub, ← Linear.comp_smul, ← Linear.smul_comp, hd,
    smul_coinvariantCobracket (letter B) (coinvariants B) isBraidedOplax_coinvariants hp,
    Preadditive.comp_sub, reassoc_of% toCoinvariants_comul, toCoinvariants_comul,
    Preadditive.sub_comp, Category.assoc, BraidedCategory.braiding_naturality, sub_self]

end Word

end FurtherTheorems.EtingofKazhdan
