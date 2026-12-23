import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.Structure
import Canon.Lemmas.TensorCat.PointedBraided.Correspondence

/-!
# Braided fusion categories with a sole fermion

A braided fusion category whose simple objects are the unit and a fermion, an object that is its own
inverse and braids with itself by the sign, is determined by this up to braided equivalence. It has
no connected étale algebra but the unit, and another braiding makes it Tannakian.

## Main results

* `FurtherProofs.EmergentFermions.IsSoleFermion`: the fermion of such a category.
* `FurtherProofs.EmergentFermions.IsSoleFermion.isBraidedEquivalent`,
  `FurtherProofs.EmergentFermions.IsSoleFermion.isCompletelyAnisotropic`,
  `FurtherProofs.EmergentFermions.IsSoleFermion.exists_equivalence`,
  `FurtherProofs.EmergentFermions.IsSoleFermion.exists_isTannakian`
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory TensorCat HigherFusion

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- The unit and `p` are the simple objects, `p` is its own inverse and braids with itself by the
sign. -/
structure IsSoleFermion {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] (p : C) : Prop where
  simple : Simple p
  isEmpty_iso : IsEmpty (p ≅ 𝟙_ C)
  square : Nonempty (p ⊗ p ≅ 𝟙_ C)
  braiding : (β_ p p).hom = -𝟙 (p ⊗ p)
  iso_of_simple (X : C) : Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ p)

namespace IsSoleFermion

section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {p : C}

variable (p) in
/-- The unit and `p`, indexed by the group of order two. -/
def family (g : Multiplicative (ZMod 2)) : C := if g = 1 then 𝟙_ C else p

theorem family_one : family p 1 = 𝟙_ C := if_pos rfl

theorem family_ofAdd_one : family p (.ofAdd 1) = p := if_neg (by decide)

end Family

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  {p : C}

theorem isPointed (h : IsSoleFermion p) : TensorCat.IsPointed C := fun X hX => by
  obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := h.iso_of_simple X hX
  · exact IsInvertible.unit.of_iso i.symm
  · exact h.square.elim fun e => (IsInvertible.of_tensorIso e e).of_iso i.symm

/-- The group of simple objects has order two. -/
theorem isGroupOfSimples (h : IsSoleFermion p) [Simple (𝟙_ C)] : IsGroupOfSimples (family p) := by
  have hg (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = .ofAdd 1 := bit_cases g
  refine ⟨fun g => ?_, fun X hX => ?_, fun a b => ?_, h.isPointed, inferInstance⟩
  · obtain rfl | rfl := hg g
    · rwa [family_one]
    · rw [family_ofAdd_one]
      exact h.simple
  · refine existsUnique_of_exists_of_unique ?_ fun g g' => ?_
    · obtain i | i := h.iso_of_simple X hX
      · exact ⟨1, by rwa [family_one]⟩
      · exact ⟨.ofAdd 1, by rwa [family_ofAdd_one]⟩
    · obtain rfl | rfl := hg g <;> obtain rfl | rfl := hg g' <;>
        simp only [family_one, family_ofAdd_one, implies_true] <;> rintro ⟨i⟩ ⟨j⟩
      · exact (h.isEmpty_iso.false (j.symm ≪≫ i)).elim
      · exact (h.isEmpty_iso.false (i.symm ≪≫ j)).elim
  · obtain rfl | rfl := hg a
    · rw [family_one, one_mul]
      exact ⟨λ_ _⟩
    · obtain rfl | rfl := hg b
      · rw [family_one, mul_one]
        exact ⟨ρ_ _⟩
      · rw [family_ofAdd_one]
        exact h.square

/-- The braiding of a simple object with itself. -/
theorem braiding_family {k : Type w} [Field k] [Linear k C] (h : IsSoleFermion p)
    (g : Multiplicative (ZMod 2)) : (β_ (family p g) (family p g)).hom =
      ((if g = 1 then 1 else -1 : kˣ) : k) • 𝟙 (family p g ⊗ family p g) := by
  obtain rfl | rfl : g = 1 ∨ g = .ofAdd 1 := bit_cases g
  · rw [family_one, if_pos rfl, Units.val_one, one_smul]
    simp [← MonoidalCategory.unitors_equal]
  · rw [family_ofAdd_one, if_neg (by decide), h.braiding]
    simp

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C] [IsFusion k C]

/-- **A braided fusion category with a sole fermion is unique** up to braided equivalence. -/
theorem isBraidedEquivalent {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] [IsFusion k D] {q : D} (h : IsSoleFermion p)
    (h' : IsSoleFermion q) : IsBraidedEquivalent k C D := by
  have := IsFusion.simple_unit k C
  have := IsFusion.simple_unit k D
  obtain ⟨ζ, F, _, hF, hF'⟩ := h.isGroupOfSimples.exists_isBraidedEquivalence_to_vecG (k := k)
  obtain ⟨ζ', G, _, hG, hG'⟩ := h'.isGroupOfSimples.exists_isBraidedEquivalence_to_vecG (k := k)
  exact (isBraidedEquivalent_iff_exists_mulEquiv_of_models h.isGroupOfSimples h'.isGroupOfSimples
    h.braiding_family h'.braiding_family hF hF' hG hG').2 ⟨.refl _, fun _ => rfl⟩

variable [CharZero k]

variable (k) in
/-- There is no connected étale algebra but the unit. -/
theorem isCompletelyAnisotropic (h : IsSoleFermion p) : IsCompletelyAnisotropic k C := by
  refine (Checks.PointedAnisotropic.isCompletelyAnisotropic_iff_of_isPointed h.isPointed).2
    fun z hz hb => (h.iso_of_simple z hz).resolve_right fun ⟨i⟩ => ?_
  have h₁ := braiding_self_eq_smul_of_iso i ((one_smul k (𝟙 (z ⊗ z))).symm ▸ hb)
  have := IsFusion.simple_unit k C
  have : Simple (p ⊗ p) := Simple.of_iso h.square.some
  rw [h.braiding, one_smul, neg_eq_iff_add_eq_zero, ← two_smul k] at h₁
  exact id_nonzero _ ((smul_eq_zero.1 h₁).resolve_left two_ne_zero)

end IsSoleFermion

open Functor.LaxMonoidal in
/-- A monoidal equivalence that preserves the braiding of a sole fermion carries it to a sole
fermion. -/
theorem IsSoleFermion.map {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
    [BraidedCategory D] {p : C} (h : IsSoleFermion p) (Φ : C ⥤ D) [Φ.Monoidal] [Φ.IsEquivalence]
    [Φ.Additive]
    (hΦ : μ Φ p p ≫ Φ.map (β_ p p).hom = (β_ (Φ.obj p) (Φ.obj p)).hom ≫ μ Φ p p) :
    IsSoleFermion (Φ.obj p) where
  simple :=
    have := h.simple
    simple_obj Φ p
  isEmpty_iso := ⟨fun i => h.isEmpty_iso.false (Φ.preimageIso (i ≪≫ Functor.Monoidal.εIso Φ))⟩
  square := h.square.map fun i =>
    Functor.Monoidal.μIso Φ p p ≪≫ Φ.mapIso i ≪≫ (Functor.Monoidal.εIso Φ).symm
  braiding := by
    rw [← cancel_mono (μ Φ p p), ← hΦ, h.braiding, Functor.map_neg, CategoryTheory.Functor.map_id]
    simp
  iso_of_simple X _ := by
    have : Simple (Φ.inv.obj X) := simple_obj Φ.inv X
    obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := h.iso_of_simple _ this
    · exact .inl ⟨(Φ.asEquivalence.counitIso.app X).symm ≪≫ Φ.mapIso i ≪≫
        (Functor.Monoidal.εIso Φ).symm⟩
    · exact .inr ⟨(Φ.asEquivalence.counitIso.app X).symm ≪≫ Φ.mapIso i⟩

section Super

variable (k : Type w) [Field k] {G : Type w} [Group G] (u : G)

/-- The representations with the signed flip, as representations. -/
def superRep : FDRep.Super k G u ≌ FDRep k G := CategoryTheory.Equivalence.refl (C := FDRep k G)

instance : (superRep k u).functor.Monoidal := inferInstanceAs (𝟭 (FDRep k G)).Monoidal

instance : (superRep k u).functor.Linear k := inferInstanceAs ((𝟭 (FDRep k G)).Linear k)

end Super

open Functor.LaxMonoidal in
/-- **A braided fusion category with a sole fermion is that of super vector spaces.** -/
theorem IsSoleFermion.exists_equivalence (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] {p : C} (h : IsSoleFermion p) :
    ∃ S : FiniteSupergroup.{0}, S.IsFermionic ∧ Nat.card S.carrier = 2 ∧
      ∃ (e : C ≌ FDRep k S.carrier) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : C,
        μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
          FDRep.superBraiding S.parity S.parity_mem_center (e.functor.obj X) (e.functor.obj Y) ≫
            μ e.functor Y X := by
  let S := FiniteSupergroup.fermionParity
  have hS : S.IsFermionic := show (-1 : ℤˣ) ≠ 1 by decide
  have hS' : Nat.card S.carrier = 2 := by simp [S]
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  have : IsFusion k (FDRep.Super k S.carrier S.parity) := fdRep_isFusion k S.carrier
  obtain ⟨-, q, h₁, h₂, h₃, h₄, h₅⟩ := exists_fermion' hS' hS (superRep k S.parity)
    fun X Y => (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨F, _, hF, _⟩ := h.isBraidedEquivalent (k := k) (q := q) ⟨h₁, h₂, h₃, h₄, h₅⟩
  have := hF.linear
  refine ⟨S, hS, hS', F.asEquivalence.trans (superRep k S.parity),
    inferInstanceAs (F ⋙ (superRep k S.parity).functor).Monoidal,
    inferInstanceAs ((F ⋙ (superRep k S.parity).functor).Linear k), fun X Y => ?_⟩
  change (𝟙 _ ≫ μ F X Y) ≫ F.map (β_ X Y).hom =
    (β_ (F.obj X) (F.obj Y)).hom ≫ 𝟙 _ ≫ μ F Y X
  rw [Category.id_comp, Category.id_comp, Functor.LaxBraided.braided]

/-- **With another braiding a braided fusion category with a sole fermion is Tannakian.** -/
theorem IsSoleFermion.exists_isTannakian (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] {p : C} (h : IsSoleFermion p) :
    ∃ _ : BraidedCategory C, IsTannakian k C := by
  obtain ⟨S, -, -, e, _, _, -⟩ := h.exists_equivalence k
  exact FurtherProofs.EmergentFermions.exists_isTannakian e

end FurtherProofs.EmergentFermions

end
