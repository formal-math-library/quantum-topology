/-
The classes of simple objects as a basis of the Grothendieck group.
-/
import Canon.Export.Category.GrothendieckGroup
import Canon.Lemmas.Categorification.ClassGroup
import Canon.Lemmas.TensorCat.CompositionMultiplicityFamily
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.TensorCat.Simples

/-!
# The classes of simple objects in the Grothendieck group

In an abelian category in which every object has finite length, the classes of the simple objects,
one for each isomorphism class, are linearly independent in the Grothendieck group and span it.
-/

open CategoryTheory CategoryTheory.Abelian TensorCat

namespace Published3.GrothendieckGroup

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A simple object is isomorphic to the chosen representative of its class. -/
theorem nonempty_iso_out (S : C) [Simple S] : Nonempty (S ≅ (SimpleClass.mk S).out) :=
  Quotient.exact (Quotient.out_eq (SimpleClass.mk S)).symm

/-- Isomorphic simple objects have the same class. -/
theorem mk_eq_mk {S T : C} [Simple S] [Simple T] (e : S ≅ T) :
    SimpleClass.mk S = SimpleClass.mk T :=
  Quotient.sound ⟨e⟩

/-- The class of the chosen representative of a class of simple objects is that class. -/
theorem mk_out (a : SimpleClass C) : SimpleClass.mk a.out = a :=
  Quotient.out_eq a

/-- Two classes of simple objects with isomorphic representatives are equal. -/
theorem eq_of_nonempty_iso_out (a b : SimpleClass C) (h : Nonempty (a.out ≅ b.out)) : a = b := by
  obtain ⟨e⟩ := h
  rw [← mk_out a, ← mk_out b, mk_eq_mk e]

/-- The class of an object of finite length is the sum of the classes of the simple objects, each
with its multiplicity in the object. -/
theorem grothendieckClass_eq_finsum {X : C} (hX : HasFiniteLength X) :
    grothendieckClass X =
      ∑ᶠ a : SimpleClass C, compositionMultiplicity X a.out • grothendieckClass a.out :=
  map_eq_finsum_compositionMultiplicity_nsmul _ grothendieckClass
    (fun _ => grothendieckClass_of_shortExact) eq_of_nonempty_iso_out
    (fun S _ => ⟨_, nonempty_iso_out S⟩)
    (exists_isJordanHolderSeries_iff.2 ((hasFiniteLength_iff_exists_compositionValue _ X).1 hX))

variable (hC : ∀ X : C, HasFiniteLength X)
include hC

/-- In a category of objects of finite length the classes of the simple objects are linearly
independent in the Grothendieck group. -/
theorem linearIndependent_out :
    LinearIndependent ℤ (M := Export.GrothendieckGroup C)
      fun a : SimpleClass C => grothendieckClass a.out := by
  classical
  let φ : C → SimpleClass C →₀ ℤ := fun S =>
    if h : Simple S then Finsupp.single (SimpleClass.mk S) 1 else 0
  have hφ : ∀ {S T : C}, Simple S → Simple T → (S ≅ T) → φ S = φ T := fun {S T} hS hT e => by
    simp only [φ, dif_pos hS, dif_pos hT, mk_eq_mk e]
  choose m hm using fun X => (hasFiniteLength_iff_exists_compositionValue φ X).1 (hC X)
  have hadd (S : ShortComplex C) (hS : S.ShortExact) : m S.X₂ = m S.X₁ + m S.X₃ :=
    CompositionValue.unique hφ (hm S.X₂) (.of_shortExact hS (hm S.X₁) (hm S.X₃))
  let F : Export.GrothendieckGroup C →+ SimpleClass C →₀ ℤ := GrothendieckClassGroup.lift m hadd
  let F' : Export.GrothendieckGroup C →ₗ[ℤ] SimpleClass C →₀ ℤ :=
    { F with map_smul' := fun n x => map_zsmul F n x }
  have h : F' ∘ (fun a : SimpleClass C => grothendieckClass a.out) =
      fun a => Finsupp.single a 1 := by
    funext a
    refine (GrothendieckClassGroup.lift_grothendieckClass m hadd a.out).trans
      ((CompositionValue.unique hφ (hm _) (.of_simple φ a.out)).trans ?_)
    simp only [φ, dif_pos a.simple_out, mk_out]
  exact .of_comp F' (h ▸ Finsupp.linearIndependent_single_one ℤ (SimpleClass C))

/-- In a category of objects of finite length the classes of the simple objects span the
Grothendieck group. -/
theorem span_range_out :
    ⊤ ≤ Submodule.span ℤ (M := Export.GrothendieckGroup C)
      (Set.range fun a : SimpleClass C => grothendieckClass a.out) := by
  rintro x -
  have hx : x ∈ AddSubgroup.closure (Set.range (grothendieckClass (C := C))) :=
    GrothendieckClassGroup.closure_range (C := C) ▸ AddSubgroup.mem_top x
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    rw [grothendieckClass_eq_finsum (hC X)]
    exact finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun a =>
      nsmul_mem (Submodule.subset_span (Set.mem_range_self a)) _
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | neg x _ hx => exact neg_mem hx

end Published3.GrothendieckGroup
