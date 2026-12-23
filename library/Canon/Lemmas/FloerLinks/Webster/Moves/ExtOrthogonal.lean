/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughProjectives.lean
  Copyright (c) 2024 Joël Riou. Authors: Joël Riou
-/
/-
Vanishing of higher extensions and adjoint functors.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Objects without higher extensions

`X` and `Y` are Ext-orthogonal when all higher extensions of `X` by `Y` vanish. Along an adjunction
`L ⊣ R` with `L` keeping projectives this passes between `L X, Y` and `X, R Y`, provided that `L`
keeps a projective resolution of `X` exact.

## Main definitions

* `FloerLinks.Webster.IsExtOrthogonal`: no higher extensions.
* `FloerLinks.Webster.IsLeftAdapted`: a functor keeps the projective presentations of an object
  and of its syzygies exact.

## Main results

* `FloerLinks.Webster.isExtOrthogonal_iff_of_adjunction`: the transfer along an adjunction.
* `FloerLinks.Webster.isLeftAdapted_of_preservesFiniteLimits`: exact functors are adapted.
-/

universe w v v' u u'

open CategoryTheory Limits Abelian

namespace FloerLinks.Webster

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]

section

variable [HasExt.{w} C]

/-- All higher extensions of `X` by `Y` vanish. -/
def IsExtOrthogonal (X Y : C) : Prop :=
  ∀ n : ℕ, Subsingleton (Ext X Y (n + 1))

variable {X X' Y Y' : C} {S : ShortComplex C}

theorem isExtOrthogonal_of_projective (X Y : C) [Projective X] : IsExtOrthogonal X Y :=
  fun n => Ext.subsingleton_of_projective X Y n

theorem IsExtOrthogonal.of_retract (h : IsExtOrthogonal X Y) (r : Retract X' X)
    (r' : Retract Y' Y) : IsExtOrthogonal X' Y' := fun n => by
  have hn := h n
  refine subsingleton_of_forall_eq 0 fun e => ?_
  have : e = ((Ext.mk₀ r.i).comp (((Ext.mk₀ r.r).comp e (zero_add _)).comp (Ext.mk₀ r'.i)
      (add_zero _)) (zero_add _)).comp (Ext.mk₀ r'.r) (add_zero _) := by
    simp
  rw [this, Subsingleton.elim (((Ext.mk₀ r.r).comp e (zero_add _)).comp (Ext.mk₀ r'.i)
    (add_zero _)) 0]
  simp

/-- Orthogonality to each term of a decomposition of the identity of `Y'`. -/
theorem IsExtOrthogonal.of_sum_right {ι : Type*} [Fintype ι] {Z : ι → C}
    (h : ∀ s, IsExtOrthogonal X (Z s)) (i : ∀ s, Y' ⟶ Z s) (r : ∀ s, Z s ⟶ Y')
    (hs : ∑ s, i s ≫ r s = 𝟙 Y') : IsExtOrthogonal X Y' := fun n => by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  let φ : (Y' ⟶ Y') →+ Ext X Y' (n + 1) :=
    AddMonoidHom.mk' (fun f => e.comp (Ext.mk₀ f) (add_zero _))
      fun f g => by rw [Ext.mk₀_add, Ext.comp_add]
  have he : φ (𝟙 Y') = e := Ext.comp_mk₀_id e
  rw [← he, ← hs, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have := h s n
  show e.comp (Ext.mk₀ (i s ≫ r s)) (add_zero _) = 0
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero e,
    Subsingleton.elim (e.comp (Ext.mk₀ (i s)) (add_zero _)) 0]
  simp

/-- Orthogonality of each term of a decomposition of the identity of `X'`. -/
theorem IsExtOrthogonal.of_sum_left {ι : Type*} [Fintype ι] {Z : ι → C}
    (h : ∀ s, IsExtOrthogonal (Z s) Y) (i : ∀ s, X' ⟶ Z s) (r : ∀ s, Z s ⟶ X')
    (hs : ∑ s, i s ≫ r s = 𝟙 X') : IsExtOrthogonal X' Y := fun n => by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  let φ : (X' ⟶ X') →+ Ext X' Y (n + 1) :=
    AddMonoidHom.mk' (fun f => (Ext.mk₀ f).comp e (zero_add _))
      fun f g => by rw [Ext.mk₀_add, Ext.add_comp]
  have he : φ (𝟙 X') = e := Ext.mk₀_id_comp e
  rw [← he, ← hs, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have := h s n
  show (Ext.mk₀ (i s ≫ r s)).comp e (zero_add _) = 0
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Subsingleton.elim ((Ext.mk₀ (r s)).comp e (zero_add _)) 0]
  simp

/-- An extension in the first variable keeps orthogonality. -/
theorem IsExtOrthogonal.of_shortExact_left (hS : S.ShortExact) (h₁ : IsExtOrthogonal S.X₁ Y)
    (h₃ : IsExtOrthogonal S.X₃ Y) : IsExtOrthogonal S.X₂ Y := fun n => by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  have := h₁ n
  have := h₃ n
  obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₂ hS Y e (Subsingleton.elim _ _)
  rw [Subsingleton.elim x 0]
  simp

/-- An extension in the second variable keeps orthogonality. -/
theorem IsExtOrthogonal.of_shortExact_right (hS : S.ShortExact) (h₁ : IsExtOrthogonal X S.X₁)
    (h₃ : IsExtOrthogonal X S.X₃) : IsExtOrthogonal X S.X₂ := fun n => by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  have := h₁ n
  have := h₃ n
  obtain ⟨x, rfl⟩ := Ext.covariant_sequence_exact₂ X hS e (Subsingleton.elim _ _)
  rw [Subsingleton.elim x 0]
  simp

variable (hS : S.ShortExact) [Projective S.X₂]
include hS

/-- With a projective presentation, no first extension means that maps out of the relations
extend. -/
theorem subsingleton_ext_one_iff :
    Subsingleton (Ext S.X₃ Y 1) ↔ Function.Surjective fun g : S.X₂ ⟶ Y => S.f ≫ g := by
  constructor
  · intro h g
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ g)
      (rfl : 1 + 0 = 1) (Subsingleton.elim _ _)
    obtain ⟨g', rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at hx
    exact ⟨g', (Ext.mk₀_bijective _ _).1 hx⟩
  · intro h
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y e (Ext.eq_zero_of_projective _)
      (rfl : 1 + 0 = 1)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    obtain ⟨g', rfl⟩ := h g
    rw [← Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]

/-- Dimension shifting along a projective presentation. -/
theorem subsingleton_ext_succ_iff (n : ℕ) :
    Subsingleton (Ext S.X₃ Y (n + 2)) ↔ Subsingleton (Ext S.X₁ Y (n + 1)) := by
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y e
      (by omega : 1 + (n + 1) = n + 2) (Subsingleton.elim _ _)
    rw [Ext.eq_zero_of_projective x, Ext.comp_zero]
  · intro h
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ hS Y e (Ext.eq_zero_of_projective _)
      (by omega : 1 + (n + 1) = n + 2)
    rw [Subsingleton.elim x 0, Ext.comp_zero]

end

/-- A bound on the projective dimension of each term of a decomposition of the identity. -/
theorem hasProjectiveDimensionLT_of_sum {ι : Type*} [Fintype ι] {Z : ι → C} {X' : C} {d : ℕ}
    (h : ∀ s, HasProjectiveDimensionLT (Z s) d) (i : ∀ s, X' ⟶ Z s) (r : ∀ s, Z s ⟶ X')
    (hs : ∑ s, i s ≫ r s = 𝟙 X') : HasProjectiveDimensionLT X' d := by
  let : HasExt.{max u v} C := HasExt.standard C
  rw [hasProjectiveDimensionLT_iff.{max u v}]
  intro n hn Y e
  let φ : (X' ⟶ X') →+ Ext X' Y n :=
    AddMonoidHom.mk' (fun f => (Ext.mk₀ f).comp e (zero_add _))
      fun f g => by rw [Ext.mk₀_add, Ext.add_comp]
  have he : φ (𝟙 X') = e := Ext.mk₀_id_comp e
  rw [← he, ← hs, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  have := h s
  show (Ext.mk₀ (i s ≫ r s)).comp e (zero_add _) = 0
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.eq_zero_of_hasProjectiveDimensionLT ((Ext.mk₀ (r s)).comp e (zero_add _)) d hn]
  simp

/-- `L` keeps the projective presentations of `X`, and so on along its syzygies, exact up to the
`n`-th. -/
def IsLeftAdaptedUpTo (L : C ⥤ D) : ℕ → C → Prop
  | 0, _ => True
  | n + 1, X => ∀ S : ShortComplex C, S.ShortExact → Projective S.X₂ → Nonempty (S.X₃ ≅ X) →
      Mono (L.map S.f) ∧ IsLeftAdaptedUpTo L n S.X₁

/-- `L` keeps projective resolutions of `X` exact. -/
def IsLeftAdapted (L : C ⥤ D) (X : C) : Prop :=
  ∀ n, IsLeftAdaptedUpTo L n X

omit [Abelian D] in
/-- Exact functors are adapted to every object. -/
theorem isLeftAdapted_of_preservesFiniteLimits (L : C ⥤ D) [PreservesFiniteLimits L] (X : C) :
    IsLeftAdapted L X := fun n => by
  induction n generalizing X with
  | zero => trivial
  | succ n ih => exact fun S hS _ _ => ⟨(have := hS.mono_f; L.map_mono S.f), ih _⟩

/-- The presentations of an adapted object map to presentations. -/
theorem IsLeftAdapted.shortExact_map {L : C ⥤ D} [L.Additive] [PreservesFiniteColimits L]
    {X : C} (hX : IsLeftAdapted L X) {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]
    (e : S.X₃ ≅ X) : (S.map L).ShortExact ∧ IsLeftAdapted L S.X₁ := by
  have hm : Mono (L.map S.f) := (hX 1 S hS inferInstance ⟨e⟩).1
  refine ⟨?_, fun n => (hX (n + 1) S hS inferInstance ⟨e⟩).2⟩
  have := hS.epi_g
  exact
    { exact := (S.map L).exact_of_g_is_cokernel
        (CokernelCofork.mapIsColimit _ hS.gIsCokernel L)
      mono_f := hm
      epi_g := L.map_epi S.g }

/-- Along an adjunction whose left adjoint keeps projectives, orthogonality passes both ways for
the objects to which the left adjoint is adapted. -/
theorem isExtOrthogonal_iff_of_adjunction [HasExt.{w} C] [HasExt.{w} D] [EnoughProjectives C]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [PreservesFiniteColimits L]
    [L.PreservesProjectiveObjects] (adj : L ⊣ R) {X : C} (hX : IsLeftAdapted L X) (Y : D) :
    IsExtOrthogonal (L.obj X) Y ↔ IsExtOrthogonal X (R.obj Y) := by
  refine forall_congr' fun n => ?_
  induction n generalizing X with
  | zero =>
    let S := ShortComplex.mk _ _ (kernel.condition (Projective.π X))
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨hL, -⟩ := hX.shortExact_map hS (Iso.refl X)
    have : Projective (S.map L).X₂ := L.projective_obj S.X₂
    rw [subsingleton_ext_one_iff hS, show L.obj X = (S.map L).X₃ from rfl,
      subsingleton_ext_one_iff hL]
    refine ⟨fun h g => ?_, fun h g => ?_⟩
    · obtain ⟨g', hg'⟩ := h ((adj.homEquiv _ _).symm g)
      refine ⟨adj.homEquiv _ _ g', ?_⟩
      simp only at hg' ⊢
      exact (adj.homEquiv_naturality_left S.f g').symm.trans
        ((congrArg (adj.homEquiv S.X₁ Y) hg').trans (Equiv.apply_symm_apply _ g))
    · obtain ⟨g', hg'⟩ := h (adj.homEquiv _ _ g)
      refine ⟨(adj.homEquiv _ _).symm g', (adj.homEquiv S.X₁ Y).injective ?_⟩
      exact ((adj.homEquiv_naturality_left S.f _).trans
        (congrArg (S.f ≫ ·) (Equiv.apply_symm_apply _ g'))).trans hg'
  | succ n ih =>
    let S := ShortComplex.mk _ _ (kernel.condition (Projective.π X))
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨hL, hK⟩ := hX.shortExact_map hS (Iso.refl X)
    have : Projective (S.map L).X₂ := L.projective_obj S.X₂
    rw [show L.obj X = (S.map L).X₃ from rfl, subsingleton_ext_succ_iff hL,
      subsingleton_ext_succ_iff hS]
    exact ih hK

end FloerLinks.Webster
