import Canon.Lemmas.Homology.ExtExternalProduct
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.Extensions

/-!
# Objects with a Künneth formula

For an exact bifunctor `B` the objects `X` for which the external product
`Ext^*(X, X') ⊗ Ext^*(Y, Y') → Ext^*(B(X, Y), B(X', Y'))` is bijective contain zero, are closed
under isomorphisms, extensions and cokernels of monomorphisms, and contain the objects without
higher extensions whose product in degree zero is bijective. Thus a finite resolution by the
latter gives the Künneth formula.

* `ExtExternal.kunneth`: this class of objects.
* `ExtExternal.kunneth_of_subsingleton`: objects without higher extensions.
-/

universe w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (X' : C₁) (Y Y' : C₂)

variable (k) in
/-- The objects on which the external product is bijective in every degree. -/
def kunneth : ObjectProperty C₁ :=
  fun X => ∀ n, Function.Bijective (product (k := k) B X' Y Y' X n)

/-- A direct sum over a subsingleton is one of its summands. -/
theorem bijective_lof_of_subsingleton {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    [Subsingleton ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (i : ι) :
    Function.Bijective (DirectSum.lof R ι M i) := by
  refine ⟨DirectSum.of_injective i, fun x => ⟨x i, ?_⟩⟩
  refine DirectSum.ext_component R fun j => ?_
  obtain rfl := Subsingleton.elim i j
  exact DirectSum.component.lof_self R i _

instance kunneth_containsZero : (kunneth k B X' Y Y').ContainsZero := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C₁)
  refine ⟨Z, hZ, fun n => ?_⟩
  have h₁ (p : ℕ) : Subsingleton (Ext.{w₁} Z X' p) := ⟨fun a b => by
    rw [← Ext.mk₀_id_comp a, ← Ext.mk₀_id_comp b, hZ.eq_of_src (𝟙 Z) 0, Ext.mk₀_zero,
      Ext.zero_comp, Ext.zero_comp]⟩
  have h₂ : Subsingleton (Ext.{w₃} ((B.obj Z).obj Y) ((B.obj X').obj Y') n) := ⟨fun a b => by
    have hz : IsZero ((B.obj Z).obj Y) := (B.flip.obj Y).map_isZero hZ
    rw [← Ext.mk₀_id_comp a, ← Ext.mk₀_id_comp b, hz.eq_of_src (𝟙 _) 0, Ext.mk₀_zero,
      Ext.zero_comp, Ext.zero_comp]⟩
  exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

instance kunneth_isClosedUnderExtensions : (kunneth k B X' Y Y').IsClosedUnderExtensions :=
  ⟨fun hS h₁ h₃ n => bijective_product₂ B hS h₁ h₃ n⟩

instance kunneth_isClosedUnderIsomorphisms : (kunneth k B X' Y Y').IsClosedUnderIsomorphisms := by
  refine ⟨fun {X₁ X₂} e h => ?_⟩
  obtain ⟨Z, hZ, hPZ⟩ := (kunneth k B X' Y Y').exists_prop_of_containsZero
  refine (kunneth k B X' Y Y').prop_X₂_of_shortExact
    (S := ShortComplex.mk e.hom (0 : X₂ ⟶ Z) comp_zero) ?_ h hPZ
  have : Epi (0 : X₂ ⟶ Z) := ⟨fun _ _ _ => hZ.eq_of_src _ _⟩
  exact { exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' e.hom comp_zero
    fun {A} x _ => ⟨x ≫ e.inv, by simp⟩) }

/-- The class contains cokernels of monomorphisms between its objects. -/
theorem kunneth_X₃_of_shortExact {S : ShortComplex C₁} (hS : S.ShortExact)
    (h₁ : kunneth k B X' Y Y' S.X₁) (h₂ : kunneth k B X' Y Y' S.X₂) :
    kunneth k B X' Y Y' S.X₃ :=
  bijective_product₃ B hS h₁ h₂

/-- Without higher extensions only the product of morphisms matters. -/
theorem kunneth_of_subsingleton {X : C₁} (hX : ∀ p, Subsingleton (Ext.{w₁} X X' (p + 1)))
    (hY : ∀ q, Subsingleton (Ext.{w₂} Y Y' (q + 1)))
    (hB : ∀ n, Subsingleton (Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') (n + 1)))
    (h₀ : Function.Bijective (TensorProduct.lift
      (pairing (k := k) B (zero_add 0) : Ext.{w₁} X X' 0 →ₗ[k] Ext.{w₂} Y Y' 0 →ₗ[k]
        Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') 0))) :
    kunneth k B X' Y Y' X := by
  intro n
  cases n with
  | zero =>
    have : Subsingleton {pq : ℕ × ℕ // pq.1 + pq.2 = 0} := ⟨fun ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ => by
      simp only at h h'
      exact Subtype.ext (Prod.ext (by simp; omega) (by simp; omega))⟩
    have hl := bijective_lof_of_subsingleton (R := k) (M := fun pq : {pq : ℕ × ℕ //
      pq.1 + pq.2 = 0} => Ext.{w₁} X X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) ⟨(0, 0), rfl⟩
    refine (Function.Bijective.of_comp_iff _ hl).1 ?_
    convert h₀ using 1
    exact funext fun x => DirectSum.toModule_lof _ _ _
  | succ n =>
    have : Subsingleton (Total (k := k) X' Y Y' X (n + 1)) := by
      refine subsingleton_of_forall_eq 0 fun x => DirectSum.ext_component k fun pq => ?_
      obtain ⟨⟨_ | p, q⟩, h⟩ := pq
      · obtain rfl : q = n + 1 := by simp only at h; omega
        have := hY n
        exact Subsingleton.elim (α := Ext.{w₁} X X' 0 ⊗[k] Ext.{w₂} Y Y' (n + 1)) _ _
      · have := hX p
        exact Subsingleton.elim (α := Ext.{w₁} X X' (p + 1) ⊗[k] Ext.{w₂} Y Y' q) _ _
    have := hB n
    exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end ExtExternal

end
