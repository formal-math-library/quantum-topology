/-
Change of rings along a quotient by a normal regular element.
-/
import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives

/-!
# Change of rings along a normal regular element

Let `π : A → B` be onto with kernel `zA`, where `z a = 0` only for `a = 0`; then `A z ⊆ z A`.  For
an `A`-module `K` on which `z` is injective, `zK` is a submodule and
`Ext^n_B(K/zK, W) ≅ Ext^n_A(K, W)` for every `B`-module `W`.  The proof shifts degrees in `W`:
an injective `B`-module has no higher extensions by such `A`-modules.  For central `z` this is
`IsCentralQuotient.reduceExt_bijective`; a normal `z` is linear only up to the endomorphism it
induces, so the construction is repeated here in the namespace of normal quotients.

## Main definitions

* `IsNormalQuotient`: the hypotheses on `π` and `z`.
* `IsNormalQuotient.reduced`: the module `K/zK`.

## Main statements

* `IsNormalQuotient.ext_injective_eq_zero`: injective `B`-modules are acyclic for such modules.
* `IsNormalQuotient.reducedExt_bijective`: the comparison of extension groups.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {z : A}

/-- `π` presents `B` as the quotient of `A` by the normal regular element `z`. -/
structure IsNormalQuotient (π : A →+* B) (z : A) : Prop where
  /-- The map is onto. -/
  surjective : Function.Surjective π
  /-- The element is regular on the left. -/
  regular : ∀ a, z * a = 0 → a = 0
  /-- The kernel consists of the multiples of the element. -/
  ker_iff : ∀ a, π a = 0 ↔ ∃ b, a = z * b

namespace IsNormalQuotient

variable (h : IsNormalQuotient π z)
include h

/-- The element goes to zero. -/
theorem map_eq_zero : π z = 0 :=
  (h.ker_iff z).2 ⟨1, (mul_one z).symm⟩

/-- The element is normal: right multiples are left multiples. -/
theorem exists_mul_eq (a : A) : ∃ b, a * z = z * b :=
  (h.ker_iff _).1 (by rw [map_mul, h.map_eq_zero, mul_zero])

/-- The multiples `zK` form a submodule. -/
def multiples (K : ModuleCat.{u} A) : Submodule A K where
  carrier := Set.range fun x : K => z • x
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, smul_add _ _ _⟩
  zero_mem' := ⟨0, smul_zero _⟩
  smul_mem' a x hx := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨b, hb⟩ := h.exists_mul_eq a
    exact ⟨b • y, by simp only [← mul_smul, hb]⟩

/-- The kernel of `π` kills `K/zK`. -/
theorem ker_le_annihilator (K : ModuleCat.{u} A) :
    RingHom.ker π ≤ RingHom.ker (Module.toAddMonoidEnd A (K ⧸ h.multiples K)) := fun a ha => by
  obtain ⟨b, rfl⟩ := (h.ker_iff a).1 ha
  refine RingHom.mem_ker.2 (AddMonoidHom.ext fun y => ?_)
  induction y using Submodule.Quotient.induction_on with
  | H x => exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b • x, (mul_smul z b x).symm⟩

/-- The action of `B` on `K/zK`. -/
def action (K : ModuleCat.{u} A) : B →+* AddMonoid.End (K ⧸ h.multiples K) :=
  π.liftOfSurjective h.surjective ⟨_, h.ker_le_annihilator K⟩

/-- The carrier of `K/zK`. -/
def ReducedCarrier (K : ModuleCat.{u} A) : Type u :=
  K ⧸ h.multiples K

instance (K : ModuleCat.{u} A) : AddCommGroup (h.ReducedCarrier K) :=
  inferInstanceAs (AddCommGroup (K ⧸ h.multiples K))

instance (K : ModuleCat.{u} A) : Module B (h.ReducedCarrier K) :=
  Module.compHom (K ⧸ h.multiples K) (h.action K)

/-- The class of an element in `K/zK`. -/
def reducedMk (K : ModuleCat.{u} A) (x : K) : h.ReducedCarrier K :=
  (h.multiples K).mkQ x

/-- Scalars act on classes through representatives. -/
theorem map_smul_reducedMk {K : ModuleCat.{u} A} (a : A) (x : K) :
    π a • h.reducedMk K x = h.reducedMk K (a • x) :=
  DFunLike.congr_fun (RingHom.liftOfRightInverse_comp_apply π _ (Function.rightInverse_surjInv
    h.surjective) ⟨_, h.ker_le_annihilator K⟩ a) _

/-- `K/zK` as a `B`-module. -/
def reduced (K : ModuleCat.{u} A) : ModuleCat.{u} B :=
  ModuleCat.of B (h.ReducedCarrier K)

/-- The projection to `K/zK`. -/
def toReduced (K : ModuleCat.{u} A) : K ⟶ (ModuleCat.restrictScalars π).obj (h.reduced K) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj (h.reduced K))
    { toFun := h.reducedMk K
      map_add' := map_add (h.multiples K).mkQ
      map_smul' := fun a x => (h.map_smul_reducedMk a x).symm }

/-- The projection is onto. -/
theorem toReduced_surjective (K : ModuleCat.{u} A) : Function.Surjective (h.toReduced K) :=
  (h.multiples K).mkQ_surjective

/-- The classes that vanish. -/
theorem toReduced_eq_zero_iff {K : ModuleCat.{u} A} {x : K} :
    h.toReduced K x = 0 ↔ ∃ y, z • y = x :=
  Submodule.Quotient.mk_eq_zero _

/-- Maps out of `K/zK` are determined on classes. -/
theorem reduced_hom_ext {K : ModuleCat.{u} A} {W : ModuleCat.{u} B} {g g' : h.reduced K ⟶ W}
    (e : ∀ x, g (h.toReduced K x) = g' (h.toReduced K x)) : g = g' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := h.toReduced_surjective K y
  exact e x

/-- A map to a `B`-module kills the multiples. -/
theorem map_smul_eq_zero {K : ModuleCat.{u} A} {W : ModuleCat.{u} B}
    (g : K ⟶ (ModuleCat.restrictScalars π).obj W) (x : K) : g (z • x) = 0 := by
  rw [map_smul]
  change π z • (show W from g x) = 0
  rw [h.map_eq_zero, zero_smul]

/-- The map out of `K/zK` given by a map to a `B`-module. -/
def desc {K : ModuleCat.{u} A} {W : ModuleCat.{u} B}
    (g : K ⟶ (ModuleCat.restrictScalars π).obj W) : h.reduced K ⟶ W :=
  let q := (h.multiples K).liftQ g.hom (by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.2 (h.map_smul_eq_zero g x))
  ModuleCat.ofHom (X := h.ReducedCarrier K)
    { toFun := q
      map_add' := map_add q
      map_smul' := fun b y => by
        obtain ⟨a, rfl⟩ := h.surjective b
        obtain ⟨x, rfl⟩ := h.toReduced_surjective K y
        change q (π a • h.reducedMk K x) = π a • _
        rw [h.map_smul_reducedMk]
        exact g.hom.map_smul a x }

/-- The map out of `K/zK` on a class. -/
@[simp]
theorem desc_toReduced {K : ModuleCat.{u} A} {W : ModuleCat.{u} B}
    (g : K ⟶ (ModuleCat.restrictScalars π).obj W) (x : K) :
    h.desc g (h.toReduced K x) = g x :=
  rfl

/-- A map into an injective `B`-module extends along a monomorphism with a torsion-free
cokernel. -/
theorem exists_extension {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (h₃ : ∀ x : S.X₃, z • x = 0 → x = 0) {I : ModuleCat.{u} B} [Injective I]
    (q : S.X₁ ⟶ (ModuleCat.restrictScalars π).obj I) :
    ∃ q' : S.X₂ ⟶ (ModuleCat.restrictScalars π).obj I, S.f ≫ q' = q := by
  let ι := h.desc (S.f ≫ h.toReduced S.X₂)
  have hex : Function.Exact S.f S.g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
  have : Mono ι := by
    refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    obtain ⟨x, rfl⟩ := h.toReduced_surjective _ y
    obtain ⟨t, ht⟩ := h.toReduced_eq_zero_iff.1 (show h.toReduced S.X₂ (S.f x) = 0 from hy)
    obtain ⟨w, rfl⟩ := (hex t).1 (h₃ _ (by rw [← map_smul, ht, hex.apply_apply_eq_zero]))
    exact h.toReduced_eq_zero_iff.2
      ⟨w, (ModuleCat.mono_iff_injective S.f).1 hS.mono_f (by rw [map_smul, ht])⟩
  refine ⟨h.toReduced S.X₂ ≫ (ModuleCat.restrictScalars π).map
    (Injective.factorThru (h.desc q) ι), ?_⟩
  ext x
  exact ConcreteCategory.congr_hom (Injective.comp_factorThru (h.desc q) ι) (h.toReduced _ x)

/-- **Injective `B`-modules have no higher extensions by torsion-free `A`-modules.** -/
theorem ext_injective_eq_zero {I : ModuleCat.{u} B} [Injective I] (n : ℕ) (K : ModuleCat.{u} A)
    (hK : ∀ x : K, z • x = 0 → x = 0)
    (e : Ext.{u} K ((ModuleCat.restrictScalars π).obj I) (n + 1)) : e = 0 := by
  induction n generalizing K with
  | zero =>
    let S := K.projectiveShortComplex
    have hS : S.ShortExact := K.shortExact_projectiveShortComplex
    have : Projective S.X₂ := inferInstance
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ e (Ext.eq_zero_of_projective _)
      (show 1 + 0 = 0 + 1 by omega)
    obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨q', rfl⟩ := h.exists_extension hS hK q
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc _
  | succ n ih =>
    let S := K.projectiveShortComplex
    have hS : S.ShortExact := K.shortExact_projectiveShortComplex
    have : Projective S.X₂ := inferInstance
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ e (Ext.eq_zero_of_projective _)
      (show 1 + (n + 1) = n + 1 + 1 by omega)
    have h₂ : ∀ x : S.X₂, z • x = 0 → x = 0 := fun x hx => Finsupp.ext fun i => by
      have hi := congrArg (Shrink.linearEquiv.{u} A A) (DFunLike.congr_fun hx i)
      change (Shrink.linearEquiv.{u} A A) (z • x i) = (Shrink.linearEquiv.{u} A A) 0 at hi
      rw [map_smul, map_zero, smul_eq_mul] at hi
      exact (Shrink.linearEquiv.{u} A A).injective ((h.regular _ hi).trans (map_zero _).symm)
    have h₁ : ∀ x : S.X₁, z • x = 0 → x = 0 := fun x hx =>
      (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
        ((h₂ _ (by rw [← map_smul, hx, map_zero])).trans (map_zero _).symm)
    rw [ih S.X₁ h₁ y, Ext.comp_zero]

/-- The comparison `Ext^n_B(K/zK, W) → Ext^n_A(K, W)`. -/
def reducedExt (K : ModuleCat.{u} A) (W : ModuleCat.{u} B) (n : ℕ) :
    Ext.{u} (h.reduced K) W n →+ Ext.{u} K ((ModuleCat.restrictScalars π).obj W) n :=
  ((Ext.mk₀ (h.toReduced K)).precomp _ (zero_add n)).comp
    ((ModuleCat.restrictScalars π).mapExtAddHom (h.reduced K) W n)

/-- The value of the comparison. -/
theorem reducedExt_apply {K : ModuleCat.{u} A} {W : ModuleCat.{u} B} {n : ℕ}
    (y : Ext.{u} (h.reduced K) W n) :
    h.reducedExt K W n y = (Ext.mk₀ (h.toReduced K)).comp
      (y.mapExactFunctor (ModuleCat.restrictScalars π)) (zero_add n) :=
  rfl

/-- The comparison commutes with composition on the target side. -/
theorem reducedExt_comp {K : ModuleCat.{u} A} {W W' : ModuleCat.{u} B} {n i m : ℕ}
    (hm : n + i = m) (y : Ext.{u} (h.reduced K) W n) (v : Ext.{u} W W' i) :
    h.reducedExt K W' m (y.comp v hm) =
      (h.reducedExt K W n y).comp (v.mapExactFunctor (ModuleCat.restrictScalars π)) hm := by
  rw [reducedExt_apply, reducedExt_apply, Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add n) hm (by omega)).symm

/-- The comparison in degree zero. -/
theorem reducedExt_mk₀ {K : ModuleCat.{u} A} {W : ModuleCat.{u} B} (g : h.reduced K ⟶ W) :
    h.reducedExt K W 0 (Ext.mk₀ g) =
      Ext.mk₀ (h.toReduced K ≫ (ModuleCat.restrictScalars π).map g) := by
  rw [reducedExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]

/-- **Change of rings:** for `z` injective on `K`, `Ext^n_B(K/zK, W) ≅ Ext^n_A(K, W)`. -/
theorem reducedExt_bijective (K : ModuleCat.{u} A) (hK : ∀ x : K, z • x = 0 → x = 0)
    (W : ModuleCat.{u} B) (n : ℕ) : Function.Bijective (h.reducedExt K W n) := by
  induction n generalizing W with
  | zero =>
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun e => ?_⟩
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
      rw [reducedExt_mk₀] at hy
      have hg := (Ext.mk₀_bijective _ _).1 (hy.trans (Ext.mk₀_zero _ _).symm)
      rw [show g = 0 from h.reduced_hom_ext fun x => ConcreteCategory.congr_hom hg x,
        Ext.mk₀_zero]
    · obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
      exact ⟨_, (h.reducedExt_mk₀ (h.desc g)).trans rfl⟩
  | succ n ih =>
    let S : ShortComplex (ModuleCat.{u} B) :=
      ShortComplex.mk (Injective.ι W) (cokernel.π (Injective.ι W)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    have hS' := hS.map_of_exact (ModuleCat.restrictScalars π)
    have : Injective S.X₂ := inferInstanceAs (Injective (Injective.under W))
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun e => ?_⟩
    · obtain ⟨y', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS y (Ext.eq_zero_of_injective _) rfl
      rw [reducedExt_comp, Ext.mapExactFunctor_extClass] at hy
      obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ _ hS' _ rfl hy
      obtain ⟨t', rfl⟩ := (ih S.X₂).2 t
      have e' : t'.comp (Ext.mk₀ S.g) (add_zero n) = y' := (ih S.X₃).1 (by
        rw [reducedExt_comp, Ext.mapExactFunctor_mk₀]
        exact ht)
      rw [← e', Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass,
        Ext.comp_zero]
    · obtain ⟨e', rfl⟩ := Ext.covariant_sequence_exact₁ _ hS' e
        (h.ext_injective_eq_zero n K hK _) rfl
      obtain ⟨y, rfl⟩ := (ih S.X₃).2 e'
      exact ⟨y.comp hS.extClass rfl, by rw [reducedExt_comp, Ext.mapExactFunctor_extClass]; rfl⟩

end IsNormalQuotient

end GarsideBaxter.FiniteGeneration.Pointed
