/-
The Grothendieck ring of a semisimple multitensor category is a based ring.
-/
import Canon.Lemmas.Grothendieck.Dual
import Canon.Lemmas.Grothendieck.Multiplicity
import Canon.Lemmas.Grothendieck.SimpleClasses
import Canon.Lemmas.TensorCat.LeftRightDual
import Canon.Lemmas.ZPlusRing.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The Grothendieck ring of a multifusion category is a based ring

Let `k` be an algebraically closed field and `C` a semisimple multitensor category over `k`.
Then the Grothendieck ring of `C`, with any basis `b` whose set of members is the set of classes
of simple objects, is a based ring (`TensorCat.GrothendieckRing.isBasedRing_of_range_eq`): the
involution sends the class of a simple object to the class of its dual. For a multifusion
category it is a multifusion ring, and for a fusion category a fusion ring
(`isMultifusionRing_of_range_eq`, `isFusionRing_of_range_eq`).

The proof computes the map `τ` of a based ring on classes of objects:

* `TensorCat.unit_end_comm`: the endomorphisms of the unit object commute, hence
  `TensorCat.finrank_unit_hom_simple_le_one`: a simple object occurs at most once in the unit
  object;
* `repr_mk_eq_finrank_hom`: the coordinate of `[Y]` at the class of a simple object `X` is
  `dim Hom(X, Y)`;
* `tau_mk_eq_finrank_unit_hom`: `τ [Y] = dim Hom(𝟙, Y)`;
* `tau_basis_mul_basis_eq_finrank`: `τ ([X] * [X']) = dim Hom(D, X')` for a right dual `D` of
  `X`, which by Schur's lemma is `1` if `X'` is a dual of `X` and `0` otherwise.

`IsBasedRing.of_map_ringEquiv` transports the property of being a based ring along a ring
isomorphism.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section UnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Endomorphisms of the unit object of a monoidal category commute. -/
theorem unit_end_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have hf : f = (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hg : g = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ g ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]
  have h1 : f ≫ g = (ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C ≫ 𝟙_ C ◁ g) ≫ (ρ_ (𝟙_ C)).hom := by
    conv_lhs => rw [hf, hg]
    simp
  have h2 : g ≫ f = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ g ≫ f ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
    conv_lhs => rw [hf, hg]
    simp
  rw [h1, h2, whisker_exchange]

end UnitEnd

section UnitHom

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C]

/-- In a semisimple multitensor category over an algebraically closed field, the space of
morphisms from the unit object to a simple object has dimension at most one: the endomorphisms
of the unit object commute. -/
theorem finrank_unit_hom_simple_le_one (X : C) [Simple X] : finrank k (𝟙_ C ⟶ X) ≤ 1 := by
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  by_cases h0 : ∀ g : 𝟙_ C ⟶ X, g = 0
  · exact finrank_le_one (0 : 𝟙_ C ⟶ X) fun w => ⟨0, by rw [h0 w, smul_zero]⟩
  · push Not at h0
    obtain ⟨f, hf⟩ := h0
    have : Epi f := epi_of_nonzero_to_simple hf
    obtain ⟨s, hs⟩ := CategoryTheory.Semisimple.exists_section_of_epi_simple
      (IsSemisimple.isSemisimpleObject (𝟙_ C)) f
    refine finrank_le_one f fun g => ?_
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (s ≫ g)
    refine ⟨c, ?_⟩
    have h1 : (f ≫ s) ≫ (g ≫ s) = (g ≫ s) ≫ (f ≫ s) := unit_end_comm _ _
    have h2 : (f ≫ s) ≫ (g ≫ s) = c • (f ≫ s) := by
      rw [Category.assoc, ← Category.assoc s g s, ← hc, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul]
    have h3 : (g ≫ s) ≫ (f ≫ s) = g ≫ s := by
      rw [Category.assoc, ← Category.assoc s f s, hs, Category.id_comp]
    have h4 : g ≫ s = c • (f ≫ s) := by rw [← h3, ← h1, h2]
    calc c • f = (c • (f ≫ s)) ≫ f := by
          rw [Linear.smul_comp, Category.assoc, hs, Category.comp_id]
      _ = (g ≫ s) ≫ f := by rw [h4]
      _ = g := by rw [Category.assoc, hs, Category.comp_id]

omit [IsAlgClosed k] in
/-- In a semisimple multitensor category, a simple object receives a nonzero morphism from the
unit object exactly when it has a nonzero morphism to it. -/
theorem finrank_unit_hom_ne_zero_iff (X : C) [Simple X] :
    finrank k (𝟙_ C ⟶ X) ≠ 0 ↔ finrank k (X ⟶ 𝟙_ C) ≠ 0 := by
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hX := exists_bicone_simple k X
  have h1 := exists_bicone_simple k (𝟙_ C)
  rw [← Nat.pos_iff_ne_zero, ← Nat.pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero,
    Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨f, hf⟩
    exact IsSemisimpleObject.exists_ne_zero_symm h1 hX hf
  · rintro ⟨f, hf⟩
    exact IsSemisimpleObject.exists_ne_zero_symm hX h1 hf

end UnitHom

namespace GrothendieckRing

open ZPlusRingB

section BasedRing

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] [IsSemisimple C] {ι : Type*}
  (b : Basis ι ℤ (GrothendieckRing C)) {X : ι → C} (hX : ∀ i, Simple (X i))
  (hbX : ∀ i, b i = mk (X i))

include k hX hbX

/-- In a basis of the Grothendieck ring formed by the classes of simple objects `X i`, the
coordinate of the class of `Y` at `i` is the dimension of the space of morphisms from `X i`
to `Y`. -/
theorem repr_mk_eq_finrank_hom (Y : C) (i : ι) :
    b.repr (mk Y) i = (finrank k (X i ⟶ Y) : ℤ) := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (X i)
  rw [← hm]
  refine addMonoidHom_ext_int b (f := ((Finsupp.applyAddHom i).comp
    b.repr.toLinearMap.toAddMonoidHom)) (g := m) (fun j => ?_) (mk Y)
  change b.repr (b j) i = m (b j)
  rw [hbX j, hm, ← hbX j, Basis.repr_self, Finsupp.single_apply]
  have := hX i
  have := hX j
  split_ifs with hji
  · subst hji
    rw [finrank_endomorphism_simple_eq_one k (X j), Nat.cast_one]
  · rw [finrank_hom_simple_simple_eq_zero_of_not_iso k, Nat.cast_zero]
    exact fun e => hji (b.injective (by rw [hbX, hbX, mk_eq_of_iso e.symm]))

/-- A simple object whose class is the basis element at `j` is isomorphic to `X j`. -/
theorem nonempty_iso_of_eq_mk (j : ι) (Z : C) [Simple Z] (h : b j = mk Z) :
    Nonempty (X j ≅ Z) := by
  let := IsLocallyFinite.toAbelian k C
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have := hX j
  have h1 : b.repr (mk Z) j = 1 := by rw [← h, Basis.repr_self, Finsupp.single_eq_same]
  rw [repr_mk_eq_finrank_hom k b hX hbX] at h1
  have hpos : 0 < finrank k (X j ⟶ Z) := by
    have : finrank k (X j ⟶ Z) = 1 := by exact_mod_cast h1
    omega
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

/-- The value of `τ` on the class of an object is the dimension of the space of morphisms from
the unit object. -/
theorem tau_mk_eq_finrank_unit_hom (Y : C) :
    tau b (mk Y) = (finrank k (𝟙_ C ⟶ Y) : ℤ) := by
  classical
  obtain ⟨m, hm⟩ := exists_addMonoidHom_finrank_hom k (𝟙_ C)
  rw [← hm]
  refine addMonoidHom_ext_int b (f := tau b) (g := m) (fun i => ?_) (mk Y)
  rw [tau_basis, mem_unitIndices, ← mk_unit, repr_mk_eq_finrank_hom k b hX hbX, hbX i, hm]
  have := hX i
  have hle := finrank_unit_hom_simple_le_one k (X i)
  have hiff := finrank_unit_hom_ne_zero_iff k (X i)
  split_ifs with h
  · have h' : finrank k (X i ⟶ 𝟙_ C) ≠ 0 := by exact_mod_cast h
    have h1 := hiff.mpr h'
    have h2 : finrank k (𝟙_ C ⟶ X i) = 1 := by omega
    rw [h2, Nat.cast_one]
  · have h' : ¬ finrank k (X i ⟶ 𝟙_ C) ≠ 0 := by exact_mod_cast h
    have h2 : finrank k (𝟙_ C ⟶ X i) = 0 := by
      by_contra h0
      exact h' (hiff.mp h0)
    rw [h2, Nat.cast_zero]

/-- The value of `τ` on a product of two basis elements: the dimension of the space of
morphisms from a right dual of the first simple object to the second. -/
theorem tau_basis_mul_basis_eq_finrank (i j : ι) (D : C) [ExactPairing (X i) D] :
    tau b (b i * b j) = (finrank k (D ⟶ X j) : ℤ) := by
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hml := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [hbX i, hbX j, ← mk_tensor, tau_mk_eq_finrank_unit_hom k b hX hbX,
    ← (CategoryTheory.Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) (X i) D
      (X j)).finrank_eq,
    (Linear.homCongr k (ρ_ D) (Iso.refl (X j))).finrank_eq]

end BasedRing

section Main

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {ι : Type*} (b : Basis ι ℤ (GrothendieckRing C))
  (hb : Set.range b = simpleClasses C)

include k hb

/-- **The Grothendieck ring of a semisimple multitensor category is a based ring.** Over an
algebraically closed field, a basis of the Grothendieck ring formed by the classes of the
simple objects is the basis of a based ring; the involution sends the class of a simple
object to the class of its dual. -/
theorem isBasedRing_of_range_eq [IsMultitensor k C] [IsSemisimple C] : IsBasedRing b := by
  classical
  let := IsLocallyFinite.toAbelian k C
  have hmp := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨r⟩ := IsMultitensor.rigid (k := k) (C := C)
  have hsimple : ∀ (Z Z' : C) [ExactPairing Z Z'] [Simple Z], Simple Z' := fun Z Z' =>
    IsMultitensor.simple_of_exactPairing k Z Z'
  have hex : ∀ i, ∃ X : C, Simple X ∧ b i = mk X := fun i => by
    have : b i ∈ simpleClasses C := hb ▸ Set.mem_range_self i
    exact this
  choose X hX hbX using hex
  have hexs : ∀ i, ∃ j, b j = mk ((X i)ᘁ : C) := fun i => by
    have := hX i
    have : (mk ((X i)ᘁ : C) : GrothendieckRing C) ∈ Set.range b :=
      hb ▸ ⟨(X i)ᘁ, hsimple (X i) _, rfl⟩
    exact this
  choose star hstar using hexs
  -- the simple object at `star i` is a right dual of the one at `i`
  have hiso : ∀ i, Nonempty (X (star i) ≅ ((X i)ᘁ : C)) := fun i => by
    have := hX i
    have := hsimple (X i) ((X i)ᘁ)
    exact nonempty_iso_of_eq_mk k b hX hbX (star i) _ (hstar i)
  -- the right dual of the simple object at `star i` is the one at `i`
  have hdd : ∀ i, Nonempty (((X (star i))ᘁ : C) ≅ X i) := fun i => by
    obtain ⟨e⟩ := hiso i
    have := hX i
    have := hsimple (X i) ((X i)ᘁ)
    have p : ExactPairing ((X i)ᘁ : C) ((X (star i))ᘁ : C) := exactPairingCongrLeft e.symm
    exact IsMultitensor.nonempty_iso_of_exactPairing k ((X i)ᘁ : C) ((X (star i))ᘁ : C) (X i)
  have hinv : Function.Involutive star := fun i => by
    obtain ⟨e⟩ := hdd i
    exact b.injective (by rw [hstar (star i), hbX i, mk_eq_of_iso e])
  have hσ : ∀ x, b.constr ℤ (fun i => b (star i)) x = MulOpposite.unop (dualHom x) := by
    intro x
    have key : b.constr ℤ (fun i => b (star i)) =
        ((MulOpposite.opAddEquiv (α := GrothendieckRing C)).symm.toAddMonoidHom.comp
          (dualHom (C := C)).toAddMonoidHom).toIntLinearMap := by
      refine b.ext fun i => ?_
      rw [Basis.constr_basis]
      change b (star i) = MulOpposite.unop (dualHom (b i))
      rw [hbX i, dualHom_mk, MulOpposite.unop_op, hstar i]
    exact congrArg (fun F : GrothendieckRing C →ₗ[ℤ] GrothendieckRing C => F x) key
  refine ⟨isZPlusRing_of_range_eq k C b hb, star, hinv, fun x y => ?_, fun j => ?_,
    fun i j hij => ?_⟩
  · rw [hσ, hσ, hσ, map_mul, MulOpposite.unop_mul]
  · obtain ⟨e⟩ := hdd j
    have := hX j
    rw [tau_basis_mul_basis_eq_finrank k b hX hbX (star j) j ((X (star j))ᘁ),
      (Linear.homCongr k e (Iso.refl (X j))).finrank_eq,
      finrank_endomorphism_simple_eq_one k (X j), Nat.cast_one]
  · have := hX i
    have := hX j
    have := hsimple (X i) ((X i)ᘁ)
    rw [tau_basis_mul_basis_eq_finrank k b hX hbX i j ((X i)ᘁ),
      finrank_hom_simple_simple_eq_zero_of_not_iso k, Nat.cast_zero]
    intro e
    apply hij
    have h1 : star i = j := b.injective (by rw [hstar i, hbX j, mk_eq_of_iso e])
    rw [← h1, hinv i]

/-- **The Grothendieck ring of a multifusion category is a multifusion ring.** Over an
algebraically closed field, a basis of the Grothendieck ring formed by the classes of the
simple objects is the basis of a based ring of finite rank. -/
theorem isMultifusionRing_of_range_eq [IsMultifusion k C] : IsMultifusionRing b := by
  refine ⟨isBasedRing_of_range_eq k b hb, ?_⟩
  have hfin : (Set.range b).Finite := hb ▸ finite_simpleClasses k C
  have := hfin.to_subtype
  exact Finite.of_injective_finite_range b.injective

/-- **The Grothendieck ring of a fusion category is a fusion ring.** Over an algebraically
closed field, a basis of the Grothendieck ring formed by the classes of the simple objects is
the basis of a based ring of finite rank, and the unit is a basis element. -/
theorem isFusionRing_of_range_eq [IsFusion k C] : IsFusionRing b :=
  ⟨isBasedRing_of_range_eq k b hb, exists_eq_one_of_isFusion k b hb,
    (isMultifusionRing_of_range_eq k b hb).2⟩

end Main

end GrothendieckRing

end TensorCat

section Transfer

open Module ZPlusRingB

variable {R A : Type*} [Ring R] [Ring A]

/-- A basis of a ring makes it a based ring as soon as its image under a ring isomorphism
does. -/
theorem IsBasedRing.of_map_ringEquiv {ι : Type*} (e : R ≃+* A) (b : Basis ι ℤ R)
    (h : IsBasedRing (b.map e.toAddEquiv.toIntLinearEquiv)) : IsBasedRing b := by
  classical
  obtain ⟨hZ, star, hinv, hanti, h1, h0⟩ := h
  have hrepr : ∀ x : R, (b.map e.toAddEquiv.toIntLinearEquiv).repr (e x) = b.repr x := by
    intro x
    rw [Basis.map_repr]
    simp
  have hmap : ∀ i, (b.map e.toAddEquiv.toIntLinearEquiv) i = e (b i) := fun i =>
    Basis.map_apply _ _ _
  have hunit : unitIndices (b.map e.toAddEquiv.toIntLinearEquiv) = unitIndices b := by
    ext i
    rw [mem_unitIndices, mem_unitIndices, ← map_one e, hrepr]
  have htau : ∀ x : R, tau (b.map e.toAddEquiv.toIntLinearEquiv) (e x) = tau b x := by
    intro x
    refine addMonoidHom_ext_int b
      (f := (tau (b.map e.toAddEquiv.toIntLinearEquiv)).comp e.toAddMonoidHom) (g := tau b)
      (fun i => ?_) x
    change tau (b.map e.toAddEquiv.toIntLinearEquiv) (e (b i)) = tau b (b i)
    rw [← hmap, tau_basis, tau_basis, hunit]
  have hconstr : ∀ x : R, (b.map e.toAddEquiv.toIntLinearEquiv).constr ℤ
      (fun i => (b.map e.toAddEquiv.toIntLinearEquiv) (star i)) (e x) =
        e (b.constr ℤ (fun i => b (star i)) x) := by
    intro x
    have key : ((b.map e.toAddEquiv.toIntLinearEquiv).constr ℤ
        (fun i => (b.map e.toAddEquiv.toIntLinearEquiv) (star i))).comp
          e.toAddMonoidHom.toIntLinearMap =
        e.toAddMonoidHom.toIntLinearMap.comp (b.constr ℤ (fun i => b (star i))) := by
      refine b.ext fun i => ?_
      change (b.map e.toAddEquiv.toIntLinearEquiv).constr ℤ
        (fun i => (b.map e.toAddEquiv.toIntLinearEquiv) (star i)) (e (b i)) =
          e (b.constr ℤ (fun i => b (star i)) (b i))
      rw [← hmap, Basis.constr_basis, Basis.constr_basis, hmap]
    exact congrArg (fun F : R →ₗ[ℤ] A => F x) key
  refine ⟨IsZPlusRing.of_map_ringEquiv e b hZ, star, hinv, fun x y => ?_, fun j => ?_,
    fun i j hij => ?_⟩
  · apply e.injective
    rw [← hconstr, map_mul, hanti, hconstr, hconstr, map_mul]
  · rw [← htau, map_mul, ← hmap, ← hmap]
    exact h1 j
  · rw [← htau, map_mul, ← hmap, ← hmap]
    exact h0 i j hij

end Transfer
