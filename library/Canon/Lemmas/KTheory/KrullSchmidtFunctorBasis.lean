/-
The split Grothendieck group of a Krull–Schmidt category with a family of translations is free
over the Laurent polynomials.
-/
import Canon.Lemmas.KTheory.KrullSchmidtBasis

/-!
# Freeness over the Laurent polynomials for a family of translation functors

Let `C` be an additive category in which every object is a finite direct sum of objects with
local endomorphism rings, and let `F s`, for integers `s`, be additive endofunctors of `C`
that compose as the integers add, up to isomorphism on each object: `F 0 X ≅ X` and
`F s (F t X) ≅ F (s + t) X`.  No naturality or coherence of these isomorphisms is asked for, so
that the `F s` need not be the shift functors of a shift structure.  Suppose that the split
Grothendieck group `KTheory.SplitK0 C` is a module over the Laurent polynomials `ℤ[T;T⁻¹]` in
which `T ^ s` sends the class of `X` to the class of `F s X`, and that an object with local
endomorphism ring is isomorphic to its translate `F s X` only for `s = 0`.  Then the split
Grothendieck group is a free module over `ℤ[T;T⁻¹]`.

## Main results

* `CategoryTheory.isLocalRing_end_of_iso`: locality of the endomorphism ring is invariant under
  isomorphism.
* `CategoryTheory.eq_one_of_iso_biproduct_of_isLocalRing`: an object with local endomorphism
  ring is not a direct sum of two or more nonzero objects.
* `KTheory.SplitK0.isLocalRing_end_obj_of_objectwise_inverse`: additive functors that are
  inverse to each other on objects preserve locality of endomorphism rings, in a category with
  Krull–Schmidt decompositions.
* `KTheory.SplitK0.nonempty_iso_obj_mul`: an object isomorphic to its translate by `s` is
  isomorphic to its translates by the multiples of `s`.
* `KTheory.SplitK0.free_laurent_of_isLocalRing_of_functor`: the freeness.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An object isomorphic to an object with local endomorphism ring has a local endomorphism
ring. -/
theorem isLocalRing_end_of_iso {X Y : C} (α : X ≅ Y) (hY : IsLocalRing (End Y)) :
    IsLocalRing (End X) := by
  have hnt : Nontrivial (End X) := by
    refine ⟨⟨1, 0, fun h10 => not_isZero_of_isLocalRing_end hY ?_⟩⟩
    have h1 : 𝟙 X = 0 := h10
    rw [IsZero.iff_id_eq_zero, ← α.inv_hom_id, ← Category.id_comp α.hom, h1, zero_comp,
      comp_zero]
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have key : ∀ b : End X, IsUnit (show End Y from α.inv ≫ b ≫ α.hom) → IsUnit b := by
    intro b hb
    obtain ⟨c, hc1, hc2⟩ := isUnit_iff_exists.1 hb
    refine isUnit_iff_exists.2 ⟨(α.hom ≫ c ≫ α.inv : X ⟶ X), ?_, ?_⟩
    · have h1 : (c : Y ⟶ Y) ≫ α.inv ≫ b ≫ α.hom = 𝟙 Y := hc1
      show (α.hom ≫ c ≫ α.inv) ≫ b = 𝟙 X
      calc (α.hom ≫ c ≫ α.inv) ≫ b = α.hom ≫ (c ≫ α.inv ≫ b ≫ α.hom) ≫ α.inv := by simp
        _ = 𝟙 X := by rw [h1, Category.id_comp, α.hom_inv_id]
    · have h2 : (α.inv ≫ b ≫ α.hom) ≫ (c : Y ⟶ Y) = 𝟙 Y := hc2
      show b ≫ α.hom ≫ c ≫ α.inv = 𝟙 X
      calc b ≫ α.hom ≫ c ≫ α.inv = α.hom ≫ ((α.inv ≫ b ≫ α.hom) ≫ c) ≫ α.inv := by simp
        _ = 𝟙 X := by rw [h2, Category.id_comp, α.hom_inv_id]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one
    (a := (show End Y from α.inv ≫ a ≫ α.hom))
    (b := (show End Y from α.inv ≫ (1 - a : End X) ≫ α.hom)) (by
      show α.inv ≫ a ≫ α.hom + α.inv ≫ (𝟙 X - show X ⟶ X from a) ≫ α.hom = 𝟙 Y
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, α.inv_hom_id,
        add_sub_cancel]) with h | h
  · exact Or.inl (key a h)
  · exact Or.inr (key _ h)

/-- An object with local endomorphism ring is not a direct sum of two or more nonzero objects,
nor an empty direct sum. -/
theorem eq_one_of_iso_biproduct_of_isLocalRing [HasFiniteBiproducts C] {X : C}
    (hX : IsLocalRing (End X)) {n : ℕ} (Z : Fin n → C) (hZ : ∀ i, ¬IsZero (Z i))
    (φ : X ≅ ⨁ Z) : n = 1 := by
  have hid : ∀ i, φ.hom ≫ biproduct.π Z i ≫ biproduct.ι Z i ≫ φ.inv = 𝟙 X := by
    intro i
    rcases eq_zero_or_eq_id_of_isLocalRing
      (φ.hom ≫ biproduct.π Z i ≫ biproduct.ι Z i ≫ φ.inv) (by simp) with h0 | h1
    · exfalso
      refine hZ i ((IsZero.iff_id_eq_zero _).2 ?_)
      calc 𝟙 (Z i) = biproduct.ι Z i ≫ φ.inv ≫
            (φ.hom ≫ biproduct.π Z i ≫ biproduct.ι Z i ≫ φ.inv) ≫ φ.hom ≫ biproduct.π Z i := by
            simp
        _ = 0 := by rw [h0, zero_comp, comp_zero, comp_zero]
    · exact h1
  have hX0 : ¬IsZero X := not_isZero_of_isLocalRing_end hX
  rcases n with - | - | n
  · exfalso
    refine hX0 ((IsZero.iff_id_eq_zero X).2 ?_)
    have h0 : 𝟙 (⨁ Z) = 0 := by
      rw [← biproduct.total]
      exact Finset.sum_of_isEmpty _
    rw [← φ.hom_inv_id, ← Category.comp_id φ.hom, h0, comp_zero, zero_comp]
  · rfl
  · exfalso
    refine hX0 ((IsZero.iff_id_eq_zero X).2 ?_)
    have hne : (0 : Fin (n + 2)) ≠ 1 := by
      intro h
      exact absurd (congrArg Fin.val h) (by simp)
    calc 𝟙 X = (φ.hom ≫ biproduct.π Z 0 ≫ biproduct.ι Z 0 ≫ φ.inv) ≫
          (φ.hom ≫ biproduct.π Z 1 ≫ biproduct.ι Z 1 ≫ φ.inv) := by
          rw [hid 0, hid 1, Category.id_comp]
      _ = φ.hom ≫ biproduct.π Z 0 ≫ (biproduct.ι Z 0 ≫ biproduct.π Z 1) ≫
            biproduct.ι Z 1 ≫ φ.inv := by simp
      _ = 0 := by rw [biproduct.ι_π_ne Z hne, zero_comp, comp_zero, comp_zero]

end CategoryTheory

namespace KTheory.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- In a category in which every object is a finite direct sum of objects with local
endomorphism rings, an additive functor `F` with an additive functor `G` such that
`G (F X) ≅ X` and `F (G X) ≅ X` for all objects `X` preserves locality of endomorphism rings.
The isomorphisms need not be natural. -/
theorem isLocalRing_end_obj_of_objectwise_inverse (F G : C ⥤ C) [F.Additive] [G.Additive]
    (hGF : ∀ X, Nonempty (G.obj (F.obj X) ≅ X)) (hFG : ∀ X, Nonempty (F.obj (G.obj X) ≅ X))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (X : C) (hX : IsLocalRing (End X)) : IsLocalRing (End (F.obj X)) := by
  obtain ⟨n, S, hS, ⟨φ⟩⟩ := hdec (F.obj X)
  have hZ : ∀ i, ¬IsZero (G.obj (S i)) := fun i h0 =>
    not_isZero_of_isLocalRing_end (hS i) ((F.map_isZero h0).of_iso (hFG (S i)).some.symm)
  have ψ : X ≅ ⨁ fun i => G.obj (S i) :=
    (hGF X).some.symm ≪≫ G.mapIso φ ≪≫ G.mapBiproduct S
  obtain rfl := eq_one_of_iso_biproduct_of_isLocalRing hX _ hZ ψ
  exact isLocalRing_end_of_iso (φ ≪≫ biproductUniqueIso S) (hS default)

omit [Preadditive C] [HasFiniteBiproducts C] in
/-- An object isomorphic to its translate by `s`, for a family of functors `F s` that compose as
the integers add, up to isomorphism on each object, is isomorphic to its translates by all
the multiples of `s`. -/
theorem nonempty_iso_obj_mul (F : ℤ → C ⥤ C) (hzero : ∀ X : C, Nonempty ((F 0).obj X ≅ X))
    (hadd : ∀ (s t : ℤ) (X : C), Nonempty ((F s).obj ((F t).obj X) ≅ (F (s + t)).obj X))
    {X : C} {s : ℤ} (h : Nonempty (X ≅ (F s).obj X)) (n : ℤ) :
    Nonempty (X ≅ (F (n * s)).obj X) := by
  have key : ∀ t : ℤ, Nonempty (X ≅ (F t).obj X) → ∀ m : ℕ,
      Nonempty (X ≅ (F ((m : ℤ) * t)).obj X) := by
    rintro t ⟨φ⟩ m
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨(hzero X).some.symm⟩
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]
      exact ⟨φ ≪≫ (F t).mapIso ih.some ≪≫ (hadd t _ X).some⟩
  have hneg : Nonempty (X ≅ (F (-s)).obj X) := by
    have h1 := hadd (-s) s X
    rw [neg_add_cancel] at h1
    exact ⟨(hzero X).some.symm ≪≫ h1.some.symm ≪≫ (F (-s)).mapIso h.some.symm⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact key s h m
  · rw [neg_mul, ← mul_neg]
    exact key (-s) hneg m

/-- **The split Grothendieck group of a Krull–Schmidt category with translations is free over
the Laurent polynomials.**  Let `F s`, for integers `s`, be additive endofunctors of an
additive category `C` with `F 0 X ≅ X` and `F s (F t X) ≅ F (s + t) X` for all objects `X`,
and let `SplitK0 C` be a module over `ℤ[T;T⁻¹]` in which `T ^ s` sends the class of `X` to the
class of `F s X`.  If every object is a finite direct sum of objects with local endomorphism
rings and such an object is isomorphic to `F s X` only for `s = 0`, the module `SplitK0 C` is
free. -/
theorem free_laurent_of_isLocalRing_of_functor [Module (LaurentPolynomial ℤ) (SplitK0 C)]
    (F : ℤ → C ⥤ C) [∀ s, (F s).Additive]
    (hF : ∀ (s : ℤ) (X : C),
      (LaurentPolynomial.T s : LaurentPolynomial ℤ) • of X = of ((F s).obj X))
    (hzero : ∀ X : C, Nonempty ((F 0).obj X ≅ X))
    (hadd : ∀ (s t : ℤ) (X : C), Nonempty ((F s).obj ((F t).obj X) ≅ (F (s + t)).obj X))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (hfree : ∀ (X : C) (s : ℤ), IsLocalRing (End X) → Nonempty (X ≅ (F s).obj X) → s = 0) :
    Module.Free (LaurentPolynomial ℤ) (SplitK0 C) := by
  classical
  -- translating back and forth
  have hneg : ∀ (s : ℤ) (X : C), Nonempty ((F (-s)).obj ((F s).obj X) ≅ X) := fun s X => by
    have h := hadd (-s) s X
    rw [neg_add_cancel] at h
    exact ⟨h.some ≪≫ (hzero X).some⟩
  have hneg' : ∀ (s : ℤ) (X : C), Nonempty ((F s).obj ((F (-s)).obj X) ≅ X) := fun s X => by
    have h := hadd s (-s) X
    rw [add_neg_cancel] at h
    exact ⟨h.some ≪≫ (hzero X).some⟩
  have hloc : ∀ (s : ℤ) (X : C), IsLocalRing (End X) → IsLocalRing (End ((F s).obj X)) :=
    fun s X hX => isLocalRing_end_obj_of_objectwise_inverse (F s) (F (-s)) (hneg s) (hneg' s)
      hdec X hX
  -- representatives of the objects with local endomorphism rings up to translation
  let r : Setoid {X : C // IsLocalRing (End X)} :=
    { r := fun X Y => ∃ s : ℤ, Nonempty (X.1 ≅ (F s).obj Y.1)
      iseqv :=
        { refl := fun X => ⟨0, ⟨(hzero X.1).some.symm⟩⟩
          symm := by
            rintro X Y ⟨s, ⟨ψ⟩⟩
            exact ⟨-s, ⟨(hneg s Y.1).some.symm ≪≫ (F (-s)).mapIso ψ.symm⟩⟩
          trans := by
            rintro X Y Z ⟨s, ⟨ψ⟩⟩ ⟨t, ⟨χ⟩⟩
            exact ⟨s + t, ⟨ψ ≪≫ (F s).mapIso χ ≪≫ (hadd s t Z.1).some⟩⟩ } }
  let P : Quotient r → C := fun b => (Quotient.out b).1
  have hP : ∀ b, IsLocalRing (End (P b)) := fun b => (Quotient.out b).2
  have hrep : ∀ X : C, IsLocalRing (End X) →
      ∃ (b : Quotient r) (s : ℤ), Nonempty (X ≅ (F s).obj (P b)) := fun X hX =>
    ⟨Quotient.mk r ⟨X, hX⟩, r.symm (Quotient.mk_out (s := r) ⟨X, hX⟩)⟩
  have hdec' : ∀ X : C, ∃ (n : ℕ) (c : Fin n → Quotient r × ℤ),
      Nonempty (X ≅ ⨁ fun i => (F (c i).2).obj (P (c i).1)) := by
    intro X
    obtain ⟨n, S, hS, ⟨φ⟩⟩ := hdec X
    choose c s hψ using fun i => hrep (S i) (hS i)
    exact ⟨n, fun i => (c i, s i), ⟨φ ≪≫ biproduct.mapIso fun i => (hψ i).some⟩⟩
  have hinj : ∀ (b b' : Quotient r) (s : ℤ), Nonempty (P b ≅ (F s).obj (P b')) →
      b = b' ∧ s = 0 := by
    intro b b' s hs
    have hb : b = b' := by
      rw [← Quotient.out_eq b, ← Quotient.out_eq b']
      exact Quotient.sound ⟨s, hs⟩
    subst hb
    exact ⟨rfl, hfree _ s (hP b) hs⟩
  -- the basis over `ℤ` of the classes of all translates
  obtain ⟨β', hβ'⟩ := exists_basis_of_isLocalRing
    (fun x : Quotient r × ℤ => (F x.2).obj (P x.1)) (fun x => hloc x.2 _ (hP x.1)) hdec' (by
      rintro ⟨b, s⟩ ⟨b', s'⟩ ⟨ψ⟩
      have ψ' : P b ≅ (F (-s + s')).obj (P b') :=
        (hneg s (P b)).some.symm ≪≫ (F (-s)).mapIso ψ ≪≫ (hadd (-s) s' (P b')).some
      obtain ⟨rfl, hs⟩ := hinj b b' _ ⟨ψ'⟩
      have : s' = s := by omega
      rw [this])
  -- the corresponding basis over `ℤ` of the free module over the Laurent polynomials
  let bT : Module.Basis (ℤ × Quotient r) ℤ (Quotient r →₀ LaurentPolynomial ℤ) :=
    (AddMonoidAlgebra.basis ℤ ℤ).smulTower Finsupp.basisSingleOne
  let Φ : (Quotient r →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] SplitK0 C :=
    Finsupp.linearCombination (LaurentPolynomial ℤ) fun b => of (P b)
  have hΦ : ∀ x : ℤ × Quotient r, Φ (bT x) = β'.reindex (Equiv.prodComm (Quotient r) ℤ) x := by
    rintro ⟨s, b⟩
    rw [Module.Basis.smulTower_apply, map_smul, Module.Basis.reindex_apply, hβ']
    simp only [Φ, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul,
      AddMonoidAlgebra.basis_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact hF s (P b)
  have hΦeq : Φ.restrictScalars ℤ =
      (bT.equiv (β'.reindex (Equiv.prodComm (Quotient r) ℤ)) (Equiv.refl _)).toLinearMap :=
    bT.ext fun x => by
      rw [LinearMap.restrictScalars_apply, hΦ, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
        Equiv.refl_apply]
  have hbij : Function.Bijective Φ := by
    have h : (Φ : (Quotient r →₀ LaurentPolynomial ℤ) → SplitK0 C) =
        (bT.equiv (β'.reindex (Equiv.prodComm (Quotient r) ℤ)) (Equiv.refl _)) :=
      funext fun x => DFunLike.congr_fun hΦeq x
    rw [h]
    exact LinearEquiv.bijective _
  exact Module.Free.of_basis (Finsupp.basisSingleOne.map (LinearEquiv.ofBijective Φ hbij))

end KTheory.SplitK0
