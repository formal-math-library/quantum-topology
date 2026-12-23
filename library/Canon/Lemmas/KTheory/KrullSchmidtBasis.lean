import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalEnd
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KTheory.Shift
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.AlgebraTower

/-!
# The split Grothendieck group of a Krull–Schmidt category is free

Let `C` be an additive category in which every object is a finite direct sum of objects with
local endomorphism rings. By the uniqueness of such decompositions
(`CategoryTheory.exists_equiv_of_iso_biproduct_of_isLocalRing`) the split Grothendieck group
`KTheory.SplitK0 C` is free abelian on representatives of these objects, and if `C` has a shift
by `ℤ` under which none of them is isomorphic to a proper shift of itself, it is free over the
Laurent polynomials `ℤ[T;T⁻¹]` on representatives up to shift.

## Main results

* `CategoryTheory.nonempty_biprod_iso_biproduct_sum`: a direct sum over a sum type is the
  direct sum of the two partial sums.
* `KTheory.SplitK0.sum_single_eq_of_iso_biproduct`: multiplicities are well defined.
* `KTheory.SplitK0.exists_basis_of_isLocalRing`: the basis over `ℤ`.
* `CategoryTheory.isLocalRing_end_shift`: shifts preserve locality of the endomorphism ring.
* `KTheory.SplitK0.exists_basis_laurent_of_isLocalRing`: the basis over `ℤ[T;T⁻¹]`.
* `KTheory.SplitK0.exists_representatives_of_isLocalRing`: representatives exist.
* `KTheory.SplitK0.free_laurent_of_isLocalRing`: freeness over `ℤ[T;T⁻¹]`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The direct sum of the direct sums of the two halves of a family indexed by a sum type is
the direct sum of the family. -/
theorem nonempty_biprod_iso_biproduct_sum {J K : Type} [Fintype J] [Fintype K]
    (h : J ⊕ K → C) :
    Nonempty (((⨁ fun j => h (Sum.inl j)) ⊞ (⨁ fun k => h (Sum.inr k))) ≅ ⨁ h) := by
  classical
  let b : Bicone h :=
    { pt := (⨁ fun j => h (Sum.inl j)) ⊞ (⨁ fun k => h (Sum.inr k))
      π := fun x => match x with
        | Sum.inl j => biprod.fst ≫ biproduct.π (fun j => h (Sum.inl j)) j
        | Sum.inr k => biprod.snd ≫ biproduct.π (fun k => h (Sum.inr k)) k
      ι := fun x => match x with
        | Sum.inl j => biproduct.ι (fun j => h (Sum.inl j)) j ≫ biprod.inl
        | Sum.inr k => biproduct.ι (fun k => h (Sum.inr k)) k ≫ biprod.inr
      ι_π := by
        rintro (j | k) (j' | k')
        · by_cases hj : j = j'
          · subst hj; simp
          · simp [biproduct.ι_π_ne _ hj, hj]
        · simp
        · simp
        · by_cases hk : k = k'
          · subst hk; simp
          · simp [biproduct.ι_π_ne _ hk, hk] }
  have total : ∑ x : J ⊕ K, b.π x ≫ b.ι x = 𝟙 b.pt := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ j, b.π (Sum.inl j) ≫ b.ι (Sum.inl j) =
        (biprod.fst : b.pt ⟶ ⨁ fun j => h (Sum.inl j)) ≫ biprod.inl := by
      have h3 : ∀ j, b.π (Sum.inl j) ≫ b.ι (Sum.inl j) =
          (biprod.fst : b.pt ⟶ ⨁ fun j => h (Sum.inl j)) ≫
            (biproduct.π (fun j => h (Sum.inl j)) j ≫
              biproduct.ι (fun j => h (Sum.inl j)) j) ≫ biprod.inl := fun j => by
        simp only [b, Category.assoc]
      rw [Finset.sum_congr rfl fun j _ => h3 j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        biproduct.total, Category.id_comp]
    have h2 : ∑ k, b.π (Sum.inr k) ≫ b.ι (Sum.inr k) =
        (biprod.snd : b.pt ⟶ ⨁ fun k => h (Sum.inr k)) ≫ biprod.inr := by
      have h3 : ∀ k, b.π (Sum.inr k) ≫ b.ι (Sum.inr k) =
          (biprod.snd : b.pt ⟶ ⨁ fun k => h (Sum.inr k)) ≫
            (biproduct.π (fun k => h (Sum.inr k)) k ≫
              biproduct.ι (fun k => h (Sum.inr k)) k) ≫ biprod.inr := fun k => by
        simp only [b, Category.assoc]
      rw [Finset.sum_congr rfl fun k _ => h3 k, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
        biproduct.total, Category.id_comp]
    rw [h1, h2]
    exact biprod.total
  exact ⟨biproduct.uniqueUpToIso h (isBilimitOfTotal b total)⟩

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- A shift of an object with local endomorphism ring has local endomorphism ring. -/
theorem isLocalRing_end_shift (X : C) (s : ℤ) [IsLocalRing (End X)] :
    IsLocalRing (End (X⟦s⟧)) :=
  ((shiftFunctor C s).isLocalRing_end_obj_iff X).2 inferInstance

end Shift

end CategoryTheory

namespace KTheory.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Basis

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- If two direct sums of members of a family of pairwise non-isomorphic objects with local
endomorphism rings are isomorphic, every member occurs the same number of times in both. -/
theorem sum_single_eq_of_iso_biproduct {B : Type w} (P : B → C)
    (hP : ∀ b, IsLocalRing (End (P b))) (hinj : ∀ b b', Nonempty (P b ≅ P b') → b = b')
    {J K : Type} [Fintype J] [Fintype K] (c : J → B) (c' : K → B)
    (φ : (⨁ fun j => P (c j)) ≅ ⨁ fun k => P (c' k)) :
    ∑ j, Finsupp.single (c j) (1 : ℤ) = ∑ k, Finsupp.single (c' k) (1 : ℤ) := by
  classical
  let eJ := Fintype.equivFin J
  let eK := Fintype.equivFin K
  let φJ : (⨁ fun i : Fin (Fintype.card J) => P (c (eJ.symm i))) ≅ ⨁ fun j => P (c j) :=
    biproduct.whiskerEquiv (f := fun i : Fin (Fintype.card J) => P (c (eJ.symm i)))
      (g := fun j => P (c j)) eJ.symm fun i => Iso.refl _
  let φK : (⨁ fun i : Fin (Fintype.card K) => P (c' (eK.symm i))) ≅ ⨁ fun k => P (c' k) :=
    biproduct.whiskerEquiv (f := fun i : Fin (Fintype.card K) => P (c' (eK.symm i)))
      (g := fun k => P (c' k)) eK.symm fun i => Iso.refl _
  obtain ⟨e, he⟩ := exists_equiv_of_iso_biproduct_of_isLocalRing
    (fun i : Fin (Fintype.card J) => P (c (eJ.symm i)))
    (fun i : Fin (Fintype.card K) => P (c' (eK.symm i)))
    (fun i => hP _) (fun i => hP _) (φJ ≪≫ φ ≪≫ φK.symm)
  have hc : ∀ i, c (eJ.symm i) = c' (eK.symm (e i)) := fun i => hinj _ _ (he i)
  calc ∑ j, Finsupp.single (c j) (1 : ℤ)
      = ∑ i, Finsupp.single (c (eJ.symm i)) (1 : ℤ) :=
        (Equiv.sum_comp eJ.symm fun j => Finsupp.single (c j) (1 : ℤ)).symm
    _ = ∑ i, Finsupp.single (c' (eK.symm (e i))) (1 : ℤ) := by simp only [hc]
    _ = ∑ k, Finsupp.single (c' k) (1 : ℤ) :=
        Equiv.sum_comp (e.trans eK.symm) fun k => Finsupp.single (c' k) (1 : ℤ)

/-- **The split Grothendieck group of a Krull–Schmidt category is free abelian.** If every
object is a finite direct sum of members of a family `P` of pairwise non-isomorphic objects
with local endomorphism rings, the classes of the members of `P` form a basis of the split
Grothendieck group. -/
theorem exists_basis_of_isLocalRing {B : Type w} (P : B → C)
    (hP : ∀ b, IsLocalRing (End (P b)))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → B), Nonempty (X ≅ ⨁ fun i => P (c i)))
    (hinj : ∀ b b', Nonempty (P b ≅ P b') → b = b') :
    ∃ β : Module.Basis B ℤ (SplitK0 C), ∀ b, β b = SplitK0.of (P b) := by
  classical
  choose n c hφ using hdec
  have φ : ∀ X, X ≅ ⨁ fun i => P (c X i) := fun X => (hφ X).some
  let d : C → (B →₀ ℤ) := fun X => ∑ i, Finsupp.single (c X i) (1 : ℤ)
  have hd_eq : ∀ (X : C) {K : Type} [Fintype K] (c' : K → B),
      Nonempty (X ≅ ⨁ fun k => P (c' k)) → d X = ∑ k, Finsupp.single (c' k) (1 : ℤ) := by
    rintro X K _ c' ⟨ψ⟩
    exact sum_single_eq_of_iso_biproduct P hP hinj (c X) c' ((φ X).symm ≪≫ ψ)
  have hd : ∀ X Y Z : C, Nonempty (X ≅ Y ⊞ Z) → d X = d Y + d Z := by
    rintro X Y Z ⟨ψ⟩
    obtain ⟨θ⟩ := nonempty_biprod_iso_biproduct_sum
      (fun x : Fin (n Y) ⊕ Fin (n Z) => P (Sum.elim (c Y) (c Z) x))
    rw [hd_eq X (Sum.elim (c Y) (c Z)) ⟨ψ ≪≫ biprod.mapIso (φ Y) (φ Z) ≪≫ θ⟩,
      Fintype.sum_sum_type]
    rfl
  let M : SplitK0 C →+ (B →₀ ℤ) := lift d hd
  let G : (B →₀ ℤ) →+ SplitK0 C :=
    (Finsupp.linearCombination ℤ fun b => of (P b)).toAddMonoidHom
  have hGs : ∀ (b : B) (k : ℤ), G (Finsupp.single b k) = k • of (P b) := fun b k => by
    simp [G]
  have hG : ∀ X, G (d X) = of X := by
    intro X
    rw [of_iso (φ X), of_biproduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hGs, one_smul]
  have hdP : ∀ b, d (P b) = Finsupp.single b 1 := by
    intro b
    rw [hd_eq (P b) (fun _ : Unit => b) ⟨(biproductUniqueIso fun _ : Unit => P b).symm⟩]
    simp
  have hMG : ∀ x, M (G x) = x := by
    intro x
    have h : M.comp G = AddMonoidHom.id _ := by
      refine Finsupp.addHom_ext fun b k => ?_
      rw [AddMonoidHom.comp_apply, hGs, map_zsmul, lift_of, hdP, AddMonoidHom.id_apply,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    exact DFunLike.congr_fun h x
  have hGM : ∀ x, G (M x) = x := by
    intro x
    have h : G.comp M = AddMonoidHom.id _ :=
      hom_ext fun X => by rw [AddMonoidHom.comp_apply, lift_of, hG, AddMonoidHom.id_apply]
    exact DFunLike.congr_fun h x
  let e : SplitK0 C ≃ₗ[ℤ] (B →₀ ℤ) :=
    (AddEquiv.mk' ⟨M, G, hGM, hMG⟩ M.map_add).toIntLinearEquiv
  refine ⟨Module.Basis.ofRepr e, fun b => ?_⟩
  rw [Module.Basis.coe_ofRepr]
  change G (Finsupp.single b 1) = _
  rw [hGs, one_smul]

end Basis

section Shift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- **The split Grothendieck group of a Krull–Schmidt category with a shift is free over the
Laurent polynomials.** If every object is a finite direct sum of shifts of members of a family
`P` of objects with local endomorphism rings, and `P b ≅ (P b')⟦s⟧` only for `b = b'` and
`s = 0`, the classes of the members of `P` form a basis of the split Grothendieck group over
`ℤ[T;T⁻¹]`. -/
theorem exists_basis_laurent_of_isLocalRing {B : Type w} (P : B → C)
    (hP : ∀ b, IsLocalRing (End (P b)))
    (hdec : ∀ X : C, ∃ (n : ℕ) (c : Fin n → B) (s : Fin n → ℤ),
      Nonempty (X ≅ ⨁ fun i => (P (c i))⟦s i⟧))
    (hinj : ∀ (b b' : B) (s : ℤ), Nonempty (P b ≅ (P b')⟦s⟧) → b = b' ∧ s = 0) :
    ∃ β : Module.Basis B (LaurentPolynomial ℤ) (SplitK0 C), ∀ b, β b = SplitK0.of (P b) := by
  classical
  -- the basis over `ℤ` of the classes of all shifts
  obtain ⟨β', hβ'⟩ := exists_basis_of_isLocalRing (fun x : B × ℤ => (P x.1)⟦x.2⟧)
    (fun x => have := hP x.1; isLocalRing_end_shift (P x.1) x.2)
    (fun X => by
      obtain ⟨n, c, s, hX⟩ := hdec X
      exact ⟨n, fun i => (c i, s i), hX⟩)
    (by
      rintro ⟨b, s⟩ ⟨b', s'⟩ ⟨ψ⟩
      have ψ' : P b ≅ (P b')⟦s' + -s⟧ :=
        (shiftShiftNeg (P b) s).symm ≪≫ (shiftFunctor C (-s)).mapIso ψ ≪≫
          (shiftAdd (P b') s' (-s)).symm
      obtain ⟨rfl, hs⟩ := hinj b b' _ ⟨ψ'⟩
      have : s' = s := by omega
      rw [this])
  -- the corresponding basis over `ℤ` of the free module over the Laurent polynomials
  let bT : Module.Basis (ℤ × B) ℤ (B →₀ LaurentPolynomial ℤ) :=
    (AddMonoidAlgebra.basis ℤ ℤ).smulTower Finsupp.basisSingleOne
  let Φ : (B →₀ LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] SplitK0 C :=
    Finsupp.linearCombination (LaurentPolynomial ℤ) fun b => of (P b)
  have hΦ : ∀ x : ℤ × B, Φ (bT x) = β'.reindex (Equiv.prodComm B ℤ) x := by
    rintro ⟨s, b⟩
    rw [Module.Basis.smulTower_apply, map_smul, Module.Basis.reindex_apply, hβ']
    simp only [Φ, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul,
      AddMonoidAlgebra.basis_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact T_smul_of s (P b)
  have hΦeq : Φ.restrictScalars ℤ =
      (bT.equiv (β'.reindex (Equiv.prodComm B ℤ)) (Equiv.refl _)).toLinearMap :=
    bT.ext fun x => by
      rw [LinearMap.restrictScalars_apply, hΦ, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
        Equiv.refl_apply]
  have hbij : Function.Bijective Φ := by
    have h : (Φ : (B →₀ LaurentPolynomial ℤ) → SplitK0 C) =
        (bT.equiv (β'.reindex (Equiv.prodComm B ℤ)) (Equiv.refl _)) :=
      funext fun x => DFunLike.congr_fun hΦeq x
    rw [h]
    exact LinearEquiv.bijective _
  refine ⟨Finsupp.basisSingleOne.map (LinearEquiv.ofBijective Φ hbij), fun b => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply]
  simp [Φ]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- In an additive category with a shift in which every object is a finite direct sum of
objects with local endomorphism rings, none of them isomorphic to a proper shift of itself,
there is a family of representatives of the objects with local endomorphism rings up to
isomorphism and shift. -/
theorem exists_representatives_of_isLocalRing
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (hfree : ∀ (X : C) (s : ℤ), IsLocalRing (End X) → Nonempty (X ≅ X⟦s⟧) → s = 0) :
    ∃ (B : Type u) (P : B → C), (∀ b, IsLocalRing (End (P b))) ∧
      (∀ X : C, IsLocalRing (End X) → ∃ (b : B) (s : ℤ), Nonempty (X ≅ (P b)⟦s⟧)) ∧
      (∀ X : C, ∃ (n : ℕ) (c : Fin n → B) (s : Fin n → ℤ),
        Nonempty (X ≅ ⨁ fun i => (P (c i))⟦s i⟧)) ∧
      ∀ (b b' : B) (s : ℤ), Nonempty (P b ≅ (P b')⟦s⟧) → b = b' ∧ s = 0 := by
  classical
  let r : Setoid {X : C // IsLocalRing (End X)} :=
    { r := fun X Y => ∃ s : ℤ, Nonempty (X.1 ≅ Y.1⟦s⟧)
      iseqv :=
        { refl := fun X => ⟨0, ⟨((shiftFunctorZero C ℤ).app X.1).symm⟩⟩
          symm := by
            rintro X Y ⟨s, ⟨ψ⟩⟩
            exact ⟨-s, ⟨(shiftShiftNeg Y.1 s).symm ≪≫ (shiftFunctor C (-s)).mapIso ψ.symm⟩⟩
          trans := by
            rintro X Y Z ⟨s, ⟨ψ⟩⟩ ⟨t, ⟨χ⟩⟩
            exact ⟨t + s, ⟨ψ ≪≫ (shiftFunctor C s).mapIso χ ≪≫ (shiftAdd Z.1 t s).symm⟩⟩ } }
  have hrep : ∀ X : C, IsLocalRing (End X) →
      ∃ (b : Quotient r) (s : ℤ), Nonempty (X ≅ (Quotient.out b).1⟦s⟧) := fun X hX =>
    ⟨Quotient.mk r ⟨X, hX⟩, r.symm (Quotient.mk_out (s := r) ⟨X, hX⟩)⟩
  refine ⟨Quotient r, fun b => (Quotient.out b).1, fun b => (Quotient.out b).2, hrep,
    fun X => ?_, fun b b' s hs => ?_⟩
  · obtain ⟨n, S, hS, ⟨φ⟩⟩ := hdec X
    choose c s hψ using fun i => hrep (S i) (hS i)
    exact ⟨n, c, s, ⟨φ ≪≫ biproduct.mapIso fun i => (hψ i).some⟩⟩
  · have hb : b = b' := by
      rw [← Quotient.out_eq b, ← Quotient.out_eq b']
      exact Quotient.sound ⟨s, hs⟩
    subst hb
    exact ⟨rfl, hfree _ s (Quotient.out b).2 hs⟩

/-- **The split Grothendieck group of a Krull–Schmidt category with a shift is free over the
Laurent polynomials**: this holds for an additive category with a shift by `ℤ` in which every
object is a finite direct sum of objects with local endomorphism rings and no such object is
isomorphic to a proper shift of itself. -/
theorem free_laurent_of_isLocalRing
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (hfree : ∀ (X : C) (s : ℤ), IsLocalRing (End X) → Nonempty (X ≅ X⟦s⟧) → s = 0) :
    Module.Free (LaurentPolynomial ℤ) (SplitK0 C) := by
  obtain ⟨B, P, hP, -, hdec', hinj'⟩ := exists_representatives_of_isLocalRing hdec hfree
  obtain ⟨β, -⟩ := exists_basis_laurent_of_isLocalRing P hP hdec' hinj'
  exact Module.Free.of_basis β

end Shift

end KTheory.SplitK0
