/-
Indecomposable objects of a Krull–Schmidt category are determined by their classes, also modulo
`T ^ 2 - 1`.
-/
import Canon.Lemmas.KTheory.KrullSchmidtFunctorBasis

/-!
# Classes of indecomposable objects

In a category in which every object is a finite direct sum of objects with local endomorphism
rings the split Grothendieck group counts these objects, so two of them with the same class are
isomorphic. If the group is a module over the Laurent polynomials, `T ^ s` acting by translations
`F s`, two of them whose classes agree modulo `T ^ 2 - 1` differ by an even translation. A
semilinear map for `T ↦ T⁻¹` that fixes a set of generators is the identity modulo `T ^ 2 - 1`.

* `KTheory.SplitK0.nonempty_iso_of_of_eq`: equal classes.
* `KTheory.SplitK0.exists_iso_obj_two_mul`: classes equal modulo `T ^ 2 - 1`.
* `LaurentPolynomial.exists_sub_eq_smul_of_semilinear`: semilinear maps modulo `T ^ 2 - 1`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace LaurentPolynomial

/-- A map that is semilinear for `T ↦ T⁻¹` and fixes a set of generators is the identity modulo
`T ^ 2 - 1`. -/
theorem exists_sub_eq_smul_of_semilinear {M : Type*} [AddCommGroup M]
    [Module (LaurentPolynomial ℤ) M] (r : M →+ M)
    (hr : ∀ (n : ℤ) (x : M), r ((T n : LaurentPolynomial ℤ) • x) =
      (T (-n) : LaurentPolynomial ℤ) • r x)
    {S : Set M} (hS : Submodule.span (LaurentPolynomial ℤ) S = ⊤) (hfix : ∀ x ∈ S, r x = x)
    (x : M) : ∃ y, r x - x = (T 2 - 1 : LaurentPolynomial ℤ) • y := by
  let N : Submodule (LaurentPolynomial ℤ) M := LinearMap.range
    (DistribSMul.toLinearMap (LaurentPolynomial ℤ) M (T 2 - 1 : LaurentPolynomial ℤ))
  suffices h : ∀ z ∈ Submodule.span (LaurentPolynomial ℤ) S, r z - z ∈ N by
    obtain ⟨y, hy⟩ := h x (by rw [hS]; trivial)
    exact ⟨y, hy.symm⟩
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => simp [hfix z hz]
  | zero => simp
  | add a b _ _ ha hb => simpa [add_sub_add_comm] using add_mem ha hb
  | smul p a _ ha =>
    induction p using LaurentPolynomial.induction_on' with
    | add p p' hp hp' =>
      simpa [add_smul, add_sub_add_comm] using add_mem hp hp'
    | C_mul_T n c =>
      have hpos : ∀ i : ℕ, ∃ y : LaurentPolynomial ℤ,
          (T i - T (-i) : LaurentPolynomial ℤ) = y * (T 2 - 1) := fun i => by
        refine ⟨T (-i) * ∑ j ∈ Finset.range i, (T 2 : LaurentPolynomial ℤ) ^ j, ?_⟩
        rw [mul_assoc, geom_sum_mul, mul_sub, mul_one, T_pow, ← T_add]
        ring_nf
      have hunit : ∀ m : ℤ, ∃ y : LaurentPolynomial ℤ,
          (T (-m) - T m : LaurentPolynomial ℤ) = y * (T 2 - 1) := by
        intro m
        obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg m
        · obtain ⟨y, hy⟩ := hpos i
          exact ⟨-y, by rw [neg_mul, ← hy, neg_sub]⟩
        · rw [neg_neg]
          exact hpos i
      obtain ⟨y, hy⟩ := hunit n
      have hC : ∀ (w : M), (C c : LaurentPolynomial ℤ) • w = c • w := fun w => by
        rw [show (C c : LaurentPolynomial ℤ) = (c : LaurentPolynomial ℤ) from map_intCast _ c,
          Int.cast_smul_eq_zsmul]
      rw [mul_smul, hC, map_zsmul, hr, ← zsmul_sub]
      refine zsmul_mem ?_ c
      have h : (T (-n) : LaurentPolynomial ℤ) • r a - (T n : LaurentPolynomial ℤ) • a =
          (T (-n) : LaurentPolynomial ℤ) • (r a - a) +
            (T 2 - 1 : LaurentPolynomial ℤ) • (y • a) := by
        rw [smul_sub, smul_smul, mul_comm _ y, ← hy, sub_smul]
        abel
      rw [h]
      exact add_mem (N.smul_mem _ ha) ⟨y • a, rfl⟩

end LaurentPolynomial

namespace KTheory.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The number of summands in a set of objects closed under isomorphism is a function of the
class, if every object is a finite sum of objects with local endomorphism rings. -/
theorem exists_count (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    (p : C → Prop) (hp : ∀ X Y, Nonempty (X ≅ Y) → p X → p Y) :
    ∃ φ : SplitK0 C →+ ℤ, ∀ X, IsLocalRing (End X) →
      (p X → φ (of X) = 1) ∧ (¬ p X → φ (of X) = 0) := by
  classical
  let r : Setoid {X : C // IsLocalRing (End X)} :=
    { r := fun X Y => Nonempty (X.1 ≅ Y.1)
      iseqv := ⟨fun X => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩⟩ }
  let P : Quotient r → C := fun b => (Quotient.out b).1
  have hrep : ∀ X (hX : IsLocalRing (End X)), Nonempty (X ≅ P (Quotient.mk r ⟨X, hX⟩)) :=
    fun X hX => r.symm (Quotient.mk_out (s := r) ⟨X, hX⟩)
  obtain ⟨β, hβ⟩ := exists_basis_of_isLocalRing P (fun b => (Quotient.out b).2)
    (fun X => by
      obtain ⟨n, S, hS, ⟨φ⟩⟩ := hdec X
      exact ⟨n, fun i => Quotient.mk r ⟨S i, hS i⟩,
        ⟨φ ≪≫ biproduct.mapIso fun i => (hrep _ (hS i)).some⟩⟩)
    (fun b b' h => by
      rw [← Quotient.out_eq b, ← Quotient.out_eq b']
      exact Quotient.sound h)
  refine ⟨(β.constr ℤ fun b => if p (P b) then (1 : ℤ) else 0).toAddMonoidHom, fun X hX => ?_⟩
  obtain ⟨e⟩ := hrep X hX
  have h : of X = β (Quotient.mk r ⟨X, hX⟩) := by rw [hβ, of_iso e]
  constructor
  · intro hpX
    simp [h, hp X _ ⟨e⟩ hpX]
  · intro hpX
    have : ¬ p (P (Quotient.mk r ⟨X, hX⟩)) := fun h' => hpX (hp _ _ ⟨e.symm⟩ h')
    simp [h, this]

/-- Objects with local endomorphism rings and the same class are isomorphic. -/
theorem nonempty_iso_of_of_eq (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    {P P' : C} (hP : IsLocalRing (End P)) (hP' : IsLocalRing (End P')) (h : of P = of P') :
    Nonempty (P ≅ P') := by
  obtain ⟨φ, hφ⟩ := exists_count hdec (fun X => Nonempty (P ≅ X))
    (fun _ _ ⟨e⟩ ⟨e'⟩ => ⟨e' ≪≫ e⟩)
  by_contra hne
  have h1 := (hφ P hP).1 ⟨Iso.refl P⟩
  rw [h, (hφ P' hP').2 hne] at h1
  exact zero_ne_one h1

/-- Objects with local endomorphism rings whose classes agree modulo `T ^ 2 - 1` differ by an
even translation. -/
theorem exists_iso_obj_two_mul [Module (LaurentPolynomial ℤ) (SplitK0 C)]
    (F : ℤ → C ⥤ C) [∀ s, (F s).Additive]
    (hF : ∀ (s : ℤ) (X : C),
      (LaurentPolynomial.T s : LaurentPolynomial ℤ) • of X = of ((F s).obj X))
    (hzero : ∀ X : C, Nonempty ((F 0).obj X ≅ X))
    (hadd : ∀ (s t : ℤ) (X : C), Nonempty ((F s).obj ((F t).obj X) ≅ (F (s + t)).obj X))
    (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    {P P' : C} (hP : IsLocalRing (End P)) (hP' : IsLocalRing (End P')) {y : SplitK0 C}
    (h : of P' - of P = (LaurentPolynomial.T 2 - 1 : LaurentPolynomial ℤ) • y) :
    ∃ j : ℤ, Nonempty (P' ≅ (F (2 * j)).obj P) := by
  have hneg : ∀ (s : ℤ) (X : C), Nonempty ((F (-s)).obj ((F s).obj X) ≅ X) := fun s X => by
    have h := hadd (-s) s X
    rw [neg_add_cancel] at h
    exact ⟨h.some ≪≫ (hzero X).some⟩
  have hneg' : ∀ (s : ℤ) (X : C), Nonempty ((F s).obj ((F (-s)).obj X) ≅ X) := fun s X => by
    simpa using hneg (-s) X
  obtain ⟨φ, hφ⟩ := exists_count hdec (fun X => ∃ j : ℤ, Nonempty (X ≅ (F (2 * j)).obj P))
    (fun _ _ ⟨e⟩ ⟨j, ⟨e'⟩⟩ => ⟨j, ⟨e.symm ≪≫ e'⟩⟩)
  have hinv : ∀ z : SplitK0 C, φ ((LaurentPolynomial.T 2 : LaurentPolynomial ℤ) • z) = φ z := by
    have hloc : ∀ X : C, IsLocalRing (End X) →
        φ (of ((F 2).obj X)) = φ (of X) := fun X hX => by
      have hX' := isLocalRing_end_obj_of_objectwise_inverse (F 2) (F (-2)) (hneg 2) (hneg' 2)
        hdec X hX
      by_cases hc : ∃ j : ℤ, Nonempty (X ≅ (F (2 * j)).obj P)
      · obtain ⟨j, ⟨e⟩⟩ := hc
        rw [(hφ X hX).1 ⟨j, ⟨e⟩⟩, (hφ _ hX').1 ⟨1 + j, ⟨(F 2).mapIso e ≪≫ (hadd 2 (2 * j) P).some ≪≫
          eqToIso (by rw [mul_add, mul_one])⟩⟩]
      · rw [(hφ X hX).2 hc, (hφ _ hX').2]
        rintro ⟨j, ⟨e⟩⟩
        exact hc ⟨-1 + j, ⟨(hneg 2 X).some.symm ≪≫ (F (-2)).mapIso e ≪≫
          (hadd (-2) (2 * j) P).some ≪≫ eqToIso (by rw [mul_add]; norm_num)⟩⟩
    intro z
    induction z using induction_on with
    | h0 => simp
    | hof X =>
      obtain ⟨n, S, hS, ⟨e⟩⟩ := hdec X
      rw [of_iso e, of_biproduct, Finset.smul_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hF, hloc _ (hS i)]
    | hneg x hx => simp [hx]
    | hadd x y hx hy => simp [smul_add, hx, hy]
  by_contra hne
  have h1 := congrArg φ h
  rw [map_sub, (hφ P' hP').2 hne, (hφ P hP).1 ⟨0, ⟨(hzero P).some.symm ≪≫
    eqToIso (by rw [mul_zero])⟩⟩, sub_smul, one_smul, map_sub, hinv, sub_self] at h1
  norm_num at h1

end KTheory.SplitK0
