/-
Multiplicities in finite sums of a triangular family of objects.
-/
import Canon.Lemmas.FoamCategories.Invariance.Summands
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Multiplicities in finite sums of a triangular family

An object that is a finite sum of members `Y t` of a triangular family indexed by the integers
has a multiplicity, the Laurent polynomial that counts the members by their level.  For a family
without zero members the multiplicity is unique, adds in sums and subtracts from a summand.  This
is the bookkeeping that replaces classes in a Grothendieck group in the computations of single
terms of link complexes.

## Main results

* `FoamCat.HasMultiplicity.unique`: the multiplicity is unique.
* `FoamCat.HasMultiplicity.of_decomposition`: multiplicities add.
* `FoamCat.HasMultiplicity.sub_of_decomposition`: multiplicities subtract.
* `FoamCat.nonempty_iso_of_hasMultiplicity`: an object whose shifts by `m` make up an object of
  multiplicity `∑ j, T ^ m j` is isomorphic to the member at level zero.
-/

open CategoryTheory LaurentPolynomial

universe v u w

namespace FoamCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The object is the sum of members of the family, as many at each level as the coefficient of
the Laurent polynomial there. -/
def HasMultiplicity (Y : ℤ → C) (X : C) (P : LaurentPolynomial ℤ) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (d : M → ℤ),
    Nonempty (Decomposition Finset.univ (fun j => Y (d j)) (𝟙 X)) ∧ ∑ j, T (d j) = P

/-- The coefficient of a sum of powers of `T` counts the exponents. -/
theorem sum_T_apply {M : Type*} [Fintype M] (d : M → ℤ) (t : ℤ) :
    (∑ j, T (d j) : LaurentPolynomial ℤ).coeff t = (Finset.univ.filter fun j => d j = t).card := by
  simp

namespace HasMultiplicity

variable {Y : ℤ → C} {X X' : C} {P P' : LaurentPolynomial ℤ}

omit [Linear k C] in
/-- A member has multiplicity a power of `T`. -/
theorem member (t : ℤ) : HasMultiplicity Y (Y t) (T t) :=
  ⟨PUnit, inferInstance, inferInstance, fun _ => t,
    ⟨{ incl := fun _ => 𝟙 _
       proj := fun _ => 𝟙 _
       incl_proj_self := fun _ _ => Category.comp_id _
       incl_proj_of_ne := fun _ _ _ _ h => (h rfl).elim
       sum_proj_incl := by simp }⟩, by simp⟩

omit [Linear k C] in
/-- An object without non-zero endomorphisms has multiplicity zero. -/
theorem of_id_eq_zero (hX : 𝟙 X = 0) : HasMultiplicity Y X 0 :=
  ⟨PEmpty, inferInstance, inferInstance, PEmpty.elim,
    ⟨{ incl := fun a => a.elim
       proj := fun a => a.elim
       incl_proj_self := fun a => a.elim
       incl_proj_of_ne := fun a => a.elim
       sum_proj_incl := by simp [hX] }⟩, by simp⟩

omit [Linear k C] in
/-- Isomorphic objects have the same multiplicities. -/
theorem of_iso (e : X' ≅ X) (hX : HasMultiplicity Y X P) : HasMultiplicity Y X' P := by
  obtain ⟨M, _, _, d, ⟨D⟩, hd⟩ := hX
  exact ⟨M, inferInstance, inferInstance, d,
    ⟨{ incl := fun a => D.incl a ≫ e.inv
       proj := fun a => e.hom ≫ D.proj a
       incl_proj_self := fun a ha => by simp [D.incl_proj_self a ha]
       incl_proj_of_ne := fun a ha b hb h => by simp [D.incl_proj_of_ne a ha b hb h]
       sum_proj_incl := by
        simp only [Category.assoc, ← Preadditive.comp_sum]
        simp only [← Category.assoc (D.proj _) (D.incl _), ← Preadditive.sum_comp,
          D.sum_proj_incl, Category.id_comp, Iso.hom_inv_id] }⟩, hd⟩

omit [Linear k C] in
/-- Multiplicities add in sums. -/
theorem of_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → C}
    {Q : ι → LaurentPolynomial ℤ} (D : Decomposition Finset.univ Z (𝟙 X))
    (hZ : ∀ i, HasMultiplicity Y (Z i) (Q i)) : HasMultiplicity Y X (∑ i, Q i) := by
  choose M fM dM d hD hd using hZ
  refine ⟨Σ i, M i, inferInstance, inferInstance, fun p => d p.1 p.2,
    ⟨{ incl := fun p => (hD p.1).some.incl p.2 ≫ D.incl p.1
       proj := fun p => D.proj p.1 ≫ (hD p.1).some.proj p.2
       incl_proj_self := ?_
       incl_proj_of_ne := ?_
       sum_proj_incl := ?_ }⟩, ?_⟩
  · rintro ⟨i, a⟩ -
    simp only [Category.assoc]
    rw [reassoc_of% (D.incl_proj_self i (Finset.mem_univ _)),
      (hD i).some.incl_proj_self a (Finset.mem_univ _)]
  · rintro ⟨i, a⟩ - ⟨i', a'⟩ - hne
    simp only [Category.assoc]
    by_cases h : i = i'
    · subst h
      rw [reassoc_of% (D.incl_proj_self i (Finset.mem_univ _))]
      exact (hD i).some.incl_proj_of_ne a (Finset.mem_univ _) a' (Finset.mem_univ _)
        fun e => hne (by rw [e])
    · rw [reassoc_of% (D.incl_proj_of_ne i (Finset.mem_univ _) i' (Finset.mem_univ _) h),
        Limits.zero_comp, Limits.comp_zero]
  · refine Eq.trans ?_ D.sum_proj_incl
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc ((hD i).some.proj _) ((hD i).some.incl _),
      ← Preadditive.sum_comp, (hD i).some.sum_proj_incl, Category.id_comp]
  · rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => hd i

variable (h : IsTriangular k Y) (h0 : ∀ t, 𝟙 (Y t) ≠ 0)
include h

/-- A direct summand of a sum of members is a sum of members. -/
theorem exists_of_retract (hX : HasMultiplicity Y X P) (s : X' ⟶ X) (p : X ⟶ X')
    (hsp : s ≫ p = 𝟙 X') : ∃ P', HasMultiplicity Y X' P' := by
  obtain ⟨M, _, _, d, ⟨D⟩, -⟩ := hX
  have hsum : ∑ j, (s ≫ D.proj j) ≫ D.incl j ≫ p = 𝟙 X' := by
    calc ∑ j, (s ≫ D.proj j) ≫ D.incl j ≫ p = s ≫ (∑ j, D.proj j ≫ D.incl j) ≫ p := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 X' := by rw [D.sum_proj_incl, Category.id_comp, hsp]
  obtain ⟨S, -, D', -, -⟩ := h.exists_decomposition d Finset.univ (𝟙 X') (Category.id_comp _)
    (fun j => D.incl j ≫ p) (fun j => s ≫ D.proj j) hsum (fun _ _ => Category.comp_id _)
    (fun _ _ => Category.id_comp _)
  exact ⟨∑ a : S, T (d a), S, inferInstance, inferInstance, fun a => d a,
    ⟨{ incl := fun a => D'.incl a
       proj := fun a => D'.proj a
       incl_proj_self := fun a _ => D'.incl_proj_self a a.2
       incl_proj_of_ne := fun a _ b _ hne =>
        D'.incl_proj_of_ne a a.2 b b.2 fun e => hne (Subtype.ext e)
       sum_proj_incl :=
        (Finset.sum_coe_sort S fun a => D'.proj a ≫ D'.incl a).trans D'.sum_proj_incl }⟩, rfl⟩

include h0

/-- An object has at most one multiplicity. -/
theorem unique (hX : HasMultiplicity Y X P) (hX' : HasMultiplicity Y X P') : P = P' := by
  obtain ⟨M, _, _, d, ⟨D⟩, rfl⟩ := hX
  obtain ⟨M', _, _, d', ⟨D'⟩, rfl⟩ := hX'
  refine LaurentPolynomial.ext fun t => ?_
  rw [sum_T_apply, sum_T_apply, Decomposition.card_filter_eq h D D' (h0 t)]

/-- If a sum of members is the sum of `X` and of sums of members, then the multiplicity of `X` is
the difference. -/
theorem sub_of_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → C}
    {Q : ι → LaurentPolynomial ℤ} (hX' : HasMultiplicity Y X' P)
    (D : Decomposition Finset.univ (fun i : Option ι => i.elim X Z) (𝟙 X'))
    (hZ : ∀ i, HasMultiplicity Y (Z i) (Q i)) : HasMultiplicity Y X (P - ∑ i, Q i) := by
  obtain ⟨P₀, hP₀⟩ := exists_of_retract h hX' (D.incl none) (D.proj none)
    (D.incl_proj_self none (Finset.mem_univ _))
  have hsum : HasMultiplicity Y X' (∑ i : Option ι, i.elim P₀ Q) :=
    of_decomposition D fun i => match i with
      | none => hP₀
      | some i => hZ i
  have := unique h h0 hX' hsum
  rw [Fintype.sum_option] at this
  simp only [Option.elim] at this
  rwa [this, add_sub_cancel_right]

end HasMultiplicity

/-- **Cancellation, by multiplicities.**  If the shifts `X{m j}` make up an object of multiplicity
`∑ j, T ^ m j`, then `X` is isomorphic to the member at level zero. -/
theorem nonempty_iso_of_hasMultiplicity {Y : ℤ → C} (F : ℤ → C ⥤ C) [∀ a, (F a).Additive]
    (h : IsTriangular k Y) (eY : ∀ a b, (F a).obj (Y b) ≅ Y (a + b)) (X : C)
    (eX : ∀ a b, (F a).obj ((F b).obj X) ≅ (F (a + b)).obj X) (eX₀ : (F 0).obj X ≅ X)
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (m : M → ℤ) {W : C}
    (DX : Decomposition Finset.univ (fun j => (F (m j)).obj X) (𝟙 W))
    (hW : HasMultiplicity Y W (∑ j, T (m j))) : Nonempty (X ≅ Y 0) := by
  classical
  obtain ⟨M', _, _, d, ⟨D⟩, hd⟩ := hW
  have hcard : ∀ t, Fintype.card {a // m a = t} = Fintype.card {b // d b = t} := fun t => by
    have := congrArg (fun P : LaurentPolynomial ℤ => P.coeff t) hd
    simp only [sum_T_apply, Nat.cast_inj] at this
    simpa [Fintype.card_subtype] using this.symm
  let e : M ≃ M' := Equiv.ofFiberEquiv fun t => Fintype.equivOfCardEq (hcard t)
  have he : ∀ j, d (e j) = m j := Equiv.ofFiberEquiv_map _
  exact nonempty_iso_of_isomorphic_multiples F h eY X eX eX₀ m DX
    { incl := fun j => eqToHom (congrArg Y (he j).symm) ≫ D.incl (e j)
      proj := fun j => D.proj (e j) ≫ eqToHom (congrArg Y (he j))
      incl_proj_self := fun j _ => by
        simp [reassoc_of% (D.incl_proj_self (e j) (Finset.mem_univ _))]
      incl_proj_of_ne := fun a _ b _ hab => by
        simp [reassoc_of% (D.incl_proj_of_ne (e a) (Finset.mem_univ _) (e b) (Finset.mem_univ _)
          fun he' => hab (e.injective he'))]
      sum_proj_incl := by
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        exact (e.sum_comp fun b => D.proj b ≫ D.incl b).trans D.sum_proj_incl }

end FoamCat
