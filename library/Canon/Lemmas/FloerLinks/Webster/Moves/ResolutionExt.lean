/-
Maps out of a projective resolution of a module without higher self-extensions.
-/
import Canon.Lemmas.Algebra.Homology.QuasiIsoElements
import Canon.Lemmas.FloerLinks.Webster.Moves.ExtOrthogonal
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Maps out of a projective resolution of a module without higher self-extensions

An augmented or coaugmented complex of modules that is exact gives a quasi-isomorphism with the
module in degree `0`. If `P` resolves `X` by a K-projective complex and `X` has no higher
self-extensions, the maps from `P` to `X` are exact in positive degrees.

## Main results

* `FloerLinks.Webster.quasiIso_of_augmented`, `FloerLinks.Webster.quasiIso_of_coaugmented`
* `FloerLinks.Webster.exists_comp_eq_of_isExtOrthogonal`
-/

universe w r

open CategoryTheory Limits Abelian CochainComplex CochainComplex.HomComplex

noncomputable section

namespace FloerLinks.Webster

section Augmented

variable {R : Type r} [Ring R] {K L : CochainComplex (ModuleCat.{w} R) ℤ}

/-- An exact augmented complex is quasi-isomorphic to its module. -/
theorem quasiIso_of_augmented (φ : K ⟶ L) (hL : ∀ i : ℤ, i ≠ 0 → Subsingleton (L.X i))
    (hK : ∀ i : ℤ, 0 < i → Subsingleton (K.X i)) (hsurj : Function.Surjective (φ.f 0))
    (h₀ : ∀ x, φ.f 0 x = 0 → ∃ y, K.d (-1) 0 y = x)
    (hneg : ∀ i j l : ℤ, j < 0 → i + 1 = j → j + 1 = l → ∀ x, K.d j l x = 0 →
      ∃ y, K.d i j y = x) : QuasiIso φ := by
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  have hdL : ∀ i j (z : L.X i), i + 1 = j → L.d i j z = 0 := fun i j z hij => by
    by_cases hj : j = 0
    · have := hL i (by omega)
      rw [Subsingleton.elim z 0, map_zero]
    · have := hL j hj
      exact Subsingleton.elim _ _
  rw [hdL n m y hn, add_zero] at hxy
  by_cases hm' : 0 < m
  · have := hK m hm'
    by_cases hn' : n = 0
    · subst hn'
      obtain ⟨x', hx'⟩ := hsurj y
      exact ⟨x', 0, Subsingleton.elim _ _, by rw [map_zero, add_zero, hx']⟩
    · have := hL n hn'
      exact ⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have := hL n (by omega)
    obtain ⟨x', hx'⟩ : ∃ x', K.d n m x' = -x := by
      by_cases hm0 : m = 0
      · subst hm0
        obtain rfl : n = -1 := by omega
        exact h₀ (-x) (by rw [map_neg, hxy, neg_zero])
      · exact hneg n m o (by omega) hn hm (-x) (by rw [map_neg, hx, neg_zero])
    exact ⟨x', 0, hx', Subsingleton.elim _ _⟩

/-- An exact coaugmented complex is quasi-isomorphic to its module. -/
theorem quasiIso_of_coaugmented (φ : L ⟶ K) (hL : ∀ i : ℤ, i ≠ 0 → Subsingleton (L.X i))
    (hK : ∀ i : ℤ, i < 0 → Subsingleton (K.X i)) (hinj : Function.Injective (φ.f 0))
    (h₀ : ∀ y, K.d 0 1 y = 0 → ∃ x, φ.f 0 x = y)
    (hpos : ∀ i j l : ℤ, 0 < j → i + 1 = j → j + 1 = l → ∀ y, K.d j l y = 0 →
      ∃ z, K.d i j z = y) : QuasiIso φ := by
  rw [CochainComplex.quasiIso_iff_relativeBoundary]
  intro k n m o hk hn hm x y hx hxy
  have hx0 : x = 0 := by
    by_cases hm0 : m = 0
    · subst hm0
      have := hK n (by omega)
      rw [Subsingleton.elim y 0, map_zero, add_zero] at hxy
      exact hinj (hxy.trans (map_zero _).symm)
    · have := hL m hm0
      exact Subsingleton.elim _ _
  subst hx0
  rw [map_zero, zero_add] at hxy
  rcases lt_trichotomy n 0 with hn' | rfl | hn'
  · have := hK n hn'
    exact ⟨0, 0, by rw [map_zero, neg_zero], Subsingleton.elim _ _⟩
  · obtain rfl : m = 1 := by omega
    obtain ⟨x', hx'⟩ := h₀ y hxy
    have := hL 1 one_ne_zero
    exact ⟨x', 0, Subsingleton.elim _ _, by rw [map_zero, add_zero, hx']⟩
  · obtain ⟨z, hz⟩ := hpos k n m hn' hk hn y hxy
    exact ⟨0, z, by rw [map_zero, neg_zero], by rw [map_zero, zero_add, hz]⟩

end Augmented

variable {R : Type w} [Ring R] {X : ModuleCat.{w} R}

/-- Without higher self-extensions of `X`, the maps to `X` out of a resolution by a K-projective
complex are exact in positive degrees. -/
theorem exists_comp_eq_of_isExtOrthogonal (hX : IsExtOrthogonal X X)
    (P : CochainComplex (ModuleCat.{w} R) ℤ) [P.IsKProjective]
    (π : P ⟶ (CochainComplex.singleFunctor _ 0).obj X) [QuasiIso π] {i j l : ℤ} (hj : j < 0)
    (hij : i + 1 = j) (hjl : j + 1 = l) (f : P.X j ⟶ X) (hf : P.d i j ≫ f = 0) :
    ∃ g : P.X l ⟶ X, P.d j l ≫ g = f := by
  let _ := HasDerivedCategory.standard (ModuleCat.{w} R)
  let C := (CochainComplex.singleFunctor (ModuleCat.{w} R) 0).obj X
  let S := (DerivedCategory.singleFunctor (ModuleCat.{w} R) 0).obj X
  obtain ⟨n, rfl⟩ : ∃ n, j = -n := ⟨-j, (neg_neg j).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨n.toNat - 1, by omega⟩
  have hS : Subsingleton (S ⟶ S⟦n⟧) := by
    subst hm
    exact @Equiv.subsingleton _ _ Ext.homEquiv.symm (hX m)
  let e₁ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) ≅ S :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{w} R)).app P ≪≫
      asIso (DerivedCategory.Q.map π) ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{w} R) 0).app X).symm
  let e₂ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj (C⟦n⟧)) ≅ S⟦n⟧ :=
    (DerivedCategory.quotientCompQhIso (ModuleCat.{w} R)).app (C⟦n⟧) ≪≫
      (DerivedCategory.Q.commShiftIso n).app C ≪≫
        (CategoryTheory.shiftFunctor _ n).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{w} R) 0).app X).symm
  have h₁ := @Equiv.subsingleton _ _ (e₁.homCongr e₂) hS
  have := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient _ _).obj (C⟦n⟧))).injective.subsingleton
  have : Subsingleton (CohomologyClass P C n) :=
    (CohomologyClass.homAddEquiv (K := P) (L := C) (n := n)).toEquiv.subsingleton
  have hδ : δ n (n + 1) (Cochain.toSingleMk f (neg_add_cancel n)) = 0 := by
    rw [Cochain.δ_toSingleMk f _ (n + 1) i (by omega), hf, Cochain.toSingleMk_zero, smul_zero]
  obtain ⟨β, hβ⟩ := (mem_coboundaries_iff _ (n - 1) (sub_add_cancel n 1)).1
    ((CohomologyClass.mk_eq_zero_iff
      (Cocycle.mk (Cochain.toSingleMk f (neg_add_cancel n)) (n + 1) rfl hδ)).1
        (Subsingleton.elim _ _))
  obtain ⟨g, rfl⟩ := Cochain.toSingleMk_surjective β l (by omega)
  rw [Cochain.δ_toSingleMk g _ n (-n) (neg_add_cancel n)] at hβ
  refine ⟨n.negOnePow • g, (Linear.comp_units_smul _ _ _).trans ?_⟩
  have := congrArg (Cochain.toSingleEquiv (neg_add_cancel n)) hβ
  rw [Units.smul_def, map_zsmul, Cochain.toSingleEquiv_toSingleMk] at this
  exact this.trans (Cochain.toSingleEquiv_toSingleMk f (neg_add_cancel n))

end FloerLinks.Webster

end
