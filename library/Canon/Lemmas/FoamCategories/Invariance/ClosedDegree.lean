/-
The degrees of closed diagrams in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.FoamCategories.EndIdBubbles
import Canon.Lemmas.KacMoody.Canonical.Reflection

/-!
# Closed diagrams: nothing in negative degree, scalars in degree zero

Every closed diagram at a weight is a scalar plus closed diagrams of positive degree, since it is
a polynomial in bubbles and each bubble is zero, a scalar or of positive degree.  Hence the
identity 1-morphism of a weight has no endomorphisms of negative degree and only scalar ones of
degree zero.  In a 2-representation this gives the triangular families of shifts that the
cancellation of multiples needs.

## Main results

* `FoamCat.exists_sub_smul_one_mem_degreeGE`: a closed diagram minus a scalar has positive degree.
* `FoamCat.eq_zero_of_mem_deg_id_of_neg`, `FoamCat.exists_smul_id_of_mem_deg_zero`: the
  statements in the graded bicategory `KacMoody.U`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KacMoody.Spanning

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)

variable (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

omit [Fact (IsBubbleCompatible α h Q c)] in
include hα hQ0 hQ hQsymm ht in
/-- Every closed diagram is a scalar multiple of the identity plus a sum of closed diagrams of
positive degree. -/
theorem exists_sub_smul_one_mem_degreeGE {a : X}
    (ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c) a
      [] []) :
    ∃ r : k, ξ - r • Hom₂.one (relU α h Q c) a [] ∈
      Hom₂.degreeGE (Gen.deg C h (leftDeg C h)) (relU α h Q c) a [] [] 1 := by
  refine endId_induction_U c C hα hQ0 hQ hQsymm ht
    (fun ξ => ∃ r : k, ξ - r • Hom₂.one (relU α h Q c) a [] ∈
      Hom₂.degreeGE (Gen.deg C h (leftDeg C h)) (relU α h Q c) a [] [] 1)
    ⟨1, by simp⟩ ?_ ?_ ?_ (fun i m => ?_) (fun i m => ?_) ξ
  · rintro f g ⟨r, hr⟩ ⟨s, hs⟩
    exact ⟨r + s, by
      rw [add_smul, add_sub_add_comm]
      exact add_mem hr hs⟩
  · rintro r f ⟨s, hs⟩
    exact ⟨r * s, by
      rw [mul_smul, ← smul_sub]
      exact Submodule.smul_mem _ r hs⟩
  · rintro f g ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r * s, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, f = x + r • Hom₂.one (relU α h Q c) a [] :=
      ⟨f - r • Hom₂.one (relU α h Q c) a [], (sub_add_cancel _ _).symm⟩
    obtain ⟨y, rfl⟩ : ∃ y, g = y + s • Hom₂.one (relU α h Q c) a [] :=
      ⟨g - s • Hom₂.one (relU α h Q c) a [], (sub_add_cancel _ _).symm⟩
    rw [add_sub_cancel_right] at hr hs
    have hxy : Hom₂.comp x y ∈
        Hom₂.degreeGE (Gen.deg C h (leftDeg C h)) (relU α h Q c) a [] [] 1 := by
      induction hs using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨n, hn, hy⟩ := hy
        exact Hom₂.degreeGE_anti (by omega : (1 : ℤ) ≤ 1 + n) (Hom₂.comp_mem_degreeGE hr hy)
      | zero =>
        rw [Hom₂.comp_zero]
        exact zero_mem _
      | add y y' _ _ ih ih' =>
        rw [Hom₂.comp_add]
        exact add_mem ih ih'
      | smul t y _ ih =>
        rw [Hom₂.comp_smul]
        exact Submodule.smul_mem _ t ih
    simp only [Hom₂.add_comp, Hom₂.comp_add, Hom₂.smul_comp, Hom₂.comp_smul, Hom₂.one_comp,
      Hom₂.comp_one]
    rw [smul_add, smul_smul, mul_comm s r, ← add_assoc, add_sub_cancel_right]
    exact add_mem (add_mem hxy (Submodule.smul_mem _ r hs)) (Submodule.smul_mem _ s hr)
  · have hm := bubbleCW_mem_cells (k := k) (α := α) a i m
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    rcases lt_trichotomy (1 - h i a + (m : ℤ)) 0 with hlt | heq | hgt
    · refine ⟨0, ?_⟩
      have h0 : Hom₂.mk (relU α h Q c) (bubbleCW k α a i m) hm = 0 :=
        Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem (Set.mem_union_right _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩)))))) hm)
      rw [h0, zero_smul, sub_zero]
      exact zero_mem _
    · refine ⟨(c a i : k), ?_⟩
      have e : bubbleCW k α a i m - algebraMap k _ (c a i : k) ∈ extendedRel k α h c a [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩)))))
      have h0 : Hom₂.mk (relU α h Q c) (bubbleCW k α a i m) hm =
          (c a i : k) • Hom₂.one (relU α h Q c) a [] := by
        rw [Hom₂.one, ← Hom₂.mk_smul]
        refine Hom₂.mk_eq_mk_iff.2 ?_
        rw [← Algebra.algebraMap_eq_smul_one]
        exact mem_ideal_of_mem (Set.mem_union_right _ e) (sub_mem hm (algebraMap_mem_cells _ _ _))
      rw [h0, sub_self]
      exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      exact Hom₂.degreeGE_anti (by nlinarith)
        (Hom₂.mem_degreeGE_of_mem_degree le_rfl
          (Hom₂.mk_mem_degree hm (bubbleCW_mem_homogeneousPart a i m)))
  · have hm := bubbleCCW_mem_cells (k := k) (α := α) a i m
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    rcases lt_trichotomy (1 + h i a + (m : ℤ)) 0 with hlt | heq | hgt
    · refine ⟨0, ?_⟩
      have h0 : Hom₂.mk (relU α h Q c) (bubbleCCW k α a i m) hm = 0 :=
        Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem (Set.mem_union_right _
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨i, m, by omega, rfl, rfl, rfl⟩)))))))) hm)
      rw [h0, zero_smul, sub_zero]
      exact zero_mem _
    · refine ⟨(((c a i)⁻¹ : kˣ) : k), ?_⟩
      have e : bubbleCCW k α a i m - algebraMap k _ (((c a i)⁻¹ : kˣ) : k) ∈
          extendedRel k α h c a [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨i, m, by omega, rfl, rfl, rfl⟩)))))))
      have h0 : Hom₂.mk (relU α h Q c) (bubbleCCW k α a i m) hm =
          (((c a i)⁻¹ : kˣ) : k) • Hom₂.one (relU α h Q c) a [] := by
        rw [Hom₂.one, ← Hom₂.mk_smul]
        refine Hom₂.mk_eq_mk_iff.2 ?_
        rw [← Algebra.algebraMap_eq_smul_one]
        exact mem_ideal_of_mem (Set.mem_union_right _ e) (sub_mem hm (algebraMap_mem_cells _ _ _))
      rw [h0, sub_self]
      exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      exact Hom₂.degreeGE_anti (by nlinarith)
        (Hom₂.mem_degreeGE_of_mem_degree le_rfl
          (Hom₂.mk_mem_degree hm (bubbleCCW_mem_homogeneousPart a i m)))

omit [Fact (IsBubbleCompatible α h Q c)] in
include hα hQ0 hQ hQsymm ht in
/-- A closed diagram of degree `n ≤ 0` is a scalar, and zero when `n` is negative. -/
theorem exists_eq_smul_one_of_mem_degree {a : X} {n : ℤ} (hn : n ≤ 0)
    (ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) (relU α h Q c) a
      [] [])
    (hξ : ξ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) (relU α h Q c) a [] [] n) :
    ∃ r : k, ξ = r • Hom₂.one (relU α h Q c) a [] ∧ (n < 0 → ξ = 0) := by
  have hR : ∀ lam x y ρ, ρ ∈ (relU α h Q c) lam x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n :=
    fun lam x y _ hρ _ =>
    hρ.elim (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ)
      hQ0 lam x y) (extendedRel_homogeneous hα c lam x y)
  obtain ⟨r, hr⟩ := exists_sub_smul_one_mem_degreeGE C hα hQ0 hQ hQsymm ht ξ
  have hone : r • Hom₂.one (relU α h Q c) a [] ∈
      Hom₂.degree (act := act α) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
        (cod := Gen.cod leftCod) (Gen.deg C h (leftDeg C h)) (relU α h Q c) a [] [] 0 :=
    Submodule.smul_mem _ r (Hom₂.one_mem_degree a [])
  rcases hn.lt_or_eq with hn | rfl
  · have hp := Hom₂.proj_eq_zero_of_mem_degreeGE hR hr (by omega : n < 1)
    rw [map_sub, Hom₂.proj_of_mem_degree hR hξ, Hom₂.proj_of_mem_degree hR hone, if_pos rfl,
      if_neg (by omega), sub_zero] at hp
    exact ⟨0, by rw [hp, zero_smul], fun _ => hp⟩
  · exact ⟨r, sub_eq_zero.1 (Hom₂.eq_zero_of_mem_degree_of_mem_degreeGE hR
      (sub_mem hξ hone) hr (by omega)), fun h => absurd h (lt_irrefl 0)⟩

include hQsymm ht in
/-- The identity 1-morphism of a weight has no non-zero 2-endomorphism of negative degree. -/
theorem eq_zero_of_mem_deg_id_of_neg {a : X} {n : ℤ} (hn : n < 0)
    (x : 𝟙 (U.obj k α h Q c a) ⟶ 𝟙 (U.obj k α h Q c a))
    (hx : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ n) : x = 0 :=
  (exists_eq_smul_one_of_mem_degree C hα hQ0 hQ hQsymm ht hn.le x hx).choose_spec.2 hn

include hQsymm ht in
/-- The 2-endomorphisms of degree zero of the identity 1-morphism of a weight are scalars. -/
theorem exists_smul_id_of_mem_deg_zero {a : X}
    (x : 𝟙 (U.obj k α h Q c a) ⟶ 𝟙 (U.obj k α h Q c a))
    (hx : x ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _ 0) :
    ∃ r : k, x = r • 𝟙 _ :=
  let ⟨r, hr, _⟩ := exists_eq_smul_one_of_mem_degree C hα hQ0 hQ hQsymm ht le_rfl x hx
  ⟨r, hr⟩

end FoamCat
