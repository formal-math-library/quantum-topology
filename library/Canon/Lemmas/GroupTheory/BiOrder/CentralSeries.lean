/-
Groups with a separated central series with torsion-free steps are bi-orderable.
-/
import Canon.OrderedGroup.Orderable
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finsupp.Lex
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Bi-orderability from a central series

Let `G = C 0 ≥ C 1 ≥ …` be subgroups with trivial intersection such that commutators with `C n`
lie in `C (n + 1)` and no root of an element of `C (n + 1)` lies in `C n` outside it.  Each step
is a torsion-free abelian group, so has an order, and an element is positive when its image in
the first step that sees it is.

## Main results

* `Group.BiOrder.exists_positive`: a torsion-free abelian group has a positive cone.
* `Group.BiOrder.biOrderable_of_centralSeries`
-/

open scoped TensorProduct

namespace Group.BiOrder

/-- A torsion-free abelian group has a set of positive elements. -/
theorem exists_positive {V : Type*} [AddCommGroup V] [IsAddTorsionFree V] :
    ∃ P : Set V, 0 ∉ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ ∀ x, x ≠ 0 → x ∈ P ∨ -x ∈ P := by
  classical
  let f : V →ₗ[ℤ] ℚ ⊗[ℤ] V :=
    ((Algebra.linearMap ℤ ℚ).rTensor V).comp (TensorProduct.lid ℤ V).symm.toLinearMap
  have hf : Function.Injective f :=
    (Module.Flat.rTensor_preserves_injective_linearMap (M := V) (Algebra.linearMap ℤ ℚ)
      Int.cast_injective).comp (TensorProduct.lid ℤ V).symm.injective
  let b := Module.Basis.ofVectorSpace ℚ (ℚ ⊗[ℤ] V)
  let : LinearOrder (Module.Basis.ofVectorSpaceIndex ℚ (ℚ ⊗[ℤ] V)) :=
    linearOrderOfSTO WellOrderingRel
  refine ⟨{x | 0 < toLex (b.repr (f x))}, by simp, fun x hx y hy => ?_, fun x hx => ?_⟩
  · simp only [Set.mem_ofPred_eq, map_add, toLex_add] at hx hy ⊢
    exact add_pos hx hy
  · have h0 : toLex (b.repr (f x)) ≠ 0 := fun h =>
      hx (hf ((b.repr.map_eq_zero_iff.1 (toLex.injective h)).trans (map_zero f).symm))
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h

/-- **Bi-orderability from a separated central series with torsion-free steps.** -/
theorem biOrderable_of_centralSeries {G : Type*} [Group G] (C : ℕ → Subgroup G) (h₀ : C 0 = ⊤)
    (hanti : Antitone C) (hsep : ∀ x, (∀ n, x ∈ C n) → x = 1)
    (hcentral : ∀ n, ∀ g, ∀ x ∈ C n, g * x * g⁻¹ * x⁻¹ ∈ C (n + 1))
    (htf : ∀ n, ∀ x ∈ C n, ∀ m : ℕ, m ≠ 0 → x ^ m ∈ C (n + 1) → x ∈ C (n + 1)) :
    Group.BiOrderable G := by
  classical
  have hnormal : ∀ n, (C n).Normal := fun n => ⟨fun x hx g => by
    have h := mul_mem (hanti n.le_succ (hcentral n g x hx)) hx
    rwa [inv_mul_cancel_right] at h⟩
  -- positive elements of each step
  have hP : ∀ n, ∃ P : Set G, (∀ x ∈ P, x ∈ C n ∧ x ∉ C (n + 1)) ∧
      (∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) ∧ (∀ x ∈ P, ∀ z ∈ C (n + 1), x * z ∈ P) ∧
      ∀ x ∈ C n, x ∉ C (n + 1) → x ∈ P ∨ x⁻¹ ∈ P := by
    intro n
    have hN : ((C (n + 1)).subgroupOf (C n)).Normal := (hnormal (n + 1)).subgroupOf _
    let Q := C n ⧸ (C (n + 1)).subgroupOf (C n)
    let : CommGroup Q :=
      { (inferInstance : Group Q) with
        mul_comm := fun a b => by
          induction a using QuotientGroup.induction_on with | _ x => ?_
          induction b using QuotientGroup.induction_on with | _ y => ?_
          rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
            Subgroup.mem_subgroupOf]
          simpa [mul_assoc] using (hnormal (n + 1)).conj_mem _
            (hcentral n (y : G) (x : G) x.2) (((x : G) * y)⁻¹) }
    have : IsMulTorsionFree Q := isMulTorsionFree_iff_not_isOfFinOrder.2 fun a ha hfin => by
      induction a using QuotientGroup.induction_on with | _ x => ?_
      obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hxm
      exact ha ((QuotientGroup.eq_one_iff x).2 (htf n x x.2 m hm.ne' (by simpa using hxm)))
    obtain ⟨P, hP0, hPadd, hPtot⟩ := exists_positive (V := Additive Q)
    refine ⟨{x | ∃ hx : x ∈ C n, Additive.ofMul (((⟨x, hx⟩ : C n)) : Q) ∈ P},
      fun x ⟨hx, hxP⟩ => ⟨hx, fun hx' => hP0 ?_⟩,
      fun x ⟨hx, hxP⟩ y ⟨hy, hyP⟩ => ⟨mul_mem hx hy, hPadd _ hxP _ hyP⟩,
      fun x ⟨hx, hxP⟩ z hz => ⟨mul_mem hx (hanti n.le_succ hz), ?_⟩, fun x hx hx' => ?_⟩
    · rwa [(QuotientGroup.eq_one_iff (⟨x, hx⟩ : C n)).2 hx', ofMul_one] at hxP
    · rwa [show (⟨x * z, _⟩ : C n) = ⟨x, hx⟩ * ⟨z, hanti n.le_succ hz⟩ from rfl,
        QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (⟨z, _⟩ : C n)).2 hz, mul_one]
    · refine (hPtot (Additive.ofMul ((⟨x, hx⟩ : C n) : Q)) fun h => hx' ?_).imp
        (fun h => ⟨hx, h⟩) fun h => ⟨inv_mem hx, h⟩
      exact (QuotientGroup.eq_one_iff (⟨x, hx⟩ : C n)).1 (ofMul_eq_zero.1 h)
  choose P hPmem hPmul hPnext hPtot using hP
  have hconj : ∀ n, ∀ x ∈ P n, ∀ f : G, f⁻¹ * x * f ∈ P n := fun n x hx f => by
    have h := hPnext n x hx _ ((hnormal (n + 1)).conj_mem _
      (hcentral n f⁻¹ x (hPmem n x hx).1) x⁻¹)
    simpa [mul_assoc] using h
  refine ⟨fun a b => ∃ n, a⁻¹ * b ∈ P n,
    { trichotomous := fun a b h1 h2 => ?_
      irrefl := fun a ⟨n, h⟩ => ?_
      trans := fun a b c ⟨n, h1⟩ ⟨m, h2⟩ => ?_ },
    fun f g h ⟨n, hn⟩ => ⟨n, by simpa [mul_assoc] using hn⟩,
    fun f g h ⟨n, hn⟩ => ⟨n, by simpa [mul_assoc] using hconj n _ hn f⟩⟩
  · by_contra hne
    obtain ⟨k, hk⟩ := not_forall.1 fun hall => hne (inv_mul_eq_one.1 (hsep (a⁻¹ * b) hall))
    have hex : ∃ n, a⁻¹ * b ∉ C n := ⟨k, hk⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero fun h : Nat.find hex = 0 =>
      Nat.find_spec hex (h.symm ▸ h₀.symm ▸ Subgroup.mem_top _)
    have hspec := Nat.find_spec hex
    have hmin := Nat.find_min hex (m := n) (by omega)
    rw [hn] at hspec
    rcases hPtot n _ (not_not.1 hmin) hspec with h | h
    · exact h1 ⟨n, h⟩
    · exact h2 ⟨n, by simpa using h⟩
  · rw [inv_mul_cancel] at h
    exact (hPmem n _ h).2 (one_mem _)
  · rw [show a⁻¹ * c = a⁻¹ * b * (b⁻¹ * c) by group]
    rcases lt_trichotomy n m with h | rfl | h
    · exact ⟨n, hPnext n _ h1 _ (hanti h (hPmem m _ h2).1)⟩
    · exact ⟨n, hPmul n _ h1 _ h2⟩
    · refine ⟨m, ?_⟩
      rw [show a⁻¹ * b * (b⁻¹ * c) = b⁻¹ * c * ((b⁻¹ * c)⁻¹ * (a⁻¹ * b) * (b⁻¹ * c)⁻¹⁻¹) by group]
      exact hPnext m _ h2 _ ((hnormal (m + 1)).conj_mem _ (hanti h (hPmem n _ h1).1) _)

end Group.BiOrder
