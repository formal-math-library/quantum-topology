import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ideals stable under the vector fields along their zero set

Let `J ≤ I` be ideals of the functions on an affine variety in characteristic zero, both kept by
derivations that at a point of the zero set span the part of the tangent space left by `J`. Then
`I` lies in `J` up to every power of the ideal of the point. If this holds at every point of the
zero set of `J` the ideals are equal; so a scheme acted on simply enough by a group is reduced.

## Main results

* `LanglandsSpectral.le_sup_pow_of_derivations`: the containment at one point.
* `LanglandsSpectral.le_of_forall_point_le_sup_pow`: the equality.
-/

namespace LanglandsSpectral

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- **An ideal stable under spanning vector fields vanishes to all orders.** The derivations `D i`
keep `I` and `J`, and `x i` are functions vanishing at the point through which every function
vanishing there is, up to `J` and second order, the combination of its derivatives. -/
theorem le_sup_pow_of_derivations [CharZero k] {ι : Type*} [Fintype ι] (ε : A →ₐ[k] k)
    (D : ι → Derivation k A A) {x : ι → A} (hx : ∀ i, ε (x i) = 0) {I J : Ideal A}
    (hJ : ∀ i, ∀ f ∈ J, D i f ∈ J) (hI : ∀ i, ∀ f ∈ I, D i f ∈ I) (hIm : I ≤ RingHom.ker ε)
    (hspan : ∀ y ∈ RingHom.ker ε,
      ∑ i, ε (D i y) • x i - y ∈ J ⊔ RingHom.ker ε ^ 2) (n : ℕ) :
    I ≤ J ⊔ RingHom.ker ε ^ n := by
  classical
  set m := RingHom.ker ε with hm
  let E : Derivation k A A := ∑ i, x i • D i
  have hE : ∀ f, E f = ∑ i, x i * D i f := fun f => by
    rw [show E f = (∑ i, x i • D i) f from rfl, ← Derivation.coeFnAddMonoidHom_apply, map_sum,
      Finset.sum_apply]
    rfl
  have hxm : ∀ i, x i ∈ m := fun i => RingHom.mem_ker.2 (hx i)
  -- first order: the Euler field is the identity modulo `J` and the square
  have hE1 : ∀ y ∈ m, E y - y ∈ J ⊔ m ^ 2 := by
    intro y hy
    have h1 : E y - ∑ i, ε (D i y) • x i ∈ J ⊔ m ^ 2 := by
      rw [hE, ← Finset.sum_sub_distrib]
      refine sum_mem fun i _ => Submodule.mem_sup_right ?_
      rw [Algebra.smul_def, mul_comm (algebraMap k A _), ← mul_sub, pow_two]
      refine Ideal.mul_mem_mul (hxm i) (RingHom.mem_ker.2 ?_)
      rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    simpa using add_mem h1 (hspan y hy)
  have hEn : ∀ n, ∀ g ∈ m ^ n, E g - n • g ∈ J ⊔ m ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro g _
      rw [zero_smul, sub_zero, zero_add, pow_one, hE]
      exact Submodule.mem_sup_right (sum_mem fun i _ => Ideal.mul_mem_right _ _ (hxm i))
    | succ n ih =>
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.mul_induction_on hg (fun p hp q hq => ?_) fun p q hp hq => ?_
      · have e : E (p * q) - (n + 1) • (p * q) = p * (E q - q) + (E p - n • p) * q := by
          rw [E.leibniz, smul_eq_mul, smul_eq_mul, succ_nsmul, nsmul_eq_mul, nsmul_eq_mul]
          ring
        rw [e]
        refine add_mem ?_ ?_
        · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hE1 q hq)
          rw [← hab, mul_add]
          refine add_mem (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ ha))
            (Submodule.mem_sup_right ?_)
          rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul hp hb
        · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (ih p hp)
          rw [← hab, add_mul]
          refine add_mem (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ ha))
            (Submodule.mem_sup_right ?_)
          rw [pow_succ]
          exact Ideal.mul_mem_mul hb hq
      · rw [map_add, smul_add, add_sub_add_comm]
        exact add_mem hp hq
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · rw [zero_add, pow_one]
      exact hIm.trans le_sup_right
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ih hf)
    -- differentiate once and multiply back
    have h1 : E (a + b) ∈ J ⊔ m ^ (n + 1 + 1) := by
      rw [hE]
      refine sum_mem fun i _ => ?_
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (ih (hI i _ hf))
      rw [← hpq, mul_add]
      refine add_mem (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hp))
        (Submodule.mem_sup_right ?_)
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hxm i) hq
    have hEa : E a ∈ J ⊔ m ^ (n + 1 + 1) := Submodule.mem_sup_left <| by
      rw [hE]
      exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (hJ i a ha)
    have hEb : E b ∈ J ⊔ m ^ (n + 1 + 1) := by
      simpa [map_add] using sub_mem h1 hEa
    have h2 : (n + 1 : ℕ) • b ∈ J ⊔ m ^ (n + 1 + 1) := by
      simpa using sub_mem hEb (hEn (n + 1) b hb)
    rw [← Nat.cast_smul_eq_nsmul k] at h2
    have h3 := Submodule.smul_of_tower_mem (J ⊔ m ^ (n + 1 + 1)) (((n + 1 : ℕ) : k)⁻¹) h2
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)), one_smul] at h3
    exact add_mem (Submodule.mem_sup_left ha) h3

/-- **Containment to all orders at every point is containment**, by the intersection theorem of
Krull. -/
theorem le_of_forall_point_le_sup_pow [IsAlgClosed k] [Algebra.FiniteType k A] {I J : Ideal A}
    (h : ∀ g : A →ₐ[k] k, J ≤ RingHom.ker g → ∀ n : ℕ, I ≤ J ⊔ RingHom.ker g ^ n) :
    I ≤ J := by
  intro f hf
  by_contra hne
  set B := A ⧸ J
  let fb : B := Ideal.Quotient.mk J f
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have htop : (Submodule.span B {fb}).annihilator ≠ ⊤ := fun h0 => hne <|
    Ideal.Quotient.eq_zero_iff_mem.1 ((one_smul B fb).symm.trans
      ((Submodule.mem_annihilator_span_singleton fb 1).1 (h0 ▸ Submodule.mem_top)))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (B ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k (B ⧸ M) := .of_surjective
    ((Ideal.Quotient.mkₐ k M).comp (Ideal.Quotient.mkₐ k J))
    ((Ideal.Quotient.mkₐ_surjective k M).comp (Ideal.Quotient.mkₐ_surjective k J))
  have : Module.Finite k (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing k _
  let e : k ≃ₐ[k] (B ⧸ M) := AlgEquiv.ofBijective (Algebra.ofId k _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let q : B →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k M)
  have hq : ∀ y, q y = 0 → y ∈ M := fun y hy =>
    Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff e.symm e.symm.injective).1 hy)
  let g : A →ₐ[k] k := q.comp (Ideal.Quotient.mkₐ k J)
  have hJg : J ≤ RingHom.ker g := fun y hy => by
    rw [RingHom.mem_ker]
    change q (Ideal.Quotient.mk J y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hy, map_zero]
  have hmap : (RingHom.ker g).map (Ideal.Quotient.mk J) ≤ M :=
    Ideal.map_le_iff_le_comap.2 fun y hy => hq _ hy
  have hf' : fb ∈ (⨅ i : ℕ, M ^ i • ⊤ : Submodule B B) := by
    simp only [Submodule.mem_iInf, smul_eq_mul, Ideal.mul_top]
    intro i
    have h1 : fb ∈ (J ⊔ RingHom.ker g ^ i).map (Ideal.Quotient.mk J) :=
      Ideal.mem_map_of_mem _ (h g hJg i hf)
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hmap i h1
  obtain ⟨⟨r, hr⟩, hr'⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff M fb).1 hf'
  have hunit : (1 - r) • fb = 0 := by rw [sub_smul, one_smul, show r • fb = fb from hr', sub_self]
  have hmem : 1 - r ∈ M := hle ((Submodule.mem_annihilator_span_singleton fb _).2 hunit)
  exact hM.ne_top ((Ideal.eq_top_iff_one M).2 (by simpa using add_mem hmem hr))

end LanglandsSpectral
