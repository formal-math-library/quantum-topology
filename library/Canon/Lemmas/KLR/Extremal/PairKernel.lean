import Canon.Lemmas.FurtherTheory.Webster.BoxWord
import Canon.Lemmas.FurtherTheory.Webster.KernelBetween
import Canon.Lemmas.FurtherTheory.Webster.PairProjection
import Canon.Lemmas.KLR.Extremal.PairHom
import Canon.Lemmas.FurtherNotions.WebsterBox.BoxIdeal

/-!
# What is killed in the module of a cap

For a longest word there is a line between two copies of the box of a cap, through which all
diagrams between the red ends factor. So what is killed in Webster's module `L_λ` is zero between
two copies of the box.

## Main results

* `KLR.Extremal.exists_boxIdem_mul_mul_eq_smul`: the line.
* `KLR.Extremal.exists_sum_boxIdem_eq`: the diagrams between the red ends.
* `KLR.Extremal.boxKernel_eq_kernelBetween`: what is killed.
-/

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster QuantumGroup KLR.CupCap FloerLinks.Webster FoamCat.Webster
open FurtherTheory.Webster

/-- A module that is not zero has a vector that an idempotent does not kill, if an element that acts
as `1` factors through it. -/
theorem exists_smul_ne_zero {A N ι : Type*} [Ring A] [AddCommGroup N] [Module A N] [Nontrivial N]
    [Fintype ι] {e b : A} (he : e * e = e) {u v : ι → A} (h : ∑ a, u a * e * v a = b)
    (hb : ∀ x : N, (1 - b) • x = 0) : ∃ x : N, e • x ≠ 0 := by
  by_contra! hx
  obtain ⟨x, hx0⟩ := exists_ne (0 : N)
  have h1 := hb x
  rw [sub_smul, one_smul, ← h, Finset.sum_smul,
    Finset.sum_eq_zero fun a _ => mul_mul_smul_eq_zero he hx _ _ x, sub_zero] at h1
  exact hx0 h1

variable {I k : Type*} [Field k] {C : CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k}
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g : Multiset I} {E : KLRAlgebra Q g}

/-- **A line between two copies of the box.** -/
theorem exists_boxHom_mul_mul_eq_smul (hline : IsLine (cycIdeal Q (lamPlus j.castSucc) g) E)
    (a : TensorProductAlgebra Q (capPair lamPlus j) g) :
    ∃ r : k, boxHom lamPlus j g Q (psi Q g E) * a * boxHom lamPlus j g Q (psi Q g E) =
      r • boxHom lamPlus j g Q (psi Q g E) := by
  obtain ⟨y, hy⟩ := exists_boxHom_eq a
  obtain ⟨r, hr⟩ := hline (psi Q g y)
  refine ⟨r, ?_⟩
  have h1 := boxHom_eq_zero (lamPlus := lamPlus) (j := j) (psi_mem_cycIdeal hr)
  rw [map_sub, map_sub, psi_mul, psi_mul, psi_psi, map_smul, map_smul, sub_eq_zero] at h1
  rw [← h1, ← mul_assoc, map_mul, map_mul, ← hy]
  have h2 : boxHom lamPlus j g Q (psi Q g E) * boxHom lamPlus j g Q 1 =
      boxHom lamPlus j g Q (psi Q g E) := by rw [← map_mul, mul_one]
  have h3 : boxHom lamPlus j g Q 1 * boxHom lamPlus j g Q (psi Q g E) =
      boxHom lamPlus j g Q (psi Q g E) := by rw [← map_mul, one_mul]
  simp only [mul_assoc]
  rw [h3, ← mul_assoc _ (boxHom lamPlus j g Q 1), h2]

/-- **The diagrams between the red ends** factor through the box. -/
theorem exists_sum_eq_boxHom_one (hfull : 1 ∈ through E ⊔ cycIdeal Q (lamPlus j.castSucc) g) :
    ∃ (n : ℕ) (u v : Fin n → TensorProductAlgebra Q (capPair lamPlus j) g),
      ∑ a, u a * boxHom lamPlus j g Q (psi Q g E) * v a = boxHom lamPlus j g Q 1 := by
  obtain ⟨x, hx, z, hz, h⟩ := Submodule.mem_sup.1 hfull
  obtain ⟨n, u, v, rfl⟩ := exists_sum_eq_of_mem_through hx
  refine ⟨n, fun a => boxHom lamPlus j g Q (psi Q g (v a)),
    fun a => boxHom lamPlus j g Q (psi Q g (u a)), ?_⟩
  rw [← psi_one Q, ← h, map_add, map_add, boxHom_eq_zero (psi_mem_cycIdeal hz), add_zero, map_sum,
    map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [psi_mul, psi_mul, map_mul, map_mul, mul_assoc]

variable (C Q lamPlus j) in
/-- The box is that of an idempotent of the divided powers of its word. -/
theorem exists_boxIdem_eq (w : List I) : ∃ E : KLRAlgebra Q (content C w (lamPlus j.castSucc)),
    IsExtremalIdem C (lamPlus j.castSucc) w E ∧
      boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) = boxHom lamPlus j _ Q (psi Q _ E) := by
  obtain ⟨E, hE, h⟩ := exists_capBox_eq C Q lamPlus j (w := w) rfl
  exact ⟨E, hE, (eq_of_heq (PSigma.mk.inj h).2).trans (flip_boxHom E)⟩

/-- What is not between the red ends at the top is in an ideal with the diagrams that have a strand
on the right of the right red end there. -/
theorem one_sub_boxHom_one_mul_mem {K : Ideal (TensorProductAlgebra Q (capPair lamPlus j) g)}
    (hK : ∀ s : StendhalTriple (capPair lamPlus j) g, (s.kappa 1 : ℕ) < Multiset.card g →
      ∀ y, TensorProductAlgebra.idem Q _ s * y ∈ K)
    (y : TensorProductAlgebra Q (capPair lamPlus j) g) : (1 - boxHom lamPlus j g Q 1) * y ∈ K := by
  have h : (1 - boxHom lamPlus j g Q 1) * y =
      ∑ s, TensorProductAlgebra.idem Q _ s * ((1 - boxHom lamPlus j g Q 1) * y) :=
    (one_mul _).symm.trans ((congrArg (· * _) (TensorProductAlgebra.sum_idem Q _).symm).trans
      (Finset.sum_mul _ _ _))
  rw [h]
  refine K.sum_mem fun s _ => ?_
  by_cases hs : s = between lamPlus j s.seq
  · have h2 : TensorProductAlgebra.idem Q _ s = boxHom lamPlus j g Q (idem Q s.seq) :=
      congrArg (TensorProductAlgebra.mk Q _) ((congrArg _ hs).trans (betweenHom_idem s.seq).symm)
    rw [← mul_assoc, mul_sub, mul_one, h2, ← map_mul, mul_one, sub_self, zero_mul]
    exact K.zero_mem
  · exact idem_mul_mem hK hs _

/-- The labels of the box. -/
theorem coe_letters_eq_content (w : List I) (n : I → ℕ) :
    (letters (extremalSequence C w fun i => (n i : ℤ)) : Multiset I) = content C w n := by
  rw [coe_letters, content_eq_divContent]

/-- The box is an idempotent. -/
theorem boxIdem_mul_self (w : List I) : boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) *
    boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) =
      boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) := by
  obtain ⟨E, hE, hbox⟩ := exists_boxIdem_eq C Q lamPlus j w
  rw [hbox, ← map_mul, ← psi_mul, hE.1]

variable (D : ℕ) [hQ : Fact (IsParameterPolynomials C Q)] [Fintype I] [DecidableEq I] {w : List I}
  (hw : C.IsLongestWord w)
include hw

/-- **A line between two copies of the box.** -/
theorem exists_boxIdem_mul_mul_eq_smul (a : TensorProductAlgebra Q (capPair lamPlus j) _) :
    ∃ r : k, boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) * a *
      boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) =
        r • boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) := by
  obtain ⟨E, hE, hbox⟩ := exists_boxIdem_eq C Q lamPlus j w
  rw [hbox]
  exact exists_boxHom_mul_mul_eq_smul
    (isLine_of_isExtremalIdem hw (coe_letters_eq_content w _) hE) a

/-- **The diagrams between the red ends** factor through the box. -/
theorem exists_sum_boxIdem_eq : ∃ (n : ℕ)
    (u v : Fin n → TensorProductAlgebra Q (capPair lamPlus j) (content C w (lamPlus j.castSucc))),
      ∑ a, u a * boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) * v a =
        boxHom lamPlus j (content C w (lamPlus j.castSucc)) Q 1 := by
  obtain ⟨E, hE, hbox⟩ := exists_boxIdem_eq C Q lamPlus j w
  rw [hbox]
  exact exists_sum_eq_boxHom_one (one_mem_through_sup hw (coe_letters_eq_content w _) hE)

variable (hmu : ∀ i, dualWeight C w (lamPlus j.castSucc) i ≤ lamPlus j.succ i)
include hmu

/-- The box is not zero in the quotient by the triples with a black strand on the right of the right
red end. -/
theorem exists_pairHom_boxIdem_ne_zero : ∃ F : TensorProductAlgebra Q (capPair lamPlus j) _ →ₐ[k]
    KLRAlgebra Q (content C w (lamPlus j.castSucc)) ⧸ cycIdeal Q (lamPlus j.castSucc) _,
      F (boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ)) ≠ 0 ∧
        ∀ s : StendhalTriple (capPair lamPlus j) (content C w (lamPlus j.castSucc)),
          (s.kappa 1 : ℕ) < Multiset.card (content C w (lamPlus j.castSucc)) →
            F (TensorProductAlgebra.idem Q _ s) = 0 := by
  have hg := coe_letters_eq_content (C := C) w (lamPlus j.castSucc)
  obtain ⟨E, hE, hbox⟩ := exists_boxIdem_eq C Q lamPlus j w
  obtain ⟨F, hF, hF0⟩ := exists_pairHom (Q := Q) hw hg hmu
  refine ⟨F, fun h => ?_, hF0⟩
  rw [hbox, hF, Ideal.Quotient.eq_zero_iff_mem] at h
  have h1 := psi_mem_cycIdeal h
  rw [psi_psi] at h1
  obtain ⟨-, -, -, h2⟩ := exists_isExtremalIdem (Q := Q)
    (CartanDatum.IsLongestWord.isFiniteType C hw) hw.1 hg
  have h3 : through E ≤ cycIdeal Q (lamPlus j.castSucc) _ := Ideal.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    exact Ideal.mul_mem_right _ _ h1)
  exact h2 (sup_le h3 le_rfl (one_mem_through_sup hw hg hE))

/-- The box is not zero. -/
theorem boxIdem_ne_zero : boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) ≠ 0 := fun h => by
  obtain ⟨F, hF, -⟩ := exists_pairHom_boxIdem_ne_zero (Q := Q) hw hmu
  exact hF (by rw [h, map_zero])

/-- **What is killed in the module of a cap** is zero between two copies of the box. -/
theorem boxKernel_eq_kernelBetween : boxKernel C Q D w lamPlus j =
    kernelBetween (boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ)) := by
  obtain ⟨F, hF, hF0⟩ := exists_pairHom_boxIdem_ne_zero (Q := Q) hw hmu
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz => ?_
  · rintro z (rfl | ⟨s, hs, n, y, -, rfl⟩) p
    · rw [mul_assoc, sub_mul, one_mul, boxIdem_mul_self, sub_self, mul_zero]
    · obtain ⟨r, hr⟩ := exists_boxIdem_mul_mul_eq_smul (Q := Q) (lamPlus := lamPlus) (j := j) hw
        (p * (TensorProductAlgebra.idem Q _ s * y))
      have h1 := congrArg F hr
      rw [map_mul, map_mul, map_mul, map_mul, hF0 s hs, zero_mul, mul_zero, mul_zero, zero_mul,
        map_smul, eq_comm, smul_eq_zero_iff_left hF] at h1
      rw [h1, zero_smul] at hr
      rw [← mul_assoc _ (TensorProductAlgebra.idem Q _ s * y), mul_assoc _ _ (boxIdem C Q w _ _),
        boxIdem_mul_self, mul_assoc (boxIdem C Q w _ _) p]
      exact hr
  · obtain ⟨n, u, v, huv⟩ := exists_sum_boxIdem_eq (Q := Q) (lamPlus := lamPlus) (j := j) hw
    have h0 := sum_mul_mul_eq_zero huv hz
    have h1 := one_sub_boxHom_one_mul_mem (K := boxKernel C Q D w lamPlus j) idem_mul_mem_boxKernel
      (z * boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ))
    rw [mul_assoc] at h0
    rw [sub_mul, one_mul, h0, sub_zero] at h1
    have h2 := Ideal.mul_mem_left (boxKernel C Q D w lamPlus j) z
      (Submodule.subset_span (Or.inl rfl))
    rw [mul_sub, mul_one] at h2
    simpa using Submodule.add_mem _ h2 h1

omit hmu in
/-- A module that is not zero has a vector that the box does not kill, if the triples with a black
strand on the right of the right red end act by zero. -/
theorem exists_boxIdem_smul_ne_zero {N : Type*} [AddCommGroup N]
    [Module (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)) N] [Nontrivial N]
    (hN : ∀ s : StendhalTriple (capPair lamPlus j) (content C w (lamPlus j.castSucc)),
      (s.kappa 1 : ℕ) < Multiset.card (content C w (lamPlus j.castSucc)) →
        ∀ x : N, TensorProductAlgebra.idem Q _ s • x = 0) :
    ∃ x : N, boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) • x ≠ 0 := by
  obtain ⟨n, u, v, huv⟩ := exists_sum_boxIdem_eq (Q := Q) (lamPlus := lamPlus) (j := j) hw
  refine exists_smul_ne_zero (boxIdem_mul_self w) huv fun x => ?_
  have h1 := one_sub_boxHom_one_mul_mem (Q := Q) (lamPlus := lamPlus) (j := j)
    (K := Module.annihilator (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)) N)
    (fun s hs y => Ideal.mul_mem_right _ _ (Module.mem_annihilator.2 (hN s hs))) 1
  rw [mul_one] at h1
  exact Module.mem_annihilator.1 h1 x

end KLR.Extremal
