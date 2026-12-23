/-
Points of an affine variety with local coordinates are points of a complex submanifold.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Chart
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Points with local coordinates are points of a submanifold

An affine variety in `ℂ^ι` is a complex submanifold near a point at which its ring of functions has
local coordinates.

## Main statements

* `FurtherNotions.WeightFiltration.IsChart.exists_equations`: equations of the variety near the point.
* `FurtherNotions.WeightFiltration.IsChart.isSubmanifoldAt`
-/

open MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A] [Algebra ℂ A] {κ ι : Type*} {φ : A →ₐ[ℂ] ℂ} {x : κ → A}

/-- A derivation lowers the order of vanishing by at most one. -/
theorem derivation_mem_pow {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) (m : Ideal R) (d : ℕ) {a : R} (ha : a ∈ m ^ (d + 1)) : D a ∈ m ^ d := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [pow_succ] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [Derivation.leibniz]
      refine add_mem (Ideal.mul_mem_right _ _ ha) ?_
      rw [smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul hb (ih ha)
    | add a _ b _ ha hb =>
      rw [map_add]
      exact add_mem ha hb

/-- The chain rule for a derivation of a polynomial in elements of a ring. -/
theorem derivation_aeval [Fintype κ] (D : Derivation ℂ A A) (F : MvPolynomial κ ℂ) :
    D (aeval x F) = ∑ i, aeval x (pderiv i F) * D (x i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp [← algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_X_of_ne hi.symm]; simp) (by simp)]
      simp

/-- A function that does not vanish at a point does not change the order of vanishing there. -/
theorem mem_pow_ker_of_mul_mem {u a : A} (hu : φ u ≠ 0) {n : ℕ}
    (h : u * a ∈ RingHom.ker φ ^ n) : a ∈ RingHom.ker φ ^ n := by
  set e : A := 1 - algebraMap ℂ A (φ u)⁻¹ * u with he
  have hem : e ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, he, map_sub, map_one, map_mul, AlgHom.commutes]
    exact sub_eq_zero.2 (inv_mul_cancel₀ hu).symm
  have hco : IsCoprime u e := ⟨algebraMap ℂ A (φ u)⁻¹, 1, by rw [he]; ring⟩
  obtain ⟨v, w, hvw⟩ := hco.pow_right (n := n)
  have : a = v * (u * a) + a * w * e ^ n := by linear_combination -a * hvw
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hem n))

/-- A function that vanishes at a point together with its derivatives vanishes to second order. -/
theorem IsChart.mem_sq [Finite κ] (h : IsChart φ x) {a : A} (ha : φ a = 0)
    (hD : ∀ D : Derivation ℂ A A, φ (D a) = 0) : a ∈ RingHom.ker φ ^ 2 := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨hx, ⟨u, D, hu, hDx, hDx'⟩, hspan⟩ := h
  obtain ⟨v, hv, hva⟩ := hspan a ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hva
  refine mem_pow_ker_of_mul_mem hv ?_
  rw [← hb, pow_two]
  refine sum_mem fun j _ => Ideal.mul_mem_mul ?_ (hx j)
  have h1 : φ (D j (v * a)) = 0 := by rw [eval_derivation_mul _ _ ha, hD, mul_zero]
  rw [← hb, map_sum, map_sum, Finset.sum_eq_single j] at h1
  · rw [eval_derivation_mul _ _ (hx j), hDx] at h1
    exact (mul_eq_zero.1 h1).resolve_right hu
  · intro i _ hij
    rw [eval_derivation_mul _ _ (hx i), hDx' j i hij.symm, map_zero, mul_zero]
  · simp

/-- Local coordinates are formally independent: a homogeneous polynomial of degree `d` in them that
vanishes to a higher order is zero. -/
theorem IsChart.eq_zero_of_aeval_mem_pow [Fintype κ] (h : IsChart φ x) {d : ℕ}
    {F : MvPolynomial κ ℂ} (hF : F.IsHomogeneous d)
    (hm : aeval x F ∈ RingHom.ker φ ^ (d + 1)) : F = 0 := by
  classical
  induction d generalizing F with
  | zero =>
    obtain ⟨c, rfl⟩ : ∃ c, F = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hF.totalDegree_le)⟩
    rw [zero_add, pow_one, RingHom.mem_ker, aeval_C, AlgHom.commutes] at hm
    rw [show c = 0 from hm, C_0]
  | succ d ih =>
    obtain ⟨u, D, hu, hD, hD'⟩ := h.2.1
    have hder : ∀ i, pderiv i F = 0 := by
      intro i
      refine ih hF.pderiv (mem_pow_ker_of_mul_mem hu ?_)
      have h1 := derivation_mem_pow (D i) _ _ hm
      rwa [derivation_aeval, Finset.sum_eq_single i
        (fun j _ hj => by rw [hD' i j hj.symm, mul_zero]) (by simp), hD, mul_comm] at h1
    have h2 := hF.sum_X_mul_pderiv
    simp only [hder, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left d.succ_ne_zero

section Equations

variable {P : Type*} [CommRing P] [Algebra ℂ P] {π : P →ₐ[ℂ] A} {J : Ideal P}

/-- A function that vanishes at a point is, up to second order, a linear combination of the local
coordinates. -/
theorem IsChart.exists_linear [Fintype κ] (h : IsChart φ x) (hπ : Function.Surjective π)
    {X : κ → P} (hX : ∀ i, π (X i) = x i)
    (hJ : RingHom.ker π ≤ J ⊔ RingHom.ker (φ.comp π) ^ 2) {a : P}
    (ha : a ∈ RingHom.ker (φ.comp π)) :
    ∃ c : κ → ℂ, a - ∑ i, c i • X i ∈ J ⊔ RingHom.ker (φ.comp π) ^ 2 := by
  set m := RingHom.ker (φ.comp π) with hm
  have hXm : ∀ i, X i ∈ m := fun i => by
    rw [hm, RingHom.mem_ker, AlgHom.comp_apply, hX, h.1]
  -- a function differs from its value by a function that vanishes at the point
  have hval : ∀ b : P, b - algebraMap ℂ P (φ (π b)) ∈ m := fun b => by
    rw [hm, RingHom.mem_ker, map_sub, AlgHom.commutes]
    exact sub_self _
  obtain ⟨v, hv, hva⟩ := h.2.2 (π a) ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hva
  obtain ⟨V, rfl⟩ := hπ v
  choose B hB using fun i => hπ (b i)
  have h1 : V * a - ∑ i, B i * X i ∈ J ⊔ m ^ 2 := hJ <| by
    rw [RingHom.mem_ker, map_sub, map_mul, map_sum, ← hb, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hB, hX]
  refine ⟨fun i => (φ (π V))⁻¹ * φ (b i), ?_⟩
  have h2 : (V - algebraMap ℂ P (φ (π V))) * a ∈ J ⊔ m ^ 2 :=
    Ideal.mem_sup_right (by rw [pow_two]; exact Ideal.mul_mem_mul (hval V) ha)
  have h3 : ∑ i, (B i - algebraMap ℂ P (φ (b i))) * X i ∈ J ⊔ m ^ 2 :=
    Ideal.mem_sup_right (sum_mem fun i _ => by
      rw [pow_two]
      exact Ideal.mul_mem_mul (by simpa only [hB] using hval (B i)) (hXm i))
  have h4 : algebraMap ℂ P (φ (π V)) * a - ∑ i, algebraMap ℂ P (φ (b i)) * X i ∈ J ⊔ m ^ 2 := by
    convert! add_mem (sub_mem h1 h2) h3 using 1
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  convert! Ideal.mul_mem_left _ (algebraMap ℂ P (φ (π V))⁻¹) h4 using 1
  rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul, Finset.mul_sum]
  refine congr_arg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Algebra.smul_def, map_mul, mul_assoc]

/-- A function that vanishes to the order `d` at a point is, up to the order `d + 1`, a homogeneous
polynomial in the local coordinates. -/
theorem IsChart.exists_isHomogeneous [Fintype κ] (h : IsChart φ x) (hπ : Function.Surjective π)
    {X : κ → P} (hX : ∀ i, π (X i) = x i)
    (hJ : RingHom.ker π ≤ J ⊔ RingHom.ker (φ.comp π) ^ 2) (d : ℕ) {a : P}
    (ha : a ∈ RingHom.ker (φ.comp π) ^ d) : ∃ F : MvPolynomial κ ℂ, F.IsHomogeneous d ∧
      a - aeval X F ∈ J ⊔ RingHom.ker (φ.comp π) ^ (d + 1) := by
  set m := RingHom.ker (φ.comp π) with hm
  have hXm : ∀ i, X i ∈ m := fun i => by
    rw [hm, RingHom.mem_ker, AlgHom.comp_apply, hX, h.1]
  induction d generalizing a with
  | zero =>
    refine ⟨C (φ (π a)), isHomogeneous_C _ _, Ideal.mem_sup_right ?_⟩
    rw [zero_add, pow_one, hm, RingHom.mem_ker, map_sub, aeval_C, AlgHom.commutes]
    exact sub_self _
  | succ d ih =>
    rw [pow_succ'] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      obtain ⟨c, hc⟩ := h.exists_linear hπ hX hJ ha
      obtain ⟨F, hF, hbF⟩ := ih hb
      have hL : (∑ i, c i • (MvPolynomial.X i : MvPolynomial κ ℂ)).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun i _ => by
          rw [smul_eq_C_mul]
          simpa using (isHomogeneous_C κ (c i)).mul (isHomogeneous_X ℂ i)
      refine ⟨(∑ i, c i • MvPolynomial.X i) * F, by rw [add_comm d]; exact hL.mul hF, ?_⟩
      have h0 : aeval X (∑ i, c i • (MvPolynomial.X i : MvPolynomial κ ℂ)) = ∑ i, c i • X i := by
        simp
      have h1 : (a - ∑ i, c i • X i) * b ∈ J ⊔ m ^ (d + 1 + 1) := by
        have := Ideal.mul_mem_mul hc hb
        refine (?_ : (J ⊔ m ^ 2) * m ^ d ≤ _) this
        rw [Ideal.sup_mul, ← pow_add]
        exact sup_le_sup Ideal.mul_le_left (le_of_eq (congr_arg _ (by ring)))
      have h2 : (∑ i, c i • X i) * (b - aeval X F) ∈ J ⊔ m ^ (d + 1 + 1) := by
        have h3 : ∑ i, c i • X i ∈ m := sum_mem fun i _ => by
          rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ (hXm i)
        refine (?_ : m * (J ⊔ m ^ (d + 1)) ≤ _) (Ideal.mul_mem_mul h3 hbF)
        rw [Ideal.mul_sup, ← pow_succ']
        exact sup_le_sup Ideal.mul_le_right le_rfl
      convert! add_mem h1 h2 using 1
      rw [map_mul, h0]
      ring
    | add a _ b _ ha hb =>
      obtain ⟨F, hF, haF⟩ := ha
      obtain ⟨G, hG, hbG⟩ := hb
      refine ⟨F + G, hF.add hG, ?_⟩
      convert! add_mem haF hbG using 1
      rw [map_add]
      ring

/-- **Equations of a variety near a point with local coordinates**: relations of the ring of
functions which give all of them up to second order give all of them near the point. -/
theorem IsChart.exists_mul_mem [Finite κ] [IsNoetherianRing P] (h : IsChart φ x)
    (hπ : Function.Surjective π) (hJ : J ≤ RingHom.ker π)
    (hJ' : RingHom.ker π ≤ J ⊔ RingHom.ker (φ.comp π) ^ 2) {a : P} (ha : a ∈ RingHom.ker π) :
    ∃ w, φ (π w) ≠ 0 ∧ w * a ∈ J := by
  have := Fintype.ofFinite κ
  choose X hX using fun i => hπ (x i)
  set m := RingHom.ker (φ.comp π) with hm
  have hle : ∀ d, RingHom.ker π ≤ J ⊔ m ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro b hb
      obtain ⟨j, hj, q, hq, rfl⟩ := Submodule.mem_sup.1 (ih hb)
      obtain ⟨F, hF, hqF⟩ := h.exists_isHomogeneous hπ hX hJ' d hq
      have hF0 : F = 0 := by
        refine h.eq_zero_of_aeval_mem_pow hF ?_
        obtain ⟨j', hj', q', hq', he⟩ := Submodule.mem_sup.1 hqF
        have h1 : aeval x F = π (-q') := by
          have h2 : π (aeval X F) = aeval x F := by
            rw [← AlgHom.comp_apply, comp_aeval]
            exact congr_arg (fun x => aeval x F) (funext hX)
          have h3 := congr_arg π he
          rw [map_add, map_sub, h2, RingHom.mem_ker.1 (hJ hj'), zero_add] at h3
          have h4 : π q = 0 := by
            rw [RingHom.mem_ker, map_add, RingHom.mem_ker.1 (hJ hj), zero_add] at hb
            exact hb
          rw [h4, zero_sub] at h3
          rw [map_neg, h3, neg_neg]
        rw [h1]
        have h5 : m ≤ (RingHom.ker φ).comap π := fun y hy => hy
        exact (Ideal.pow_right_mono h5 _).trans (Ideal.le_comap_pow _ _) (neg_mem hq')
      rw [hF0, map_zero, sub_zero] at hqF
      exact add_mem (Ideal.mem_sup_left hj) hqF
  have h1 : Ideal.Quotient.mk J a ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule P (P ⧸ J)) := by
    refine (Submodule.mem_iInf _).2 fun d => ?_
    obtain ⟨j, hj, q, hq, rfl⟩ := Submodule.mem_sup.1 (hle d ha)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add]
    have h2 := Submodule.smul_mem_smul (N := (⊤ : Submodule P (P ⧸ J))) hq
      (Submodule.mem_top (x := 1))
    rwa [Algebra.smul_def, mul_one] at h2
  obtain ⟨⟨r, hr⟩, hra⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m _).1 h1
  refine ⟨1 - r, ?_, ?_⟩
  · rw [map_sub, map_sub, map_one, map_one, show φ (π r) = 0 from hr, sub_zero]
    exact one_ne_zero
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
    exact hra.symm

end Equations

section Euclidean

variable [Fintype ι]

/-- The differential of a polynomial function has the partial derivatives as coefficients. -/
theorem exists_hasFDerivAt_eval_pderiv (F : MvPolynomial ι ℂ) (p : ι → ℂ) :
    ∃ D : (ι → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => eval y F) D p ∧
      ∀ w, D w = ∑ i, eval p (pderiv i F) * w i := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const c p, fun w => by simp⟩
  | add f g hf hg =>
    obtain ⟨D, hD, hDw⟩ := hf
    obtain ⟨E, hE, hEw⟩ := hg
    exact ⟨D + E, by simp only [map_add]; exact hD.fun_add hE,
      fun w => by simp [hDw, hEw, add_mul, Finset.sum_add_distrib]⟩
  | mul_X f j hf =>
    obtain ⟨D, hD, hDw⟩ := hf
    have hX : HasFDerivAt (fun y : ι → ℂ => y j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) p :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).hasFDerivAt
    refine ⟨_, by simp only [map_mul, eval_X]; exact hD.fun_mul hX, fun w => ?_⟩
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib,
      _root_.add_apply, _root_.smul_apply, hDw, smul_eq_mul,
      Finset.mul_sum, ContinuousLinearMap.proj_apply]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi.symm]) (by simp)]
      simp

/-- A polynomial that vanishes at a point is a combination of the differences of the coordinates
from their values. -/
theorem exists_eq_sum_of_eval_eq_zero {F : MvPolynomial ι ℂ} {p : ι → ℂ} (h : eval p F = 0) :
    ∃ G : ι → MvPolynomial ι ℂ, F = ∑ i, G i * (X i - C (p i)) := by
  have key : ∀ F : MvPolynomial ι ℂ,
      F - C (eval p F) ∈ Ideal.span (Set.range fun i => (X i - C (p i) : MvPolynomial ι ℂ)) := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg =>
      convert! add_mem hf hg using 1
      simp only [map_add]
      ring
    | mul_X f j hf =>
      have h1 := Ideal.mul_mem_left _ f (Ideal.subset_span (α := MvPolynomial ι ℂ)
        (Set.mem_range_self (f := fun i => (X i - C (p i) : MvPolynomial ι ℂ)) j))
      convert! add_mem h1 (Ideal.mul_mem_left _ (C (p j)) hf) using 1
      simp only [map_mul, eval_X]
      ring
  have h1 := key F
  rw [h, C_0, sub_zero, Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨G, hG⟩ := h1
  exact ⟨G, hG.symm⟩

/-- A polynomial that vanishes at a point together with its derivatives vanishes to second order. -/
theorem mem_sq_of_eval_pderiv_eq_zero {F : MvPolynomial ι ℂ} {p : ι → ℂ} (h : eval p F = 0)
    (h' : ∀ i, eval p (pderiv i F) = 0) : F ∈ RingHom.ker (eval p) ^ 2 := by
  classical
  obtain ⟨G, rfl⟩ := exists_eq_sum_of_eval_eq_zero h
  refine sum_mem fun i _ => ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul ?_ (by simp [RingHom.mem_ker])
  have h1 := h' i
  simp only [map_sum, pderiv_mul, map_add, map_mul, map_sub, eval_X, eval_C, sub_self, mul_zero,
    zero_add, pderiv_C, sub_zero] at h1
  rwa [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj]; simp) (by simp),
    pderiv_X_self, map_one, mul_one] at h1

/-- **Equations near a point with local coordinates**: near such a point an affine variety in `ℂ^ι`
is given by equations whose differentials are independent of each other and of those of the
coordinates of `ℂ^ι` with independent differentials on the variety. -/
theorem IsChart.exists_equations [Finite κ] {z : ι → A} (hz : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (h : IsChart φ x) : ∃ (r : ℕ) (g : (ι → ℂ) → Fin r → ℂ), ContDiffAt ℂ 1 g (fun i => φ (z i)) ∧
      (∀ᶠ y in 𝓝 fun i => φ (z i), (y ∈ Set.range fun (ψ : A →ₐ[ℂ] ℂ) i => ψ (z i)) ↔ g y = 0) ∧
      ∀ I : Set ι, (IsIndependentAt φ fun i : I => z i) → ∀ (a : Fin r → ℂ) (b : I → ℂ),
        ∃ w, fderiv ℂ g (fun i => φ (z i)) w = a ∧ ∀ i : I, w i = b i := by
  classical
  set p : ι → ℂ := fun i => φ (z i) with hp
  set π : MvPolynomial ι ℂ →ₐ[ℂ] A := aeval z with hπdef
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, hπdef, ← Algebra.adjoin_range_eq_range_aeval, hz]
  have heval : ∀ (ψ : A →ₐ[ℂ] ℂ) F, ψ (π F) = eval (fun i => ψ (z i)) F := by
    intro ψ F
    rw [← AlgHom.comp_apply, hπdef, comp_aeval, ← coe_aeval_eq_eval]
    rfl
  have hker : RingHom.ker (φ.comp π) = RingHom.ker (eval p) := by
    ext F
    rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.comp_apply, heval]
  -- equations whose differentials are a basis of all differentials of equations
  set grad : MvPolynomial ι ℂ →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun i => (aeval p).toLinearMap ∘ₗ (pderiv i).toLinearMap with hgrad
  have hgrad' : ∀ F i, grad F i = eval p (pderiv i F) := fun F i => by
    rw [← coe_aeval_eq_eval]
    rfl
  obtain ⟨b, hbt, hbspan, hb⟩ := exists_linearIndependent ℂ (grad '' (RingHom.ker π))
  have hbfin : Finite b := hb.finite
  have := Fintype.ofFinite b
  choose F hF hFv using fun v : b => hbt v.2
  set J : Ideal (MvPolynomial ι ℂ) := Ideal.span (Set.range F) with hJ
  have hJle : J ≤ RingHom.ker π := Ideal.span_le.2 (Set.range_subset_iff.2 hF)
  have hle : RingHom.ker π ≤ J ⊔ RingHom.ker (φ.comp π) ^ 2 := by
    intro G hG
    have h1 : grad G ∈ Submodule.span ℂ b := hbspan ▸ Submodule.subset_span ⟨G, hG, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
      (show grad G ∈ Submodule.span ℂ (Set.range ((↑) : b → ι → ℂ)) by rwa [Subtype.range_coe])
    have h2 : ∑ v, c v • F v ∈ J := sum_mem fun v _ => by
      rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
    rw [← add_sub_cancel (∑ v, c v • F v) G]
    refine add_mem (Ideal.mem_sup_left h2) (Ideal.mem_sup_right ?_)
    rw [hker]
    refine mem_sq_of_eval_pderiv_eq_zero ?_ fun i => ?_
    · rw [← heval φ, map_sub, RingHom.mem_ker.1 hG, RingHom.mem_ker.1 (hJle h2), sub_zero, map_zero]
    · rw [← hgrad', map_sub, map_sum, ← hc, Pi.sub_apply, sub_eq_zero]
      refine congr_fun (Finset.sum_congr rfl fun v _ => ?_) i
      rw [map_smul, hFv]
  have hmul := fun G hG => h.exists_mul_mem hπ hJle hle (a := G) hG
  choose D hD hDw using fun v => exists_hasFDerivAt_eval_pderiv (F v) p
  let e := (Finite.equivFin b).symm
  have hd : HasFDerivAt (fun y k => eval y (F (e k))) (ContinuousLinearMap.pi fun k => D (e k)) p :=
    hasFDerivAt_pi.2 fun k => hD (e k)
  refine ⟨Nat.card b, fun y k => eval y (F (e k)),
    (contDiff_pi.2 fun k => (AnalyticOnNhd.eval_mvPolynomial (F (e k))).contDiff).contDiffAt, ?_,
    fun I hI c d => ?_⟩
  · obtain ⟨Q, hQ⟩ := IsNoetherian.noetherian (RingHom.ker π)
    choose! w hw hwJ using hmul
    have hne : ∀ᶠ y in 𝓝 p, ∀ q ∈ Q, eval y (w q) ≠ 0 := by
      refine (Finset.eventually_all Q).2 fun q hq => ?_
      refine (AnalyticOnNhd.eval_mvPolynomial (w q)).continuous.continuousAt.eventually_ne ?_
      rw [← heval φ]
      exact hw q (hQ ▸ Ideal.subset_span hq)
    filter_upwards [hne] with y hy
    constructor
    · rintro ⟨ψ, rfl⟩
      ext k
      rw [← heval ψ, RingHom.mem_ker.1 (hF (e k)), map_zero, Pi.zero_apply]
    · intro h0
      have haev : ∀ q : MvPolynomial ι ℂ, aeval y q = eval y q := fun q => by
        rw [← coe_aeval_eq_eval]
        rfl
      have h1 : J ≤ RingHom.ker (aeval y : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) := by
        refine Ideal.span_le.2 (Set.range_subset_iff.2 fun v => ?_)
        rw [SetLike.mem_coe, RingHom.mem_ker, haev]
        obtain ⟨k, rfl⟩ := e.surjective v
        exact congr_fun h0 k
      have h2 : RingHom.ker π ≤ RingHom.ker (aeval y : MvPolynomial ι ℂ →ₐ[ℂ] ℂ) := by
        rw [← hQ]
        refine Ideal.span_le.2 fun q hq => ?_
        have h3 := h1 (hwJ q (hQ ▸ Ideal.subset_span hq))
        rw [RingHom.mem_ker, map_mul, mul_eq_zero] at h3
        exact h3.resolve_left (by rw [haev]; exact hy q hq)
      refine ⟨AlgHom.liftOfSurjective π hπ (aeval y) h2, _root_.funext fun i => ?_⟩
      have h3 := AlgHom.liftOfSurjective_apply π hπ (aeval y) h2 (X i)
      rwa [show π (X i) = z i from aeval_X z i, aeval_X] at h3
  · -- the differentials of functions on the variety
    have := Fintype.ofFinite I
    let L : (ι → ℂ) →ₗ[ℂ] Derivation ℂ A A → ℂ :=
      LinearMap.pi fun D => ∑ i, φ (D (z i)) • LinearMap.proj i
    have hL : ∀ v : b, (v : ι → ℂ) ∈ LinearMap.ker L := fun v => by
      ext D
      have h1 := congr_arg φ (derivation_aeval (x := z) D (F v))
      rw [← hπdef, hF v, map_zero, map_zero, map_sum] at h1
      simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, Pi.zero_apply]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, heval φ, ← hp, ← hgrad', hFv, smul_eq_mul, mul_comm]
    let M : Matrix (b ⊕ I) ι ℂ := Matrix.of (Sum.elim (fun v => v) fun i => Pi.single (i : ι) 1)
    have hM : LinearMap.range M.mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [Module.finrank_fintype_fun_eq_card]
      refine LinearIndependent.rank_matrix (M := M) ?_
      refine LinearIndependent.sumElim_of_quotient (M' := LinearMap.ker L)
        (f := fun v : b => ⟨v, hL v⟩) (LinearIndependent.of_comp (Submodule.subtype _) hb) _
        (LinearIndependent.of_comp ((LinearMap.ker L).liftQ L le_rfl) ?_)
      have h1 : (fun i : I => L (Pi.single (i : ι) 1)) = fun i D => φ (D (z i)) := by
        ext i D
        simp [L, Pi.single_apply]
      change LinearIndependent ℂ fun i : I => L (Pi.single (i : ι) 1)
      rwa [h1]
    obtain ⟨w, hw⟩ := LinearMap.range_eq_top.1 hM (Sum.elim (fun v => c (e.symm v)) d)
    refine ⟨w, ?_, fun i => ?_⟩
    · ext k
      have h1 := congr_fun hw (.inl (e k))
      rw [Sum.elim_inl, e.symm_apply_apply] at h1
      rw [hd.fderiv, ContinuousLinearMap.pi_apply, hDw, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hgrad', hFv]
      rfl
    · have h1 := congr_fun hw (.inr i)
      simpa [M, Matrix.mulVec, dotProduct, Pi.single_apply] using h1

/-- **A point with local coordinates is a point of a submanifold**: an affine variety in `ℂ^ι` is a
complex submanifold near such a point. -/
theorem IsChart.isSubmanifoldAt [Finite κ] {z : ι → A} (hz : Algebra.adjoin ℂ (Set.range z) = ⊤)
    (h : IsChart φ x) :
    IsSubmanifoldAt (Set.range fun (ψ : A →ₐ[ℂ] ℂ) i => ψ (z i)) fun i => φ (z i) := by
  obtain ⟨r, g, hg, hgz, hI⟩ := h.exists_equations hz
  exact ⟨r, g, hg, fun a => (hI ∅ linearIndependent_empty_type a fun i => i.2.elim).imp
    fun _ h => h.1, hgz⟩

end Euclidean

end FurtherNotions.WeightFiltration
