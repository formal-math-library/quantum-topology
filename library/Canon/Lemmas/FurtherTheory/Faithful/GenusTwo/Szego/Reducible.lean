/-
Szegő kernels of reducible representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Affine
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint

/-!
# Szegő kernels of reducible representations

The Szegő kernel of a representation commutes with everything that commutes with the representation.
On a surface of genus two the determinants of the Szegő kernels of reducible representations
therefore satisfy a polynomial equation.

## Main results

* `FurtherTheory.Faithful.Szego.mul_eq_mul_of_commute`;
* `FurtherTheory.Faithful.Szego.exists_discriminant_eq_sq`;
* `FurtherTheory.Faithful.Szego.exists_commute_of_not_isIrreducible`.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {N : Matrix (Fin 2) (Fin 2) ℂ} {p q r z w : ℂ}

/-- **The Szegő kernel commutes with what commutes with the representation.** -/
theorem mul_eq_mul_of_commute (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hN : ∀ γ, (ρ γ).1 * N = N * (ρ γ).1) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) : N * S z w = S z w * N := by
  by_cases hn : ∀ γ, moebius (ι γ) w ≠ z
  swap
  · push Not at hn
    obtain ⟨γ, rfl⟩ := hn
    rw [hS.orbit γ w hw, mul_zero, zero_mul]
  have hne : z ≠ w := fun he => hn 1 (by rw [map_one, moebius_one hw, he])
  have hn' := forall_moebius_ne_comm hz hn
  ext i j
  have key := sum_residue_eq_zero (F := {z, w}) (q := fun x => (S z x * N * S x w) i j)
    (r := fun x => if x = z then -(N * S z w) i j else (S z w * N) i j) h
    (forall_mem_pair hz hw) (fun x hx y hy γ he => ?_) (fun x hx hxn => ?_) (fun γ x hx _ => ?_)
    fun x hx => ?_
  · rw [Finset.sum_pair hne, if_pos rfl, if_neg hne.symm] at key
    linear_combination -key
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [hfree γ _ hz he, absurd he (hn' γ), absurd he (hn γ), hfree γ _ hw he]
  · exact analyticAt_mul (M := fun x => S z x * N) (N := fun x => S x w)
      (analyticAt_mul (N := fun _ => N) (hS.analyticAt_right h hz hx
        (forall_moebius_ne_comm hx (hxn z (by simp)))) fun _ _ => analyticAt_const)
      (hS.analyticAt_left h hx hw (hxn w (by simp))) i j
  · have hu : star (ρ γ).1 * (ρ γ).1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).1
    have e : S z (moebius (ι γ) x) * N * S (moebius (ι γ) x) w =
        automorphyFactor (ι γ) x ^ 2 • (S z x * N * S x w) := by
      rw [hS.right γ z hz x hx, hS.left γ x hx w hw, smul_mul_assoc, smul_mul_smul_comm, ← sq]
      congr 1
      calc S z x * star (ρ γ).1 * N * ((ρ γ).1 * S x w) =
          S z x * (star (ρ γ).1 * (N * (ρ γ).1)) * S x w := by simp only [mul_assoc]
        _ = S z x * N * S x w := by rw [← hN, ← mul_assoc (star _), hu, one_mul]
    rw [e, deriv_moebius_eq _ hx, Matrix.smul_apply, smul_eq_mul, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hx)), one_mul]
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · obtain ⟨B, hB, hBS⟩ := hS.exists_pole_right hz
      have h1 := hS.analyticAt_left h hz hw hn
      have h2 := analyticAt_mul (M := fun _ => N) (N := fun x => S x w)
        (fun _ _ => analyticAt_const) h1
      simp only [if_pos]
      refine exists_simplePole (g := fun y => -(N * S y w) i j)
        (k := fun y => (B y * (N * S y w)) i j) (h2 i j).neg
        (analyticAt_mul (N := fun y => N * S y w) hB h2 i j) (hBS.mono fun y hy => ?_)
      rw [mul_assoc, hy, add_mul, smul_mul_assoc, one_mul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, ← neg_sub y x, inv_neg]
      ring
    · obtain rfl := Finset.mem_singleton.1 hx
      obtain ⟨B, hB, hBS⟩ := hS.exists_pole_left hw
      have h1 := hS.analyticAt_right h hz hw hn
      have h2 := analyticAt_mul (M := fun x => S z x) (N := fun _ => N) h1
        fun _ _ => analyticAt_const
      rw [if_neg hne.symm]
      refine exists_simplePole (g := fun y => (S z y * N) i j)
        (k := fun y => (S z y * N * B y) i j) (h2 i j)
        (analyticAt_mul (M := fun y => S z y * N) h2 hB i j) (hBS.mono fun y hy => ?_)
      rw [hy, mul_add, mul_smul_comm, mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- The discriminant of a matrix that commutes with a matrix without trace. -/
theorem trace_mul_sq {M : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.trace = 0) (hM : N * M = M * N) :
    (N * M).trace ^ 2 = -N.det * discriminant M := by
  have h0 : N 1 1 = -N 0 0 := by
    rw [Matrix.trace_fin_two] at hN
    linear_combination hN
  have e1 := congrFun (congrFun hM 0) 0
  have e2 := congrFun (congrFun hM 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h0] at e1 e2
  simp only [discriminant, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, h0]
  linear_combination (N 1 0 * (M 0 0 - M 1 1) - 2 * N 0 0 * M 1 0) * e2 +
    (N 0 1 * M 1 0 - N 1 0 * M 0 1) * e1

/-- **For a reducible representation the discriminant along a triangle is the square of a
differential.** -/
theorem exists_discriminant_eq_sq (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hN0 : N.trace = 0) (hNd : N.det ≠ 0) (hN : ∀ γ, (ρ γ).1 * N = N * (ρ γ).1)
    (hp : p ∈ upperHalfPlaneSet) (hr : r ∈ upperHalfPlaneSet) (hpr : ∀ γ, moebius (ι γ) r ≠ p) :
    ∃ v ∈ differentials ι, ∀ q ∈ upperHalfPlaneSet,
      (∀ x ∈ ({p, r} : Finset ℂ), ∀ γ, moebius (ι γ) x ≠ q) →
        discriminant (triangle S p r q) = v q ^ 2 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-N.det)⁻¹ two_pos
  obtain ⟨v, hv, hv'⟩ := exists_differential_triangle hS hS h hfree hp hr hpr
    (s • (Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.mulLeft ℂ N)) 0 (by simp [hN0])
  refine ⟨v, hv, fun q hq hn => ?_⟩
  have hc : N * triangle S p r q = triangle S p r q * N := by
    have e := fun {z w} hz hw => mul_eq_mul_of_commute (z := z) (w := w) hS h hfree hN hz hw
    rw [triangle, ← mul_assoc, ← mul_assoc, e hp hq, mul_assoc (S p q), e hq hr, mul_assoc,
      mul_assoc, e hr hp]
    simp only [mul_assoc]
  have h1 : v q = s * (N * triangle S p r q).trace := by simpa using (hv' q hq).2 hn
  rw [h1, mul_pow, hs, trace_mul_sq hN0 hc, inv_mul_cancel_left₀ (neg_ne_zero.2 hNd)]

/-- A reducible representation commutes with an invertible matrix without trace. -/
theorem exists_commute_of_not_isIrreducible {X : Type*} {g : X → Γ}
    (hg : Subgroup.closure (range g) = ⊤) (hi : ¬FlatConnection.IsIrreducible fun x => ρ (g x)) :
    ∃ N : Matrix (Fin 2) (Fin 2) ℂ, N.trace = 0 ∧ N.det ≠ 0 ∧
      ∀ γ, (ρ γ).1 * N = N * (ρ γ).1 := by
  rw [isIrreducible_iff two_pos] at hi
  push Not at hi
  obtain ⟨Y, hY, hY0⟩ := hi
  refine ⟨Y.1, Y.2.2, fun h0 => hY0 (Subtype.ext ?_), fun γ => ?_⟩
  · have e := fun i j => congrFun (congrFun Y.2.1 i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have ht := Y.2.2
    simp only [Matrix.star_apply, Matrix.neg_apply, star_def] at e00 e01
    rw [Matrix.trace_fin_two] at ht
    have h1 : normSq (Y.1 0 0) + normSq (Y.1 1 0) = 0 := by
      refine ofReal_injective ?_
      rw [ofReal_add, ofReal_zero, ← mul_conj, ← mul_conj, e00, e01, ← h0, Matrix.det_fin_two]
      linear_combination -Y.1 0 0 * ht
    obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).1 h1
    rw [normSq_eq_zero] at h2 h3
    rw [h3, map_zero] at e01
    rw [h2, zero_add] at ht
    ext i j
    fin_cases i <;> fin_cases j
    exacts [h2, neg_eq_zero.1 e01.symm, h3, ht]
  · have hγ : γ ∈ Subgroup.closure (range g) := hg ▸ Subgroup.mem_top γ
    have key : suAd 2 (ρ γ) Y = Y := by
      induction hγ using Subgroup.closure_induction with
      | mem a ha =>
        obtain ⟨y, rfl⟩ := ha
        exact hY y
      | one => simp
      | mul a b _ _ ha hb => rw [map_mul, map_mul, Module.End.mul_apply, hb, ha]
      | inv a _ ha =>
        rw [map_inv]
        nth_rw 1 [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have h1 := congrArg (fun Z : suAlgebra 2 => Z.1 * (ρ γ).1) key
    simpa only [coe_suAd, mul_assoc, su_star_mul, mul_one] using h1

end FurtherTheory.Faithful.Szego
