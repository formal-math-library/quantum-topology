/-
The fusion matrices of the vacua of a level and the products of the Verlinde ring.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.ModularAlternants
import Canon.Lemmas.FurtherNotions.FusionRing.ModularNormal
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Number
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.VacuaFunctor
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Modular
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Operators
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Exchange

/-!
# The deviation of the fusion matrices from the Verlinde ring

The fusion matrices `N a` of a simple Lie algebra at a level are diagonalised by a modular matrix,
and so are the structure constants of the Verlinde ring, for the same twists `θ`.  The differences
of the rows of the two matrices measure how far the product of two classes is from the one that the
fusion matrices give.  They satisfy two linear relations for each label with the right products, one
of them with the twists as coefficients, and all products are right as soon as they vanish.

## Main results

* `FurtherNotions.FusionRing.exists_deviation`.
-/

noncomputable section

open CFT LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup Verlinde Verlinde.AlcoveComplex
open FarTopology.ConformalBlocks LevelVacua
open ModularFunctor (LabelSet)
open FurtherProofs.LevelVacua (Label twist twist_eq smallFusion exists_sum_mul_eq norm_twist
  norm_sum_twist_mul_projectorTrace_sq)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.FusionRing

open Matrix

section Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The deviation** of fusion matrices from the Verlinde ring. -/
theorem exists_deviation_of_modularMatrix (hC : C.IsSimple) (e : Λ ≃ Label C k) {o : Λ}
    {star : Λ → Λ} (heo : (e o).1 = 0) (hinv : Function.Involutive star) {N : Λ → Matrix Λ Λ ℕ}
    (ho : ∀ a b, N a o b = if b = a then 1 else 0)
    (hstar : ∀ a b, N a b o = if b = star a then 1 else 0)
    (hcomm : ∀ a b, N a * N b = N b * N a)
    (hsmall : ∀ A ∈ smallFusion C k, ∃ a, ∀ x y, (N a x y : ℤ) = A (e x) (e y))
    {S : Matrix Λ Λ ℂ} (hdet : IsUnit S.det) {l : Λ → Λ → ℂ}
    (hS : ∀ a, (N a).map (Nat.cast : ℕ → ℂ) * S = S * diagonal (l a))
    (hSS : ∀ x z, z ≠ star x → (S * S) z x = 0) {θ : Λ → ℂ} (hθ : ∀ x, θ x = twist C k (e x).1)
    {c : ℂ} (hST : ∀ x y, θ x * (S * diagonal θ * S) x y * θ y = c * S x y)
    {P : Λ → Λ → Prop} (hP : ∀ a x, P a x ↔ ∑ w, (N a x w : ℤ) • simpleClass C k (e w).1 =
      simpleClass C k (e a).1 * simpleClass C k (e x).1) :
    ∃ g : Λ → Λ → ℂ, (∀ a, (∀ x, P a x) → g a = 0) ∧
      (∀ a x, P a x → g a = 0 → g x = 0 → ∑ w, (N a x w : ℂ) • g w = 0) ∧
      (∀ a x, (∀ z, P a z) → g x = 0 → ∑ w, ((θ w)⁻¹ * N a x w) • g w = 0) ∧
      ((∀ a, g a = 0) → ∀ a x, P a x) := by
  obtain ⟨d, hd, hd1, hds, hdN, hdp⟩ := exists_sum_mul_eq hC e hinv ho hstar hcomm hsmall
  have hd0 : ∀ x, (d x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hd x).ne'
  have hθ1 : ∀ x, ‖θ x‖ = 1 := fun x => by rw [hθ, norm_twist]
  have hθ0 : ∀ x, θ x ≠ 0 := fun x => norm_ne_zero_iff.1 (by rw [hθ1]; exact one_ne_zero)
  have hθo : θ o = 1 := by rw [hθ, twist_eq, heo, zero_add, mul_comm, conj_gaussian_mul]
  have hD : 0 < ∑ x, d x ^ 2 := Finset.sum_pos (fun x _ => pow_pos (hd x) 2) ⟨o, Finset.mem_univ o⟩
  have hG : ‖∑ x, θ x * (d x : ℂ) ^ 2‖ ^ 2 = ∑ x, d x ^ 2 := by
    have h : ∑ x, θ x * (d x : ℂ) ^ 2 =
        (∑ x, d x ^ 2 : ℝ) * ∑ x, θ x * (projectorTrace C k (e x).1 : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← hdp, mul_left_comm, ← Complex.ofReal_mul, mul_div_cancel₀ _ hD.ne', Complex.ofReal_pow]
    have h1 := norm_sum_twist_mul_projectorTrace_sq hC k
    rw [← e.sum_comp, ← heo, ← hdp, hd1] at h1
    simp only [← hθ] at h1
    rw [h, norm_mul, mul_pow, h1, Complex.norm_real, Real.norm_of_nonneg hD.le]
    field_simp
  have hG0 : ∑ x, θ x * (d x : ℂ) ^ 2 ≠ 0 := fun h => by
    rw [h, norm_zero, zero_pow two_ne_zero] at hG
    exact hD.ne hG
  obtain ⟨T, hT, hTN⟩ :=
    exists_isModular_of_twist hinv ho hstar hdet hS hSS hθ1 hθo hST hd hd1 hds hdN hG
  have hK := (isModular_simpleClass hC heo (d := fun x => d (e.symm x)) (mul_alternant_rho_eq hC heo
    (fun x => hd _) (by rw [e.symm_apply_apply, hd1]) (D := ∑ x, d x ^ 2) fun x => by
      rw [hdp, e.apply_symm_apply])).comp_equiv e rfl
  simp only [e.symm_apply_apply, ← hθ] at hK
  set K : Matrix Λ Λ ℂ := fun x y => (starRingEnd ℂ) (simpleClass C k (e x).1 (e y)) * d y
  have hKN : ∀ a x, P a x ↔ ∀ y, (∑ w, (N a x w : ℂ) * K w y) * d y = K a y * K x y := fun a x => by
    have h1 : ∀ σ, (∑ w, (N a x w : ℤ) • simpleClass C k (e w).1) σ =
        ∑ w, (N a x w : ℂ) * simpleClass C k (e w).1 σ := fun σ =>
      (Finset.sum_apply σ _ _).trans (Finset.sum_congr rfl fun w _ => by
        rw [← Int.cast_natCast (R := ℂ), ← zsmul_eq_mul]
        rfl)
    refine (hP a x).trans <| funext_iff.trans <|
      e.surjective.forall.trans <| forall_congr' fun y => ?_
    rw [h1, ← (starRingEnd ℂ).injective.eq_iff, ← mul_left_inj' (pow_ne_zero 2 (hd0 y))]
    have h2 : (∑ w, (N a x w : ℂ) * K w y) * d y =
        (starRingEnd ℂ) (∑ w, (N a x w : ℂ) * simpleClass C k (e w).1 (e y)) * d y ^ 2 := by
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => by rw [map_mul, Complex.conj_natCast]; ring
    have h3 : K a y * K x y = (starRingEnd ℂ)
        (simpleClass C k (e a).1 (e y) * simpleClass C k (e x).1 (e y)) * d y ^ 2 := by
      rw [map_mul]
      ring
    rw [h2, h3]
    rfl
  refine ⟨fun x y => T x y - K x y, fun a ha => ?_, fun a x h ha hx => ?_, fun a x ha hx => ?_,
    fun h a x => ?_⟩
  · funext x
    rw [Pi.zero_apply, sub_eq_zero, hT.apply_eq hθ0 hG0 hθo (hTN a x),
      hK.apply_eq hθ0 hG0 hθo ((hKN a x).1 (ha x))]
  · funext y
    have ha' : T a y = K a y := sub_eq_zero.1 (congrFun ha y)
    have hx' : T x y = K x y := sub_eq_zero.1 (congrFun hx y)
    have h1 := (hTN a x y).trans (ha' ▸ hx' ▸ ((hKN a x).1 h y).symm)
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (mul_right_cancel₀ (hd0 y) h1)
  · funext y
    rw [Finset.sum_apply]
    exact hT.sum_inv_twist_mul_sub_eq_zero hK hθ0 hG0 (M := fun x w => N a x w)
      (e := fun y => T a y / d y) (e' := fun y => K a y / d y)
      (fun x y => by rw [div_mul_eq_mul_div, ← hTN, mul_div_cancel_right₀ _ (hd0 y)])
      (fun x y => by rw [div_mul_eq_mul_div, ← (hKN a x).1 (ha x), mul_div_cancel_right₀ _ (hd0 y)])
      (fun y => sub_eq_zero.1 (congrFun hx y)) y
  · have hTK : T = K := Matrix.ext fun x y => sub_eq_zero.1 (congrFun (h x) y)
    exact (hKN a x).2 (hTK ▸ hTN a x)

end Matrix

variable {D : LevelData} {C : CartanDatum D.index}

variable (C) in
/-- The product of the classes of `a` and `x` has the numbers of fusion forms for its
coefficients. -/
def IsCharacterProduct [Fintype D.Label] (a x : D.Label) : Prop :=
  ∑ y : D.Label, (finrank ℂ (fusionForms (topAction (D.rep a)) x y) : ℤ) •
      simpleClass C D.level (fun i => (y.1 i : ℤ)) =
    simpleClass C D.level (fun i => (a.1 i : ℤ)) * simpleClass C D.level (fun i => (x.1 i : ℤ))

/-- **The deviation** of the numbers of fusion forms from the products of the Verlinde ring. -/
theorem exists_deviation [Fintype D.Label] (hC : C.IsSimple)
    (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i) (hcm : D.datum.comark = C.comark) :
    ∃ g : D.Label → D.Label → ℂ,
      (∀ a, (∀ x, IsCharacterProduct C a x) → g a = 0) ∧
      (∀ a x, IsCharacterProduct C a x → g a = 0 → g x = 0 →
        ∑ w, (finrank ℂ (fusionForms (topAction (D.rep a)) x w) : ℂ) • g w = 0) ∧
      (∀ a x, (∀ z, IsCharacterProduct C a z) → g x = 0 →
        ∑ w, ((twist C D.level fun i => (w.1 i : ℤ))⁻¹ *
          finrank ℂ (fusionForms (topAction (D.rep a)) x w)) • g w = 0) ∧
      ((∀ a, g a = 0) → ∀ a x, IsCharacterProduct C a x) := by
  have := Classical.decEq D.Label
  obtain ⟨V, E, he⟩ := exists_isVacuaIdentification_level D
  obtain ⟨b, X, hb, hX, hq⟩ := exists_torusOperators V he.hasSymmetricUnion
  obtain ⟨T, l, θ, c, hθ, hdet, hT, hTT, hST⟩ := he.exists_modularMatrix hb hX hq
  obtain ⟨ε, hε⟩ := LevelData.exists_labelEquiv hC hcm
  have hε' : ∀ x, (ε x).1 = fun i => (x.1 i : ℤ) := fun x => funext (hε x)
  have hN (a x y : D.Label) : fusionMatrix V a x y =
      finrank ℂ (fusionForms (topAction (D.rep a)) x y) :=
    fusionMatrix_eq_finrank_fusionForms E a x y
  have hθ' : ∀ x, θ x = twist C D.level (ε x).1 := fun x => by
    rw [hθ, D.conformalWeight_eq hC hA hcm, hε', twist, ← mul_div_assoc, mul_assoc 2, mul_assoc 2,
      mul_div_mul_left _ _ two_ne_zero]
  have h := exists_deviation_of_modularMatrix hC ε (o := LabelSet.one)
    ((hε' _).trans (funext fun _ => Nat.cast_zero)) LabelSet.dual_dual (fusionMatrix_one_apply V)
    (fusionMatrix_apply_one V) (fun a b => commute_fusionMatrix V a b) (fun A hA' => by
      obtain ⟨a, ha⟩ := LevelData.exists_finrank_fusionForms_eq hC hA hcm hA'
      exact ⟨a, fun x y => by rw [hN, ha x y _ _ (hε x) (hε y)]⟩)
    hdet hT hTT hθ' hST (P := IsCharacterProduct C) fun a x => by
      simp only [hN, hε', IsCharacterProduct]
  simpa only [hθ', hε', hN] using h

end FurtherNotions.FusionRing
