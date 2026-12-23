/-
The perturbation given by a family of paths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathTerm

/-!
# The perturbation given by a family of paths

The holonomies along the paths of a family, multiplied by three weights with compact support in the
box, are a perturbation of the equation of anti-self-duality.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_perturbation`: the perturbation.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]}

namespace PathFamily

variable (γ : PathFamily e G) {w : Fin 3 → (Fin 4 → ℝ) → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- A gauge transformation intertwines a connection and its transform. -/
private theorem intertwine_gaugeTransform {u : M → ℍ[ℝ]} (A : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) {x : M}
    (hu : u x ≠ 0) :
    frameDeriv e i u x + A i x * u x - u x * gaugeTransform e u A i x = 0 := by
  rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hu,
    one_mul, one_mul, add_comm, sub_self]

section Norms

variable {v : ℍ[ℝ]} {N : ℝ≥0} {x y z : ℝ} {X Y Z : ℝ≥0∞}

private theorem enorm_le_two (hx : 0 ≤ x) (hX : ENNReal.ofReal x ≤ X) (hY : ENNReal.ofReal y ≤ Y)
    (h : ‖v‖ ≤ N * x * y) : ‖v‖ₑ ≤ N * (X * Y) := by
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg N.coe_nonneg hx), ENNReal.ofReal_mul N.coe_nonneg, mul_assoc,
    ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right (mul_le_mul' hX hY) _

private theorem enorm_le_three (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : ENNReal.ofReal x ≤ X)
    (hY : ENNReal.ofReal y ≤ Y) (hZ : ENNReal.ofReal z ≤ Z) (h : ‖v‖ ≤ N * x * y * z) :
    ‖v‖ₑ ≤ N * (X * Y * Z) := by
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg N.coe_nonneg hx) hy),
    ENNReal.ofReal_mul (mul_nonneg N.coe_nonneg hx), ENNReal.ofReal_mul N.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, mul_assoc, mul_assoc, mul_assoc X]
  exact mul_le_mul_right (mul_le_mul' hX (mul_le_mul' hY hZ)) _

end Norms

section Products

variable {γ} {h : (Fin 4 → ℝ) → ℍ[ℝ]} {W c K N : ℝ≥0} {u v z : M → ℝ≥0∞}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private theorem formSize_term_le_one (ht : IsTwist e q) (hW : ∀ i p, ‖w i p‖ₑ ≤ W)
    (hK : 81 * W * c ≤ K) (hN : N ≤ 27)
    (hh : ∀ p ∈ γ.box, ‖h p‖ₑ ≤ N * (c * γ.sweep u (γ.coord p))) (x : M) :
    formSize (γ.term q w h) x ≤ K * ∑ g : G, γ.sweep u (g • x) := by
  refine (formSize_term_le ht hW (u := fun y => N * (c * γ.sweep u y)) hh x).trans ?_
  have h1 : 3 * W * (N * c) ≤ K := le_trans (by
    calc 3 * W * (N * c) = 3 * N * (W * c) := by ring
      _ ≤ 3 * 27 * (W * c) := by gcongr
      _ = 81 * W * c := by ring) hK
  calc (3 : ℝ≥0∞) * W * ∑ g : G, N * (c * γ.sweep u (g • x))
      = ((3 * W * (N * c) : ℝ≥0) : ℝ≥0∞) * ∑ g : G, γ.sweep u (g • x) := by
        simp only [← Finset.mul_sum, ENNReal.coe_mul, ENNReal.coe_ofNat]
        ring
    _ ≤ _ := mul_le_mul_left (mod_cast h1) _

private theorem formSize_term_le_two (ht : IsTwist e q) (hW : ∀ i p, ‖w i p‖ₑ ≤ W)
    (hK : 81 * W * c ^ 2 ≤ K ^ 2) (hN : N ≤ 27) (hh : ∀ p ∈ γ.box, ‖h p‖ₑ ≤
      N * (c * γ.sweep u (γ.coord p) * (c * γ.sweep v (γ.coord p)))) (x : M) :
    formSize (γ.term q w h) x ≤
      (K * ∑ g : G, γ.sweep u (g • x)) * (K * ∑ g : G, γ.sweep v (g • x)) := by
  refine (formSize_term_le ht hW (u := fun y => N * (c * γ.sweep u y * (c * γ.sweep v y)))
    hh x).trans ?_
  have h1 : 3 * W * (N * c ^ 2) ≤ K ^ 2 := le_trans (by
    calc 3 * W * (N * c ^ 2) = 3 * N * (W * c ^ 2) := by ring
      _ ≤ 3 * 27 * (W * c ^ 2) := by gcongr
      _ = 81 * W * c ^ 2 := by ring) hK
  calc (3 : ℝ≥0∞) * W * ∑ g : G, N * (c * γ.sweep u (g • x) * (c * γ.sweep v (g • x)))
      = ((3 * W * (N * c ^ 2) : ℝ≥0) : ℝ≥0∞) *
          ∑ g : G, γ.sweep u (g • x) * γ.sweep v (g • x) := by
        simp only [Finset.mul_sum, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_pow]
        exact Finset.sum_congr rfl fun g _ => by ring
    _ ≤ ((K ^ 2 : ℝ≥0) : ℝ≥0∞) *
          ((∑ g : G, γ.sweep u (g • x)) * ∑ g : G, γ.sweep v (g • x)) :=
        mul_le_mul' (mod_cast h1) (sum_mul_le _ _)
    _ = _ := by
        rw [ENNReal.coe_pow]
        ring

private theorem formSize_term_le_three (ht : IsTwist e q) (hW : ∀ i p, ‖w i p‖ₑ ≤ W)
    (hK : 81 * W * c ^ 3 ≤ K ^ 3) (hN : N ≤ 27) (hh : ∀ p ∈ γ.box, ‖h p‖ₑ ≤
      N * (c * γ.sweep u (γ.coord p) * (c * γ.sweep v (γ.coord p)) *
        (c * γ.sweep z (γ.coord p)))) (x : M) :
    formSize (γ.term q w h) x ≤
      (K * ∑ g : G, γ.sweep u (g • x)) * (K * ∑ g : G, γ.sweep v (g • x)) *
        (K * ∑ g : G, γ.sweep z (g • x)) := by
  refine (formSize_term_le ht hW (u := fun y => N * (c * γ.sweep u y * (c * γ.sweep v y) *
    (c * γ.sweep z y))) hh x).trans ?_
  have h1 : 3 * W * (N * c ^ 3) ≤ K ^ 3 := le_trans (by
    calc 3 * W * (N * c ^ 3) = 3 * N * (W * c ^ 3) := by ring
      _ ≤ 3 * 27 * (W * c ^ 3) := by gcongr
      _ = 81 * W * c ^ 3 := by ring) hK
  calc (3 : ℝ≥0∞) * W * ∑ g : G, N * (c * γ.sweep u (g • x) * (c * γ.sweep v (g • x)) *
        (c * γ.sweep z (g • x)))
      = ((3 * W * (N * c ^ 3) : ℝ≥0) : ℝ≥0∞) *
          ∑ g : G, γ.sweep u (g • x) * γ.sweep v (g • x) * γ.sweep z (g • x) := by
        simp only [Finset.mul_sum, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_pow]
        exact Finset.sum_congr rfl fun g _ => by ring
    _ ≤ ((K ^ 3 : ℝ≥0) : ℝ≥0∞) * ((∑ g : G, γ.sweep u (g • x)) * (∑ g : G, γ.sweep v (g • x)) *
          ∑ g : G, γ.sweep z (g • x)) := by
        refine mul_le_mul' (mod_cast h1) ((sum_mul_le _ _).trans (mul_le_mul_left ?_ _))
        exact sum_mul_le _ _
    _ = _ := by
        rw [ENNReal.coe_pow]
        ring

end Products

/-- **The perturbation given by a family of paths** and three weights, with its majorant. -/
theorem exists_perturbation_majorant (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ∀ i, γ.IsBoxFunction (w i)) : ∃ P : Perturbation (I := I) e q,
      (∀ A, P.toFun A = γ.term q w (γ.holonomy q A)) ∧
      (∀ A a, P.deriv A a = γ.term q w (γ.holonomyDeriv q A a)) ∧
      P.support = {x | ∃ g : G, g • x ∈ γ.coord '' γ.box} ∧ P.HasCompactDomain ∧
      ∃ K, P.majorant = γ.majorant ht he K := by
  have hq := ht.norm_eq_one γ.element
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, ∀ i p, ‖w i p‖ₑ ≤ W := by
    choose B hB using fun i => (hw i).contDiff.continuous.bounded_above_of_compact_support
      (hw i).hasCompactSupport
    refine ⟨∑ i, (B i).toNNReal, fun i p => ?_⟩
    rw [ENNReal.ofNNReal_finsetSum]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ((B i).toNNReal : ℝ≥0∞))
      (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB i p)
  obtain ⟨c, hc⟩ := γ.exists_ofReal_pathNorm_le he
  obtain ⟨C₁, hC₁⟩ := exists_orderSize_holonomy_le ht he hw 1
  obtain ⟨C₂, hC₂⟩ := exists_jetSize_holonomyDeriv_le ht he hw
  obtain ⟨C₆, hC₆⟩ := γ.exists_eLpNorm_sweep_six_le he
  set K : ℝ≥0 := (1 + 81 * W) * (1 + c) + C₁ + 2 * C₂ with hK
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ≥0) ≤ (1 + 81 * W) * (1 + c) := one_le_mul le_self_add le_self_add
    exact (h1.trans le_self_add).trans le_self_add
  have hKC₁ : C₁ ≤ K := le_add_self.trans le_self_add
  have hKC₂ : 2 * C₂ ≤ K := le_add_self
  have hKW : ∀ n : ℕ, 1 ≤ n → 81 * W * c ^ n ≤ K ^ n := fun n hn => by
    have h1 : (1 + 81 * W) * (1 + c) ≤ K := le_self_add.trans le_self_add
    refine le_trans ?_ (pow_le_pow_left₀ zero_le h1 n)
    rw [mul_pow]
    exact mul_le_mul' (le_add_self.trans (le_self_pow₀ le_self_add (by omega)))
      (pow_le_pow_left₀ zero_le le_add_self n)
  have hKW1 : 81 * W * c ≤ K := by simpa using hKW 1 le_rfl
  have hsm : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A j) :=
    fun hA j => (hA j).1
  have hmul : ∀ {A B : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]} (x : M), IsConnection I q A →
      IsConnection I q B → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → IsTwisted q f →
        formSize (fun i y => f y * γ.term q w (γ.holonomy q B) i y -
          γ.term q w (γ.holonomy q A) i y * f y) x ≤ K * ∑ g : G, γ.sweep
            (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * B i y) (g • x) := by
    intro A B f x hA hB hf hft
    have hD : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞
        fun y => frameDeriv e j f y + A j y * f y - f y * B j y := fun j =>
      ((contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) hf).add
        (contDiff_mul.comp_contMDiff ((hA j).1.prodMk_space hf))).sub
          (contDiff_mul.comp_contMDiff (hf.prodMk_space (hB j).1))
    refine (formSize_mul_term_sub_le ht hW hft (u := fun y => c * γ.sweep
      (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * B i y) y)
        (fun p hp => ?_) x).trans ?_
    · rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (norm_mul_holonomy_sub_le he hq hA hB hf hft hp)).trans
        (hc _ hD p hp)
    · rw [← Finset.mul_sum, ← mul_assoc]
      refine mul_le_mul_left ?_ _
      refine le_trans ?_ (ENNReal.coe_le_coe.2 hKW1)
      rw [ENNReal.coe_mul, ENNReal.coe_mul]
      gcongr
      norm_num
  have hle : ∀ {a : Fin 4 → M → ℍ[ℝ]}, IsConnection I q a → ∀ p ∈ γ.box,
      ENNReal.ofReal (γ.pathNorm a p) ≤ c * γ.sweep (formSize a) (γ.coord p) := fun ha p hp =>
    hc _ (hsm ha) p hp
  have htwo : ∀ {a b : Fin 4 → M → ℍ[ℝ]} {N : ℝ≥0} {p : Fin 4 → ℝ} {z : ℍ[ℝ]}, IsConnection I q a →
      IsConnection I q b → p ∈ γ.box → ‖z‖ ≤ N * γ.pathNorm b p * γ.pathNorm a p →
        ‖z‖ₑ ≤ N * (c * γ.sweep (formSize b) (γ.coord p) *
          (c * γ.sweep (formSize a) (γ.coord p))) := fun ha hb hp h =>
    enorm_le_two (pathNorm_nonneg _ _) (hle hb _ hp) (hle ha _ hp) h
  have hthree : ∀ {a b d : Fin 4 → M → ℍ[ℝ]} {N : ℝ≥0} {p : Fin 4 → ℝ} {z : ℍ[ℝ]},
      IsConnection I q a → IsConnection I q b → IsConnection I q d → p ∈ γ.box →
      ‖z‖ ≤ N * γ.pathNorm d p * γ.pathNorm b p * γ.pathNorm a p →
        ‖z‖ₑ ≤ N * (c * γ.sweep (formSize d) (γ.coord p) * (c * γ.sweep (formSize b) (γ.coord p)) *
          (c * γ.sweep (formSize a) (γ.coord p))) := fun ha hb hd hp h =>
    enorm_le_three (pathNorm_nonneg _ _) (pathNorm_nonneg _ _) (hle hd _ hp) (hle hb _ hp)
      (hle ha _ hp) h
  have hKX : ∀ X : ℝ≥0∞, X ≤ K * X := fun X => le_mul_of_one_le_left' (mod_cast hK1)
  obtain ⟨L, hLc, hL⟩ : ∃ L : Set M, IsCompact L ∧ ∀ f h : M → ℝ≥0∞, EqOn f h L →
      (γ.majorant ht he K).toFun f = (γ.majorant ht he K).toFun h := by
    obtain ⟨L, hLc, hL⟩ := γ.exists_sweep_congr
    exact ⟨L, hLc, fun f h hfh => congrArg (fun (u : M → ℝ≥0∞) x => K * ∑ g : G, u (g • x))
      (hL f h hfh)⟩
  refine ⟨{
    toFun := fun A => γ.term q w (γ.holonomy q A)
    deriv := fun A a => γ.term q w (γ.holonomyDeriv q A a)
    majorant := γ.majorant ht he K
    bound := 3 * W * Fintype.card G + C₁ + K * Fintype.card G * C₆
    support := {x | ∃ g : G, g • x ∈ γ.coord '' γ.box}
    contMDiff := fun {A} i hA => contMDiff_spread ht he ((hw i).smul γ (contDiff_holonomy hA))
    re_eq_zero := fun {A} i x _ => (isCarried_spread ht _).mem x
    isTwisted := fun {A} i _ g x => (isCarried_spread ht _).smul g x
    eq_zero := fun {A} i {x} hx => by
      have h1 : ∀ (f : (Fin 4 → ℝ) → ℍ[ℝ]) (g : G), γ.push f (g • x) = 0 := fun f g =>
        γ.push_eq_zero _ fun h => hx ⟨g, h⟩
      simp [term, spread, average, h1]
    gaugeTransform := fun {A u} i x hA hu => by
      have hu0 : u x ≠ 0 := ne_zero_of_mem_gaugeGroup hu x
      have h1 := hmul x hA (hA.gaugeTransform ht he hu) hu.1 (isTwisted_of_mem_gaugeGroup ht hu)
      have h2 : (formSize fun i y => frameDeriv e i u y + A i y * u y -
          u y * gaugeTransform e u A i y) = 0 := funext fun y => by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hu0' : u y ≠ 0 := ne_zero_of_mem_gaugeGroup hu y
        rw [enorm_eq_zero]
        exact intertwine_gaugeTransform A j hu0'
      have h3 : ∀ y, γ.sweep (0 : M → ℝ≥0∞) y = 0 := fun y => by
        have h := γ.sweep_const_mul 0 (f := (0 : M → ℝ≥0∞)) measurable_const y
        simp only [zero_mul] at h
        exact h
      rw [h2] at h1
      simp only [h3, Finset.sum_const_zero, mul_zero, nonpos_iff_eq_zero] at h1
      have h4 := (Finset.sum_eq_zero_iff.1 h1) i (Finset.mem_univ i)
      rw [enorm_eq_zero, sub_eq_zero] at h4
      rw [mul_assoc, ← h4, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    formSize_mul_sub_le := fun x hA hB hf hft => hmul x hA hB hf hft
    formSize_le := fun {A} x hA => by
      refine (formSize_term_le ht hW (u := fun _ => 1) (fun p _ => ?_) x).trans ?_
      · rw [← ofReal_norm, norm_holonomy hq hA, ENNReal.ofReal_one]
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact mod_cast le_self_add.trans le_self_add
    jetSize_le := fun {A} x hA => by
      have hX := γ.sum_sweep_ne_top (G := G) he 1 (hsm hA) x
      have h1 := hC₁ A x (1 + (∑ g : G, γ.sweep (orderSize e 1 A) (g • x)).toNNReal) hA le_self_add
        fun i hi1 hi => by
          obtain rfl : i = 1 := le_antisymm hi hi1
          rw [pow_one, ENNReal.coe_add, ENNReal.coe_toNNReal hX]
          exact le_add_self
      rw [pow_one, ENNReal.coe_add, ENNReal.coe_toNNReal hX, ENNReal.coe_one, mul_add,
        mul_one] at h1
      refine (le_add_self.trans h1).trans (add_le_add ?_ (mul_le_mul_left (mod_cast hKC₁) _))
      exact mod_cast le_add_self.trans le_self_add
    contMDiff_deriv := fun {A a} i hA ha =>
      contMDiff_spread ht he ((hw i).smul γ (contDiff_holonomyDeriv hA ha))
    deriv_add := fun {A a b} hA ha hb => by rw [holonomyDeriv_add hA ha hb, term_add]
    deriv_smul := fun {A a} r hA ha => by rw [holonomyDeriv_smul, term_smul]
    formSize_deriv_le := fun {A a} x hA ha => formSize_term_le_one ht hW hKW1 (N := 1) (by norm_num)
      (fun p hp => by
        rw [ENNReal.coe_one, one_mul, ← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal (norm_holonomyDeriv_le hq hA ha p)).trans (hle ha p hp)) x
    formSize_sub_le := fun {A a} x hA ha => by
      rw [← term_sub, ← term_sub, sq]
      exact formSize_term_le_two ht hW (hKW 2 one_le_two) (N := 1) (by norm_num)
        (fun p hp => htwo ha ha hp (by
          simpa [sq] using norm_holonomy_add_sub_le hq hA ha p)) x
    formSize_deriv_sub_le := fun {A a b} x hA ha hb => by
      rw [← term_sub]
      exact formSize_term_le_two ht hW (hKW 2 one_le_two) (N := 3) (by norm_num)
        (fun p hp => htwo ha hb hp (norm_holonomyDeriv_add_sub_le hq hA hb ha p)) x
    jetSize_deriv_le := fun {A a} x hA ha => by
      refine (le_add_self.trans (hC₂ A a x hA ha)).trans ?_
      rw [mul_add, ← mul_assoc, mul_comm (C₂ : ℝ≥0∞) 2]
      refine add_le_add (mul_le_mul_left (mod_cast hKC₂) _) ?_
      have h1 : C₂ ≤ K * K := ((le_mul_of_one_le_left' one_le_two).trans hKC₂).trans
        (le_mul_of_one_le_left' hK1)
      refine (mul_le_mul_left (ENNReal.coe_le_coe.2 h1) _).trans_eq ?_
      rw [ENNReal.coe_mul]
      exact mul_mul_mul_comm _ _ _ _
    formSize_secondDifference_le := fun {A a b d} x hA ha hb hd => by
      rw [← term_sub, ← term_sub, ← term_add]
      exact formSize_term_le_three ht hW (hKW 3 (by norm_num)) (N := 27) le_rfl
        (fun p hp => hthree ha hd hb hp
          (norm_holonomyDeriv_secondDifference_le hq hA hb hd ha p)) x
    exists_isCompact := fun _ => ⟨L, hLc, fun f k hfk x _ => congrFun (hL f k hfk) x⟩
    eLpNorm_six_le := fun {a} ha => by
      obtain ⟨f, hf, hfa⟩ := exists_continuous_orderSize he 0 (hsm ha)
      have hm : Measurable (formSize a) := by
        have h1 : formSize a = fun x => (f x : ℝ≥0∞) := hfa
        rw [h1]
        exact hf.measurable.coe_nnreal_ennreal
      refine (eLpNorm_sum_sweep_le ht he K hm (by norm_num)).trans
        ((mul_le_mul_right (hC₆ a (hsm ha)) _).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      have h1 : K * Fintype.card G * C₆ ≤ 3 * W * Fintype.card G + C₁ + K * Fintype.card G * C₆ :=
        le_add_self
      exact mod_cast h1
    orderSize_le := fun m he => by
      obtain ⟨C, hC⟩ := exists_orderSize_holonomy_le ht he hw m
      exact ⟨C, fun A x R hA hR h => hC A x R hA hR fun i hi1 hi => (hKX _).trans (h i hi1 hi)⟩
    orderSize_deriv_le := fun m he => by
      obtain ⟨C, hC⟩ := exists_orderSize_holonomyDeriv_le ht he hw m
      exact ⟨C, fun A a x R B hA ha hR h h' => hC A a x R B hA ha hR
        (fun i hi1 hi => (hKX _).trans (h i hi1 hi)) fun i hi => (hKX _).trans (h' i hi)⟩ },
    fun _ => rfl, fun _ _ => rfl, rfl, ⟨L, hLc, hL⟩, K, rfl⟩

/-- **The perturbation given by a family of paths** and three weights. -/
theorem exists_perturbation (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hw : ∀ i, γ.IsBoxFunction (w i)) : ∃ P : Perturbation (I := I) e q,
      (∀ A, P.toFun A = γ.term q w (γ.holonomy q A)) ∧
      (∀ A a, P.deriv A a = γ.term q w (γ.holonomyDeriv q A a)) ∧
      P.support = {x | ∃ g : G, g • x ∈ γ.coord '' γ.box} ∧ P.HasCompactDomain := by
  obtain ⟨P, h1, h2, h3, h4, -⟩ := γ.exists_perturbation_majorant ht he hw
  exact ⟨P, h1, h2, h3, h4⟩

end PathFamily

end FurtherProofs.PropertyP
