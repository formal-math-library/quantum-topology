/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.FurtherProofs.PushForward.PowerSpan
import Canon.Lemmas.FurtherProofs.PushForward.TorusCharacters

/-!
# Classes of representations of norm one

A class in the representation ring of a compact group whose character has absolute value one
everywhere is the class of a character with values in the circle, up to sign: by the orthogonality
of the irreducible characters it is plus or minus an irreducible one, whose degree is one.

## Main results

* `KTheory.exists_eq_charClass_of_norm_character_eq_one`: the classes of norm one.
-/

open Matrix MeasureTheory WittenVolume
open scoped ComplexConjugate Kronecker

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k m : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} {W : G →* Matrix (Fin m) (Fin m) ℂ}

section

variable [MeasurableSpace G] [BorelSpace G]

/-- A product of two continuous functions is integrable. -/
theorem integrable_mul_of_compact {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun a => f a * g a) (compactHaar G) :=
  (hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The character at the inverse is continuous. -/
theorem continuous_trace_apply_inv (hV : Continuous V) : Continuous fun a => (V a⁻¹).trace :=
  (hV.comp continuous_inv).matrix_trace

/-- The integral of a character times the inverse of another one is a natural number. -/
theorem exists_nat_integral_trace_mul_trace_inv (hV : Continuous V) (hW : Continuous W) :
    ∃ n : ℕ, ∫ a, (V a).trace * (W a⁻¹).trace ∂compactHaar G = n := by
  let T : G →* Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
    { toFun := fun a => V a ⊗ₖ (W a⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun a a' => by simp [Matrix.mul_kronecker_mul] }
  have hT : Continuous T := continuous_matrix fun x y => (hV.matrix_elem x.1 y.1).mul
    ((hW.comp continuous_inv).matrix_elem y.2 x.2)
  obtain ⟨n, hn⟩ := exists_nat_integral_trace_eq
    ((Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toMonoidHom.comp T)
    (hT.matrix_reindex finProdFinEquiv finProdFinEquiv)
  refine ⟨n, hn ▸ integral_congr_ae (.of_forall fun a => ?_)⟩
  refine Eq.trans ?_ (Equiv.sum_comp finProdFinEquiv.symm fun x => T a x x).symm
  exact (Matrix.trace_transpose (W a⁻¹) ▸ (Matrix.trace_kronecker (V a) (W a⁻¹)ᵀ).symm :)

/-- A continuous function that is orthogonal to the irreducible characters is orthogonal to all
characters. -/
theorem integral_mul_trace_inv_eq_zero_of_irrep {F : G → ℂ} (hF : Continuous F)
    (h : ∀ (s : ℕ) (σ : G →* Matrix (Fin s) (Fin s) ℂ), MatrixIrrep σ →
      ∫ a, F a * (σ a⁻¹).trace ∂compactHaar G = 0) (hV : Continuous V) :
    ∫ a, F a * (V a⁻¹).trace ∂compactHaar G = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Matrix.trace]
    obtain ⟨s, σ, i, p, hσ, hpi, hi, hp⟩ := exists_irreducible_summand hV hk
    obtain ⟨t, V', -, -, hV', -, -, -, -, -, -, htr⟩ := exists_complement_summand hV hpi hi hp
    have ht : t < k := by
      have h1 := htr 1
      simp only [map_one, Matrix.trace_one, Fintype.card_fin] at h1
      have h2 : k = s + t := by exact_mod_cast h1
      have := hσ.pos
      omega
    simp only [htr, mul_add]
    rw [integral_add (integrable_mul_of_compact hF (continuous_trace_apply_inv hσ.continuous))
      (integrable_mul_of_compact hF (continuous_trace_apply_inv hV')), h s σ hσ, ih t ht hV',
      add_zero]

end

/-- **Differences of characters of absolute value one** are characters of degree one, up to sign. -/
theorem exists_monoidHom_eq_trace_sub_of_norm (hV : Continuous V) (hW : Continuous W)
    (h : ∀ g, ‖(V g).trace - (W g).trace‖ = 1) :
    ∃ χ : G →* ℂ, Continuous χ ∧ ((∀ g, (V g).trace - (W g).trace = χ g) ∨
      ∀ g, (V g).trace - (W g).trace = -χ g) := by
  borelize G
  let μ := compactHaar G
  let F : G → ℂ := fun g => (V g).trace - (W g).trace
  have hF : Continuous F := hV.matrix_trace.sub hW.matrix_trace
  have hFs (g : G) : F g⁻¹ = conj (F g) := by
    show (V g⁻¹).trace - (W g⁻¹).trace = _
    rw [trace_inv_eq_star μ hV, trace_inv_eq_star μ hW, ← star_sub]
    rfl
  have hFF (g : G) : F g * F g⁻¹ = 1 := by
    rw [hFs, Complex.mul_conj', h g]
    norm_num
  -- an irreducible character that is not orthogonal to the difference
  obtain ⟨s, σ, hσ, hne⟩ : ∃ (s : ℕ) (σ : G →* Matrix (Fin s) (Fin s) ℂ), MatrixIrrep σ ∧
      ∫ a, F a * (σ a⁻¹).trace ∂μ ≠ 0 := by
    by_contra! h0
    have h1 : ∫ a, F a * F a⁻¹ ∂μ = 0 := by
      show ∫ a, F a * ((V a⁻¹).trace - (W a⁻¹).trace) ∂μ = 0
      simp only [mul_sub]
      rw [integral_sub (integrable_mul_of_compact hF (continuous_trace_apply_inv hV))
        (integrable_mul_of_compact hF (continuous_trace_apply_inv hW)),
        integral_mul_trace_inv_eq_zero_of_irrep hF h0 hV,
        integral_mul_trace_inv_eq_zero_of_irrep hF h0 hW, sub_zero]
    simp [hFF] at h1
  have hσc := hσ.continuous
  have hσs (g : G) : (σ g).trace = conj (σ g⁻¹).trace := by
    rw [trace_inv_eq_star μ hσc]
    exact (star_star _).symm
  have hσi := continuous_trace_apply_inv hσc
  have hFi : Continuous fun a => F a⁻¹ := hF.comp continuous_inv
  -- the coefficient is an integer
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∫ a, F a * (σ a⁻¹).trace ∂μ = c := by
    obtain ⟨n, hn⟩ := exists_nat_integral_trace_mul_trace_inv hV hσc
    obtain ⟨n', hn'⟩ := exists_nat_integral_trace_mul_trace_inv hW hσc
    refine ⟨n - n', ?_⟩
    show ∫ a, ((V a).trace - (W a).trace) * (σ a⁻¹).trace ∂μ = _
    simp only [sub_mul]
    rw [integral_sub (integrable_mul_of_compact hV.matrix_trace hσi)
      (integrable_mul_of_compact hW.matrix_trace hσi), hn, hn']
    push_cast
    rfl
  have hc' : ∫ a, (σ a).trace * F a⁻¹ ∂μ = c := by
    have h1 (a : G) : (σ a).trace * F a⁻¹ = conj (F a * (σ a⁻¹).trace) := by
      rw [map_mul, hFs, ← hσs, mul_comm]
    simp only [h1]
    rw [integral_conj, hc, map_intCast]
  -- the norm of the difference
  let H : G → ℂ := fun a => F a - c * (σ a).trace
  have hH : Continuous H := hF.sub (continuous_const.mul hσc.matrix_trace)
  have hHH (a : G) : H a * H a⁻¹ = ((‖H a‖ ^ 2 : ℝ) : ℂ) := by
    have : H a⁻¹ = conj (H a) := by
      rw [map_sub, map_mul, hσs, ← hFs, map_intCast, Complex.conj_conj]
    rw [this, Complex.mul_conj']
    push_cast
    rfl
  have hI : ((∫ a, ‖H a‖ ^ 2 ∂μ : ℝ) : ℂ) = 1 - c ^ 2 := by
    have i0 : Integrable (fun _ : G => (1 : ℂ)) μ := integrable_const 1
    have i1 := (integrable_mul_of_compact hF hσi).const_mul (c : ℂ)
    have i2 := (integrable_mul_of_compact hσc.matrix_trace hFi).const_mul (c : ℂ)
    have i3 := (integrable_mul_of_compact hσc.matrix_trace hσi).const_mul ((c : ℂ) ^ 2)
    refine integral_complex_ofReal.symm.trans ?_
    refine (integral_congr_ae (.of_forall fun a => ?_)).trans ((integral_sub' (i0.sub i1)
      (i2.sub i3)).trans ?_)
    · refine (hHH a).symm.trans ?_
      show H a * H a⁻¹ = 1 - c * (F a * (σ a⁻¹).trace) -
        (c * ((σ a).trace * F a⁻¹) - c ^ 2 * ((σ a).trace * (σ a⁻¹).trace))
      linear_combination hFF a
    · rw [integral_sub' i0 i1, integral_sub' i2 i3, integral_const_mul, integral_const_mul,
        integral_const_mul, hc, hc', hσ.integral_trace_mul_trace_inv μ]
      simp
      ring
  have hI' : ∫ a, ‖H a‖ ^ 2 ∂μ = 1 - (c : ℝ) ^ 2 := by exact_mod_cast hI
  have hc0 : c ≠ 0 := fun h0 => hne (by rw [hc, h0, Int.cast_zero])
  have hc1 : c ^ 2 = 1 := by
    have h1 : (0 : ℝ) ≤ 1 - (c : ℝ) ^ 2 := hI' ▸ integral_nonneg fun a => by positivity
    have h2 : c ^ 2 ≤ 1 := by exact_mod_cast (sub_nonneg.1 h1)
    have := Int.one_le_abs hc0
    nlinarith [sq_abs c]
  have hH0 : (fun a => ‖H a‖ ^ 2) = fun _ => (0 : ℝ) := by
    have hn : Continuous fun a => ‖H a‖ ^ 2 := hH.norm.pow 2
    refine (Continuous.ae_eq_iff_eq μ hn continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg ‖H a‖)
        (hn.integrable_of_hasCompactSupport (.of_compactSpace _))).1 ?_)
    have h1 : (c : ℝ) ^ 2 = 1 := by exact_mod_cast hc1
    rw [hI', h1, sub_self]
  have hFσ (g : G) : F g = c * (σ g).trace :=
    sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun hH0 g)))
  have hc2 : c = 1 ∨ c = -1 := sq_eq_one_iff.1 hc1
  have hcn : ‖(c : ℂ)‖ = 1 := by
    rcases hc2 with rfl | rfl <;> simp
  obtain rfl : s = 1 := by
    have h1 := h 1
    rw [show (V 1).trace - (W 1).trace = c * (σ 1).trace from hFσ 1, norm_mul, hcn, map_one,
      Matrix.trace_one, Fintype.card_fin, one_mul] at h1
    simpa using h1
  refine ⟨Matrix.detMonoidHom.comp σ, hσc.matrix_det, ?_⟩
  have ht (g : G) : (σ g).trace = Matrix.detMonoidHom.comp σ g := by
    rw [Matrix.trace_fin_one]
    exact (Matrix.det_fin_one _).symm
  rcases hc2 with rfl | rfl
  · exact .inl fun g => (hFσ g).trans (by rw [Int.cast_one, one_mul, ht])
  · exact .inr fun g => (hFσ g).trans (by rw [Int.cast_neg, Int.cast_one, neg_one_mul, ht])

/-- **Classes of representations of norm one**: a class in the representation ring of a compact
group whose character has absolute value one everywhere is the class of a character with values in
the circle, up to sign. -/
theorem exists_eq_charClass_of_norm_character_eq_one
    {r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))} (h : ∀ g, ‖equivariantK0.character g r‖ = 1) :
    ∃ (χ : G →* ℂ) (hχ : Continuous χ), r = charClass χ hχ ∨ r = -charClass χ hχ := by
  obtain ⟨k, m, V, hV, W, hW, rfl⟩ := FurtherProofs.PushForward.exists_eq_repClass_sub r
  have hc (g : G) : equivariantK0.character g (repClass V hV - repClass W hW) =
      (V g).trace - (W g).trace := by
    rw [map_sub, repClass, repClass, equivariantK0.character_idemClass_one,
      equivariantK0.character_idemClass_one]
  obtain ⟨χ, hχ, h'⟩ := exists_monoidHom_eq_trace_sub_of_norm hV hW fun g => by rw [← hc, h]
  refine ⟨χ, hχ, h'.imp (fun h' => ?_) fun h' => ?_⟩ <;>
    refine equivariantK0.eq_of_character_eq fun g => ?_
  · rw [hc, h', character_charClass]
  · rw [hc, h', map_neg, character_charClass]

end KTheory
