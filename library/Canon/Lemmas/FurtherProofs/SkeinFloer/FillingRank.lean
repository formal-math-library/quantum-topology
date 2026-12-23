/-
The rank of the filling of slope four of the figure-eight module.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.FillingFunctional
import Canon.Lemmas.FurtherProofs.SkeinFloer.FillingIdeal

/-!
# Seven independent skeins in the filling of slope four

Let the skein algebra of the torus act on a module `V`, and let an equivariant map send `V` to the
combinations of the sequences `p`, `u`, `v` of the figure-eight knot, with `u` among its values.  If
a linear map `ε` on `V` kills nothing but the skeins `x · v` with `x` dying in the solid torus glued
along the slope four, then its target has rank at least seven.

The functionals of `exists_filling_functional` applied after `X - X⁻¹` vanish on all these skeins:
the curve `(4, -1)` acts on them as the disc `-(A² + A⁻²)`, and moving a longitude once along it
multiplies by `-A³`.

## Main results

* `FurtherProofs.SkeinFloer.functional_eq_zero`: the functionals vanish on the relations.
* `FurtherProofs.SkeinFloer.seven_le_rank`: the rank.
-/

open scoped LaurentPolynomial
open DAHA.RankOne DAHA.RankOne.FigureEight
open Skein Skein.QuantumTorus

namespace FurtherProofs.SkeinFloer

section Kernel

variable {F : Type*} [Field F] {Q : Fˣ} {V : Type*} [AddCommGroup V] [Module F V]
  (σ : TorusRep F Q V) {M : Submodule F V} (hM : ∀ i k, ∀ w ∈ M, σ.mono i k w ∈ M)
  {L : V →ₗ[F] F} (hL : ∀ w ∈ M, L ((Q : F) ^ 4 • σ.mono (-4) 1 w) = -L w)
include hM hL

/-- The values of the functional on the generators applied to a vector, along the slope
`(-4, 1)`. -/
theorem functional_e_step {w : V} (hw : w ∈ M) (a b : ℤ) :
    L (σ.torusHom (e Q detForm (a - 4, b + 1)) w) =
      -(Q : F) ^ (a + 4 * b) * L (σ.torusHom (e Q detForm (a, b)) w) := by
  have h1 : σ.torusHom (e Q detForm (a, b)) w ∈ M := by
    rw [TorusRep.torusHom_e]
    exact M.smul_mem _ (hM _ _ _ hw)
  have h2 : σ.torusHom (e Q detForm (-4, 1)) (σ.torusHom (e Q detForm (a, b)) w) =
      ((Q : F) ^ (a + 4 * b))⁻¹ • σ.torusHom (e Q detForm (a - 4, b + 1)) w := by
    rw [← Module.End.mul_apply, ← map_mul, e_mul_e, map_smul, TorusRep.detForm_val,
      show ((-4, 1) : ℤ × ℤ) + (a, b) = (a - 4, b + 1) by
        rw [Prod.mk_add_mk, neg_add_eq_sub, add_comm],
      show -4 * b - a * 1 = -(a + 4 * b) by ring, zpow_neg, Units.val_inv_eq_inv_val,
      Units.val_zpow_eq_zpow_val]
    rfl
  have h3 : ∀ x, σ.torusHom (e Q detForm (-4, 1)) x = (Q : F) ^ 4 • σ.mono (-4) 1 x := fun x => by
    rw [TorusRep.torusHom_e, show -((-4 : ℤ) * 1) = (4 : ℕ) by norm_num, zpow_natCast]
    rfl
  have h4 := hL _ h1
  rw [← h3, h2, map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ Q.ne_zero)] at h4
  rw [h4]
  ring

omit hM hL in
/-- A power of `X` applied after a generator. -/
theorem mono_torusHom_e (i a b : ℤ) (w : V) : σ.mono i 0 (σ.torusHom (e Q detForm (a, b)) w) =
    (Q : F) ^ (i * b) • σ.torusHom (e Q detForm (i + a, b)) w := by
  have h : σ.mono i 0 = σ.torusHom (e Q detForm (i, 0)) := by simp [TorusRep.torusHom_e]
  rw [h, ← Module.End.mul_apply, ← map_mul, e_mul_e, map_smul, TorusRep.detForm_val,
    Prod.mk_add_mk, zero_add, mul_zero, sub_zero, Units.val_zpow_eq_zpow_val]
  rfl

omit hM hL in
/-- A functional on `X - X⁻¹` times the action of a threaded element. -/
theorem functional_threaded (L : V →ₗ[F] F) (w : V) (a b : ℤ) :
    L ((σ.mono 1 0 - σ.mono (-1) 0)
      (σ.torusHom (threaded Q detForm (a, b) : QuantumTorus F Q detForm) w)) =
      (Q : F) ^ b * L (σ.torusHom (e Q detForm (1 + a, b)) w) +
        ((Q : F) ^ b)⁻¹ * L (σ.torusHom (e Q detForm (1 - a, -b)) w) -
        ((Q : F) ^ b)⁻¹ * L (σ.torusHom (e Q detForm (-1 + a, b)) w) -
        (Q : F) ^ b * L (σ.torusHom (e Q detForm (-1 - a, -b)) w) := by
  rw [coe_threaded, map_add, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_add,
    Prod.neg_mk, mono_torusHom_e, mono_torusHom_e, mono_torusHom_e, mono_torusHom_e]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, one_mul, neg_mul, neg_neg, mul_neg, zpow_neg,
    ← sub_eq_add_neg]
  ring

/-- The curve of slope `(4, -1)` acts as a disc on the functionals. -/
theorem functional_meridian {w : V} (hw : w ∈ M) :
    L ((σ.mono 1 0 - σ.mono (-1) 0)
      (σ.torusHom (threaded Q detForm (4, -1) : QuantumTorus F Q detForm) w)) =
      -((Q : F) ^ 2 + ((Q : F) ^ 2)⁻¹) * L ((σ.mono 1 0 - σ.mono (-1) 0) w) := by
  have h := functional_e_step σ hM hL hw
  have h1 := h 1 0
  have h2 := h 5 (-1)
  have h3 := h 3 (-1)
  have h4 := h (-1) 0
  have hX : ∀ i, σ.mono i 0 w = σ.torusHom (e Q detForm (i, 0)) w := fun i => by
    simp [TorusRep.torusHom_e]
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  rw [functional_threaded, LinearMap.sub_apply, map_sub, hX, hX]
  norm_num at h1 h2 h3 h4 ⊢
  rw [h1, h4, h2, h3]
  field_simp
  ring

/-- Moving the curve once along the disc multiplies by `-A³`. -/
theorem functional_longitude {w : V} (hw : w ∈ M) (n : ℤ) :
    L ((σ.mono 1 0 - σ.mono (-1) 0)
      (σ.torusHom (threaded Q detForm (1 - 4 * (n + 1), n + 1) : QuantumTorus F Q detForm) w)) =
      -(Q : F) ^ 3 * L ((σ.mono 1 0 - σ.mono (-1) 0)
        (σ.torusHom (threaded Q detForm (1 - 4 * n, n) : QuantumTorus F Q detForm) w)) := by
  have h := functional_e_step σ hM hL hw
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  set φ : ℤ → ℤ → F := fun a b => L (σ.torusHom (e Q detForm (a, b)) w) with hφ
  have hs : ∀ n, φ (-4 * (n + 1)) (n + 1) = -φ (-4 * n) n := fun n => by
    have h1 := h (-4 * n) n
    rw [show -4 * n + 4 * n = 0 by ring, show -4 * n - 4 = -4 * (n + 1) by ring, zpow_zero,
      neg_one_mul] at h1
    exact h1
  have hc : ∀ n, φ (-4 * n) n = (-1) ^ n * φ 0 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hs, ih, zpow_add_one₀ (neg_ne_zero.2 one_ne_zero)]
      ring
    | pred n ih =>
      have h1 := hs (-n - 1)
      rw [sub_add_cancel, ih] at h1
      rw [← neg_eq_iff_eq_neg.2 h1, zpow_sub_one₀ (neg_ne_zero.2 one_ne_zero), inv_neg_one]
      ring
  have h0 : ∀ n, φ (1 - (1 - 4 * n)) (-n) = φ (-1 + (1 - 4 * n)) n := fun n => by
    have h1 := hc (-n)
    rw [zpow_neg, ← inv_zpow, inv_neg_one, ← hc] at h1
    rwa [show 1 - (1 - 4 * n) = -4 * -n by ring, show -1 + (1 - 4 * n) = -4 * n by ring]
  have h1 : φ (1 + (1 - 4 * (n + 1))) (n + 1) = -(Q : F) ^ 2 * φ (1 + (1 - 4 * n)) n := by
    have h1 := h (2 - 4 * n) n
    rwa [show 2 - 4 * n + 4 * n = 2 by ring, zpow_ofNat,
      show 2 - 4 * n - 4 = 1 + (1 - 4 * (n + 1)) by ring,
      show 2 - 4 * n = 1 + (1 - 4 * n) by ring] at h1
  have h2 : (Q : F) ^ 2 * φ (-1 - (1 - 4 * n)) (-n) = -φ (-1 - (1 - 4 * (n + 1))) (-(n + 1)) := by
    have h2 := h (4 * n + 2) (-(n + 1))
    rw [show 4 * n + 2 + 4 * -(n + 1) = -2 by ring, zpow_neg, zpow_ofNat,
      show 4 * n + 2 - 4 = -1 - (1 - 4 * n) by ring, show -(n + 1) + 1 = -n by ring,
      show 4 * n + 2 = -1 - (1 - 4 * (n + 1)) by ring] at h2
    show _ * L _ = -L _
    rw [h2]
    field_simp
  rw [functional_threaded, functional_threaded, zpow_add_one₀ hq]
  show (Q : F) ^ n * Q * φ _ _ + _ * φ _ _ - _ * φ _ _ - _ * φ _ _ =
    -(Q : F) ^ 3 * ((Q : F) ^ n * φ _ _ + _ * φ _ _ - _ * φ _ _ - _ * φ _ _)
  rw [h0, h0, h1]
  linear_combination -((Q : F) ^ n * Q) * h2

end Kernel

variable {F : Type*} [Field F] {Q : Fˣ}

/-- A functional on `X - X⁻¹` times a symmetrised power of `X` applied to an eigenvector of the
involution. -/
theorem functional_symmetrised (L : (ℤ → F) →ₗ[F] F) {b : ℤ → F} {c : F}
    (hb : (seqRep F Q).s b = c • b) (i : ℤ) :
    L (((seqRep F Q).mono 1 0 - (seqRep F Q).mono (-1) 0)
      ((seqRep F Q).e ((seqRep F Q).mono i 0 b))) =
      L ((seqRep F Q).mono (1 + i) 0 b) - L ((seqRep F Q).mono (-1 + i) 0 b) +
        c * (L ((seqRep F Q).mono (1 - i) 0 b) - L ((seqRep F Q).mono (-1 - i) 0 b)) := by
  have hm : ∀ i j w, (seqRep F Q).mono i 0 ((seqRep F Q).mono j 0 w) =
      (seqRep F Q).mono (i + j) 0 w := fun i j w => by simp [TorusRep.mono_mono_apply]
  rw [TorusRep.e_apply, TorusRep.s_mono_apply, hb, neg_zero, map_smul, map_add, map_smul]
  simp only [LinearMap.sub_apply, hm, map_add, map_sub, map_smul, smul_eq_mul, ← sub_eq_add_neg]

/-- The values of the functionals on seven symmetrised sequences. -/
theorem exists_test_functional (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
    (hinj : Function.Injective (combination F Q)) (p₀ p₁ p₂ b₀ b₁ b₂ a₀ : F) :
    ∃ L : (ℤ → F) →ₗ[F] F,
      (∀ w ∈ LinearMap.range (combination F Q),
        L ((Q : F) ^ 4 • (seqRep F Q).mono (-4) 1 w) = -L w) ∧
      ∀ i : Fin 7, L (((seqRep F Q).mono 1 0 - (seqRep F Q).mono (-1) 0) ((seqRep F Q).e
        (![(seqRep F Q).mono 0 0 (FigureEight.empty Q), (seqRep F Q).mono 0 0 (extra Q),
          (seqRep F Q).mono 2 0 (FigureEight.empty Q), (seqRep F Q).mono 1 0 (unknot Q),
          (seqRep F Q).mono 3 0 (unknot Q), (seqRep F Q).mono 2 0 (unknot Q),
          (seqRep F Q).mono 1 0 (FigureEight.empty Q)] i))) =
        ![4 * b₁, -4 * (Q : F) ^ 4 * b₂,
          2 * (b₁ + (Q : F) ^ 4 * b₂ + ((Q : F) ^ 4)⁻¹ * b₀ + p₂ - p₀), 2 * (p₂ - p₀),
          2 * (((Q : F) ^ 4)⁻¹ * p₀ - p₂), 2 * (((Q : F) ^ 2)⁻¹ - 1) * p₁, 2 * a₀] i := by
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  have hu : ∀ m : ℤ, m ≠ 0 → (Q : F) ^ m ≠ 1 := fun m hm h => hQ m hm <| Units.ext <| by
    rw [Units.val_zpow_eq_zpow_val, h, Units.val_one]
  obtain ⟨P, s, h0, h1, h1', h2, hb0, hb1, hb2, ha0, s0, sm1, sm2, hP, hs, hl⟩ :=
    exists_filling_sequences hq hu p₀ p₁ p₂ b₀ b₁ b₂ a₀
  obtain ⟨L, hL, hL'⟩ := exists_filling_functional hQ hinj hP hs hl
  refine ⟨L, hL', fun i => ?_⟩
  have hp := fun i => (hL i).1
  have hu := fun i => (hL i).2.1
  have hv := fun i => (hL i).2.2
  have fp := functional_symmetrised (Q := Q) L (b := unknot Q) (c := -1) (by
    rw [neg_one_smul]
    rfl)
  have fu := functional_symmetrised (Q := Q) L (b := FigureEight.empty Q) (c := 1) (by
    have h := s_empty (F := F) Q
    rw [param_self] at h
    rw [h, one_smul])
  have fv := functional_symmetrised (Q := Q) L (b := extra Q) (c := 1) (by
    have h := s_extra (F := F) (q := Q) (by rwa [param_self])
    rw [param_self] at h
    rw [h, one_smul])
  have hP2 : P (-2) = p₂ := by
    rw [hP (-2), show 2 * (-2 : ℤ) = -4 by ring, zpow_neg, zpow_ofNat,
      show (-2 : ℤ) + 4 = 2 by ring, h2]
    field_simp
  have hP3 : P 3 = ((Q : F) ^ 2)⁻¹ * p₁ := by
    rw [← h1', hP (-1), show 2 * (-1 : ℤ) = -2 by ring, zpow_neg, zpow_ofNat,
      show (-1 : ℤ) + 4 = 3 by ring]
    field_simp
  have hP3' : P (-3) = ((Q : F) ^ 2)⁻¹ * p₁ := by
    rw [hP (-3), show 2 * (-3 : ℤ) = -6 by ring, zpow_neg, zpow_ofNat,
      show (-3 : ℤ) + 4 = 1 by ring, h1]
    field_simp
  have hP4 : P 4 = ((Q : F) ^ 4)⁻¹ * p₀ := by
    rw [← h0, hP 0, mul_zero, zpow_zero, zero_add]
    field_simp
  have hP4' : P (-4) = ((Q : F) ^ 4)⁻¹ * p₀ := by
    rw [hP (-4), show 2 * (-4 : ℤ) = -8 by ring, zpow_neg, zpow_ofNat,
      show (-4 : ℤ) + 4 = 0 by ring, h0]
    field_simp
  fin_cases i
  · refine (fu 0).trans ?_
    show _ = 4 * b₁
    rw [hu, hu, hu, hu]
    norm_num [sm1, hb1]
    ring
  · refine (fv 0).trans ?_
    show _ = -4 * (Q : F) ^ 4 * b₂
    rw [hv, hv, hv, hv]
    norm_num [sm1, hb2]
    ring
  · refine (fu 2).trans ?_
    show _ = 2 * (b₁ + (Q : F) ^ 4 * b₂ + ((Q : F) ^ 4)⁻¹ * b₀ + p₂ - p₀)
    rw [hu, hu, hu, hu]
    have e1 := hs 1 0
    have e2 := hs (-1) 0
    have e3 := mul_inv_cancel₀ (pow_ne_zero 4 hq)
    norm_num [sm1, hb0, hb1, hb2, h0, h2, hP2] at e1 e2 ⊢
    refine mul_left_cancel₀ (pow_ne_zero 4 hq) ?_
    linear_combination e1 - e2 - 2 * b₀ * e3
  · refine (fp 1).trans ?_
    show _ = 2 * (p₂ - p₀)
    rw [hp, hp, hp, hp]
    norm_num [h0, h2, hP2]
    ring
  · refine (fp 3).trans ?_
    show _ = 2 * (((Q : F) ^ 4)⁻¹ * p₀ - p₂)
    rw [hp, hp, hp, hp]
    norm_num [h2, hP2, hP4, hP4']
    ring
  · refine (fp 2).trans ?_
    show _ = 2 * (((Q : F) ^ 2)⁻¹ - 1) * p₁
    rw [hp, hp, hp, hp]
    norm_num [h1, h1', hP3, hP3']
    ring
  · refine (fu 1).trans ?_
    show _ = 2 * a₀
    rw [hu, hu, hu, hu]
    norm_num [s0, sm2, ha0]
    ring

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  {ρ : symmetricSubalgebra Q detForm →ₐ[F] Module.End F V} {Ψ : V →ₗ[F] (ℤ → F)}
  (hρ : ∀ x v, Ψ (ρ x v) =
    (seqRep F Q).crossedHom (ofTorus Q (x : QuantumTorus F Q detForm)) (Ψ v))

include hρ in
/-- A functional on which the generator of slope `(-4, 1)` acts as `-1` gives one which vanishes on
the relations of the filling of slope four. -/
theorem functional_eq_zero (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
    (hr : ∀ v, Ψ v ∈ LinearMap.range (combination F Q)) {L : (ℤ → F) →ₗ[F] F}
    (hL : ∀ w ∈ LinearMap.range (combination F Q),
      L ((Q : F) ^ 4 • (seqRep F Q).mono (-4) 1 w) = -L w) {r s : ℤ} (hdet : s * 4 - 1 * r = 1)
    {x : symmetricSubalgebra Q detForm}
    (hx : solidTorusClass F Q (torusGluing F Q 1 s 4 r x) = 0) (v : V) :
    L (((seqRep F Q).mono 1 0 - (seqRep F Q).mono (-1) 0) (Ψ (ρ x v))) = 0 := by
  have hM : ∀ i k, ∀ w ∈ LinearMap.range (combination F Q),
      (seqRep F Q).mono i k w ∈ LinearMap.range (combination F Q) := fun i k w hw =>
    mono_mem_range (by rwa [param_self]) i k hw
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  obtain rfl : r = 4 * s - 1 := by linarith
  refine apply_eq_zero_of_solidTorusClass_eq_zero ρ
    (L ∘ₗ ((seqRep F Q).mono 1 0 - (seqRep F Q).mono (-1) 0) ∘ₗ Ψ) (by linarith) (fun v => ?_)
    (fun v => ?_) hx v
  · have h := functional_meridian (seqRep F Q) hM hL (hr v)
    simp only [LinearMap.comp_apply, hρ, TorusRep.crossedHom_ofTorus]
    rw [h]
    simp
  · have h := functional_longitude (seqRep F Q) hM hL (hr v) (s - 1)
    rw [sub_add_cancel, show 1 - 4 * s = -(4 * s - 1) by ring,
      show 1 - 4 * (s - 1) = 4 - (4 * s - 1) by ring] at h
    simp only [LinearMap.comp_apply, hρ, TorusRep.crossedHom_ofTorus]
    rw [h]
    simp

include hρ in
/-- Every symmetrised combination is a value of an equivariant map which takes the value `u`. -/
theorem exists_apply_eq_symmetrised [CharZero F] (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
    (hs : ∀ v, (seqRep F Q).s (Ψ v) = Ψ v) (h0 : ∃ v, Ψ v = FigureEight.empty Q) {w : ℤ → F}
    (hw : w ∈ LinearMap.range (combination F Q)) : ∃ v, Ψ v = (seqRep F Q).e w := by
  have hle : LinearMap.range Ψ ≤ (seqRep F Q).lift (LinearMap.range Ψ) := by
    refine (seqRep F Q).le_lift ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hs v
    · rintro i k _ ⟨v, rfl⟩
      refine ⟨((Q ^ (i * k) : Fˣ) : F) • ρ (threaded Q detForm (i, k)) v, ?_⟩
      rw [map_smul, hρ, TorusRep.crossedHom_threaded, LinearMap.smul_apply, smul_smul,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  exact (seqRep F Q).e_mem_of_mem_lift (range_le_of_empty_mem hQ
    (fun i k w hw => (seqRep F Q).mono_mem_lift hw i k) (fun w hw => (seqRep F Q).s_mem_lift hw)
    (hle (LinearMap.mem_range.2 h0)) hw)

include hρ in
/-- **Seven independent skeins.** -/
theorem seven_le_rank [CharZero F] (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
    (hinj : Function.Injective (combination F Q)) (hs : ∀ v, (seqRep F Q).s (Ψ v) = Ψ v)
    (h0 : ∃ v, Ψ v = FigureEight.empty Q) (hr : ∀ v, Ψ v ∈ LinearMap.range (combination F Q))
    {r s : ℤ} (hdet : s * 4 - 1 * r = 1) (ε : V →ₗ[F] W)
    (hker : LinearMap.ker ε ≤ Submodule.span F {y | ∃ x v,
      solidTorusClass F Q (torusGluing F Q 1 s 4 r x) = 0 ∧ ρ x v = y}) :
    7 ≤ Module.rank F W := by
  have hq : (Q : F) ≠ 0 := Q.ne_zero
  let b : Fin 7 → ℤ → F := ![(seqRep F Q).mono 0 0 (FigureEight.empty Q),
    (seqRep F Q).mono 0 0 (extra Q), (seqRep F Q).mono 2 0 (FigureEight.empty Q),
    (seqRep F Q).mono 1 0 (unknot Q), (seqRep F Q).mono 3 0 (unknot Q),
    (seqRep F Q).mono 2 0 (unknot Q), (seqRep F Q).mono 1 0 (FigureEight.empty Q)]
  have hb : ∀ i, b i ∈ LinearMap.range (combination F Q) := fun i => by
    have h := fun i => combination_single (Q := Q) i
    fin_cases i
    exacts [⟨_, (h 0).2.1⟩, ⟨_, (h 0).2.2⟩, ⟨_, (h 2).2.1⟩, ⟨_, (h 1).1⟩, ⟨_, (h 3).1⟩, ⟨_, (h 2).1⟩,
      ⟨_, (h 1).2.1⟩]
  choose v hv using fun i => exists_apply_eq_symmetrised hρ hQ hs h0 (hb i)
  have hli : LinearIndependent F fun i => ε (v i) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have key : ∀ p₀ p₁ p₂ b₀ b₁ b₂ a₀ : F, ∑ i, g i * (![4 * b₁, -4 * (Q : F) ^ 4 * b₂,
          2 * (b₁ + (Q : F) ^ 4 * b₂ + ((Q : F) ^ 4)⁻¹ * b₀ + p₂ - p₀), 2 * (p₂ - p₀),
          2 * (((Q : F) ^ 4)⁻¹ * p₀ - p₂), 2 * (((Q : F) ^ 2)⁻¹ - 1) * p₁, 2 * a₀] :
          Fin 7 → F) i = 0 := by
      intro p₀ p₁ p₂ b₀ b₁ b₂ a₀
      obtain ⟨L, hL, hval⟩ := exists_test_functional hQ hinj p₀ p₁ p₂ b₀ b₁ b₂ a₀
      let μ : V →ₗ[F] F := L ∘ₗ ((seqRep F Q).mono 1 0 - (seqRep F Q).mono (-1) 0) ∘ₗ Ψ
      have hμ : LinearMap.ker ε ≤ LinearMap.ker μ := by
        refine hker.trans (Submodule.span_le.2 ?_)
        rintro _ ⟨x, v, hx, rfl⟩
        exact functional_eq_zero hρ hQ hr hL hdet hx v
      have h : μ (∑ i, g i • v i) = 0 := hμ (by
        rw [LinearMap.mem_ker, map_sum]
        simpa only [map_smul] using hg)
      rw [map_sum] at h
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      have h1 : μ (v i) = L (((seqRep F Q).mono 1 0 - (seqRep F Q).mono (-1) 0)
          ((seqRep F Q).e (b i))) := by
        rw [← hv]
        rfl
      rw [map_smul, smul_eq_mul, h1]
      exact congrArg (g i * ·) (hval i).symm
    have e1 := key 0 0 0 1 0 0 0
    have e2 := key 0 0 0 0 1 0 0
    have e3 := key 0 0 0 0 0 1 0
    have e4 := key 0 0 0 0 0 0 1
    have e5 := key 0 1 0 0 0 0 0
    have e6 := key 1 0 0 0 0 0 0
    have e7 := key 0 0 1 0 0 0 0
    simp [Fin.sum_univ_succ] at e1 e2 e3 e4 e5 e6 e7
    have hne : ∀ m : ℕ, m ≠ 0 → ((Q : F) ^ m)⁻¹ - 1 ≠ 0 := fun m hm h =>
      hQ m (by exact_mod_cast hm) <| Units.ext <| by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_one]
        exact inv_eq_one.1 (sub_eq_zero.1 h)
    have g0 : g 0 = 0 := by simpa [e1] using e2
    have g1 : g 1 = 0 := by simpa [e1, hq] using e3
    have g5 : g 5 = 0 := e5.resolve_right (hne 2 two_ne_zero)
    have g4 : g 4 = 0 := by
      refine (mul_eq_zero.1 (?_ : g 4 * (((Q : F) ^ 4)⁻¹ - 1) = 0)).resolve_right
        (hne 4 four_ne_zero)
      linear_combination (1 / 2 : F) * e6 + (1 / 2 : F) * e7
    have g3 : g 3 = 0 := by simpa [e1, g4] using e7
    intro i
    fin_cases i
    exacts [g0, g1, e1, g3, g4, g5, e4]
  simpa using hli.cardinal_lift_le_rank

end FurtherProofs.SkeinFloer
