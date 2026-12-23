/-
Conjugate principal images come from conjugate Fuchsian homomorphisms.
-/
import Canon.Lemmas.FurtherTheory.PrincipalEmbedding
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Positive
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The principal embedding separates Fuchsian homomorphisms

An element of `GL_m(ℝ)` that conjugates the principal image of a hyperbolic diagonal matrix to
that of another is diagonal, as the eigenvalues are ordered by their absolute values; if it also
carries the image of a matrix moving the first axis into the image, its entries are in geometric
progression, so it lies in the image up to a scalar.  Hence two cocompact torsion-free Fuchsian
homomorphisms with conjugate principal images are conjugate in `PGL₂(ℝ)`.

## Main statements

* `FurtherTheory.exists_principalHom_eq_of_conj`: the conjugating element lies in the image.
* `FurtherTheory.exists_conj_of_fuchsianLift_conj`: the Fuchsian homomorphisms are conjugate.
-/

open scoped MatrixGroups LinearAlgebra.Projectivization Polynomial
open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller GarsideBaxter.Anosov

noncomputable section

namespace FurtherTheory

variable {n : ℕ}

/-- The first column of the principal image. -/
theorem principalHom_column_zero (g : GL (Fin 2) ℝ) (i : Fin (n + 2)) :
    (principalHom (n + 2) g).val i 0 =
      (n + 1).choose i * g.val 0 0 ^ (n + 1 - (i : ℕ)) * g.val 1 0 ^ (i : ℕ) := by
  rw [principalHom_entry]
  have h : columnForm g.val 0 = (Polynomial.X + Polynomial.C (g.val 0 0)).comp
      (Polynomial.C (g.val 1 0) * Polynomial.X) := by
    simp [columnForm, add_comm]
  simp only [Fin.val_zero, tsub_zero, pow_zero, mul_one, h, ← Polynomial.pow_comp,
    Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_X_add_C_pow]
  simp only [show n + 2 - 1 = n + 1 from rfl]
  ring

/-- The principal image of a diagonal matrix. -/
theorem principalHom_diag (g : GL (Fin 2) ℝ) (h01 : g.val 0 1 = 0) (h10 : g.val 1 0 = 0)
    (i j : Fin (n + 2)) :
    (principalHom (n + 2) g).val i j =
      if i = j then g.val 0 0 ^ (n + 1 - (i : ℕ)) * g.val 1 1 ^ (i : ℕ) else 0 := by
  rw [principalHom_entry]
  simp [columnForm, h01, h10, ← map_pow, mul_pow, ← mul_assoc, ← map_mul,
    Fin.ext_iff]
  split_ifs with h
  · simp [h]
  · rfl

/-- A matrix conjugating the principal image of `diag (l, l⁻¹)` to a multiple of that of
`diag (l', l'⁻¹)`, with `|l|, |l'| > 1`, is diagonal. -/
theorem isDiag_of_conj {g : GL (Fin (n + 2)) ℝ} {D D' : GL (Fin 2) ℝ} {l l' t : ℝ}
    (hl : 1 < |l|) (hl' : 1 < |l'|) (hD : D.val = !![l, 0; 0, 1 / l])
    (hD' : D'.val = !![l', 0; 0, 1 / l'])
    (h : g.val * (principalHom (n + 2) D).val = t • ((principalHom (n + 2) D').val * g.val))
    {i j : Fin (n + 2)} (hij : i ≠ j) : g.val i j = 0 := by
  have hlog := Real.log_pos hl
  have hlog' := Real.log_pos hl'
  have hl0 : l ≠ 0 := fun h => by simp [h] at hl; linarith
  have hl0' : l' ≠ 0 := fun h => by simp [h] at hl'; linarith
  -- A non-zero entry matches a weight of the first matrix with one of the second.
  have key : ∀ a b : Fin (n + 2), g.val a b ≠ 0 →
      ((n + 1 - (b : ℕ) : ℕ) - ((b : ℕ) : ℝ)) * Real.log |l| =
        Real.log |t| + ((n + 1 - (a : ℕ) : ℕ) - ((a : ℕ) : ℝ)) * Real.log |l'| := by
    intro a b hab
    have e := congrFun (congrFun h a) b
    have h1 : (g.val * (principalHom (n + 2) D).val) a b =
        g.val a b * (l ^ (n + 1 - (b : ℕ)) * (1 / l) ^ (b : ℕ)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single b]
      · simp [principalHom_diag D (by simp [hD]) (by simp [hD]), hD]
      · intro c _ hc
        simp [principalHom_diag D (by simp [hD]) (by simp [hD]), hc]
      · simp
    have h2 : ((principalHom (n + 2) D').val * g.val) a b =
        (l' ^ (n + 1 - (a : ℕ)) * (1 / l') ^ (a : ℕ)) * g.val a b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [principalHom_diag D' (by simp [hD']) (by simp [hD']), hD']
      · intro c _ hc
        simp [principalHom_diag D' (by simp [hD']) (by simp [hD']), Ne.symm hc]
      · simp
    rw [Matrix.smul_apply, smul_eq_mul, h1, h2, mul_comm (g.val a b), ← mul_assoc t] at e
    have e' := mul_right_cancel₀ hab e
    have ht : t ≠ 0 := fun ht => by simp [ht, hl0] at e'
    have := congrArg (fun x => Real.log |x|) e'
    simp only [abs_mul, abs_pow, abs_div, abs_one] at this
    rw [Real.log_mul (abs_ne_zero.2 ht)
      (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.2 hl0'))
        (pow_ne_zero _ (div_ne_zero one_ne_zero (abs_ne_zero.2 hl0')))),
      Real.log_mul (pow_ne_zero _ (abs_ne_zero.2 hl0))
        (pow_ne_zero _ (div_ne_zero one_ne_zero (abs_ne_zero.2 hl0))),
      Real.log_mul (pow_ne_zero _ (abs_ne_zero.2 hl0'))
        (pow_ne_zero _ (div_ne_zero one_ne_zero (abs_ne_zero.2 hl0')))] at this
    simp only [Real.log_pow, one_div, Real.log_inv] at this
    linarith
  have hsum : ∀ a : Fin (n + 2), ((n + 1 - (a : ℕ) : ℕ) : ℝ) + ((a : ℕ) : ℝ) = n + 1 := fun a => by
    have : (n + 1 - (a : ℕ)) + (a : ℕ) = n + 1 := by omega
    exact_mod_cast this
  have huniq : ∀ a a' b, g.val a b ≠ 0 → g.val a' b ≠ 0 → a = a' := fun a a' b ha ha' => by
    have e := (key a b ha).symm.trans (key a' b ha')
    have e' := mul_right_cancel₀ hlog'.ne' (add_left_cancel e)
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith [hsum a, hsum a']))
  have hex : ∀ b, ∃ a, g.val a b ≠ 0 := fun b => by
    by_contra hc
    push Not at hc
    have := congrFun (congrFun g.inv_val b) b
    simp [Matrix.mul_apply, hc] at this
  choose f hf using hex
  have hf' : StrictMono f := fun b b' hbb => by
    have e := key _ _ (hf b)
    have e' := key _ _ (hf b')
    have hr : ((b : ℕ) : ℝ) < (b' : ℕ) := by exact_mod_cast hbb
    show (f b : ℕ) < (f b' : ℕ)
    have := hsum b; have := hsum b'; have := hsum (f b); have := hsum (f b')
    by_contra hle
    have hr' : ((f b' : ℕ) : ℝ) ≤ (f b : ℕ) := by exact_mod_cast not_lt.1 hle
    nlinarith
  have hid : f = id := by
    refine (hf'.range_inj strictMono_id).1 ?_
    rw [Set.range_id]
    exact (Finite.injective_iff_surjective.1 hf'.injective).range_eq
  by_contra hg
  refine hij (huniq i j j hg ?_)
  simpa [hid] using hf j

/-- A diagonal matrix that carries the image of a matrix moving the first axis into the image has
entries in geometric progression, so it is in the image up to a scalar. -/
theorem exists_principalHom_eq_of_conj {g : GL (Fin (n + 2)) ℝ}
    (hg : ∀ i j, i ≠ j → g.val i j = 0) {A A' : GL (Fin 2) ℝ} {t : ℝ}
    (ha : A.val 0 0 ≠ 0) (hc : A.val 1 0 ≠ 0)
    (h : g.val * (principalHom (n + 2) A).val = t • ((principalHom (n + 2) A').val * g.val)) :
    ∃ (k : GL (Fin 2) ℝ) (u : ℝˣ),
      g = principalHom (n + 2) k * GeneralLinearGroup.scalar (Fin (n + 2)) u := by
  set a := A.val 0 0 with ha'
  set c := A.val 1 0 with hc'
  set a' := A'.val 0 0
  set c' := A'.val 1 0
  set d : Fin (n + 2) → ℝ := fun i => g.val i i
  have hgd : g.val = Matrix.diagonal d := Matrix.ext fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [d]
    · simp [hij, hg i j hij]
  have hd : ∀ i, d i ≠ 0 := fun i hi => by
    have := congrFun (congrFun g.inv_val i) i
    simp [hgd, hi] at this
  -- the first column
  have key : ∀ i : Fin (n + 2), d i * (a ^ (n + 1 - (i : ℕ)) * c ^ (i : ℕ)) =
      t * d 0 * (a' ^ (n + 1 - (i : ℕ)) * c' ^ (i : ℕ)) := fun i => by
    have e := congrFun (congrFun h i) 0
    rw [hgd, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, principalHom_column_zero,
      principalHom_column_zero, smul_eq_mul] at e
    have hch : ((n + 1).choose i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    refine mul_left_cancel₀ hch ?_
    linear_combination e
  have hN : a ^ (n + 1) = t * a' ^ (n + 1) := by
    refine mul_left_cancel₀ (hd 0) ?_
    have := key 0
    simp at this
    linear_combination this
  have ha0 : a' ≠ 0 := fun e => ha (pow_eq_zero_iff (n := n + 1) (by omega) |>.1 (by simp [hN, e]))
  have hgeom : ∀ i : Fin (n + 2),
      d i * (c * a') ^ (i : ℕ) = d 0 * (a * c') ^ (i : ℕ) := fun i => by
    refine mul_left_cancel₀ (pow_ne_zero (n + 1 - (i : ℕ)) ha) ?_
    have hi : (n + 1 - (i : ℕ)) + (i : ℕ) = n + 1 := by omega
    have e' : a' ^ (n + 1 - (i : ℕ)) * a' ^ (i : ℕ) = a' ^ (n + 1) := by rw [← pow_add, hi]
    have e'' : a ^ (n + 1 - (i : ℕ)) * a ^ (i : ℕ) = a ^ (n + 1) := by rw [← pow_add, hi]
    rw [mul_pow, mul_pow]
    linear_combination (a' ^ (i : ℕ)) * key i + (d 0 * t * c' ^ (i : ℕ)) * e' -
      (d 0 * c' ^ (i : ℕ)) * hN - (d 0 * c' ^ (i : ℕ)) * e''
  set b := a * c' / (c * a')
  have hb : b ≠ 0 := fun e => by
    have h1 := hgeom 1
    rcases div_eq_zero_iff.1 e with e | e
    · simp [e, hd, hc, ha0] at h1
    · exact mul_ne_zero hc ha0 e
  set k : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, b] (by simp [det_fin_two, hb])
  have hk : k.val = !![1, 0; 0, b] := rfl
  refine ⟨k, Units.mk0 (d 0) (hd 0), Units.ext ?_⟩
  rw [Units.val_mul, hgd, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j
  rw [Matrix.mul_diagonal, principalHom_diag k (by simp [hk]) (by simp [hk])]
  rcases eq_or_ne i j with rfl | hij
  · simp [hk, b, div_pow]
    field_simp [mul_ne_zero hc ha0]
    linear_combination hgeom i
  · simp [hij]

variable {Γ : Type*} [Group Γ]

/-- An element of a cocompact torsion-free Fuchsian group that moves a given fixed point of
another. -/
theorem exists_moving {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) {γ : Γ} (hγ : γ ≠ 1) {x : ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsAttracting ρ₀ γ x) :
    ∃ (η : Γ) (N : SL(2, ℝ)), η ≠ 1 ∧ (N : PSL(2, ℝ)) = ρ₀ η ∧ N • x ≠ x := by
  obtain ⟨M, a, b, y, hM, ha, hb, hy, hMa, -, hya, hyb, -⟩ :=
    exists_axis_of_ne_one h₀ hC hcov htf hγ
  obtain rfl := hx.unique ha
  obtain ⟨η, hη, hηy⟩ := hy
  obtain ⟨P, N, l, -, hN, -, hp, hq⟩ := exists_axis_frame h₀ hC hcov htf hη
  refine ⟨η, N, hη, hN, fun hfix => ?_⟩
  rcases eq_or_eq_of_smul_eq hp hq hN hfix with h | h
  · exact hya ((IsAttracting.unique hηy hp).trans h.symm)
  · have hMy : M • y = y := by
      rw [IsAttracting.unique hηy hp]
      exact hq.smul_eq_of_smul_eq h₀ hC hcov (by rwa [inv_inv]) hM (h ▸ hMa)
    rcases eq_or_eq_of_smul_eq ha hb hM hMy with h' | h'
    exacts [hya h', hyb h']

/-- In a frame a matrix fixes the point at infinity exactly when it is upper triangular. -/
theorem smul_frameInfty_eq {P N : SL(2, ℝ)} (h : (P⁻¹ * N * P).1 1 0 = 0) :
    N • frameInfty P = frameInfty P := by
  have hfix : (P⁻¹ * N * P) • slopeInfty = slopeInfty := by
    rw [slopeInfty, smul_mk_eq, Projectivization.mk_eq_mk_iff']
    refine ⟨(P⁻¹ * N * P).1 0 0, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simpa using h.symm
  have := congrArg (P • ·) hfix
  simpa [frameInfty, smul_smul, mul_assoc] using this

/-- Equal projective classes of matrices are proportional. -/
theorem exists_smul_of_conj {m : ℕ} {g X Y : GL (Fin m) ℝ}
    (h : (g : RealPGL m) * X * (g : RealPGL m)⁻¹ = Y) :
    ∃ t : ℝ, g.val * X.val = t • (Y.val * g.val) := by
  rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨((u⁻¹ : ℝˣ) : ℝ), ?_⟩
  have e : Y * g = g * X * GeneralLinearGroup.scalar (Fin m) u := by
    rw [hu, mul_inv_cancel_left]
  rw [← Units.val_mul Y g, e, Units.val_mul, GeneralLinearGroup.coe_scalar, Units.val_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.scalar_apply, Matrix.mul_diagonal, smul_eq_mul]
  rw [mul_left_comm, Units.inv_mul, mul_one]

/-- **Conjugate principal images come from conjugate Fuchsian homomorphisms.** -/
theorem exists_conj_of_fuchsianLift_conj {m : ℕ} (hm : 2 ≤ m) {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)}
    {C C' : Set SL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (h₁ : IsDiscreteFaithful ρ₁) (hC' : IsCompact C')
    (hcov' : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₁ γ ∧ M⁻¹ * e ∈ C')
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) [Nontrivial Γ]
    (hinj : Function.Injective (fuchsianLift m (MonoidHom.id (RealPGL 2))))
    (g : RealPGL m) (h : ∀ γ, fuchsianLift m (pslToPGL.comp ρ₁) γ =
      g * fuchsianLift m (pslToPGL.comp ρ₀) γ * g⁻¹) :
    ∃ x : RealPGL 2, ∀ γ, pslToPGL (ρ₁ γ) = x * pslToPGL (ρ₀ γ) * x⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  set L : SL(2, ℝ) →* GL (Fin 2) ℝ := SpecialLinearGroup.toGL
  set Φ : GL (Fin 2) ℝ →* GL (Fin (n + 2)) ℝ := principalHom (n + 2)
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  obtain ⟨P, M, l, hl, hM, hD, hp, -⟩ := exists_axis_frame h₀ hC hcov htf hγ
  obtain ⟨Q, M', l', hl', hM', hD', -, -⟩ := exists_axis_frame h₁ hC' hcov' htf hγ
  set g' : GL (Fin (n + 2)) ℝ := (Φ (L Q))⁻¹ * g * Φ (L P)
  have hrel : ∀ (δ : Γ) (N N' : SL(2, ℝ)), (N : PSL(2, ℝ)) = ρ₀ δ → (N' : PSL(2, ℝ)) = ρ₁ δ →
      ∃ t : ℝ, g'.val * (Φ (L (P⁻¹ * N * P))).val =
        t • ((Φ (L (Q⁻¹ * N' * Q))).val * g'.val) := by
    intro δ N N' hN hN'
    refine exists_smul_of_conj ?_
    have e : ((Φ (L N') : GL (Fin (n + 2)) ℝ) : RealPGL (n + 2)) =
        (g : RealPGL (n + 2)) * (Φ (L N) : GL (Fin (n + 2)) ℝ) * (g : RealPGL (n + 2))⁻¹ := by
      have := h δ
      change fuchsianLift (n + 2) (MonoidHom.id (RealPGL 2)) (pslToPGL (ρ₁ δ)) =
        _ * fuchsianLift (n + 2) (MonoidHom.id (RealPGL 2)) (pslToPGL (ρ₀ δ)) * _ at this
      rw [← hN, ← hN'] at this
      exact this
    simp only [g', map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, e]
    group
  obtain ⟨N, N', η, hN, hN', ha, hc⟩ : ∃ (N N' : SL(2, ℝ)) (η : Γ), (N : PSL(2, ℝ)) = ρ₀ η ∧
      (N' : PSL(2, ℝ)) = ρ₁ η ∧ (P⁻¹ * N * P).1 0 0 ≠ 0 ∧ (P⁻¹ * N * P).1 1 0 ≠ 0 := by
    obtain ⟨η, N, hη, hN, hmove⟩ := exists_moving h₀ hC hcov htf hγ hp
    have hc : (P⁻¹ * N * P).1 1 0 ≠ 0 := fun e => hmove (smul_frameInfty_eq e)
    by_cases ha : (P⁻¹ * N * P).1 0 0 = 0
    · obtain ⟨N', hN'⟩ := QuotientGroup.mk_surjective (ρ₁ (η * η))
      refine ⟨N * N, N', η * η, by rw [map_mul, ← hN]; rfl, hN', ?_⟩
      have htr := two_lt_abs_trace h₀ hC hcov htf hη hN
      have hconj : (P⁻¹ * N * P).1.trace = N.1.trace := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
        simp
      rw [← hconj, Matrix.trace_fin_two, ha, zero_add] at htr
      have hdet := (P⁻¹ * N * P).2
      rw [Matrix.det_fin_two, ha, zero_mul, zero_sub] at hdet
      have hsq : P⁻¹ * (N * N) * P = (P⁻¹ * N * P) * (P⁻¹ * N * P) := by
        group
      rw [hsq, Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, zero_add, mul_zero]
      refine ⟨fun e => by linarith, mul_ne_zero (fun e => ?_) hc⟩
      rw [e, abs_zero] at htr
      linarith
    · obtain ⟨N', hN'⟩ := QuotientGroup.mk_surjective (ρ₁ η)
      exact ⟨N, N', η, hN, hN', ha, hc⟩
  obtain ⟨t, ht⟩ := hrel γ M M' hM hM'
  obtain ⟨s, hs⟩ := hrel η N N' hN hN'
  obtain ⟨k, u, hk⟩ := exists_principalHom_eq_of_conj
    (fun i j hij => isDiag_of_conj hl hl' hD hD' ht hij) ha hc hs
  refine ⟨((L Q * k * (L P)⁻¹ : GL (Fin 2) ℝ) : RealPGL 2), fun δ => hinj ?_⟩
  have hg : (g : RealPGL (n + 2)) = fuchsianLift (n + 2) (MonoidHom.id (RealPGL 2))
      ((L Q * k * (L P)⁻¹ : GL (Fin 2) ℝ) : RealPGL 2) := by
    have hu : (GeneralLinearGroup.scalar (Fin (n + 2)) u : GL (Fin (n + 2)) ℝ) ∈
        Subgroup.center (GL (Fin (n + 2)) ℝ) := by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨_, rfl⟩
    have e : g = Φ (L Q) * g' * (Φ (L P))⁻¹ := by simp only [g']; group
    show _ = ((Φ (L Q * k * (L P)⁻¹) : GL (Fin (n + 2)) ℝ) : RealPGL (n + 2))
    rw [e, hk]
    simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      (QuotientGroup.eq_one_iff _).2 hu, mul_one]
    rfl
  have := h δ
  rw [hg] at this
  simp only [map_mul, map_inv]
  exact this

end FurtherTheory
