/-
The density of the endpoints of closed geodesics of a cocompact group.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The endpoints of closed geodesics of a cocompact group are dense

Let `ρ₀ : Γ → PSL₂(ℝ)` be cocompact: a compact set of `SL₂(ℝ)` meets every coset of the lifts of its
image.  Then some element is hyperbolic, and the translates of its two fixed points come as close
as wanted to every point of the absolute.

## Main statements

* `GarsideBaxter.Anosov.exists_endpoint_near`: density, read in a frame `e`.
* `GarsideBaxter.Anosov.exists_endpoint_slope`: an endpoint in a given interval of a given frame.
-/

open Matrix FockGoncharov Projectivization Filter Topology
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.Anosov

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)}

/-- The diagonal element of `SL₂(ℝ)` that stretches the slope of a line sixteen times. -/
noncomputable def stretch : SL(2, ℝ) :=
  ⟨!![4, 0; 0, 1 / 4], by simp [Matrix.det_fin_two_of]⟩

/-- The powers of the stretching element. -/
theorem coe_stretch_pow (n : ℕ) :
    ((stretch ^ n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![4 ^ n, 0; 0, (1 / 4) ^ n] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    simp [stretch, pow_succ]

/-- An element of `SL₂(ℝ)` sends non-zero vectors to non-zero vectors. -/
theorem mulVec_ne_zero (M : SL(2, ℝ)) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v ≠ 0 := fun h =>
  hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [M.2]; exact one_ne_zero) h)

/-- The action of `SL₂(ℝ)` on a line is that on a vector spanning it. -/
theorem smul_mk_eq (M : SL(2, ℝ)) (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    M • mk ℝ v hv = mk ℝ ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (mulVec_ne_zero M hv) :=
  rfl

/-- Proportional vectors span the same line. -/
theorem mk_eq_of_eq_smul {v w : Fin 2 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) (c : ℝ) (h : v = c • w) :
    mk ℝ v hv = mk ℝ w hw :=
  (mk_eq_mk_iff' ℝ v w hv hw).2 ⟨c, h.symm⟩

/-- The endpoints are moved to endpoints by the lifts of the image. -/
theorem smul_mem_endpoints {δ : Γ} {N : SL(2, ℝ)} (hN : (N : PSL(2, ℝ)) = ρ₀ δ)
    {x : ℙ ℝ (Fin 2 → ℝ)} (hx : x ∈ geodesicEndpoints ρ₀) : N • x ∈ geodesicEndpoints ρ₀ := by
  obtain ⟨γ, hγ, M, lam, v, hv, hM, hlam, hMv, rfl⟩ := hx
  refine ⟨δ * γ * δ⁻¹, fun h => hγ (conj_eq_one_iff.1 h), N * M * N⁻¹, lam, _,
    mulVec_ne_zero N hv, ?_, hlam, ?_, (smul_mk_eq N v hv).symm⟩
  · rw [map_mul, map_mul, map_inv, ← hN, ← hM]
    rfl
  · rw [Matrix.mulVec_mulVec, show ((N * M * N⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        (N : Matrix (Fin 2) (Fin 2) ℝ) = (N : Matrix (Fin 2) (Fin 2) ℝ) *
          (M : Matrix (Fin 2) (Fin 2) ℝ) from
        congrArg Subtype.val (inv_mul_cancel_right (N * M) N),
      ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]

/-- An element of trace above `2` has an attracting fixed line, an endpoint. -/
theorem exists_attracting {γ : Γ} {M : SL(2, ℝ)} (hM : (M : PSL(2, ℝ)) = ρ₀ γ)
    (ht : 2 < (M : Matrix (Fin 2) (Fin 2) ℝ).trace) :
    ∃ (lam : ℝ) (v : Fin 2 → ℝ) (hv : v ≠ 0), 1 < lam ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = lam • v ∧ mk ℝ v hv ∈ geodesicEndpoints ρ₀ := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) with hA
  set s := Real.sqrt (A.trace ^ 2 - 4)
  have hs : s ^ 2 = A.trace ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set lam := (A.trace + s) / 2 with hlam
  have h1 : 1 < lam := by
    have := Real.sqrt_nonneg (A.trace ^ 2 - 4)
    simp only [hlam]
    linarith
  have hdet : (A - lam • 1).det = 0 := by
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact M.2
    rw [Matrix.trace_fin_two] at hs hlam
    simp [Matrix.det_fin_two, hlam]
    linear_combination hd + hs / 4
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
  refine ⟨lam, v, hv, h1, hMv, γ, ?_, M, lam, v, hv, hM, by rwa [abs_of_pos (by linarith)], hMv,
    rfl⟩
  rintro rfl
  rw [map_one] at hM
  obtain ⟨r, hr, hz⟩ :=
    Matrix.SpecialLinearGroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff M).1 hM)
  rcases (sq_eq_one_iff (a := r)).1 (by simpa using hr) with rfl | rfl
  · simp [hA, ← hz] at ht
  · simp [hA, ← hz] at ht
    linarith

variable {C : Set SL(2, ℝ)}

/-- A cocompact image has two distinct endpoints. -/
theorem exists_pair_endpoints (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C) :
    ∃ (v v' : Fin 2 → ℝ) (hv : v ≠ 0) (hv' : v' ≠ 0), mk ℝ v hv ≠ mk ℝ v' hv' ∧
      mk ℝ v hv ∈ geodesicEndpoints ρ₀ ∧ mk ℝ v' hv' ∈ geodesicEndpoints ρ₀ := by
  choose γ M hM hMC using fun n : ℕ => hcov (stretch ^ n)
  set c : ℕ → SL(2, ℝ) := fun n => (M n)⁻¹ * stretch ^ n
  obtain ⟨c₀, -, hc₀⟩ := hC.exists_mapClusterPt (f := atTop) (u := c)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hMC)))
  have hmul : Continuous fun p : SL(2, ℝ) × SL(2, ℝ) => p.1⁻¹ * p.2 := by fun_prop
  have hcont : Continuous fun p : SL(2, ℝ) × SL(2, ℝ) =>
      ((p.1⁻¹ * p.2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) :=
    continuous_subtype_val.comp hmul
  set O : Set (Matrix (Fin 2) (Fin 2) ℝ) := {A | 1 / 2 < A 0 0 ∧ -2 < A 1 1}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const (continuous_apply_apply 0 0)).inter
      (isOpen_lt continuous_const (continuous_apply_apply 1 1))
  have hmem : (c₀, c₀) ∈ (fun p : SL(2, ℝ) × SL(2, ℝ) =>
      ((p.1⁻¹ * p.2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) ⁻¹' O := by
    simp only [Set.mem_preimage, inv_mul_cancel, O, Set.mem_ofPred_eq,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
    norm_num
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 ((hO.preimage hcont).mem_nhds hmem)
  have hfreq := mapClusterPt_iff_frequently.1 hc₀ _ (inter_mem hU₁ hU₂)
  obtain ⟨j, hj⟩ := hfreq.exists
  obtain ⟨k, hjk, hk⟩ := frequently_atTop.1 hfreq (j + 2)
  obtain ⟨h00, h11⟩ := hU (Set.mk_mem_prod hk.1 hj.2)
  set g : SL(2, ℝ) := M k * (M j)⁻¹ with hg
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  have hg' : g = stretch ^ j * (stretch ^ d * ((c (j + d))⁻¹ * c j)) * (stretch ^ j)⁻¹ := by
    simp [hg, c, pow_add, mul_assoc]
  have htr : 2 < (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [hg', Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left, Matrix.SpecialLinearGroup.coe_mul,
      coe_stretch_pow, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
    have h16 : (16 : ℝ) ≤ 4 ^ d := by
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    have hlt : ((1 : ℝ) / 4) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp : (0 : ℝ) < ((1 : ℝ) / 4) ^ d := by positivity
    nlinarith
  have hgγ : (g : PSL(2, ℝ)) = ρ₀ (γ (j + d) * (γ j)⁻¹) := by
    rw [map_mul, map_inv, ← hM, ← hM]
    rfl
  have htr' : 2 < ((g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    rw [Matrix.trace_fin_two] at htr
    simpa [add_comm] using htr
  obtain ⟨lam, v, hv, h1, hgv, hx⟩ := exists_attracting hgγ htr
  obtain ⟨lam', v', hv', h1', hgv', hy⟩ :=
    exists_attracting (γ := (γ (j + d) * (γ j)⁻¹)⁻¹) (M := g⁻¹)
      (by rw [map_inv, ← hgγ]; rfl) htr'
  refine ⟨v, v', hv, hv', fun h => ?_, hx, hy⟩
  obtain ⟨r, hr⟩ := (mk_eq_mk_iff' ℝ v v' hv hv').1 h
  have : (lam' * lam) • v = v := by
    conv_rhs => rw [show v = ((g⁻¹ * g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v by simp,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_smul, ← hr,
      Matrix.mulVec_smul, hgv']
    rw [← hr, smul_smul, smul_smul, smul_smul]
    ring_nf
  have := smul_left_injective ℝ hv (this.trans (one_smul ℝ v).symm)
  nlinarith

/-- **The endpoints are dense**, seen from any frame. -/
theorem exists_endpoint_near (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (e : SL(2, ℝ)) (R : ℝ) :
    ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0), mk ℝ v hv ∈ geodesicEndpoints ρ₀ ∧
      R * |(((e⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1| <
        |(((e⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0| := by
  obtain ⟨v, v', hv, hv', hne, hx, hy⟩ := exists_pair_endpoints hC hcov
  let w : (Fin 2 → ℝ) → SL(2, ℝ) → Fin 2 → ℝ := fun u c =>
    ((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u
  have hinv : Continuous fun c : SL(2, ℝ) => c⁻¹ := continuous_inv
  have hwc : ∀ u i, Continuous fun c => w u c i := fun u i =>
    (continuous_apply i).comp ((continuous_subtype_val.comp hinv).matrix_mulVec continuous_const)
  have hCne : C.Nonempty := ⟨_, (hcov 1).choose_spec.choose_spec.2⟩
  obtain ⟨cm, hcm, hmin⟩ := hC.exists_isMinOn hCne
    ((((hwc v 0).abs).add ((hwc v' 0).abs)).continuousOn)
  have hδ : 0 < |w v cm 0| + |w v' cm 0| := by
    refine (add_nonneg (abs_nonneg _) (abs_nonneg _)).lt_of_ne fun h => hne ?_
    obtain ⟨h1, h2⟩ : w v cm 0 = 0 ∧ w v' cm 0 = 0 := by
      constructor <;> refine abs_eq_zero.1 ?_ <;>
        linarith [abs_nonneg (w v cm 0), abs_nonneg (w v' cm 0)]
    have h1' : w v cm 1 ≠ 0 := fun h => mulVec_ne_zero cm⁻¹ hv (funext fun i => by
      fin_cases i; exacts [h1, h])
    have h2' : w v' cm 1 ≠ 0 := fun h => mulVec_ne_zero cm⁻¹ hv' (funext fun i => by
      fin_cases i; exacts [h2, h])
    refine MulAction.injective cm⁻¹ ?_
    change cm⁻¹ • _ = cm⁻¹ • _
    rw [smul_mk_eq, smul_mk_eq]
    refine mk_eq_of_eq_smul _ _ (w v cm 1 / w v' cm 1) (funext fun i => ?_)
    fin_cases i
    · change w v cm 0 = _ * w v' cm 0
      rw [h1, h2, mul_zero]
    · change w v cm 1 = _ * w v' cm 1
      rw [div_mul_cancel₀ _ h2']
  obtain ⟨K, hK⟩ := hC.exists_bound_of_continuousOn
    (((hwc v 1).abs).add ((hwc v' 1).abs)).continuousOn
  set δ := |w v cm 0| + |w v' cm 0|
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * |R| * K / δ) (show (1 : ℝ) < 16 by norm_num)
  obtain ⟨γ, M, hM, hMC⟩ := hcov (e * stretch ^ n)
  set c := M⁻¹ * (e * stretch ^ n) with hc
  have hcoord : ∀ u i, (((e⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      ((M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ u)) i = ![4 ^ n * w u c 0, (1 / 4) ^ n * w u c 1] i := by
    intro u i
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      show e⁻¹ * M = stretch ^ n * c⁻¹ by simp [hc, mul_assoc], Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, coe_stretch_pow]
    fin_cases i <;> simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hKc : |w v c 1| + |w v' c 1| ≤ K := (le_abs_self _).trans (hK c hMC)
  have key : ∀ u (hu : u ≠ 0), mk ℝ u hu ∈ geodesicEndpoints ρ₀ → δ / 2 ≤ |w u c 0| →
      |w u c 1| ≤ K → ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0), mk ℝ v hv ∈ geodesicEndpoints ρ₀ ∧
        R * |(((e⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1| <
          |(((e⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0| := fun u hu hmem hu0 hu1 => by
    refine ⟨_, mulVec_ne_zero M hu, smul_mk_eq M u hu ▸ smul_mem_endpoints hM hmem, ?_⟩
    rw [hcoord, hcoord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_mul, abs_pow]
    norm_num [abs_of_pos]
    rw [div_lt_iff₀ hδ] at hn
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    have h16 : (16 : ℝ) ^ n = 4 ^ n * 4 ^ n := by rw [← mul_pow]; norm_num
    calc R * ((1 / 4) ^ n * |w u c 1|) ≤ |R| * ((1 / 4) ^ n * K) :=
          mul_le_mul (le_abs_self R) (by gcongr) (by positivity) (abs_nonneg R)
      _ = |R| * K / 4 ^ n := by rw [one_div, inv_pow]; ring
      _ < 4 ^ n * (δ / 2) := by rw [div_lt_iff₀ h4]; nlinarith
      _ ≤ 4 ^ n * |w u c 0| := by gcongr
  have hsum : δ ≤ |w v c 0| + |w v' c 0| := hmin hMC
  rcases le_total (|w v' c 0|) (|w v c 0|) with h | h
  · exact key v hv hx (by linarith) (by linarith [abs_nonneg (w v' c 1)])
  · exact key v' hv' hy (by linarith) (by linarith [abs_nonneg (w v c 1)])

/-- **An endpoint in every interval**: in every frame some endpoint has its slope in a given open
interval. -/
theorem exists_endpoint_slope (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (c : SL(2, ℝ)) {lo hi : ℝ} (h : lo < hi) :
    ∃ (v : Fin 2 → ℝ) (hv : v ≠ 0), mk ℝ v hv ∈ geodesicEndpoints ρ₀ ∧
      (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 ≠ 0 ∧
      (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 /
        (((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 ∈ Set.Ioo lo hi := by
  let T : SL(2, ℝ) := ⟨!![(lo + hi) / 2, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩
  obtain ⟨v, hv, hmem, hlt⟩ := exists_endpoint_near hC hcov (c * T) (3 / (hi - lo))
  have hpos : 0 < 3 / (hi - lo) := div_pos three_pos (sub_pos.2 h)
  set w := (((c * T)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
  have hw0 : w 0 ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hlt
    nlinarith [abs_nonneg (w 1)]
  have hc : ((c⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v =
      ![(lo + hi) / 2 * w 0 - w 1, w 0] := by
    rw [show (c⁻¹ : SL(2, ℝ)) = T * (c * T)⁻¹ by simp, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec]
    ext i
    fin_cases i
    · simp [T, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [T, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨v, hv, hmem, by rw [hc]; simpa using hw0, ?_⟩
  have hq : |w 1 / w 0| < (hi - lo) / 3 := by
    rw [abs_div, div_lt_iff₀ (abs_pos.2 hw0)]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 h)] at hlt
    linarith
  rw [abs_lt] at hq
  simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [sub_div, mul_div_assoc, div_self hw0, mul_one]
  constructor <;> linarith

end GarsideBaxter.Anosov
