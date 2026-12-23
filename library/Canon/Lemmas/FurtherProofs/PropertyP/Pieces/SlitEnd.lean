/-
The end of a slit sum is a half cylinder over a three-torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.SurfaceEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitSum
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusEnd

/-!
# The end of a slit sum

Let a piece be cut along the points where a complex function `h` is positive or zero, and glued
again so that two points are exchanged when one goes through this slit.  If `h` is zero on two tori
which are exchanged, the new piece has an end there.  Around the end it is the product of a torus
and a punctured disc with a coordinate `w`, and `w ^ 2` is the value of `h`.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsZeroTube κ T h V δ A Ψ`: coordinates around the two tori.
* `FurtherProofs.PropertyP.Piece.slitTube`: the coordinates of the end.

## Main results

* `FurtherProofs.PropertyP.Piece.IsSlitSum.mfderiv_slitTube`: the coordinate fields in the frame.
* `FurtherProofs.PropertyP.Piece.IsSlitSum.isTorusTube_slitTube`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The coordinate around the end -/

/-- The coordinate around the end. -/
def slitRoot (δ : ℝ) (p : ℝ × (Fin 3 → ℝ)) : ℂ := √δ * exp (-p.1 - 2 * Real.pi * p.2 2 * I)

/-- The coordinates of the torus and the square of the coordinate around the end. -/
def slitSquare (δ : ℝ) (p : ℝ × (Fin 3 → ℝ)) : (Fin 2 → ℝ) × ℂ :=
  (fun i => p.2 i.castSucc, slitRoot δ p ^ 2)

/-- The derivative of the square in the coordinates. -/
def slitMatrix (z : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-2 * z.re, -2 * z.im, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1;
    4 * Real.pi * z.im, -4 * Real.pi * z.re, 0, 0]

theorem det_slitMatrix (z : ℂ) : (slitMatrix z).det = 8 * Real.pi * (z.re ^ 2 + z.im ^ 2) := by
  rw [slitMatrix, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

variable {δ : ℝ} {p : ℝ × (Fin 3 → ℝ)}

theorem norm_slitRoot : ‖slitRoot δ p‖ = √δ * Real.exp (-p.1) := by
  rw [slitRoot, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp

theorem slitRoot_eq : slitRoot δ p = ‖slitRoot δ p‖ * exp ((-(2 * Real.pi * p.2 2) : ℝ) * I) := by
  rw [norm_slitRoot, slitRoot, ofReal_mul, ofReal_exp, mul_assoc (√δ : ℂ), ← exp_add]
  congr 2
  push_cast
  ring

theorem norm_slitRoot_sq (hδ : 0 < δ) : ‖slitRoot δ p ^ 2‖ = δ * Real.exp (-2 * p.1) := by
  rw [norm_pow, norm_slitRoot, mul_pow, Real.sq_sqrt hδ.le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem slitRoot_ne_zero (hδ : 0 < δ) : slitRoot δ p ≠ 0 := by
  rw [← norm_pos_iff, norm_slitRoot]
  positivity

theorem norm_slitSquare (hδ : 0 < δ) (hp : 0 < p.1) : ‖(slitSquare δ p).2‖ < δ :=
  (norm_slitRoot_sq hδ).trans_lt (mul_lt_of_lt_one_right hδ (by simpa using hp))

theorem hasFDerivAt_slitRoot : ∃ D : ℝ × (Fin 3 → ℝ) →L[ℝ] ℂ, HasFDerivAt (slitRoot δ) D p ∧
    ∀ v, D v = slitRoot δ p * (-v.1 - 2 * Real.pi * v.2 2 * I) := by
  let L : ℝ × (Fin 3 → ℝ) →L[ℝ] ℂ := -ofRealCLM.comp (.fst ℝ ℝ (Fin 3 → ℝ)) -
    ((2 * Real.pi * I : ℂ) • ofRealCLM.comp
      ((ContinuousLinearMap.proj 2).comp (.snd ℝ ℝ (Fin 3 → ℝ))))
  have hL : ∀ v, L v = -v.1 - 2 * Real.pi * v.2 2 * I := fun v => by
    simp [L]
    ring
  refine ⟨_, ((L.hasFDerivAt (x := p)).cexp.const_mul (√δ : ℂ)).congr_of_eventuallyEq
    (.of_forall fun v => by simp only [slitRoot, hL]), fun v => ?_⟩
  simp [hL, slitRoot]
  ring

theorem contDiff_slitRoot : ContDiff ℝ ∞ (slitRoot δ) :=
  contDiff_const.mul ((((ofRealCLM.contDiff.comp contDiff_fst).neg).sub ((contDiff_const.mul
    (ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ 2).comp contDiff_snd))).mul contDiff_const)).cexp)

theorem contDiff_slitSquare : ContDiff ℝ ∞ (slitSquare δ) :=
  (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × (Fin 3 → ℝ) => fun i : Fin 2 => p.2 i.castSucc).prodMk
    (contDiff_slitRoot.pow 2)

theorem fderiv_slitSquare (i : Fin 4) : fderiv ℝ (slitSquare δ) p (endBasis i) =
    ∑ j, slitMatrix (slitRoot δ p ^ 2) i j • torusBasis j := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_slitRoot (δ := δ) (p := p)
  let L : ℝ × (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj i.castSucc).comp (.snd ℝ ℝ (Fin 3 → ℝ))
  have h1 : HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) => fun i : Fin 2 => p.2 i.castSucc) L p :=
    L.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun _ => rfl)
  have h3 : fderiv ℝ (slitSquare δ) p = _ := (h1.prodMk (hD.pow 2)).fderiv
  have h4 : fderiv ℝ (slitSquare δ) p (endBasis i) = (L (endBasis i), slitRoot δ p ^ 2 *
      (-2 * (endBasis i).1 - 4 * Real.pi * (endBasis i).2 2 * I)) := by
    rw [h3]
    refine Prod.ext rfl ?_
    simp [hDv]
    ring
  rw [h4, sum_smul_torusBasis]
  generalize slitRoot δ p ^ 2 = z
  have h5 : endBasis = ![(1, 0), (0, Pi.single 0 1), (0, Pi.single 1 1), (0, Pi.single 2 1)] :=
    funext fun i => by fin_cases i <;> rfl
  rw [h5]
  fin_cases i <;> refine Prod.ext (funext fun k => ?_) (Complex.ext ?_ ?_) <;> try fin_cases k
  all_goals simp [L, slitMatrix, mul_comm]

theorem slitRoot_eq_iff (hδ : 0 < δ) {p' : ℝ × (Fin 3 → ℝ)} :
    slitRoot δ p = slitRoot δ p' ↔ p.1 = p'.1 ∧ ∃ n : ℤ, p.2 2 = p'.2 2 + n := by
  have h1 : (√δ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hδ).ne'
  rw [slitRoot, slitRoot, mul_right_inj' h1, exp_eq_exp_iff_exists_int]
  have h2 : 2 * Real.pi ≠ 0 := by positivity
  constructor
  · rintro ⟨n, hn⟩
    have h3 := congrArg re hn
    have h4 := congrArg im hn
    simp at h3 h4
    refine ⟨h3, -n, mul_left_cancel₀ h2 ?_⟩
    push_cast
    linarith
  · rintro ⟨h3, n, hn⟩
    refine ⟨-n, ?_⟩
    rw [h3, hn]
    push_cast
    ring

theorem exists_slitRoot_eq (hδ : 0 < δ) {w : ℂ} (hw : w ≠ 0) (u : Fin 2 → ℝ) :
    ∃ p : ℝ × (Fin 3 → ℝ), slitRoot δ p = w ∧ ∀ i, p.2 (Fin.castSucc i) = u i := by
  have h1 : (√δ : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hδ).ne'
  let L := log (w / √δ)
  refine ⟨(-L.re, ![u 0, u 1, -L.im / (2 * Real.pi)]), ?_, fun i => by fin_cases i <;> rfl⟩
  have h2 : (-(-L.re : ℝ) - 2 * Real.pi * (-L.im / (2 * Real.pi) : ℝ) * I : ℂ) = L := by
    have h3 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    conv_rhs => rw [← re_add_im L]
    push_cast
    field_simp
    ring
  rw [slitRoot]
  refine (congrArg (fun z => (√δ : ℂ) * exp z) h2).trans ?_
  rw [exp_log (div_ne_zero hw h1), mul_div_cancel₀ _ h1]

theorem sq_mem_slitPlane_iff {w : ℂ} : w ^ 2 ∈ slitPlane ↔ w.re ≠ 0 := by
  rw [mem_slitPlane_iff, sq, mul_re, mul_im]
  refine ⟨?_, fun hw => ?_⟩
  · rintro h h0
    simp only [h0, zero_mul, mul_zero, zero_add, ne_eq, not_true, or_false, zero_sub] at h
    exact h.not_ge (neg_nonpos.2 (mul_self_nonneg _))
  · by_cases h0 : w.im = 0
    · have := mul_self_pos.2 hw
      exact Or.inl (by rw [h0]; linarith)
    · exact Or.inr (by rw [mul_comm w.im, ← two_mul]; simp [h0, hw])

theorem neg_sq_mem_slitPlane_iff {w : ℂ} : -w ^ 2 ∈ slitPlane ↔ w.im ≠ 0 := by
  have h1 : -w ^ 2 = (I * w) ^ 2 := by rw [mul_pow, I_sq, neg_one_mul]
  rw [h1, sq_mem_slitPlane_iff]
  simp

open Classical in
/-- A root with a given sign of the real or imaginary part. -/
theorem exists_slitSquare_eq (hδ : 0 < δ) {f : ℂ → ℝ} (hf : ∀ w, f (-w) = -f w) (b : Bool)
    {z : ℂ} (hz : ∀ w, w ^ 2 = z → f w ≠ 0) (u : Fin 2 → ℝ) : ∃ p : ℝ × (Fin 3 → ℝ),
      slitSquare δ p = (u, z) ∧ f (slitRoot δ p) ≠ 0 ∧ decide (0 < f (slitRoot δ p)) = b := by
  obtain ⟨w, hw⟩ : ∃ w, w ^ 2 = z := IsAlgClosed.exists_pow_nat_eq z two_pos
  obtain ⟨w', hw', hb⟩ : ∃ w', w' ^ 2 = z ∧ (0 < f w' ↔ b) := by
    by_cases h1 : 0 < f w ↔ b
    · exact ⟨w, hw, h1⟩
    · refine ⟨-w, by rw [neg_sq, hw], ?_⟩
      rw [hf, Left.neg_pos_iff]
      rcases (hz w hw).lt_or_gt with h2 | h2
      · simpa [h2, h2.not_gt] using h1
      · simpa [h2, h2.not_gt] using h1
  have h0 : w' ≠ 0 := by
    rintro rfl
    refine hz 0 hw' ?_
    have := hf 0
    rw [neg_zero] at this
    linarith
  obtain ⟨p, hp, hu⟩ := exists_slitRoot_eq hδ h0 u
  refine ⟨p, Prod.ext (funext hu) ?_, ?_, ?_⟩
  · rw [slitSquare, hp, hw']
  · rw [hp]
    exact hz w' hw'
  · rw [hp]
    exact Bool.eq_iff_iff.2 (decide_eq_true_iff.trans hb)

/-! ### Quarters of angles -/

theorem planeTurn_eq_of_exp_eq {θ θ' : ℝ} (h : exp (θ * I) = exp (θ' * I)) :
    planeTurn θ = planeTurn θ' := by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h1 h2
  rw [planeTurn, planeTurn, h1, h2]

theorem pairTurn_unitQuaternion (t : ℝ) : pairTurn (unitQuaternion unitI (exp (t * I)))
    (unitQuaternion unitI (exp (t * I))) = planeTurn (2 * t) := by
  rw [← pairTurn_halfTurn]
  have h1 : unitQuaternion unitI (exp (t * I)) = halfTurn (2 * t) := by
    rw [halfTurn, mul_div_cancel_left₀ _ two_ne_zero, unitQuaternion, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im]
    have h2 : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp [h2]
  rw [h1]

theorem exp_log_sq {w : ℂ} (hw : 0 < w.re) : exp (((log (w ^ 2)).im / 2 : ℝ) * I) = w / ‖w‖ := by
  have h0 : w ≠ 0 := fun h0 => by simp [h0] at hw
  have h1 : exp (log (w ^ 2) / 2) = w := by
    have h := sq_cpow_two_inv hw
    rwa [cpow_def_of_ne_zero (pow_ne_zero 2 h0), ← div_eq_mul_inv] at h
  have h2 : ‖w‖ = Real.exp ((log (w ^ 2)).re / 2) := by
    conv_lhs => rw [← h1, norm_exp]
    simp
  rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)), h2, ofReal_exp, ← exp_add]
  refine Eq.trans ?_ h1
  congr 1
  refine Complex.ext ?_ ?_ <;> simp

open Classical in
/-- The turn on the right part, in terms of the root. -/
theorem planeTurn_mul_quarterTurn {w : ℂ} (hw : w.re ≠ 0) {θ : ℝ} (hθ : w = ‖w‖ * exp (θ * I)) :
    planeTurn (if 0 < w.re then 0 else Real.pi) * pairTurn (unitQuaternion unitI
      (quarterTurn (w ^ 2))) (unitQuaternion unitI (quarterTurn (w ^ 2))) = planeTurn θ := by
  have h0 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h0 => by simp [h0] at hw)
  have h1 : w / ‖w‖ = exp (θ * I) := by
    rw [div_eq_iff h0, mul_comm]
    exact hθ
  have h2 : quarterTurn (w ^ 2) = exp (((log (w ^ 2)).im / 4 : ℝ) * I) := by simp [quarterTurn]
  rw [h2, pairTurn_unitQuaternion, planeTurn_mul]
  refine planeTurn_eq_of_exp_eq ?_
  have h3 : 2 * ((log (w ^ 2)).im / 4) = (log (w ^ 2)).im / 2 := by ring
  rw [h3, ofReal_add, add_mul, exp_add, ← h1]
  split_ifs with h4
  · simp only [ofReal_zero, zero_mul, exp_zero, one_mul]
    exact exp_log_sq h4
  · have h5 := exp_log_sq (w := -w) (by simpa using lt_of_le_of_ne (not_lt.1 h4) hw)
    rw [neg_sq, norm_neg] at h5
    rw [h5, exp_pi_mul_I, neg_one_mul, neg_div, neg_neg]

open Classical in
/-- The turn on the left part, in terms of the root. -/
theorem planeTurn_mul_slitTurn {w : ℂ} (hw : w.im ≠ 0) {θ : ℝ} (hθ : w = ‖w‖ * exp (θ * I)) :
    planeTurn (if 0 < w.im then 0 else Real.pi) * pairTurn (unitQuaternion unitI
      (slitTurn 1 (w ^ 2))) (unitQuaternion unitI (slitTurn 1 (w ^ 2))) = planeTurn θ := by
  have h0 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h0 => by simp [h0] at hw)
  have h1 : w / ‖w‖ = exp (θ * I) := by
    rw [div_eq_iff h0, mul_comm]
    exact hθ
  have h2 : slitTurn 1 (w ^ 2) = exp ((Real.pi / 4 + (log (-w ^ 2)).im / 4 : ℝ) * I) := by
    simp [slitTurn]
  rw [h2, pairTurn_unitQuaternion, planeTurn_mul]
  refine planeTurn_eq_of_exp_eq ?_
  have h3 : 2 * (Real.pi / 4 + (log (-w ^ 2)).im / 4) = Real.pi / 2 + (log (-w ^ 2)).im / 2 := by
    ring
  rw [h3, ofReal_add, ofReal_add, add_mul, add_mul, exp_add, exp_add, ← h1]
  have h4 : exp ((Real.pi / 2 : ℝ) * I) = I := by
    rw [ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
  rw [h4]
  split_ifs with h5
  · have h6 := exp_log_sq (w := -I * w) (by simpa using h5)
    rw [mul_pow, neg_sq, I_sq, neg_one_mul, norm_mul, norm_neg, norm_I, one_mul] at h6
    rw [h6]
    simp only [ofReal_zero, zero_mul, exp_zero, one_mul]
    rw [← mul_div_assoc, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  · have h6 := exp_log_sq (w := I * w) (by simpa using lt_of_le_of_ne (not_lt.1 h5) hw)
    rw [mul_pow, I_sq, neg_one_mul, norm_mul, norm_I, one_mul] at h6
    rw [h6, exp_pi_mul_I, ← mul_div_assoc, ← mul_assoc, I_mul_I, neg_one_mul, neg_one_mul, neg_div,
      neg_neg]

namespace Piece

variable {q : (Fin 2 → ℤˣ) → ℍ[ℝ]} {X W : Piece (Fin 2 → ℤˣ) q}

open Classical in
/-- Coordinates around two tori on which the function `h` is zero, such that `h` is small on the
part `V` only there.  The coordinate fields are given by the matrix `A` in the frame.  The map `T`
exchanges the tori and turns the frame by half a turn, and `g` translates them by the half periods
of `κ g`. -/
structure IsZeroTube (κ : (Fin 2 → ℤˣ) → Fin 2 → ℤˣ) (T : X → X) (h : X → ℂ) (V : Set X) (δ : ℝ)
    (A : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ) (Ψ : Bool → (Fin 2 → ℝ) × ℂ → X) :
    Prop where
  contMDiffOn (b : Bool) : ContMDiffOn 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) ∞ (Ψ b) {p | ‖p.2‖ < δ}
  mfderiv_tube (b : Bool) {p : (Fin 2 → ℝ) × ℂ} : ‖p.2‖ < δ →
    ∀ i, mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (Ψ b) p (torusBasis i) =
      ∑ j, (A p * planeTurn (if b then 0 else Real.pi)) i j • X.frame j (Ψ b p)
  contDiffOn_matrix (i j : Fin 4) : ContDiffOn ℝ ∞ (fun p => A p i j) {p | ‖p.2‖ < δ}
  det_pos {p : (Fin 2 → ℝ) × ℂ} : ‖p.2‖ < δ → 0 < (A p).det
  matrix_add {u : Fin 2 → ℝ} {z : ℂ} (i : Fin 2) : ‖z‖ < δ →
    A (u + Pi.single i (1 / 2), z) = A (u, z)
  map_eq (b : Bool) {p : (Fin 2 → ℝ) × ℂ} : ‖p.2‖ < δ → h (Ψ b p) = p.2
  eq_iff {b b' : Bool} {u v : Fin 2 → ℝ} {z : ℂ} : ‖z‖ < δ →
    (Ψ b (u, z) = Ψ b' (v, z) ↔ b = b' ∧ ∃ n : Fin 2 → ℤ, ∀ i, u i = v i + n i)
  smul (g : Fin 2 → ℤˣ) (b : Bool) {u : Fin 2 → ℝ} {z : ℂ} : ‖z‖ < δ →
    g • Ψ b (u, z) = Ψ b (fun i => u i + halfShift (κ g) i.castSucc, z)
  map_tube (b : Bool) {p : (Fin 2 → ℝ) × ℂ} : ‖p.2‖ < δ → T (Ψ b p) = Ψ (!b) p
  exists_eq_iff {x : X} : (∃ b p, ‖p.2‖ < δ ∧ Ψ b p = x) ↔ x ∈ V ∧ ‖h x‖ < δ

open Classical in
/-- The coordinates of the end of a slit sum. -/
def slitTube (l r : X → W) (Ψ : Bool → (Fin 2 → ℝ) × ℂ → X) (δ : ℝ) (p : ℝ × (Fin 3 → ℝ)) : W :=
  if (slitRoot δ p).im = 0 then r (Ψ (0 < (slitRoot δ p).re) (slitSquare δ p))
  else l (Ψ (0 < (slitRoot δ p).im) (slitSquare δ p))

variable {κ : (Fin 2 → ℤˣ) → Fin 2 → ℤˣ} {T : X → X} {h : X → ℂ} {χ : X → ℝ} {V : Set X}
  {l r : X → W} {A : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ}
  {Ψ : Bool → (Fin 2 → ℝ) × ℂ → X}

theorem IsZeroTube.mem (hΨ : IsZeroTube κ T h V δ A Ψ) (b : Bool) {p : (Fin 2 → ℝ) × ℂ}
    (hp : ‖p.2‖ < δ) : Ψ b p ∈ V :=
  (hΨ.exists_eq_iff.1 ⟨b, p, hp, rfl⟩).1

theorem IsZeroTube.isCompact_norm_le (hΨ : IsZeroTube κ T h V δ A Ψ) {a : ℝ} (ha : a < δ) :
    IsCompact {x | x ∈ V ∧ ‖h x‖ ≤ a} := by
  have h1 : ∀ b, IsCompact (Ψ b '' (Icc 0 1 ×ˢ Metric.closedBall 0 a)) := fun b =>
    (isCompact_Icc.prod (isCompact_closedBall 0 a)).image_of_continuousOn
      ((hΨ.contMDiffOn b).continuousOn.mono fun p hp =>
        lt_of_le_of_lt (mem_closedBall_zero_iff.1 hp.2) ha)
  convert (h1 true).union (h1 false)
  ext x
  constructor
  · rintro ⟨hx, hxa⟩
    obtain ⟨b, ⟨u, z⟩, hz, rfl⟩ := hΨ.exists_eq_iff.2 ⟨hx, hxa.trans_lt ha⟩
    rw [hΨ.map_eq b hz] at hxa
    have h2 : Ψ b (u, z) ∈ Ψ b '' (Icc 0 1 ×ˢ Metric.closedBall 0 a) := by
      refine ⟨(fun i => Int.fract (u i), z), ⟨⟨fun i => Int.fract_nonneg _, fun i =>
        (Int.fract_lt_one _).le⟩, mem_closedBall_zero_iff.2 hxa⟩, ?_⟩
      refine (hΨ.eq_iff hz).2 ⟨rfl, fun i => -⌊u i⌋, fun i => ?_⟩
      push_cast
      exact (Int.self_sub_floor (u i)).symm.trans (sub_eq_add_neg _ _)
    cases b
    exacts [.inr h2, .inl h2]
  · have h3 : ∀ b, ∀ x ∈ Ψ b '' (Icc 0 1 ×ˢ Metric.closedBall 0 a), x ∈ V ∧ ‖h x‖ ≤ a := by
      rintro b _ ⟨p, hp, rfl⟩
      have h4 := mem_closedBall_zero_iff.1 hp.2
      have h5 : ‖p.2‖ < δ := h4.trans_lt ha
      exact ⟨hΨ.mem b h5, by rwa [hΨ.map_eq b h5]⟩
    rintro (hx | hx)
    exacts [h3 _ x hx, h3 _ x hx]

/-- Functions on the end. -/
theorem IsZeroTube.exists_slitTube_eq (hΨ : IsZeroTube κ T h V δ A Ψ) (hδ : 0 < δ) {β : Type*}
    {f : W → β} {f' : X → β} (hl : ∀ x, -h x ∈ slitPlane → f (l x) = f' x)
    (hr : ∀ x ∈ V, h x ∈ slitPlane → f (r x) = f' x) (hp : 0 < p.1) :
    ∃ b, f (slitTube l r Ψ δ p) = f' (Ψ b (slitSquare δ p)) := by
  have hn := norm_slitSquare hδ hp
  rw [slitTube]
  split_ifs with h0
  · refine ⟨_, hr _ (hΨ.mem _ hn) ?_⟩
    rw [hΨ.map_eq _ hn]
    exact sq_mem_slitPlane_iff.2 fun h1 => slitRoot_ne_zero hδ (Complex.ext h1 h0)
  · refine ⟨_, hl _ ?_⟩
    rw [hΨ.map_eq _ hn]
    exact neg_sq_mem_slitPlane_iff.2 h0

/-- A map which translates the tori translates the end. -/
theorem IsZeroTube.map_slitTube (hΨ : IsZeroTube κ T h V δ A Ψ) (hδ : 0 < δ) {ρ : W → W}
    {ρ' : X → X} (hl : ∀ x, -h x ∈ slitPlane → ρ (l x) = l (ρ' x))
    (hr : ∀ x ∈ V, h x ∈ slitPlane → ρ (r x) = r (ρ' x)) {v : Fin 3 → ℝ} (hv : v 2 = 0)
    (hρ : ∀ b u z, ‖z‖ < δ → ρ' (Ψ b (u, z)) = Ψ b (fun i => u i + v i.castSucc, z)) {t : ℝ}
    (ht : 0 < t) (x : Fin 3 → ℝ) :
    ρ (slitTube l r Ψ δ (t, x)) = slitTube l r Ψ δ (t, fun i => x i + v i) := by
  have hn := norm_slitSquare hδ (p := (t, x)) ht
  have h1 : slitRoot δ (t, fun i => x i + v i) = slitRoot δ (t, x) := by simp [slitRoot, hv]
  have h2 : ∀ b, Ψ b (slitSquare δ (t, fun i => x i + v i)) = ρ' (Ψ b (slitSquare δ (t, x))) :=
    fun b => by
      simp only [slitSquare, h1]
      exact (hρ b _ _ hn).symm
  rw [slitTube, slitTube, h1, h2, h2]
  split_ifs with h0
  · refine hr _ (hΨ.mem _ hn) ?_
    rw [hΨ.map_eq _ hn]
    exact sq_mem_slitPlane_iff.2 fun h3 => slitRoot_ne_zero hδ (Complex.ext h3 h0)
  · refine hl _ ?_
    rw [hΨ.map_eq _ hn]
    exact neg_sq_mem_slitPlane_iff.2 h0

/-- The image of a sum under a linear map. -/
theorem map_sum_matrix_smul {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (L : V →ₗ[ℝ] V') {v : Fin 4 → V} {v' : Fin 4 → V'} {A : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ j, L (v j) = ∑ k, A j k • v' k) (B : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    L (∑ j, B i j • v j) = ∑ k, (B * A) i k • v' k := by
  simp only [map_sum, map_smul, h]
  exact sum_smul_sum_smul B A v' i

/-- The sign of a continuous function is constant near a point where the function is not zero. -/
theorem eventually_pos_iff {f : ℝ × (Fin 3 → ℝ) → ℝ} (hf : ContinuousAt f p) (h0 : f p ≠ 0) :
    ∀ᶠ p' in 𝓝 p, f p' ≠ 0 ∧ (0 < f p' ↔ 0 < f p) := by
  rcases h0.lt_or_gt with h1 | h1
  · filter_upwards [hf.eventually_lt_const h1] with p' hp'
    exact ⟨hp'.ne, by simp [hp'.not_gt, h1.not_gt]⟩
  · filter_upwards [hf.eventually_const_lt h1] with p' hp'
    exact ⟨hp'.ne', by simp [hp', h1]⟩

namespace IsSlitSum

variable (hW : IsSlitSum unitI T h χ V l r) (hδ : 0 < δ) (hΨ : IsZeroTube κ T h V δ A Ψ)

include hW hδ hΨ

open Classical in
/-- The two formulas for the coordinates agree. -/
theorem slitTube_of_re_ne_zero (hp : 0 < p.1) (h0 : (slitRoot δ p).re ≠ 0) :
    slitTube l r Ψ δ p = r (Ψ (0 < (slitRoot δ p).re) (slitSquare δ p)) := by
  have hn := norm_slitSquare hδ hp
  have him : ∀ b, (h (Ψ b (slitSquare δ p))).im = 2 * ((slitRoot δ p).re * (slitRoot δ p).im) :=
    fun b => by
      rw [hΨ.map_eq b hn, slitSquare, sq, mul_im]
      ring
  rw [slitTube]
  split_ifs with h1
  · rfl
  rcases (mul_ne_zero h0 h1).lt_or_gt with h2 | h2
  · rw [hW.eq_of_im_neg (hΨ.mem _ hn) (by rw [him]; linarith), hΨ.map_tube _ hn]
    congr 2
    rcases mul_neg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp [h3, h4.not_gt]
    · simp [h4, h3.not_gt]
  · rw [hW.eq_of_im_pos (hΨ.mem _ hn) (by rw [him]; linarith)]
    congr 2
    rcases mul_pos_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp [h3, h4]
    · simp [h4.not_gt, h3.not_gt]

open Classical in
theorem slitTube_eq_iff {p' : ℝ × (Fin 3 → ℝ)} (hp : 0 < p.1) (hp' : 0 < p'.1) :
    slitTube l r Ψ δ p = slitTube l r Ψ δ p' ↔
      p.1 = p'.1 ∧ ∃ n : Fin 3 → ℤ, ∀ i, p.2 i = p'.2 i + n i := by
  have hn := norm_slitSquare hδ hp
  have hn' := norm_slitSquare hδ hp'
  have hl : ∀ {p} b, ‖(slitSquare δ p).2‖ < δ → (slitRoot δ p).im ≠ 0 →
      Ψ b (slitSquare δ p) ∈ {x | -h x ∈ slitPlane} := fun b hn h0 => by
    show -h _ ∈ slitPlane
    rw [hΨ.map_eq _ hn]
    exact neg_sq_mem_slitPlane_iff.2 h0
  have hr : ∀ {p} b, ‖(slitSquare δ p).2‖ < δ → (slitRoot δ p).re ≠ 0 →
      Ψ b (slitSquare δ p) ∈ {x | x ∈ V ∧ h x ∈ slitPlane} := fun b hn h0 => by
    refine ⟨hΨ.mem _ hn, ?_⟩
    rw [hΨ.map_eq _ hn]
    exact sq_mem_slitPlane_iff.2 h0
  constructor
  · -- equal points around the tori
    have key : ∀ f : ℂ → ℝ, (∀ w, f (-w) = -f w) → f (slitRoot δ p') ≠ 0 →
        Ψ (0 < f (slitRoot δ p)) (slitSquare δ p) = Ψ (0 < f (slitRoot δ p')) (slitSquare δ p') →
        p.1 = p'.1 ∧ ∃ n : Fin 3 → ℤ, ∀ i, p.2 i = p'.2 i + n i := by
      intro f hf h0 h1
      have h2 := congrArg h h1
      rw [hΨ.map_eq _ hn, hΨ.map_eq _ hn'] at h2
      have h3 : slitSquare δ p' = (fun i => p'.2 i.castSucc, (slitSquare δ p).2) :=
        Prod.ext rfl h2.symm
      rw [h3] at h1
      obtain ⟨h4, n, h5⟩ := (hΨ.eq_iff hn).1 h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h6 | h6
      · obtain ⟨h7, k, hk⟩ := (slitRoot_eq_iff hδ).1 h6
        refine ⟨h7, ![n 0, n 1, k], fun i => ?_⟩
        fin_cases i
        exacts [h5 0, h5 1, hk]
      · rw [h6, hf, decide_eq_decide, Left.neg_pos_iff] at h4
        exact (h0 (le_antisymm (not_lt.1 fun h => (h4.2 h).not_gt h)
          (not_lt.1 fun h => (h4.1 h).not_gt h))).elim
    intro h0
    -- points on the real and on the imaginary line
    have hm : ∀ {p p' : ℝ × (Fin 3 → ℝ)}, ‖(slitSquare δ p).2‖ < δ → ‖(slitSquare δ p').2‖ < δ →
        (slitRoot δ p).re = 0 → (slitRoot δ p').im = 0 →
          slitTube l r Ψ δ p ≠ slitTube l r Ψ δ p' := by
      intro p p' hn hn' h1 h2 h3
      have h4 : (slitRoot δ p).im ≠ 0 := fun h4 => slitRoot_ne_zero hδ (Complex.ext h1 h4)
      have h5 : (slitRoot δ p').re ≠ 0 := fun h5 => slitRoot_ne_zero hδ (Complex.ext h5 h2)
      rw [slitTube, if_neg h4, slitTube, if_pos h2] at h3
      refine (hW.of_eq (hl _ hn h4) (hr _ hn' h5).1 (hr _ hn' h5).2 h3).2 ?_
      rw [hΨ.map_eq _ hn, slitSquare, sq, mul_im, h1]
      ring
    by_cases h1 : (slitRoot δ p).im ≠ 0 ∧ (slitRoot δ p').im ≠ 0
    · rw [slitTube, if_neg h1.1, slitTube, if_neg h1.2] at h0
      exact key im neg_im h1.2 (hW.isPartOn_left.injOn (hl _ hn h1.1) (hl _ hn' h1.2) h0)
    by_cases h2 : (slitRoot δ p).re ≠ 0 ∧ (slitRoot δ p').re ≠ 0
    · rw [hW.slitTube_of_re_ne_zero hδ hΨ hp h2.1, hW.slitTube_of_re_ne_zero hδ hΨ hp' h2.2] at h0
      exact key re neg_re h2.2 (hW.isPartOn_right.injOn (hr _ hn h2.1) (hr _ hn' h2.2) h0)
    have h3 : ∀ {p}, (slitRoot δ p).re = 0 → (slitRoot δ p).im ≠ 0 := fun h3 h4 =>
      slitRoot_ne_zero hδ (Complex.ext h3 h4)
    by_cases h4 : (slitRoot δ p).re = 0
    · exact (hm hn hn' h4 (not_not.1 fun h5 => h1 ⟨h3 h4, h5⟩) h0).elim
    · have h5 : (slitRoot δ p').re = 0 := not_not.1 fun h5 => h2 ⟨h4, h5⟩
      exact (hm hn' hn h5 (not_not.1 fun h6 => h1 ⟨h6, h3 h5⟩) h0.symm).elim
  · rintro ⟨h1, n, h2⟩
    have h3 := (slitRoot_eq_iff hδ).2 ⟨h1, n 2, h2 2⟩
    have h4 : ∀ b, Ψ b (slitSquare δ p) = Ψ b (slitSquare δ p') := fun b => by
      have h5 : slitSquare δ p' = (fun i => p'.2 i.castSucc, (slitSquare δ p).2) :=
        Prod.ext rfl (by rw [slitSquare, slitSquare, h3])
      rw [h5]
      exact (hΨ.eq_iff hn).2 ⟨rfl, fun i => n i.castSucc, fun i => h2 i.castSucc⟩
    simp only [slitTube, h3, h4]

open Classical in
/-- The coordinate fields in the frame. -/
theorem mfderiv_slitTube (hχ : ∀ x ∈ V, ‖h x‖ < δ → χ x = 1) (hp : 0 < p.1) :
    ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) ∞ (slitTube l r Ψ δ) p ∧
      ∀ i, mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) (slitTube l r Ψ δ) p (endBasis i) =
        ∑ j, (slitMatrix (slitRoot δ p ^ 2) * A (slitSquare δ p) *
          planeTurn (-(2 * Real.pi * p.2 2))) i j • W.frame j (slitTube l r Ψ δ p) := by
  have hn := norm_slitSquare hδ hp
  have key : ∀ {f : X → W} {b : Bool} {B : Matrix (Fin 4) (Fin 4) ℝ},
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ f (Ψ b (slitSquare δ p)) →
      (∀ i, mfderiv (𝓡 4) (𝓡 4) f (Ψ b (slitSquare δ p)) (X.frame i (Ψ b (slitSquare δ p))) =
        ∑ j, B i j • W.frame j (f (Ψ b (slitSquare δ p)))) →
      (slitTube l r Ψ δ =ᶠ[𝓝 p] fun p => f (Ψ b (slitSquare δ p))) →
      planeTurn (if b then 0 else Real.pi) * B = planeTurn (-(2 * Real.pi * p.2 2)) →
      ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) ∞ (slitTube l r Ψ δ) p ∧
      ∀ i, mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) (slitTube l r Ψ δ) p (endBasis i) =
        ∑ j, (slitMatrix (slitRoot δ p ^ 2) * A (slitSquare δ p) *
          planeTurn (-(2 * Real.pi * p.2 2))) i j • W.frame j (slitTube l r Ψ δ p) := by
    intro f b B hf hB he hbB
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) ∞ (slitSquare δ) p :=
      contDiff_slitSquare.contMDiff p
    have h2 : ContMDiffAt 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) ∞ (Ψ b) (slitSquare δ p) :=
      (hΨ.contMDiffOn b).contMDiffAt ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hn)
    refine ⟨((hf.comp _ h2).comp p h1).congr_of_eventuallyEq he, fun i => ?_⟩
    have h4 := (((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp _
      (h2.mdifferentiableAt (by simp)).hasMFDerivAt).comp p
        (h1.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq he
    have h5 : (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (slitSquare δ) p (endBasis i) :
        (Fin 2 → ℝ) × ℂ) = _ := (DFunLike.congr_fun mfderiv_eq_fderiv _).trans (fderiv_slitSquare i)
    rw [h4.mfderiv, he.eq_of_nhds, ← hbB, mul_assoc, ← mul_assoc (A _)]
    show mfderiv (𝓡 4) (𝓡 4) f _ (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (Ψ b) _
      (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (slitSquare δ) p (endBasis i))) = _
    rw [h5]
    have h6 := map_sum_matrix_smul
      (mfderiv 𝓘(ℝ, (Fin 2 → ℝ) × ℂ) (𝓡 4) (Ψ b) (slitSquare δ p)).toLinearMap
        (hΨ.mfderiv_tube b hn) (slitMatrix (slitRoot δ p ^ 2)) i
    have h7 := map_sum_matrix_smul (mfderiv (𝓡 4) (𝓡 4) f (Ψ b (slitSquare δ p))).toLinearMap hB
      (slitMatrix (slitRoot δ p ^ 2) * (A (slitSquare δ p) *
        planeTurn (if b then 0 else Real.pi))) i
    rw [← mul_assoc (slitMatrix _)]
    exact (congrArg _ h6).trans h7
  have hc : Continuous (slitRoot δ) := contDiff_slitRoot.continuous
  by_cases h0 : (slitRoot δ p).im = 0
  · have h1 : (slitRoot δ p).re ≠ 0 := fun h1 => slitRoot_ne_zero hδ (Complex.ext h1 h0)
    have h2 : Ψ (decide (0 < (slitRoot δ p).re)) (slitSquare δ p) ∈ {x | x ∈ V ∧ h x ∈ slitPlane} :=
      ⟨hΨ.mem _ hn, by rw [hΨ.map_eq _ hn]; exact sq_mem_slitPlane_iff.2 h1⟩
    refine key (hW.isPartOn_right.contMDiffAt h2) (fun i => hW.mfderiv_right i h2.1 h2.2) ?_ ?_
    · filter_upwards [eventually_pos_iff (continuous_re.comp hc).continuousAt h1,
        IsTorusTube.isOpen_pos.mem_nhds hp] with p' hp' hp0
      rw [hW.slitTube_of_re_ne_zero hδ hΨ hp0 hp'.1]
      congr 2
      exact decide_eq_decide.2 hp'.2
    · rw [hΨ.map_eq _ hn]
      simpa [slitSquare] using planeTurn_mul_quarterTurn h1 slitRoot_eq
  · have h2 : Ψ (decide (0 < (slitRoot δ p).im)) (slitSquare δ p) ∈ {x | -h x ∈ slitPlane} := by
      show -h _ ∈ slitPlane
      rw [hΨ.map_eq _ hn]
      exact neg_sq_mem_slitPlane_iff.2 h0
    refine key (hW.isPartOn_left.contMDiffAt h2) (fun i => hW.mfderiv_left i h2) ?_ ?_
    · filter_upwards [eventually_pos_iff (continuous_im.comp hc).continuousAt h0] with p' hp'
      rw [slitTube, if_neg (show (slitRoot δ p').im ≠ 0 from hp'.1)]
      congr 2
      exact decide_eq_decide.2 hp'.2
    · rw [hχ _ (hΨ.mem _ hn) (by rw [hΨ.map_eq _ hn]; exact hn), hΨ.map_eq _ hn]
      simpa [slitSquare] using planeTurn_mul_slitTurn h0 slitRoot_eq

omit hδ hΨ in
/-- The function `h` has the same values on both parts. -/
theorem of_left_eq_right (hTV : ∀ x ∈ V, T x ∈ V ∧ h (T x) = h x) {x y : X}
    (hx : -h x ∈ slitPlane) (hy : y ∈ V) (hy' : h y ∈ slitPlane) (hxy : l x = r y) :
    x ∈ V ∧ h x = h y := by
  obtain ⟨h1, h2⟩ := hW.of_eq hx hy hy' hxy
  have h0 : h x ∈ slitPlane := mem_slitPlane_iff.2 (.inr h2)
  refine ⟨h1, ?_⟩
  rcases h2.lt_or_gt with h3 | h3
  · rw [hW.eq_of_im_neg h1 h3] at hxy
    rw [← (hTV x h1).2, hW.isPartOn_right.injOn ⟨(hTV x h1).1, (hTV x h1).2.symm ▸ h0⟩
      ⟨hy, hy'⟩ hxy]
  · rw [hW.eq_of_im_pos h1 h3] at hxy
    rw [hW.isPartOn_right.injOn ⟨h1, h0⟩ ⟨hy, hy'⟩ hxy]

omit hδ hΨ in
/-- A part which is given by a closed set of points of `V` and values of `h` is closed. -/
theorem isClosed_image (hTV : ∀ x ∈ V, T x ∈ V ∧ h (T x) = h x) {B : Set ℂ}
    (hB : IsClosed {x | x ∈ V ∧ h x ∈ B}) :
    IsClosed {z | ∃ x ∈ V, h x ∈ B ∧
      (-h x ∈ slitPlane ∧ l x = z ∨ h x ∈ slitPlane ∧ r x = z)} := by
  have h1 : ∀ {f : X → W} {U : Set X}, IsPartOn f U → ∀ x ∈ U, ¬(x ∈ V ∧ h x ∈ B) →
      f '' (U \ {x | x ∈ V ∧ h x ∈ B}) ∈ 𝓝 (f x) := fun hf x hx hxB =>
    image_mem_nhds (hf.isOpen.sdiff hB) (fun y hy => hf.isLocalDiffeomorphAt hy.1) ⟨hx, hxB⟩
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
  rcases hW.exists_eq z with ⟨x, hx, rfl⟩ | ⟨x, hxV, hx, rfl⟩
  · refine mem_of_superset (h1 hW.isPartOn_left x hx fun h2 =>
      hz ⟨x, h2.1, h2.2, .inl ⟨hx, rfl⟩⟩) ?_
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ ⟨x', hx', hB', ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact hy' (hW.isPartOn_left.injOn h3 hy h4 ▸ ⟨hx', hB'⟩)
    · obtain ⟨h5, h6⟩ := hW.of_left_eq_right hTV hy hx' h3 h4.symm
      exact hy' ⟨h5, h6 ▸ hB'⟩
  · refine mem_of_superset (h1 hW.isPartOn_right x ⟨hxV, hx⟩ fun h2 =>
      hz ⟨x, h2.1, h2.2, .inr ⟨hx, rfl⟩⟩) ?_
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ ⟨x', hx', hB', ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact hy' ⟨hy.1, (hW.of_left_eq_right hTV h3 hy.1 hy.2 h4).2 ▸ hB'⟩
    · exact hy' (hW.isPartOn_right.injOn ⟨hx', h3⟩ hy h4 ▸ ⟨hx', hB'⟩)

/-- The part of the end with given values of `h`. -/
theorem slitTube_image {B : Set ℂ} (hB : ∀ w ∈ B, ‖w‖ < δ) :
    slitTube l r Ψ δ '' {p | slitRoot δ p ^ 2 ∈ B} = {z | ∃ x ∈ V, h x ∈ B ∧
      (-h x ∈ slitPlane ∧ l x = z ∨ h x ∈ slitPlane ∧ r x = z)} := by
  have h0 : ∀ {p}, slitRoot δ p ^ 2 ∈ B → 0 < p.1 := fun {p} hp => by
    have h1 := (norm_slitRoot_sq hδ).symm.trans_lt (hB _ hp)
    have h2 := Real.exp_lt_one_iff.1 (lt_of_mul_lt_mul_left (h1.trans_eq (mul_one δ).symm) hδ.le)
    linarith
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hn := norm_slitSquare hδ (h0 hp)
    have h1 : ∀ b, h (Ψ b (slitSquare δ p)) = slitRoot δ p ^ 2 := fun b => hΨ.map_eq b hn
    by_cases h2 : (slitRoot δ p).im = 0
    · refine ⟨_, hΨ.mem _ hn, (h1 _).symm ▸ hp, .inr ⟨?_, (if_pos h2).symm⟩⟩
      rw [h1]
      exact sq_mem_slitPlane_iff.2 fun h1 => slitRoot_ne_zero hδ (Complex.ext h1 h2)
    · refine ⟨_, hΨ.mem _ hn, (h1 _).symm ▸ hp, .inl ⟨?_, (if_neg h2).symm⟩⟩
      rw [h1]
      exact neg_sq_mem_slitPlane_iff.2 h2
  · rintro ⟨x, hx, hxB, hz⟩
    obtain ⟨b, ⟨u, w⟩, hw, rfl⟩ := hΨ.exists_eq_iff.2 ⟨hx, hB _ hxB⟩
    rw [hΨ.map_eq b hw] at hxB hz
    have h2 : ∀ {p}, slitSquare δ p = (u, w) → slitRoot δ p ^ 2 ∈ B := fun {p} hp => by
      rwa [show slitRoot δ p ^ 2 = w from congrArg Prod.snd hp]
    rcases hz with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · obtain ⟨p, hp, h4, h5⟩ := exists_slitSquare_eq hδ neg_im b
        (fun w hw => neg_sq_mem_slitPlane_iff.1 (hw ▸ h3)) u
      refine ⟨p, h2 hp, (if_neg h4).trans ?_⟩
      rw [hp, h5]
    · obtain ⟨p, hp, h4, h5⟩ := exists_slitSquare_eq hδ neg_re b
        (fun w hw => sq_mem_slitPlane_iff.1 (hw ▸ h3)) u
      refine ⟨p, h2 hp, (hW.slitTube_of_re_ne_zero hδ hΨ (h0 (h2 hp)) h4).trans ?_⟩
      rw [hp, h5]

/-- **The end of a slit sum** at two tori on which the function is zero. -/
theorem isTorusTube_slitTube (hTV : ∀ x ∈ V, T x ∈ V ∧ h (T x) = h x)
    (hχ : ∀ x ∈ V, ‖h x‖ < δ → χ x = 1) :
    IsTorusTube (𝓡 4) (fun g => halfShift (κ g)) (slitTube l r Ψ δ) where
  contMDiffOn p hp := (hW.mfderiv_slitTube hδ hΨ hχ hp).1.contMDiffWithinAt
  bijective_mfderiv p hp := by
    have hn := norm_slitSquare hδ hp
    have h0 := normSq_pos.2 (pow_ne_zero 2 (slitRoot_ne_zero (p := p) hδ))
    rw [normSq_apply, ← sq, ← sq] at h0
    have h1 : 0 < (slitMatrix (slitRoot δ p ^ 2) * A (slitSquare δ p) *
        planeTurn (-(2 * Real.pi * p.2 2))).det := by
      rw [Matrix.det_mul, Matrix.det_mul, det_slitMatrix, det_planeTurn, mul_one]
      exact mul_pos (mul_pos (by positivity) h0) (hΨ.det_pos hn)
    have h2 := isLocalFrameOn_matrix_smul W.isLocalFrameOn h1.ne'.isUnit
    refine RootData.bijective_of_apply_eq (v := endBasis) ?_
      (h2.linearIndependent (mem_univ (slitTube l r Ψ δ p))) (h2.generating (mem_univ _))
        (L := (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 4) (slitTube l r Ψ δ) p).toLinearMap)
          (hW.mfderiv_slitTube hδ hΨ hχ hp).2
    rintro v -
    have h3 : v = v.1 • endBasis 0 + ∑ i, v.2 i • endBasis (Fin.succ i) := by
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [endBasis, Prod.fst_sum]
      · simp [endBasis, Prod.snd_sum, Pi.single_apply]
    rw [h3]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  eq_iff t t' x y ht ht' := hW.slitTube_eq_iff hδ hΨ ht ht'
  smul g t x ht := hΨ.map_slitTube hδ (fun _ hx => (hW.isPartOn_left.map_smul g hx).symm)
    (fun _ hx hx' => (hW.isPartOn_right.map_smul g ⟨hx, hx'⟩).symm) rfl
    (fun b _ _ hz => hΨ.smul g b hz) ht x
  isClosed_image a ha := by
    have h1 : {p : ℝ × (Fin 3 → ℝ) | a ≤ p.1} =
        {p | slitRoot δ p ^ 2 ∈ {w : ℂ | ‖w‖ ≤ δ * Real.exp (-2 * a)}} := by
      ext p
      simp [norm_slitRoot_sq hδ, hδ]
    have h2 : δ * Real.exp (-2 * a) < δ := mul_lt_of_lt_one_right hδ (by simpa using ha)
    rw [h1, hW.slitTube_image hδ hΨ (B := {w | ‖w‖ ≤ δ * Real.exp (-2 * a)})
      fun w hw => lt_of_le_of_lt hw h2]
    exact hW.isClosed_image hTV (hΨ.isCompact_norm_le h2).isClosed

end IsSlitSum

end Piece

end FurtherProofs.PropertyP
