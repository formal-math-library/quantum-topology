/-
Round configurations of holes in the disc and the bodies spun from them.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.HandleCalculus.Model.PlanarDiscs
import Canon.Lemmas.Manifold.SpunDomain.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Round configurations

The function `(‖p‖² - 1) ∏ (‖p - cᵢ‖² - r²)` defines the disc with round holes.  A diffeomorphism
of the plane which carries one planar domain onto another is covered by a diffeomorphism of
`ℝ² × ℝ²` of the spinning functions; hence any two round configurations with equally many holes
spin to diffeomorphic bodies, among them the model one-handlebody.

## Main definitions

* `HandleCalculus.roundFun c r`, `HandleCalculus.IsRound c r`: round configurations.

## Main results

* `HandleCalculus.IsRound.isDefining`
* `HandleCalculus.exists_lift`: the covering diffeomorphism.
* `HandleCalculus.IsRound.exists_ambient`: equally many holes give equal bodies.
* `HandleCalculus.exists_round_eq_height`: the model is a round configuration.
-/

open Set Metric Filter Function Topology Module Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The function of the unit disc with round holes of centres `c` and radius `r`. -/
def roundFun {n : ℕ} (c : Fin n → Plane) (r : ℝ) (p : Plane) : ℝ :=
  (‖p‖ ^ 2 - 1) * ∏ i, (‖p - c i‖ ^ 2 - r ^ 2)

/-- The round holes lie in the open disc and are disjoint. -/
structure IsRound {n : ℕ} (c : Fin n → Plane) (r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The holes lie inside the disc. -/
  norm_add_lt : ∀ i, ‖c i‖ + r < 1
  /-- The holes are disjoint. -/
  two_mul_lt : ∀ i j, i ≠ j → 2 * r < ‖c i - c j‖

variable {n : ℕ} {c : Fin n → Plane} {r : ℝ}

/-- The function of a round configuration is smooth. -/
theorem contDiff_roundFun (c : Fin n → Plane) (r : ℝ) : ContDiff ℝ ∞ (roundFun c r) :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (contDiff_prod fun _ _ => ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)

/-- A product with one vanishing factor has differential nonzero if the vanishing factor has. -/
theorem fderiv_mul_apply_of_eq_zero {F G : Plane → ℝ} {p v : Plane}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) (h0 : F p = 0) :
    fderiv ℝ (fun x => F x * G x) p v = fderiv ℝ F p v * G p := by
  rw [fderiv_fun_mul hF hG]
  simp [h0, mul_comm]

/-- The differential of a squared distance, in the radial direction. -/
theorem fderiv_norm_sub_sq_apply (a p : Plane) (t : ℝ) :
    fderiv ℝ (fun x : Plane => ‖x - a‖ ^ 2 - t) p (p - a) = 2 * ‖p - a‖ ^ 2 := by
  have h1 : HasFDerivAt (fun x : Plane => ‖x - a‖ ^ 2 - t) _ p :=
    ((hasFDerivAt_id p).sub_const a).norm_sq.sub_const t
  rw [h1.fderiv]
  simp [two_mul, -map_sub]

namespace IsRound

variable (h : IsRound c r)

include h in
/-- The centres are distinct. -/
theorem injective : Injective c := fun i j e => by_contra fun hij => by
  have := h.two_mul_lt i j hij
  rw [e, sub_self, norm_zero] at this
  linarith [h.pos]

include h in
/-- Outside the open disc every hole is far. -/
theorem lt_norm_sub_of_one_le {p : Plane} (hp : 1 ≤ ‖p‖) (i : Fin n) : r < ‖p - c i‖ := by
  have := norm_sub_norm_le p (c i)
  linarith [h.norm_add_lt i]

include h in
/-- A point in a hole is far from the other holes. -/
theorem lt_norm_sub_of_le {p : Plane} {i j : Fin n} (hij : i ≠ j) (hp : ‖p - c i‖ ≤ r) :
    r < ‖p - c j‖ := by
  have h1 : ‖c i - c j‖ ≤ ‖p - c i‖ + ‖p - c j‖ := by
    rw [norm_sub_rev p (c i)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [h.two_mul_lt i j hij]

include h in
/-- A point in a hole is inside the disc. -/
theorem norm_lt_one_of_le {p : Plane} {i : Fin n} (hp : ‖p - c i‖ ≤ r) : ‖p‖ < 1 := by
  linarith [norm_le_norm_add_norm_sub' p (c i), h.norm_add_lt i]

include h in
/-- The domain is the closed disc less the open holes. -/
theorem roundFun_nonpos_iff {p : Plane} :
    roundFun c r p ≤ 0 ↔ ‖p‖ ≤ 1 ∧ ∀ i, r ≤ ‖p - c i‖ := by
  have sq : ∀ {a b : ℝ}, 0 ≤ a → a < b → 0 < b ^ 2 - a ^ 2 := fun ha hab =>
    sub_pos.2 (pow_lt_pow_left₀ hab ha two_ne_zero)
  constructor
  · intro hp
    refine ⟨le_of_not_gt fun h1 => hp.not_gt (mul_pos ?_ (Finset.prod_pos fun i _ => ?_)),
      fun i => le_of_not_gt fun hi => hp.not_gt ?_⟩
    · simpa using sq zero_le_one h1
    · exact sq h.pos.le (h.lt_norm_sub_of_one_le h1.le i)
    · rw [roundFun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg ?_ ?_) (Finset.prod_pos fun j hj => ?_)
      · exact sub_neg.2 (pow_lt_one₀ (norm_nonneg p) (h.norm_lt_one_of_le hi.le) two_ne_zero)
      · exact sub_neg.2 (pow_lt_pow_left₀ hi (norm_nonneg _) two_ne_zero)
      · exact sq h.pos.le (h.lt_norm_sub_of_le (Finset.ne_of_mem_erase hj).symm hi.le)
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_one₀ (norm_nonneg p) h1))
      (Finset.prod_nonneg fun i _ => sub_nonneg.2 (pow_le_pow_left₀ h.pos.le (h2 i) 2))

include h in
/-- Zero is a regular value. -/
theorem fderiv_roundFun_ne_zero {p : Plane} (hp : roundFun c r p = 0) :
    fderiv ℝ (roundFun c r) p ≠ 0 := by
  have hd : ∀ a : Plane, ∀ t : ℝ, DifferentiableAt ℝ (fun x : Plane => ‖x - a‖ ^ 2 - t) p :=
    fun a t => (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).differentiable
      (n := ∞) (by simp) p
  have hprod : ∀ s : Finset (Fin n),
      DifferentiableAt ℝ (fun x : Plane => ∏ i ∈ s, (‖x - c i‖ ^ 2 - r ^ 2)) p := fun s =>
    (contDiff_prod fun i _ => ((contDiff_id.sub (contDiff_const (c := c i))).norm_sq ℝ).sub
      contDiff_const).differentiable (n := ∞) (by simp) p
  intro h0
  rcases mul_eq_zero.1 hp with h1 | h1
  · have h2 : fderiv ℝ (roundFun c r) p p =
        2 * ‖p‖ ^ 2 * ∏ i, (‖p - c i‖ ^ 2 - r ^ 2) := by
      have := fderiv_mul_apply_of_eq_zero (v := p) (F := fun x : Plane => ‖x - 0‖ ^ 2 - 1)
        (hd 0 1) (hprod Finset.univ) (by simpa using h1)
      rw [show fderiv ℝ (fun x : Plane => ‖x - 0‖ ^ 2 - 1) p p = 2 * ‖p - 0‖ ^ 2 from by
        simpa using fderiv_norm_sub_sq_apply 0 p 1] at this
      simp only [sub_zero] at this
      exact this
    rw [h0, zero_apply] at h2
    have hn : ‖p‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1
      (sub_eq_zero.1 h1)
    refine (mul_pos ?_ (Finset.prod_pos fun i _ => ?_)).ne h2
    · rw [hn]; norm_num
    · exact sub_pos.2 (pow_lt_pow_left₀ (h.lt_norm_sub_of_one_le hn.ge i) h.pos.le two_ne_zero)
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
    set G : Plane → ℝ := fun x =>
      (‖x - 0‖ ^ 2 - 1) * ∏ j ∈ Finset.univ.erase i, (‖x - c j‖ ^ 2 - r ^ 2) with hG
    have he : roundFun c r = fun x => (‖x - c i‖ ^ 2 - r ^ 2) * G x := funext fun x => by
      simp only [roundFun, hG, sub_zero,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    have h2 := fderiv_mul_apply_of_eq_zero (v := p - c i) (hd (c i) (r ^ 2))
      ((hd 0 1).mul (hprod (Finset.univ.erase i))) hi
    change fderiv ℝ (fun x => (‖x - c i‖ ^ 2 - r ^ 2) * G x) p (p - c i) = _ * G p at h2
    rw [← he, h0, zero_apply, fderiv_norm_sub_sq_apply, sub_eq_zero.1 hi, hG] at h2
    have hn : ‖p - c i‖ = r :=
      (pow_left_inj₀ (norm_nonneg _) h.pos.le two_ne_zero).1 (sub_eq_zero.1 hi)
    refine (mul_neg_of_pos_of_neg (by have := h.pos; positivity)
      (mul_neg_of_neg_of_pos ?_ (Finset.prod_pos fun j hj => ?_))).ne h2.symm
    · rw [sub_zero]
      exact sub_neg.2 (pow_lt_one₀ (norm_nonneg p) (h.norm_lt_one_of_le hn.le) two_ne_zero)
    · exact sub_pos.2 (pow_lt_pow_left₀ (h.lt_norm_sub_of_le (Finset.ne_of_mem_erase hj).symm
        hn.le) h.pos.le two_ne_zero)

include h in
/-- A round configuration defines a planar domain. -/
theorem isDefining : IsDefining (roundFun c r) where
  contDiff := contDiff_roundFun c r
  fderiv_ne_zero _ hp := h.fderiv_roundFun_ne_zero hp
  isCompact := (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
    (isClosed_le (contDiff_roundFun c r).continuous continuous_const)
    fun _ hp => mem_closedBall_zero_iff.2 (h.roundFun_nonpos_iff.1 hp).1

end IsRound

/-- A symmetry of a round configuration preserves its function. -/
theorem roundFun_comp_isometry (R : Plane ≃ₗᵢ[ℝ] Plane) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, c (σ i) = R (c i)) (p : Plane) : roundFun c r (R p) = roundFun c r p := by
  rw [roundFun, R.norm_map, ← Equiv.prod_comp σ]
  simp [roundFun, hσ, ← map_sub, R.norm_map]

/-- A function with regular zeros keeps regular zeros under a diffeomorphism. -/
theorem fderiv_comp_diffeomorph_ne_zero {g : Plane → ℝ} (hg : IsDefining g)
    (φ : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) {p : Plane} (hp : g (φ p) = 0) :
    fderiv ℝ (g ∘ φ) p ≠ 0 := fun h0 => by
  apply hg.fderiv_ne_zero _ hp
  have h1 : HasFDerivAt (g ∘ φ) (fderiv ℝ (g ∘ φ) p) (φ.symm (φ p)) := by
    rw [φ.symm_apply_apply]
    exact (((hg.contDiff.comp φ.contMDiff.contDiff)).differentiable (by simp) p).hasFDerivAt
  have h2 := h1.comp (φ p)
    ((φ.symm.contMDiff.contDiff.differentiable (by simp)) (φ p)).hasFDerivAt
  rw [h0, ContinuousLinearMap.zero_comp] at h2
  have h3 : (g ∘ φ) ∘ φ.symm = g := funext fun y => congrArg g (φ.apply_symm_apply y)
  rw [h3] at h2
  exact h2.fderiv

variable {f g : Plane → ℝ}

/-- **A diffeomorphism of planar domains is covered by one of the bodies.** -/
theorem exists_lift (hf : IsDefining f) (hg : IsDefining g)
    (φ : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) (hle : ∀ p, f p ≤ 0 ↔ g (φ p) ≤ 0) :
    ∃ A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient,
      (∀ q, ∃ u : ℝ, 0 < u ∧ spinFun g (A q) = u * spinFun f q) ∧ ∀ q, (A q).1 = φ q.1 := by
  have hφ : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
  have hzero : ∀ p, f p = 0 ↔ g (φ p) = 0 := fun p => by
    constructor
    · intro h0
      by_contra hne
      have hlt : g (φ p) < 0 := ((hle p).1 h0.le).lt_of_ne hne
      refine hf.fderiv_ne_zero p h0 (IsLocalMax.fderiv_eq_zero ?_)
      filter_upwards [(hg.contDiff.continuous.comp hφ.continuous).continuousAt.eventually_lt_const
        hlt] with x hx
      rw [h0]
      exact (hle x).2 (le_of_lt hx)
    · intro h0
      by_contra hne
      have hlt : f p < 0 := ((hle p).2 h0.le).lt_of_ne hne
      refine fderiv_comp_diffeomorph_ne_zero hg φ h0 (IsLocalMax.fderiv_eq_zero ?_)
      filter_upwards [hf.contDiff.continuous.continuousAt.eventually_lt_const hlt] with x hx
      change g (φ x) ≤ g (φ p)
      rw [h0]
      exact (hle x).1 hx.le
  obtain ⟨u, hu, hupos, hueq⟩ := DefiningQuotient.exists_contDiffOn_pos_mul isOpen_univ
    hf.contDiff.contDiffOn (hg.contDiff.comp hφ).contDiffOn
    (fun p _ h0 => hf.fderiv_ne_zero p h0)
    (fun p _ h0 => fderiv_comp_diffeomorph_ne_zero hg φ h0)
    (fun p _ => by simp only [comp_apply, lt_iff_le_and_ne, hle p, Ne, hzero p])
    fun p _ => hzero p
  let s : Plane → ℝ := fun p => Real.sqrt (u p)
  have hsq : ∀ p, 0 < s p := fun p => Real.sqrt_pos.2 (hupos p trivial)
  have hs : ContDiff ℝ ∞ s := (contDiffOn_univ.1 hu).sqrt fun p => (hupos p trivial).ne'
  let A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient :=
    { toFun := fun q => (φ q.1, s q.1 • q.2)
      invFun := fun q => (φ.symm q.1, (s (φ.symm q.1))⁻¹ • q.2)
      left_inv := fun q => by
        simp [smul_smul, inv_mul_cancel₀ (hsq q.1).ne']
      right_inv := fun q => by
        simp [smul_smul, mul_inv_cancel₀ (hsq (φ.symm q.1)).ne']
      contMDiff_toFun :=
        ((hφ.comp contDiff_fst).prodMk ((hs.comp contDiff_fst).smul contDiff_snd)).contMDiff
      contMDiff_invFun := by
        have h1 : ContDiff ℝ ∞ fun q : Ambient => φ.symm q.1 :=
          φ.symm.contMDiff.contDiff.comp contDiff_fst
        exact (h1.prodMk (((hs.comp h1).inv fun q => (hsq _).ne').smul contDiff_snd)).contMDiff }
  refine ⟨A, fun q => ⟨u q.1, hupos q.1 trivial, ?_⟩, fun _ => rfl⟩
  change g (φ q.1) + ‖s q.1 • q.2‖ ^ 2 = u q.1 * (f q.1 + ‖q.2‖ ^ 2)
  rw [show g (φ q.1) = u q.1 * f q.1 from hueq q.1 trivial, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (hupos q.1 trivial).le, mul_add]

/-- **Round configurations with equally many holes give the same body.** -/
theorem IsRound.exists_ambient (h : IsRound c r) {d : Fin n → Plane} {s : ℝ} (h' : IsRound d s) :
    ∃ A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient,
      ∀ q, ∃ u : ℝ, 0 < u ∧ spinFun (roundFun d s) (A q) = u * spinFun (roundFun c r) q := by
  set e : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr with he
  set a : Fin n → ℂ := fun i => e.symm (c i)
  set b : Fin n → ℂ := fun i => e.symm (d i)
  have hn : ∀ x : Plane, ‖e.symm x‖ = ‖x‖ := e.symm.norm_map
  obtain ⟨G, δ, hG, hδ, hG1, hG0⟩ := PlanarDiscs.exists_diffeo_discs (a := a) (b := b) h.pos h'.pos
    (e.symm.injective.comp h.injective) (e.symm.injective.comp h'.injective)
    (fun i => by simpa [a, hn] using h.norm_add_lt i)
    (fun i => by simpa [b, hn] using h'.norm_add_lt i)
    (fun i j hij => by simpa [a, ← map_sub, hn] using h.two_mul_lt i j hij)
    (fun i j hij => by simpa [b, ← map_sub, hn] using h'.two_mul_lt i j hij)
  let φ : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane :=
    { toEquiv := (e.symm.toEquiv.trans G.toEquiv).trans e.toEquiv
      contMDiff_toFun := (e.contDiff.comp (hG.contDiff.comp e.symm.contDiff)).contMDiff
      contMDiff_invFun := (e.contDiff.comp (hG.contDiff_symm.comp e.symm.contDiff)).contMDiff }
  have hφ : ∀ p, φ p = e (G (e.symm p)) := fun _ => rfl
  have hφn : ∀ p, ‖φ p‖ = ‖G (e.symm p)‖ := fun p => e.norm_map _
  have hφd : ∀ p i, ‖φ p - d i‖ = ‖G (e.symm p) - b i‖ := fun p i => by
    rw [← hn (φ p - d i), map_sub, hφ, e.symm_apply_apply]
  have hdisc : ∀ z : ℂ, ∀ i, ‖z - a i‖ < r ↔ ‖G z - b i‖ < s := fun z i => by
    have hr := h.pos
    have hs := h'.pos
    constructor <;> intro hz
    · rw [hG1 i z (by rw [dist_eq_norm]; linarith), add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hs hr).le, div_mul_eq_mul_div, div_lt_iff₀ hr]
      gcongr
    · set v : ℂ := a i + (r / s) • (G z - b i) with hv
      have hvn : ‖v - a i‖ < r := by
        rw [hv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hr hs).le,
          div_mul_eq_mul_div, div_lt_iff₀ hs]
        gcongr
      have hGv : G v = G z := by
        rw [hG1 i v (by rw [dist_eq_norm]; linarith), hv, add_sub_cancel_left, smul_smul,
          show s / r * (r / s) = 1 by field_simp, one_smul, add_sub_cancel]
      rwa [G.injective hGv] at hvn
  have hout : ∀ z : ℂ, 1 < ‖z‖ ↔ 1 < ‖G z‖ := fun z => by
    constructor <;> intro hz
    · rwa [hG0 z (by linarith)]
    · have h1 : G (G z) = G z := hG0 _ (by linarith)
      rwa [G.injective h1] at hz
  refine (exists_lift h.isDefining h'.isDefining φ fun p => ?_).imp fun _ hA => hA.1
  rw [h.roundFun_nonpos_iff, h'.roundFun_nonpos_iff, hφn, ← hn p]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · simpa only [not_lt] using not_congr (hout (e.symm p))
  · rw [hφd, ← hn (p - c i), map_sub]
    simpa only [not_lt] using not_congr (hdisc (e.symm p) i)

/-- The coordinates `(q₀, q₁), (q₂, q₃)` of four-space. -/
def splitEquiv : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (!₂[q 0, q 1], !₂[q 2, q 3])
      invFun := fun p => !₂[p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp
      map_smul' := fun a x => by ext i <;> fin_cases i <;> simp
      left_inv := fun q => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i <;> fin_cases i <;> simp }

/-- **The model is spun from a round configuration.** -/
theorem exists_round_eq_height (k : ℕ) :
    ∃ (c : Fin k → Plane) (r : ℝ), IsRound c r ∧
      ∀ q, spinFun (roundFun c r) (splitEquiv q) = Model.height k q := by
  refine ⟨fun i => !₂[-1 + (2 * (i : ℝ) + 1) / k, 0], 1 / (3 * max (k : ℝ) 1), ⟨by positivity,
    fun i => ?_, fun i j hij => ?_⟩, fun q => ?_⟩
  · have h1 := Surface.StandardModel.neg_one_lt_centre_sub_radius i
    have h2 := Surface.StandardModel.centre_add_radius_lt_one i
    rw [max_eq_left (Nat.one_le_cast.2 (Fin.pos i)), EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    rcases abs_cases (-1 + (2 * (i : ℝ) + 1) / k : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] <;> linarith
  · have h1 := Surface.StandardModel.three_radius_lt_abs_centre_sub hij
    rw [max_eq_left (Nat.one_le_cast.2 (Fin.pos i)), EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq_eq_abs]
    linarith [Surface.StandardModel.radius_pos i]
  · have e1 : ∀ i : Fin k, ‖(splitEquiv q).1 - !₂[-1 + (2 * (i : ℝ) + 1) / k, 0]‖ ^ 2 -
        (1 / (3 * max (k : ℝ) 1)) ^ 2 = Surface.StandardModel.hole k i (q 0) (q 1) := fun i => by
      rw [max_eq_left (Nat.one_le_cast.2 (Fin.pos i)), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [Surface.StandardModel.hole, splitEquiv]
    have e2 : ‖(splitEquiv q).1‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 ∧
        ‖(splitEquiv q).2‖ ^ 2 = q 2 ^ 2 + q 3 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, splitEquiv]
    simp only [spinFun, roundFun, e1, e2.1, e2.2, Model.height,
      Surface.StandardModel.profile_eq]
    ring

end HandleCalculus
