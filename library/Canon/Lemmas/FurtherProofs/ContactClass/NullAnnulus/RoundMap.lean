/-
The coordinates about a point of the binding of an open book.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairBook

/-!
# The coordinates about a point of the binding

The coordinates are a point `ζ` of the half plane `-40 < im ζ` and an angle `θ`.  They are smooth
and immersed.  Two points of the box `|re ζ| ≤ 36` with one image have one `ζ` and one `e^{iθ}`.

## Main results

* `FurtherProofs.ContactClass.contMDiff_roundMap`: the coordinates are smooth.
* `FurtherProofs.ContactClass.injective_mfderiv_roundMap`: immersions to them are immersed.
* `FurtherProofs.ContactClass.eq_of_roundMap_eq`, `roundMap_eq_iff`: the points with one image.
* `FurtherProofs.ContactClass.isOpen_roundImage`, `isCompact_roundImage`: the points over an open
  or a compact set.
* `FurtherProofs.ContactClass.IsTurnedBook.angle_roundMap`, `turn_roundMap`: the angle of the open
  book and the turn of its pages.
-/

open Set Function Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

section

variable {T : Knot.Tube L} {j : Fin n} {t₀ σ : ℝ}

/-- The coordinates are smooth. -/
theorem contMDiff_roundMap :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2 := by
  refine (T.contMDiff_self j).comp (f := fun p : ℂ × ℝ => (t₀ + σ * p.1.re,
    ((σ * (40 + p.1.im) : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I))) (ContDiff.contMDiff ?_)
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact (contDiff_const.add (contDiff_const.mul h1)).prodMk ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_const.add h2))).mul (h3.mul contDiff_const).cexp)

/-- Immersions to the coordinates are immersed off the binding. -/
theorem injective_mfderiv_roundMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Z : E → ℂ}
    {θ : E → ℝ} {p : E} {Z' : E →L[ℝ] ℂ} {θ' : E →L[ℝ] ℝ} (hσ : σ ≠ 0) (hZ : HasFDerivAt Z Z' p)
    (hθ : HasFDerivAt θ θ' p) (h : -40 < (Z p).im) (hi : ∀ v, Z' v = 0 → θ' v = 0 → v = 0) :
    Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) (fun q => roundMap T j t₀ σ (Z q) (θ q)) p) := by
  have h1 := ((Complex.reCLM.hasFDerivAt.comp p hZ).const_mul σ).const_add t₀
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp p
    (((Complex.imCLM.hasFDerivAt.comp p hZ).const_add 40).const_mul σ)
  have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp p hθ).mul_const Complex.I).cexp
  have h4 := h1.prodMk (h2.mul h3)
  have h5 := (((T.contMDiff_self j).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    h4.hasMFDerivAt).mfderiv
  refine (congrArg (fun f : E →L[ℝ] EuclideanSpace ℝ (Fin 3) => Injective f) h5).mpr
    ((T.mfderiv_self_injective j _).comp ((injective_iff_map_eq_zero _).2 fun v hv => ?_))
  have h6 : σ * (Z' v).re = 0 := congrArg Prod.fst hv
  have h7 : ((σ * (40 + (Z p).im) : ℝ) : ℂ) * (Complex.exp (θ p * Complex.I) *
      (Complex.I * (θ' v : ℂ))) + Complex.exp (θ p * Complex.I) * ((σ * (Z' v).im : ℝ) : ℂ) = 0 :=
    congrArg Prod.snd hv
  have h8 : ((σ * (Z' v).im : ℝ) : ℂ) + ((σ * (40 + (Z p).im) * θ' v : ℝ) : ℂ) * Complex.I = 0 :=
    mul_left_cancel₀ (Complex.exp_ne_zero (θ p * Complex.I)) (by
      rw [mul_zero, ← h7]
      push_cast
      ring)
  obtain ⟨h9, h10⟩ := Complex.ext_iff.1 h8
  have h11 : σ = 0 ∨ (Z' v).im = 0 := by simpa using h9
  have h12 : (σ = 0 ∨ 40 + (Z p).im = 0) ∨ θ' v = 0 := by simpa using h10
  exact hi v (Complex.ext ((mul_eq_zero.1 h6).resolve_left hσ) (h11.resolve_left hσ))
    (h12.resolve_left (not_or.2 ⟨hσ, (by linarith : 0 < 40 + (Z p).im).ne'⟩))

/-- **The coordinates about the binding are injective**: the point of the half plane is determined,
and the angle too unless this point lies on the binding. -/
theorem eq_of_roundMap_eq (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ ζ' : ℂ} {θ θ' : ℝ}
    (h : roundMap T j t₀ σ ζ θ = roundMap T j t₀ σ ζ' θ') (hr : |ζ.re| ≤ 36) (hi : -40 ≤ ζ.im)
    (hr' : |ζ'.re| ≤ 36) (hi' : -40 ≤ ζ'.im) :
    ζ = ζ' ∧ (ζ.im ≠ -40 → ∃ k : ℤ, θ - θ' = k * (2 * π)) := by
  obtain ⟨-, h1, k, hk⟩ := T.injective h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_of_nonneg (by nlinarith), Complex.norm_of_nonneg (by nlinarith), mul_one, mul_one,
    mul_right_inj' hσ.ne', add_right_inj] at h2
  have h3 : k = 0 := by
    by_contra hne
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h5 : |σ * (ζ.re - ζ'.re)| = |(k : ℝ)| * (2 * π) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hk]
      congr 1
      ring
    rw [abs_mul, abs_of_pos hσ] at h5
    have h6 : |ζ.re - ζ'.re| ≤ 72 := (abs_sub _ _).trans (by linarith)
    nlinarith [Real.two_le_pi]
  rw [h3, Int.cast_zero, zero_mul] at hk
  refine ⟨Complex.ext ?_ h2, fun hne => ?_⟩
  · have h4 : σ * (ζ.re - ζ'.re) = 0 := by linarith
    linarith [(mul_eq_zero.1 h4).resolve_left hσ.ne']
  · rw [← h2] at h1
    have h4 : ((σ * (40 + ζ.im) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero hσ.ne' fun h => hne (by linarith))
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h4 h1)
    refine ⟨m, ?_⟩
    have h5 : ((θ - θ' : ℝ) : ℂ) * Complex.I = ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hm
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h5

/-- Two points of the box with one image have one coordinate in the half plane and one direction. -/
theorem roundMap_eq_iff (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ ζ' : ℂ} {θ θ' : ℝ} (hζ : |ζ.re| ≤ 36)
    (hζ' : |ζ'.re| ≤ 36) (hi : -40 < ζ.im) (hi' : -40 < ζ'.im) :
    roundMap T j t₀ σ ζ θ = roundMap T j t₀ σ ζ' θ' ↔
      ζ = ζ' ∧ Complex.exp (θ * Complex.I) = Complex.exp (θ' * Complex.I) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := eq_of_roundMap_eq hσ hσ1 h hζ hi.le hζ' hi'.le
    obtain ⟨k, hk⟩ := h2 hi.ne'
    refine ⟨h1, Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩⟩
    rw [sub_eq_iff_eq_add.1 hk]
    push_cast
    ring
  · rintro ⟨rfl, h⟩
    rw [roundMap, roundMap, h]

end

variable (T : Knot.Tube L) (j : Fin n) (t₀ : ℝ) {σ : ℝ}

/-- The coordinates are continuous. -/
theorem continuous_roundMap (σ : ℝ) :
    Continuous fun p : ℂ × ℝ => roundMap T j t₀ σ p.1 p.2 :=
  contMDiff_roundMap.continuous

/-- The points over a set of the half plane. -/
def roundImage (σ : ℝ) (O : Set ℂ) : Set M := {x | ∃ ζ ∈ O, ∃ θ, roundMap T j t₀ σ ζ θ = x}

/-- The points over a compact set are a compact set. -/
theorem isCompact_roundImage (σ : ℝ) {C : Set ℂ} (hC : IsCompact C) :
    IsCompact (roundImage T j t₀ σ C) := by
  convert (hC.prod (isCompact_Icc (a := -π) (b := π))).image (continuous_roundMap T j t₀ σ) using 1
  ext x
  constructor
  · rintro ⟨ζ, hζ, θ, rfl⟩
    refine ⟨(ζ, Complex.arg (Complex.exp (θ * Complex.I))),
      ⟨hζ, Ioc_subset_Icc_self (Complex.arg_mem_Ioc _)⟩, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
    simp only [roundMap, h]
  · rintro ⟨⟨ζ, θ⟩, ⟨hζ, -⟩, rfl⟩
    exact ⟨ζ, hζ, θ, rfl⟩

/-- The points over an open set of the half plane are an open set. -/
theorem isOpen_roundImage (hσ : 0 < σ) {O : Set ℂ} (hO : IsOpen O) (h : ∀ ζ ∈ O, -40 < ζ.im) :
    IsOpen (roundImage T j t₀ σ O) := by
  have h1 : roundImage T j t₀ σ O =
      T j '' {p : ℝ × ℂ | (⟨(p.1 - t₀) / σ, ‖p.2‖ / σ - 40⟩ : ℂ) ∈ O} := by
    ext x
    constructor
    · rintro ⟨ζ, hζ, θ, rfl⟩
      refine ⟨_, ?_, rfl⟩
      have h2 := h ζ hζ
      rw [mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith)]
      convert hζ using 1
      apply Complex.ext <;> field_simp <;> ring
    · rintro ⟨⟨t, w⟩, hp, rfl⟩
      refine ⟨_, hp, Complex.arg w, ?_⟩
      rw [roundMap]
      congr 2
      · field_simp
        ring
      · rw [show σ * (40 + (‖w‖ / σ - 40)) = ‖w‖ by field_simp; ring,
          Complex.norm_mul_exp_arg_mul_I]
  rw [h1]
  refine T.isOpenMap j _ (hO.preimage ?_)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

namespace IsTurnedBook

variable [IsManifold (𝓡 3) ∞ M] {T : Knot.Tube L} {j : Fin n} {t₀ : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The angle of the open book in the coordinates. -/
theorem angle_roundMap (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) {ζ : ℂ} (hi : -40 < ζ.im) (θ : ℝ) :
    ρ (roundMap T j t₀ σ ζ θ) = Complex.exp (θ * Complex.I) := by
  have h1 : (0 : ℝ) < σ * (40 + ζ.im) := by nlinarith
  have h2 : ((σ * (40 + ζ.im) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  rw [roundMap, h.angle_tube _ _ _ (mul_ne_zero h2 (Complex.exp_ne_zero _)), norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1.le,
    mul_div_cancel_left₀ _ h2]

/-- The pages turn by a change of the angle. -/
theorem turn_roundMap (h : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ}
    (hi : -40 ≤ ζ.im) (hi' : ζ.im ≤ 36) (u θ : ℝ) :
    H u (roundMap T j t₀ σ ζ θ) = roundMap T j t₀ σ ζ (θ + u) := by
  rw [roundMap, h.turn_tube, roundMap, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  · congr 2
    ring
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith)]
    nlinarith

end IsTurnedBook

end FurtherProofs.ContactClass
