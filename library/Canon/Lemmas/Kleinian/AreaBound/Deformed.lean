/-
The area of surfaces deformed from one covered disc.
-/
import Canon.Lemmas.Kleinian.AreaBound.Cover
import Canon.Lemmas.Kleinian.Univalent.HalfPlane

/-!
# A uniform area bound over deformations

A deformed surface comes with an equivariant map of the closed disc to itself that is injective on
the circle into the circle.  Followed by the change of model from the conformal disc to the disc of
forms it is equivariant up to positive factors, on the closed disc by continuity, so the area of the
deformed surface is bounded by a number that depends only on the cover of the undeformed one.

## Main definitions

* `Kleinian.AreaBound.formDisc`: from the conformal disc to the disc of forms.

## Main results

* `Kleinian.AreaBound.exists_nonneg_diskForm_eq`: equivariance on the closed disc.
* `Kleinian.AreaBound.exists_volume_le_of_extension`: the bound.
-/

open Complex Metric Set MeasureTheory Function Kleinian.Univalent
open scoped UpperHalfPlane MatrixGroups ENNReal ComplexConjugate

noncomputable section

namespace Kleinian.AreaBound

/-- A point of the conformal disc about `i` in the disc of forms. -/
def formDisc (u : ℂ) : ℂ :=
  2 * conj u / ((1 + ‖u‖ ^ 2 : ℝ) : ℂ)

/-- It is continuous. -/
theorem continuous_formDisc : Continuous formDisc := by
  refine (continuous_const.mul Complex.continuous_conj).div₀ (by fun_prop) fun u => ?_
  exact_mod_cast (by positivity : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0)

/-- It keeps the closed disc, -/
theorem norm_formDisc_le (u : ℂ) : ‖formDisc u‖ ≤ 1 := by
  rw [formDisc, norm_div, norm_mul, Complex.norm_ofNat, norm_conj, norm_real,
    Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith [sq_nonneg (‖u‖ - 1)]

/-- and is the conjugation on the circle. -/
theorem formDisc_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : formDisc u = conj u := by
  rw [formDisc, hu]
  push_cast
  ring

/-- The disc coordinate about `i` of a point goes to its point in the disc of forms. -/
theorem formDisc_discCoord (z : ℍ) : formDisc (discCoord UpperHalfPlane.I z) = formPoint z := by
  have hy := z.im_pos
  have hne : ((z : ℂ) + I) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = I := rfl
  have e : discCoord UpperHalfPlane.I z = ((z : ℂ) - I) / ((z : ℂ) + I) := by
    rw [discCoord, hI, conj_I, sub_neg_eq_add]
  set D : ℝ := z.re ^ 2 + z.im ^ 2 + 1 with hD
  have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast (by positivity : D ≠ 0)
  have hden : (1 + ‖discCoord UpperHalfPlane.I z‖ ^ 2 : ℝ) =
      2 * D / normSq ((z : ℂ) + I) := by
    rw [e, ← normSq_eq_norm_sq, normSq_div, one_add_div (normSq_pos.2 hne).ne']
    congr 1
    simp [normSq_apply, hD]
    ring
  rw [formDisc, hden, e, map_div₀, map_sub, map_add, conj_I, ofReal_div,
    ← mul_conj ((z : ℂ) + I), map_add, conj_I]
  rw [mul_div_assoc', div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  have hne' : conj (z : ℂ) + -I ≠ 0 := by
    simpa [← sub_eq_add_neg, ← conj_I] using (map_ne_zero conj).2 hne
  rw [show (2 : ℂ) * (conj (z : ℂ) - -I) * (((z : ℂ) + I) * (conj (z : ℂ) + -I)) =
      2 * ((conj (z : ℂ) - -I) * ((z : ℂ) + I)) * (conj (z : ℂ) + -I) by ring,
    show (conj (z : ℂ) + -I) * ((2 * D : ℝ) : ℂ) = 2 * (D : ℂ) * (conj (z : ℂ) + -I) by
      push_cast; ring,
    mul_div_mul_right _ _ hne', mul_div_mul_left _ _ two_ne_zero, div_eq_iff hD0]
  apply Complex.ext <;> simp [formPoint, hD, sq] <;> field_simp <;> ring

/-- An image of the form of a point of the closed disc has positive trace. -/
theorem trace_formAct_diskForm_pos (g : SL(2, ℝ)) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    0 < formAct g (diskForm v) 0 + formAct g (diskForm v) 2 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two] at this
  have key : ∀ w : Fin 2 → ℝ, formAct g (squareForm w) 0 + formAct g (squareForm w) 2 =
      (g 0 0 * w 0 + g 0 1 * w 1) ^ 2 + (g 1 0 * w 0 + g 1 1 * w 1) ^ 2 := fun w => by
    rw [formAct_squareForm]
    simp [squareForm]
  rw [diskForm_eq_sum hv, map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  simp only [key]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun b _ => by positivity) fun h0 => ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by positivity).1 h0.symm
  have hw : ∀ b, diskRoot v b = 0 := fun b => by
    have h := hz b (Finset.mem_univ _)
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
      at h
    ext i
    fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one]
    · linear_combination g 1 1 * h.1 - g 0 1 * h.2 - diskRoot v b 0 * hdet
    · linear_combination g 0 0 * h.2 - g 1 0 * h.1 - diskRoot v b 1 * hdet
  have htr := congrArg (fun f : Fin 3 → ℝ => f 0 + f 2) (diskForm_eq_sum hv)
  simp [hw, diskForm, squareForm] at htr

/-- **Equivariance on the closed disc.**  A map of the closed disc equivariant on the open disc
is equivariant up to non-negative factors as a map into the disc of forms. -/
theorem exists_nonneg_diskForm_eq {h : SL(2, ℝ)} {σ g : ℂ → ℂ}
    (hσ : ContinuousOn σ (closedBall 0 1)) (hσm : MapsTo σ (closedBall 0 1) (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1))
    (hgb : MapsTo g (ball 0 1) (ball 0 1))
    (heq : ∀ u ∈ ball (0 : ℂ) 1, ∀ z : ℍ, g u = discCoord UpperHalfPlane.I z →
      g (σ u) = discCoord UpperHalfPlane.I (h • z))
    {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    ∃ k : ℝ, 0 ≤ k ∧
      diskForm (formDisc (g (σ u))) = k • formAct h (diskForm (formDisc (g u))) := by
  set Φ := fun u => formDisc (g u)
  set tr : (Fin 3 → ℝ) → ℝ := fun v => v 0 + v 2
  have hΦ : ContinuousOn Φ (closedBall 0 1) := continuous_formDisc.comp_continuousOn hg
  have hd : Continuous diskForm := continuous_pi fun i => by
    fin_cases i <;> simp [diskForm] <;> fun_prop
  have hL : ∀ u ∈ closedBall (0 : ℂ) 1, tr (formAct h (diskForm (Φ u))) • diskForm (Φ (σ u)) =
      (2 : ℝ) • formAct h (diskForm (Φ u)) := by
    have hball : EqOn (fun u => tr (formAct h (diskForm (Φ u))) • diskForm (Φ (σ u)))
        (fun u => (2 : ℝ) • formAct h (diskForm (Φ u))) (ball 0 1) := fun u hu => by
      set z : ℍ := ⟨discChart UpperHalfPlane.I (g u), mapsTo_discChart _ (hgb hu)⟩
      have hz : g u = discCoord UpperHalfPlane.I z := (discCoord_discChart _ (hgb hu)).symm
      simp only [Φ, heq u hu z hz, hz, formDisc_discCoord]
      obtain ⟨a, ha, hza⟩ : ∃ a : ℝ, 0 < a ∧ pointForm z = a • diskForm (formPoint z) :=
        ⟨_, by have := z.im_pos; positivity, (formPoint_spec z).2⟩
      obtain ⟨b, hb, hzb⟩ : ∃ b : ℝ, 0 < b ∧
          pointForm (h • z) = b • diskForm (formPoint (h • z)) :=
        ⟨_, by have := (h • z).im_pos; positivity, (formPoint_spec (h • z)).2⟩
      rw [pointForm_smul, hza, map_smul] at hzb
      have hv : formAct h (diskForm (formPoint z)) = (b / a) • diskForm (formPoint (h • z)) := by
        rw [div_eq_inv_mul, mul_smul, ← hzb, inv_smul_smul₀ ha.ne']
      rw [hv, smul_smul]
      congr 1
      simp [tr, diskForm]
      ring
    intro u hu
    have hc : ContinuousOn (fun u => formAct h (diskForm (Φ u))) (closedBall 0 1) :=
      (LinearMap.continuous_of_finiteDimensional _).comp_continuousOn (hd.comp_continuousOn hΦ)
    exact hball.of_subset_closure
      ((((continuous_apply 0).comp_continuousOn hc).add
        ((continuous_apply 2).comp_continuousOn hc)).smul
          (hd.comp_continuousOn (hΦ.comp hσ hσm)))
      (hc.const_smul (2 : ℝ)) ball_subset_closedBall
      (by rw [closure_ball (0 : ℂ) one_ne_zero]) hu
  have hpos : 0 < tr (formAct h (diskForm (Φ u))) :=
    trace_formAct_diskForm_pos h (norm_formDisc_le _)
  refine ⟨2 / tr (formAct h (diskForm (Φ u))), by positivity, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hL u hu, inv_smul_smul₀ hpos.ne']

/-- **The uniform area bound.**  All surfaces to which the closed disc maps equivariantly, with
the circle injectively into the circle, from one covered disc have area at most a bound depending
only on the number of indices of the cover up to the group. -/
theorem exists_volume_le_of_extension (M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ]
      [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] (ρ : G → SL(2, ℝ)) (F : Set ℍ) (A : Type*)
      (S : A → Set ℂ) (s : A → ℂ) (A₀ : Finset A) (σ : G → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ (γ : G) (τ : ℍ), γ • τ = ρ γ • τ) → IsFundamentalDomain G F (volume : Measure ℍ) →
      (∀ γ, ContinuousOn (σ γ) (closedBall 0 1) ∧
        MapsTo (σ γ) (closedBall 0 1) (closedBall 0 1)) →
      ContinuousOn g (closedBall 0 1) → MapsTo g (ball 0 1) (ball 0 1) →
      MapsTo g (sphere 0 1) (sphere 0 1) → InjOn g (sphere 0 1) →
      (∀ γ, ∀ u ∈ ball (0 : ℂ) 1, ∀ z : ℍ, g u = discCoord UpperHalfPlane.I z →
        g (σ γ u) = discCoord UpperHalfPlane.I (γ • z)) →
      (∀ a, s a ∈ closedBall (0 : ℂ) 1) → (∀ a, IsOpen (S a)) → ball (0 : ℂ) 1 ⊆ ⋃ a, S a →
      (∀ ξ ∈ sphere (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < δ →
        ∀ a, z ∈ S a → dist (s a) ξ < ε) →
      A₀.card ≤ M →
      (∀ z ∈ ball (0 : ℂ) 1, ∃ γ : G, ∀ a, z ∈ S a → ∃ a₀ ∈ A₀, s a = σ γ (s a₀)) →
      volume F ≤ C := by
  obtain ⟨C, hC, hle⟩ := exists_volume_le_of_cover M
  refine ⟨C, hC, fun G _ _ _ _ ρ F A S s A₀ σ g hρ hF hσ hg hgb hgs hgi heq hs hS hcover hlim hM
    hact => ?_⟩
  refine hle G ρ F A S s (formDisc ∘ g) A₀ hρ hF (continuous_formDisc.comp_continuousOn hg)
    (fun u _ => mem_closedBall_zero_iff.2 (norm_formDisc_le _)) ?_ ?_ hs hS hcover hlim hM
    fun z hz => ?_
  · intro u hu
    have h1 := mem_sphere_zero_iff_norm.1 (hgs hu)
    rw [mem_sphere_zero_iff_norm, comp_apply, formDisc_of_norm_eq_one h1, norm_conj, h1]
  · intro u hu v hv huv
    rw [comp_apply, comp_apply, formDisc_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (hgs hu)),
      formDisc_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (hgs hv))] at huv
    exact hgi hu hv ((starRingEnd ℂ).injective huv)
  · obtain ⟨γ, hγ⟩ := hact z hz
    refine ⟨γ, fun a ha => ?_⟩
    obtain ⟨a₀, ha₀, he⟩ := hγ a ha
    obtain ⟨k, hk, hke⟩ := exists_nonneg_diskForm_eq (h := ρ γ) (hσ γ).1 (hσ γ).2 hg hgb
      (fun u hu z hz => by rw [heq γ u hu z hz, hρ]) (hs a₀)
    exact ⟨a₀, ha₀, k, hk, by simpa [he] using hke⟩

end Kleinian.AreaBound
