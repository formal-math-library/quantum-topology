import Canon.Lemmas.FreeFermion.LocalizerHom

/-!
# Full diagonal weights

The class of the localizers does not change if the weight between a site and itself is raised to
one. A constant term of the coefficients then passes to the localizer unchanged.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped unitInterval

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {e : G.ι → ℤˣ} {Y : Set X}
  {n : Type} [Fintype n] [DecidableEq n] {N M : ℕ}

/-- The standard weights with ones on the diagonal. -/
noncomputable def fullWeight (μ : ℝ) (i l : Site M) : ℝ := if i = l then 1 else stdWeight μ i l

/-- The interpolation from the standard to the full weights. -/
noncomputable def fullMix (μ : ℝ) (t : ℝ) (i l : Site M) : ℝ :=
  (1 - t) * stdWeight μ i l + t * fullWeight μ i l

/-- The full weights are symmetric and even. -/
lemma isWeight_fullWeight (μ : ℝ) : IsWeight (fullWeight (M := M) μ) := by
  refine ⟨fun i l => ?_, fun r i l => ?_⟩
  · simp only [fullWeight, eq_comm (a := i), (isWeight_stdWeight μ).symm i l]
  · simp only [fullWeight, (isWeight_stdWeight μ).refl r i l]
    exact if_congr ⟨fun h => by simpa using congrArg (siteAct r) h, congrArg _⟩ rfl rfl

/-- The full weights form a shape. -/
lemma isShape_full (τ : G.ι → C(X, X)) (μ : ℝ) :
    IsShape τ (fun _ => fullWeight (M := M) μ) fun _ => prof μ :=
  ⟨fun _ _ => continuous_const, fun _ => continuous_const, fun _ => isWeight_fullWeight μ,
    fun _ => prof_siteAct μ, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The interpolated weights form a shape on the cylinder. -/
lemma isShape_fullMix (τ : G.ι → C(X, X)) (μ : ℝ) :
    IsShape (M := M) (cylinderAct τ) (fun p => fullMix μ p.2) fun _ => prof μ where
  continuous_weight i l := by unfold fullMix; fun_prop
  continuous_profile i := continuous_const
  weight p := ⟨fun i l => by
      simp only [fullMix, (isWeight_stdWeight μ).symm i l, (isWeight_fullWeight μ).symm i l],
    fun r i l => by
      simp only [fullMix, (isWeight_stdWeight μ).refl r i l, (isWeight_fullWeight μ).refl r i l]⟩
  odd _ r i := prof_siteAct _ r i
  weight_invariant _ _ := rfl
  profile_invariant _ _ := rfl

/-- At a large scale the interpolated localizer of coefficients with a given bound and gap is
invertible. -/
lemma eventually_isUnit_fullMix (n : Type) [Fintype n] [DecidableEq n] (K : ℕ) {m C : ℝ}
    (hm : 0 < m) (hC : 0 ≤ C) :
    ∀ᶠ μ : ℝ in atTop, ∀ (M : ℕ), μ + K ≤ M → ∀ {X : Type} [TopologicalSpace X]
      {τ : G.ι → C(X, X)} {R : Rep G n} {a : ℤ → X → Matrix n n ℂ}, IsCoef R τ e K a → ∀ x,
      (∀ d s t, ‖a d x s t‖ ≤ C) → (∀ z v, m * nrm v ≤ nrm (lau K a x z *ᵥ v)) → ∀ t : I,
      IsUnit (localizer a (fun _ => fullMix (M := M) μ t) (fun _ => prof μ) x) := by
  set ρ : ℝ := Fintype.card n * (2 * K + 1) * C
  have hρ : 0 ≤ ρ := by positivity
  set A : ℝ := 2 * ((2 / m) ^ 2 + (2 * (ρ * 1 + m) / m) ^ 2)
  have hA : 0 ≤ A := by positivity
  set η : ℝ := min (m / 2 / (ρ + 1)) (1 / 2 / ((A + 1) * (ρ + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_slow K hη, eventually_gt_atTop (0 : ℝ)] with μ hμ hμ0
  intro M hM X _ τ R a ha x hCx hlow t
  refine isUnit_localizer (b₀ := 1) ha hm hη.le zero_le_one hlow hCx
    ((isShape_fullMix τ μ).weight (x, t))
    (θ := siteCut μ) (siteCut_eq_zero hμ0 hM) (fun i l h => ?_) (fun i l h => ?_)
    (fun i => one_le_cut_add_abs _) rfl ?_ ?_
  · have h1 := (hμ M i l h).1
    have ht := t.2
    by_cases hil : i = l
    · subst hil
      simp only [fullMix, fullWeight, if_true]
      have h2 := one_le_cut_add_abs (prof μ i)
      have h3 := cut_mem (prof μ i)
      rw [abs_of_nonneg h3.1] at h2
      simp only [siteCut] at h1 ⊢
      rw [abs_le] at h1 ⊢
      constructor <;> nlinarith [ht.1, ht.2, abs_nonneg (prof μ i)]
    · simp only [fullMix, fullWeight, if_neg hil, ← add_mul, sub_add_cancel, one_mul]
      linarith [abs_nonneg (prof μ l)]
  · by_cases hil : i = l
    · simp [hil, hη.le]
    · simpa only [fullMix, fullWeight, if_neg hil, ← add_mul, sub_add_cancel, one_mul] using
        (hμ M i l h).2
  · calc ρ * η ≤ (ρ + 1) * (m / 2 / (ρ + 1)) :=
          mul_le_mul (by linarith) (min_le_left _ _) hη.le (by linarith)
      _ = m / 2 := by field_simp
  · calc A * (ρ * η) ≤ (A + 1) * ((ρ + 1) * (1 / 2 / ((A + 1) * (ρ + 1)))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
          exact mul_le_mul (by linarith) (min_le_right _ _) hη.le (by linarith)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num

variable [CompactSpace X]

/-- The stable class is computed by the full weights. -/
lemma eventually_fullWeight (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ μ : ℝ in atTop, ∀ M : ℕ, μ + N ≤ M →
      (∀ x (t : I),
        IsUnit (localizer (coef N d.H) (fun _ => fullMix (M := M) μ t) (fun _ => prof μ) x) ∧
        IsUnit (localizer (coef N d.H₀) (fun _ => fullMix (M := M) μ t) (fun _ => prof μ) x)) ∧
      ∀ (hu : ∀ x,
          IsUnit (localizer (coef N d.H) (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) x))
        (hu₀ : ∀ x,
          IsUnit (localizer (coef N d.H₀) (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) x)),
        locClass d = Phases.cls (localizerPair d.rep e (coef N d.H) (coef N d.H₀)
          (fun _ => fullWeight (M := M) μ) (fun _ => prof μ) (isCoef_coef d.ham N)
          (isCoef_coef d.ham₀ N) (fun k _ hx => coef_congr N k fun _ => d.eqOn ⟨hx, trivial⟩)
          (isShape_full τ μ) hu hu₀) := by
  obtain ⟨m, hm, ε, hε, gap⟩ := exists_gap d.ham
  obtain ⟨m', hm', ε', hε', gap'⟩ := exists_gap d.ham₀
  obtain ⟨C, hC, bd⟩ := exists_entry_bound d.ham.continuous
  obtain ⟨C', hC', bd'⟩ := exists_entry_bound d.ham₀.continuous
  filter_upwards [locClass_spec d, tendsto_lau_coef d.ham.continuous hε,
    tendsto_lau_coef d.ham₀.continuous hε'] with N hN hl hl'
  filter_upwards [hN, eventually_isUnit_fullMix (G := G) (e := e) n N hm hC,
    eventually_isUnit_fullMix (G := G) (e := e) n N hm' hC'] with μ hμ hfull hfull' M hM
  have hmix : ∀ x (t : I),
      IsUnit (localizer (coef N d.H) (fun _ => fullMix (M := M) μ t) (fun _ => prof μ) x) ∧
      IsUnit (localizer (coef N d.H₀) (fun _ => fullMix (M := M) μ t) (fun _ => prof μ) x) :=
    fun x t => ⟨hfull M hM (isCoef_coef d.ham N) x
      (fun k s u => norm_coef_le N s u (fun z => bd (x, z) s u) k)
      (fun z => gap x z _ (hl x z)) t,
      hfull' M hM (isCoef_coef d.ham₀ N) x
      (fun k s u => norm_coef_le N s u (fun z => bd' (x, z) s u) k)
      (fun z => gap' x z _ (hl' x z)) t⟩
  refine ⟨hmix, fun hu hu₀ => ?_⟩
  obtain ⟨r, hr⟩ := hμ M hM
  rw [← hr, locVal_eq r]
  have cyl : ∀ {F}, IsHam d.rep (loopAct τ e) F →
      IsCoef d.rep (cylinderAct τ) e N fun k (p : X × I) => coef N F k p.1 := fun hF =>
    have h := isCoef_coef hF N
    ⟨fun k => (h.continuous k).comp continuous_fst, fun k p => h.band k p.1,
      fun k p => h.herm k p.1, fun i k p => h.equiv i k p.1⟩
  exact cls_localizer_homotopy d.rep (cyl d.ham) (cyl d.ham₀)
    (fun k p hp => coef_congr N k fun _ => d.eqOn ⟨hp.1, trivial⟩) (isShape_fullMix τ μ)
    (fun p => (hmix p.1 p.2).1) (fun p => (hmix p.1 p.2).2) _ _ rfl rfl
    (fun x => by simp [locPair, localizerPair, localizer, locMat, fullMix])
    (fun x => by simp [locPair, localizerPair, localizer, locMat, fullMix])
    (fun x => by simp [localizerPair, localizer, locMat, fullMix])
    (fun x => by simp [localizerPair, localizer, locMat, fullMix])

end FreeFermion
