import Canon.Lemmas.FreeFermion.Smoothing
import Canon.Lemmas.FreeFermion.Profile
import Canon.Lemmas.FreeFermion.LocalizerMoves
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The stable value of the spectral localizer

For a pair of Hamiltonians on `X × S¹` the class of the pair of localizers does not depend on the
degree of the smoothing, the scale and the window once they are large enough.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped unitInterval

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {e : G.ι → ℤˣ}
  {Y : Set X} {n : Type} [Fintype n] [DecidableEq n] {N K M : ℕ}

/-- A band is a band for every larger width. -/
lemma IsCoef.mono {R : Rep G n} {a : ℤ → X → Matrix n n ℂ} (ha : IsCoef R τ e N a) (h : N ≤ K) :
    IsCoef R τ e K a :=
  ⟨ha.continuous, fun d x hd => ha.band d x (lt_of_le_of_lt (by exact_mod_cast h) hd), ha.herm,
    ha.equiv⟩

/-- The Laurent polynomial does not depend on the width of the band. -/
lemma IsCoef.lau_eq {R : Rep G n} {a : ℤ → X → Matrix n n ℂ} (ha : IsCoef R τ e N a) (h : N ≤ K)
    (x : X) (z : Circle) : lau K a x z = lau N a x z := by
  refine (sum_subset (Icc_subset_Icc (by omega) (by omega)) fun d _ hd => ?_).symm
  rw [ha.band d x, smul_zero]
  by_contra hd'
  exact hd (mem_Icc.2 (abs_le.1 (not_lt.1 hd')))

/-- The constant shape at one scale. -/
lemma isShape_std (τ : G.ι → C(X, X)) (μ : ℝ) :
    IsShape τ (fun _ => stdWeight (M := M) μ) fun _ => prof μ :=
  ⟨fun _ _ => continuous_const, fun _ => continuous_const, fun _ => isWeight_stdWeight μ,
    fun _ => prof_siteAct μ, fun _ _ => rfl, fun _ _ => rfl⟩

/-- At a large scale the localizer of coefficients with a given bound and gap is invertible. -/
lemma eventually_isUnit (n : Type) [Fintype n] [DecidableEq n] (K : ℕ) {m C : ℝ} (hm : 0 < m)
    (hC : 0 ≤ C) :
    ∀ᶠ μ : ℝ in atTop, ∀ (M : ℕ), μ + K ≤ M → ∀ {X : Type} [TopologicalSpace X]
      {τ : G.ι → C(X, X)} {R : Rep G n} {a : ℤ → X → Matrix n n ℂ}, IsCoef R τ e K a → ∀ x,
      (∀ d s t, ‖a d x s t‖ ≤ C) → (∀ z v, m * nrm v ≤ nrm (lau K a x z *ᵥ v)) →
      IsUnit (fromBlocks (locMat a (stdWeight (M := M) μ) x) (posMat n (prof μ))
        (posMat n (prof μ)) (-locMat a (stdWeight (M := M) μ) x)) := by
  set ρ : ℝ := Fintype.card n * (2 * K + 1) * C
  have hρ : 0 ≤ ρ := by positivity
  set A : ℝ := 2 * ((2 / m) ^ 2 + (2 * (ρ * 0 + m) / m) ^ 2)
  have hA : 0 ≤ A := by positivity
  set η : ℝ := min (m / 2 / (ρ + 1)) (1 / 2 / ((A + 1) * (ρ + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_slow K hη, eventually_gt_atTop (0 : ℝ)] with μ hμ hμ0
  intro M hM X _ τ R a ha x hCx hlow
  refine isUnit_localizer (b₀ := 0) ha hm hη.le le_rfl hlow hCx (isWeight_stdWeight μ)
    (θ := siteCut μ) (siteCut_eq_zero hμ0 hM) (fun i l h => ?_) (fun i l h => (hμ M i l h).2)
    (fun i => one_le_cut_add_abs _) rfl ?_ ?_
  · simpa using (hμ M i l h).1
  · calc ρ * η ≤ (ρ + 1) * (m / 2 / (ρ + 1)) :=
          mul_le_mul (by linarith) (min_le_left _ _) hη.le (by linarith)
      _ = m / 2 := by field_simp
  · calc A * (ρ * η) ≤ (A + 1) * ((ρ + 1) * (1 / 2 / ((A + 1) * (ρ + 1)))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
          exact mul_le_mul (by linarith) (min_le_right _ _) hη.le (by linarith)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num

variable [CompactSpace X]

/-- A continuous gapped family on `X × S¹` has a gap which survives small entrywise changes. -/
lemma exists_gap {R : Rep G n} {F : X × Circle → Matrix n n ℂ} (hF : IsHam R (loopAct τ e) F) :
    ∃ m > 0, ∃ ε > 0, ∀ x z (A : Matrix n n ℂ), (∀ s t, ‖A s t - F (x, z) s t‖ ≤ ε) →
      ∀ v, m * nrm v ≤ nrm (A *ᵥ v) := by
  obtain ⟨c, hc, hlow⟩ := exists_lower_bound hF.continuous hF.unit
  refine ⟨c / 2, half_pos hc, c / 2 / (Fintype.card n + 1), by positivity, fun x z A hA v => ?_⟩
  have h1 := hlow (x, z) v
  have h2 : nrm ((F (x, z) - A) *ᵥ v) ≤ Fintype.card n * (c / 2 / (Fintype.card n + 1)) * nrm v :=
    nrm_mulVec_le_of_entry _ (by positivity) (fun s t => by
      rw [Matrix.sub_apply, norm_sub_rev]; exact hA s t) v
  have h3 : (Fintype.card n : ℝ) * (c / 2 / (Fintype.card n + 1)) ≤ c / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have h4 := nrm_le_add_nrm_sub (F (x, z) *ᵥ v) (A *ᵥ v)
  rw [← sub_mulVec] at h4
  nlinarith [mul_le_mul_of_nonneg_right h3 (nrm_nonneg v)]

/-- The entries of a continuous family are bounded. -/
lemma exists_entry_bound {F : X × Circle → Matrix n n ℂ} (hF : Continuous F) :
    ∃ B, 0 ≤ B ∧ ∀ p s t, ‖F p s t‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_finsetSum univ fun s _ =>
    continuous_finsetSum univ fun t _ => (hF.matrix_elem s t).norm)).bddAbove
  refine ⟨max B 0, le_max_right _ _, fun p s t => ?_⟩
  refine ((single_le_sum (f := fun t => ‖F p s t‖) (fun _ _ => norm_nonneg _) (mem_univ t)).trans
    (single_le_sum (f := fun s => ∑ t, ‖F p s t‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ s))).trans ?_
  exact (hB ⟨p, rfl⟩).trans (le_max_left _ _)

/-- The smoothed families are eventually uniformly gapped and bounded, and so is every
interpolation between two of them. -/
lemma exists_uniform_gap {R : Rep G n} {F : X × Circle → Matrix n n ℂ}
    (hF : IsHam R (loopAct τ e) F) :
    ∃ m > 0, ∃ C, 0 ≤ C ∧ ∃ N₀, ∀ N ≥ N₀, ∀ N' ≥ N₀, ∀ K, N ≤ K → N' ≤ K → ∀ (x : X) (t : I),
      let a := fun d => ((1 - t : ℝ) : ℂ) • coef N F d x + ((t : ℝ) : ℂ) • coef N' F d x
      (∀ d s u, ‖a d s u‖ ≤ C) ∧
      ∀ (z : Circle) v, m * nrm v ≤ nrm ((∑ d ∈ Icc (-(K : ℤ)) K, (z : ℂ) ^ d • a d) *ᵥ v) := by
  obtain ⟨m, hm, ε, hε, hgap⟩ := exists_gap hF
  obtain ⟨C, hC0, hC⟩ := exists_entry_bound hF.continuous
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_lau_coef hF.continuous hε)
  refine ⟨m, hm, C, hC0, N₀, fun N hN N' hN' K hK hK' x t => ?_⟩
  have ht := t.2
  have hconv : ∀ p q : ℂ, ∀ B : ℝ, ‖p‖ ≤ B → ‖q‖ ≤ B →
      ‖((1 - t : ℝ) : ℂ) * p + ((t : ℝ) : ℂ) * q‖ ≤ B := fun p q B hp hq => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2]
  refine ⟨fun d s u => ?_, fun z => hgap x z _ fun s u => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact hconv _ _ _ (norm_coef_le N s u (fun z => hC _ _ _) d)
      (norm_coef_le N' s u (fun z => hC _ _ _) d)
  · simp only [smul_add, smul_comm _ ((1 - t : ℝ) : ℂ), smul_comm _ ((t : ℝ) : ℂ), sum_add_distrib,
      ← smul_sum]
    rw [show (∑ d ∈ Icc (-(K : ℤ)) K, (z : ℂ) ^ d • coef N F d x) = lau N (coef N F) x z from
        (isCoef_coef hF N).lau_eq hK x z,
      show (∑ d ∈ Icc (-(K : ℤ)) K, (z : ℂ) ^ d • coef N' F d x) = lau N' (coef N' F) x z from
        (isCoef_coef hF N').lau_eq hK' x z]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ((1 - t : ℝ) : ℂ) * lau N (coef N F) x z s u +
        ((t : ℝ) : ℂ) * lau N' (coef N' F) x z s u - F (x, z) s u =
        ((1 - t : ℝ) : ℂ) * (lau N (coef N F) x z s u - F (x, z) s u) +
        ((t : ℝ) : ℂ) * (lau N' (coef N' F) x z s u - F (x, z) s u) by push_cast; ring]
    exact hconv _ _ _ (hN₀ N hN x z s u) (hN₀ N' hN' x z s u)

omit [CompactSpace X]

/-- The localizers at this degree, scale and window are invertible. -/
def Ready (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) (N : ℕ) (μ : ℝ) (M : ℕ) : Prop :=
  (∀ x, IsUnit (localizer (coef N d.H) (fun _ => stdWeight (M := M) μ) (fun _ => prof μ) x)) ∧
    ∀ x, IsUnit (localizer (coef N d.H₀) (fun _ => stdWeight (M := M) μ) (fun _ => prof μ) x)

/-- The pair of localizers at this degree, scale and window. -/
noncomputable def locPair (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) (N : ℕ) (μ : ℝ) (M : ℕ)
    (h : Ready d N μ M) : Data (G.ext e) (extAct e τ) Y ((n × Site M) ⊕ (n × Site M)) :=
  localizerPair d.rep e (coef N d.H) (coef N d.H₀) _ _ (isCoef_coef d.ham N) (isCoef_coef d.ham₀ N)
    (fun k x hx => coef_congr N k fun _ => d.eqOn ⟨hx, trivial⟩) (isShape_std τ μ) h.1 h.2

open Classical in
/-- The class of the pair of localizers, zero where they are not invertible. -/
noncomputable def locVal (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) (N : ℕ) (μ : ℝ) (M : ℕ) :
    Phases (G.ext e) (extAct e τ) Y :=
  if h : Ready d N μ M then Phases.cls (locPair d N μ M h) else 0

/-- The class of the localizers where they are invertible. -/
lemma locVal_eq {d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n} {μ : ℝ} (h : Ready d N μ M) :
    locVal d N μ M = Phases.cls (locPair d N μ M h) := dif_pos h

/-- A larger window gives the same class. -/
lemma locVal_padding (d : Data G (loopAct τ e) (Y ×ˢ Set.univ) n) {μ : ℝ} {M' : ℕ} (hμ : 0 < μ)
    (hM : μ + N ≤ M) (hMM' : M ≤ M') (h : Ready d N μ M) (h' : Ready d N μ M') :
    locVal d N μ M' = locVal d N μ M := by
  rw [locVal_eq h, locVal_eq h']
  have hcut : ∀ i : Site M', (M : ℤ) < |i.pos| → siteCut μ i = 0 := fun i hi => by
    refine cut_eq_zero ?_
    rw [prof, abs_div, abs_of_pos hμ, one_le_div hμ]
    have : (M : ℝ) < |(i.pos : ℝ)| := by exact_mod_cast hi
    have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith
  refine cls_localizer_padding hMM' d.rep
    (fun x i l i' l' hi hl => by simp only [stdWeight, siteCut, prof, hi, hl])
    (fun x i i' hi => by simp only [prof, hi]) (fun x i l hil => ?_) _ _ rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rcases hil with hi | hl
  · simp [stdWeight, hcut i hi]
  · simp [stdWeight, hcut l hl]

end FreeFermion
