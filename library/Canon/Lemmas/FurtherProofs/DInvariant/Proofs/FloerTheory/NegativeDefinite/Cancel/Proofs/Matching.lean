import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.PairChart

/-!
# Crossings from matched charts

Linear charts at a zero of index one and one of index two, such that the orbit of each point of
the section at the first passes the point of the section at the second with the proportional
coordinates, make a crossing: the time of transit is smooth, and near the middle everything stays
in the cubes of the charts.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isCrossing`: the crossing.
-/

noncomputable section

open Set Filter Canon Canon.MorseDynamics

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {p q : M} {χp χq : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {Rp Rq ρ r a c : ℝ}

/-- The section at index one is smooth. -/
theorem contDiff_lowerSection (ρ : ℝ) : ContDiff ℝ ∞ (lowerSection ρ) := by
  refine (contDiff_piLp (p := 2)).2 fun l => ?_
  fin_cases l
  · exact contDiff_euclidean.1 contDiff_id 0
  · exact contDiff_const
  · exact contDiff_euclidean.1 contDiff_id 1
  · exact contDiff_euclidean.1 contDiff_id 2

/-- The section at index two is smooth. -/
theorem contDiff_upperSection (r a c : ℝ) : ContDiff ℝ ∞ (upperSection r a c) := by
  refine (contDiff_piLp (p := 2)).2 fun l => ?_
  fin_cases l
  · exact contDiff_const
  · exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)
  · exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1)
  · exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id 2)

/-- **A crossing.**  Charts matched by the flow across the middle sections make a crossing. -/
theorem exists_isCrossing (hX : IsPseudoGradient f X) (hF : IsFlowOf φ X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hp : IsLinearChart X p 1 χp) (hq : IsLinearChart X q 2 χq)
    (hRp : coordBox Rp ⊆ χp.target) (hRq : coordBox Rq ⊆ χq.target) (hρ : |ρ| < Rp)
    (hr : |r| < Rq) (hρ0 : ρ ≠ 0) (hr0 : r ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hmatch : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), ∃ t,
      φ t (χp.symm (lowerSection ρ z)) = χq.symm (upperSection r a c z)) :
    ∃ (T : ℝ) (δ : EuclideanSpace ℝ (Fin 3) → ℝ) (η : ℝ),
      IsCrossing f X φ p q χp χq Rp Rq ρ r a c T δ η := by
  have hL := (contDiff_lowerSection ρ).continuous
  have hU := (contDiff_upperSection r a c).continuous
  have hbox : ∀ {A : ℝ} {v : EuclideanSpace ℝ (Fin 4)} (l : Fin 4), |v l| < A →
      (∀ l' ≠ l, v l' = 0) → v ∈ openBox A := fun {A v} l hl h0 l' => by
    rcases eq_or_ne l' l with rfl | e
    · exact hl
    · rw [h0 l' e, abs_zero]
      exact (abs_nonneg _).trans_lt hl
  have hL0 : lowerSection ρ 0 ∈ openBox Rp :=
    hbox 1 (by simpa [lowerSection] using hρ) fun l hl => by
      fin_cases l <;> simp [lowerSection] at hl ⊢
  have hU0 : upperSection r a c 0 ∈ openBox Rq :=
    hbox 0 (by simpa [upperSection] using hr) fun l hl => by
      fin_cases l <;> simp [upperSection] at hl ⊢
  have hP : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)),
      ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun z => χp.symm (lowerSection ρ z)) z := by
    filter_upwards [hL.continuousAt.eventually_mem (isOpen_openBox.mem_nhds hL0)] with z hz
    exact ((contMDiffOn_symm_of_mem_maximalAtlas hp.mem_atlas).contMDiffAt
      (χp.open_target.mem_nhds (hRp (openBox_subset hz)))).comp z
      (contDiff_lowerSection ρ).contMDiff.contMDiffAt
  obtain ⟨T, δ, hδ0, hδ⟩ := exists_transit hq hX hF hf hRq hP hU hU0 (l₀ := 0) hr0
    (by simp [morseSign]) (fun z => by simp [upperSection]) hmatch
  have hflow : ∀ (i : ℕ) (t : ℝ), Continuous fun w : EuclideanSpace ℝ (Fin 4) => linFlow i t w :=
    fun i t => (contDiff_linFlow (i := i)).continuous.comp (continuous_const.prodMk continuous_id)
  have hL1 : linFlow 1 lowerTime (lowerSection ρ 0) ∈ openBox Rp := by
    refine hbox 1 ?_ fun l hl => by fin_cases l <;> simp [lowerSection] at hl ⊢
    simp only [linFlow_apply, lowerSection, morseSign]
    simp [abs_mul]
    rw [lowerTime, Real.exp_neg, Real.exp_log (by norm_num)]
    linarith [abs_nonneg ρ]
  have hU1 : linFlow 2 (upperTime T) (upperSection r a c 0) ∈ openBox Rq := by
    refine hbox 0 ?_ fun l hl => by fin_cases l <;> simp [upperSection] at hl ⊢
    simp only [linFlow_apply, upperSection, morseSign]
    simp [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg r)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right T 0)))).trans_lt hr
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    ((((hL.continuousAt.eventually_mem (isOpen_openBox.mem_nhds hL0)).and
      (((hflow 1 lowerTime).comp hL).continuousAt.eventually_mem
        (isOpen_openBox.mem_nhds hL1))).and
      (hU.continuousAt.eventually_mem (isOpen_openBox.mem_nhds hU0))).and
      (((hflow 2 (upperTime T)).comp hU).continuousAt.eventually_mem
        (isOpen_openBox.mem_nhds hU1))).and hδ
  exact ⟨T, δ, η,
    { pseudo := hX
      isFlowOf := hF
      contMDiff_height := hf
      lower := hp
      upper := hq
      lower_cube := hRp
      upper_cube := hRq
      lower_lt := hρ
      upper_lt := hr
      lower_ne := hρ0
      upper_ne := hr0
      falling_ne := ha
      rising_ne := hc
      radius_pos := hη
      delay_zero := hδ0
      delay_smooth := fun z hz => (hball z hz).2.1
      section_mem := fun z hz => ⟨openBox_subset (hball z hz).1.1.1.1, (hball z hz).1.1.1.2,
        openBox_subset (hball z hz).1.1.2, (hball z hz).1.2⟩
      transit := fun z hz => (hball z hz).2.2 }⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
