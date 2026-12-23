/-
Parametrisations of the solutions on long necks near pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FamilyLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.PairChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SameLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SliceDensity

/-!
# Existence of parametrisations on long necks

Let two regular solutions on the halves of a long neck have the same limits on the neck.  The
solutions near them have parameters.  On longer and longer necks the solutions near the pair have
the pairs of parameters, and the density of the volume tends to the product.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eventually_nonempty`: there are solutions.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isGluedChart`: they have parameters.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} [Finite η] [Finite κ] [Finite κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P' : Perturbation F'} {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  {k k' : ℕ} {u : ∀ k, (K k).CriticalClass} {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass} {r₀ : ℝ} {j' : EuclideanSpace ℝ (Fin k) → F'.imaginaryForms.jets}
  {j'' : EuclideanSpace ℝ (Fin k') → F''.imaginaryForms.jets}
  {γ' : EuclideanSpace ℝ (Fin k) →
    P'.problem.SolutionSpace (W'.ofDimension P'.problem (Sum.rec u x) k)}
  {γ'' : EuclideanSpace ℝ (Fin k') →
    P''.problem.SolutionSpace (W''.ofDimension P''.problem (Sum.rec u y) k')}

section

variable (hγ' : IsSliceChart r₀ j' γ') (hγ'' : IsSliceChart r₀ j'' γ'')
  (hab : W'.AreMatched W'' (γ' 0).field (γ'' 0).field)
include hγ' hγ'' hab

/-- Solutions near matched ones are matched. -/
theorem areMatched_of_isSliceChart {s : EuclideanSpace ℝ (Fin k)} {t : EuclideanSpace ℝ (Fin k')}
    (hs : s ∈ ball 0 r₀) (ht : t ∈ ball 0 r₀) : W'.AreMatched W'' (γ' s).field (γ'' t).field := by
  obtain ⟨B, B', hB, hB', h⟩ := hab
  obtain ⟨w, hw, h1, h2⟩ := hγ'.exists_isJet hs
  obtain ⟨w', hw', h1', h2'⟩ := hγ''.exists_isJet ht
  refine ⟨B, B', ?_, ?_, h⟩
  · rw [h1]
    exact hB.of_fixing_eq_zero (γ' 0).isSolution hw (h1 ▸ (γ' s).isSolution) h2
  · rw [h1']
    exact hB'.of_fixing_eq_zero (γ'' 0).isSolution hw' (h1' ▸ (γ'' t).isSolution) h2'

end

variable (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
    (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
  (hW' : W'.IsRegularUpTo P' k) (hW'' : W''.IsRegularUpTo P'' k') (hr₀ : 0 < r₀)
  (hγ' : IsSliceChart r₀ j' γ') (hγ'' : IsSliceChart r₀ j'' γ'')
  (hab : W'.AreMatched W'' (γ' 0).field (γ'' 0).field)
include h hW' hW'' hr₀ hγ' hγ'' hab

/-- Families of solutions near the centres of two parametrisations. -/
private theorem exists_family_of_isSliceChart [l.NeBot]
    {U : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))} (hU : U ∈ 𝓝 0) :
    ∃ r > 0, closedBall 0 r ⊆ U ∧ ∃ θ γ, IsSolutionFamily l X
      (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
      (fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms) P
      (fun i => (W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)) (γ' 0).field
      (γ'' 0).field j' j'' (closedBall 0 r) θ γ := by
  have h1 := hγ'.exists_isRegularFamily hr₀ (hW'.isRegularPoint le_rfl (γ' 0))
  have h2 := hγ''.exists_isRegularFamily hr₀ (hW''.isRegularPoint le_rfl (γ'' 0))
  exact h.exists_isSolutionFamily hW' hW'' (γ' 0).2 (γ'' 0).2 hab (hW'.exists_hasGap le_rfl _)
    (hW''.exists_hasGap le_rfl _) h1 h2 hU

/-- **Long necks have solutions** if there are two matched solutions on the halves. -/
theorem IsStretching.eventually_nonempty : ∀ᶠ i in l, Nonempty ((P i).problem.SolutionSpace
    ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have h1 := exists_family_of_isSliceChart h hW' hW'' hr₀ hγ' hγ'' hab univ_mem
  obtain ⟨r, hr, -, θ, φ, hS⟩ := h1
  exact hS.mem.mono fun i hi => ⟨⟨_, hi 0 (mem_closedBall_self hr.le)⟩⟩

section

variable {K₀ : ∀ i, Set (Unit × (M i → FormSpace))} {r r₁ r₂ : ℝ} (hr₁ : r₁ ≤ r₀) (hr₂ : r₂ ≤ r₀)
  (hr : closedBall (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k')) r ⊆
    ball 0 r₁ ×ˢ ball 0 r₂)
  {θ : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → (F i).imaginaryForms.jets}
  {φ : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → M i → FormSpace}
  (hS : IsSolutionFamily l X (fun i => (h.isGluedProblem i).left.isIdentification_imaginaryForms)
    (fun i => (h.isGluedProblem i).right.isIdentification_imaginaryForms) P K₀ (γ' 0).field
    (γ'' 0).field j' j'' (closedBall 0 r) θ φ)
  {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k')} (hp : p ∈ ball 0 r)
include hr₁ hr₂ hr hS hp

omit hr₀ in
/-- The limits of the solutions. -/
private theorem tendsto_nearPair_of_isSliceChart :
    Tendsto (fun q => (⟨q.1, φ q.1 q.2⟩ : Σ i, M i → FormSpace)) (l ×ˢ 𝓝 p)
      (nearPair l F X ((γ' p.1).field, (γ'' p.2).field)) := by
  have h1 := hr (ball_subset_closedBall hp)
  have h2 := ball_subset_ball hr₁ h1.1
  have h3 := ball_subset_ball hr₂ h1.2
  have h4 := Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  exact hS.tendsto_nearPair h h4
    (hγ'.isTranslate p.1 h2) (hγ''.isTranslate p.2 h3) (γ' p.1).isSolution (γ'' p.2).isSolution
    (areMatched_of_isSliceChart hγ' hγ'' hab h2 h3) (hW'.exists_hasGap le_rfl _)
    (hW''.exists_hasGap le_rfl _)

omit hr₀ in
/-- The limits of the densities. -/
private theorem tendsto_abs_det_of_isSliceChart :
    Tendsto (fun q => |((P q.1).frameCoordinates (k + k') (φ q.1 q.2) ∘L
      fderiv ℝ (θ q.1) q.2 ∘L EuclideanSpace.finAddEquivProd.toContinuousLinearMap).det|)
        (l ×ˢ 𝓝 p) (𝓝 (|(P'.frameCoordinates k (γ' p.1).field ∘L fderiv ℝ j' p.1).det| *
          |(P''.frameCoordinates k' (γ'' p.2).field ∘L fderiv ℝ j'' p.2).det|)) := by
  have h1 := hr (ball_subset_closedBall hp)
  have h2 := ball_subset_ball hr₁ h1.1
  have h3 := ball_subset_ball hr₂ h1.2
  have h4 := Filter.mem_of_superset (isOpen_ball.mem_nhds hp) ball_subset_closedBall
  exact hS.tendsto_abs_det h h4
    (hγ'.isTranslate p.1 h2) (hγ''.isTranslate p.2 h3) (γ' p.1).isSolution (γ'' p.2).isSolution
    (areMatched_of_isSliceChart hγ' hγ'' hab h2 h3) (hW'.isRegularPoint le_rfl _)
    (hW''.isRegularPoint le_rfl _)

end

/-- **Parametrisations near matched pairs of solutions.** -/
theorem IsStretching.exists_isGluedChart
    (hW : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) (k + k' : ℕ))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    [∀ i, Nonempty ((P i).problem.SolutionSpace
      ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)))] :
    ∃ ρ > 0, ρ ≤ r₀ ∧ ∃ (γ : ∀ i, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') →
      (P i).problem.SolutionSpace ((W i).ofDimension (P i).problem (Sum.rec x y) (k + k' : ℕ)))
      (g : ι → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k') → ℝ),
      IsGluedChart l X γ' γ'' ρ γ g := by
  rcases l.eq_or_neBot with rfl | hl
  · have h1 : nearPair ⊥ F X ((γ' 0).field, (γ'' 0).field) = ⊥ := by
      rw [nearPair, comap_bot, bot_inf_eq, bot_inf_eq]
    exact ⟨r₀, hr₀, le_rfl, fun _ _ => Classical.arbitrary _, 0, eventually_bot, fun p _ => by
      rw [bot_prod]
      exact tendsto_bot, fun p _ => by
      rw [bot_prod]
      exact tendsto_bot, h1 ▸ eventually_bot⟩
  obtain ⟨r₁, hr₁, hr₁', h1⟩ := hγ'.exists_det_ne_zero hr₀ hW' hL
  obtain ⟨r₂, hr₂, hr₂', h2⟩ := hγ''.exists_det_ne_zero hr₀ hW'' hR
  have h3 := exists_family_of_isSliceChart h hW' hW'' hr₀ hγ' hγ'' hab
    (U := ball 0 r₁ ×ˢ ball 0 r₂) (prod_mem_nhds (ball_mem_nhds 0 hr₁) (ball_mem_nhds 0 hr₂))
  obtain ⟨r, hr, hrU, θ, φ, hS⟩ := h3
  have h4 (i : ι) (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k')) :
      ∃ z : (P i).problem.SolutionSpace ((W i).ofDimension (P i).problem (Sum.rec x y)
        (k + k' : ℕ)), ((), φ i p) ∈ (P i).problem.solutions ((W i).ofDimension (P i).problem
          (Sum.rec x y) (k + k' : ℕ)) → z.field = φ i p := by
    by_cases hp : ((), φ i p) ∈ (P i).problem.solutions ((W i).ofDimension (P i).problem
      (Sum.rec x y) (k + k' : ℕ))
    · exact ⟨⟨_, hp⟩, fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _, fun h => (hp h).elim⟩
  choose γ hγ using h4
  have h5 := hS.exists_eventually_mem univ univ_mem
  obtain ⟨ρ₀, hρ₀, h5⟩ := h5
  have hdet (p) (hp : p ∈ ball 0 r) := tendsto_abs_det_of_isSliceChart h hW' hW'' hγ' hγ'' hab
    hr₁' hr₂' hrU hS hp
  have hnear (p) (hp : p ∈ ball 0 r) := tendsto_nearPair_of_isSliceChart h hW' hW'' hγ' hγ'' hab
    hr₁' hr₂' hrU hS hp
  have h6 := (LongNeck.tendsto_nearPair.1 (hnear 0 (mem_ball_self hr))).2.2 (ρ₀ / 2) (half_pos hρ₀)
  obtain ⟨q, hq, q', hq', h6⟩ := eventually_prod_iff.1 h6
  obtain ⟨r₃, hr₃, h7⟩ := Metric.eventually_nhds_iff_ball.1 hq'
  set r₄ := min r r₃ / 2
  have hr₄ : 0 < r₄ := half_pos (lt_min hr hr₃)
  have hr₄r : r₄ < r := (half_lt_self (lt_min hr hr₃)).trans_le (min_le_left _ _)
  have hr₄r' : r₄ < r₃ := (half_lt_self (lt_min hr hr₃)).trans_le (min_le_right _ _)
  have h8 := eventually_forall_of_isCompact (l := l) (isCompact_closedBall 0 r₄)
    (q := fun i p => ((P i).frameCoordinates (k + k') (φ i p) ∘L
      fderiv ℝ (θ i) p ∘L EuclideanSpace.finAddEquivProd.toContinuousLinearMap).det ≠ 0)
      fun p hp => by
        have h9 := hrU (ball_subset_closedBall (closedBall_subset_ball hr₄r hp))
        refine ((hdet p (closedBall_subset_ball hr₄r hp)).eventually_ne (mul_ne_zero
          (abs_ne_zero.2 (h1 p.1 h9.1)) (abs_ne_zero.2 (h2 p.2 h9.2)))).mono fun x hx h0 => hx ?_
        rw [h0, abs_zero]
  have hfield (p) (hp : p ∈ ball 0 r) : ∀ᶠ x in l ×ˢ 𝓝 p, (γ x.1 x.2).field = φ x.1 x.2 := by
    filter_upwards [tendsto_fst.eventually hS.mem, tendsto_snd.eventually (isOpen_ball.mem_nhds hp)]
      with x hx hx' using hγ _ _ (hx x.2 (ball_subset_closedBall hx'))
  have hρ : 0 < min (r₄ / 2) r₀ := by positivity
  have hρr : closedBall (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))
      (min (r₄ / 2) r₀) ⊆ ball 0 r₄ :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₄))
  refine ⟨min (r₄ / 2) r₀, hρ, min_le_right _ _, γ, fun i p =>
    |((P i).frameCoordinates (k + k') (γ i p).field ∘L
      fderiv ℝ (θ i) p ∘L EuclideanSpace.finAddEquivProd.toContinuousLinearMap).det|,
        ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩
  · filter_upwards [hW, hS.mem, hS.isTranslate, hS.contDiffAt, hS.eq_of_isGaugeEquivalent, h5, hq,
      h8] with i hWi hmem htr hθ hinj hcov hqi hdi
    obtain ⟨C, hC⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    have hγi (p) (hp : p ∈ closedBall 0 r) := hγ i p (hmem p hp)
    have hV := ball_subset_closedBall.trans (closedBall_subset_closedBall
      (x := (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k'))) hr₄r.le)
    refine Perturbation.isDensityChart_of_isClose (hWi.isVolume_volume le_rfl).2
      (fun z => hWi.isRegularPoint le_rfl z) ((F i).imaginaryForms.isEmbedded hC)
      (isCompact_closedBall 0 r) isOpen_ball hV (A := (X i).glue (γ' 0).field (γ'' 0).field)
      ?_ (fun p hp => ?_) hθ (fun p hp q hq hpq => ?_) (ρ := ρ₀ / 2) (half_pos hρ₀) (fun p hp => ?_)
      (fun B hB hB' => ?_) (fun p hp => ?_) measurableSet_closedBall hρr
    · exact (X i).isConnection_glue (h.joinsEnds i).isIdentification_left
        (h.joinsEnds i).isIdentification_right (γ' 0).isSolution.isField.1
          (γ'' 0).isSolution.isField.1
    · rw [hγi p hp]
      exact htr p hp
    · rw [hγi p hp, hγi q hq] at hpq
      exact hinj p hp q hq hpq
    · rw [hγi p (hV hp)]
      exact h6 hqi (h7 p (ball_subset_ball hr₄r'.le hp))
    · rw [← ENNReal.coe_add, add_halves] at hB'
      obtain ⟨p, hp, h9⟩ := hcov B hB hB'
      refine ⟨p, hp.2, ?_⟩
      rw [hγi p hp.2]
      exact h9
    · rw [hγi p (hV hp)]
      exact hdi p (ball_subset_closedBall hp)
  · have h9 := ball_subset_ball hr₄r.le (hρr hp)
    have h10 := hrU (ball_subset_closedBall h9)
    rw [hγ'.orbitDensity_eq (ball_subset_ball hr₁' h10.1),
      hγ''.orbitDensity_eq (ball_subset_ball hr₂' h10.2)]
    refine (hdet p h9).congr' ((hfield p h9).mono fun x hx => ?_)
    simp only [hx]
  · have h9 := ball_subset_ball hr₄r.le (hρr hp)
    refine (hnear p h9).congr' ((hfield p h9).mono fun x hx => ?_)
    simp only [hx]
  · have h9 := hS.exists_eventually_mem _ (closedBall_mem_nhds 0 hρ)
    obtain ⟨ρ₁, hρ₁, h9⟩ := h9
    obtain ⟨h10, -, h11⟩ := LongNeck.tendsto_nearPair.1
      (tendsto_id (x := nearPair l F X ((γ' 0).field, (γ'' 0).field)))
    filter_upwards [h10.eventually h9, h10.eventually hS.mem, h11 ρ₁ hρ₁] with A h12 h13 h14 hA
    have h15 := h12 A.2 hA.1 h14
    obtain ⟨p, hp, h15⟩ := h15
    refine ⟨p, hp.1, ?_⟩
    have h16 := hγ _ _ (h13 p hp.2)
    exact h16.symm ▸ h15.symm

end FurtherProofs.InstantonKnot.LongNeck
