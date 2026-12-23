/-
Limits of strips that solve Floer's equation off small squares about two points of the edges.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StripCongr
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.StripChain
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.SmallShears
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExactPair

/-!
# Strips off two points of the edges

Let maps of the strip solve Floer's equation for converging structures off squares about the points
`0` and `1` of the edges, whose radii tend to zero, with values in one compact set and with bounded
energy.  Translates of them in time have a subsequence that converges, with first derivatives, to a
solution on the whole strip, off two points of the edges.

## Main definitions

* `SeidelSmith.outerPart r`: the strip off the squares of radius `r`.
* `SeidelSmith.IsStripIn Tα Tβ K J e A D v`: the solutions on a part `D` of the strip.

## Main results

* `SeidelSmith.IsExactPair.exists_eventually_taming_le`: one constant of taming.
* `SeidelSmith.IsExactPair.exists_subseq_outer`: the limit.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {θ : W → W →L[ℝ] ℝ}
  {gα gβ : W → ℝ} {A : ℝ}

/-- The map `v` of the strip has its values in `K` and energy at most `A`, and it solves Floer's
equation on the part `D` of the strip. -/
structure IsStripIn (Tα Tβ K : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W)
    (A : ℝ) (D : Set (ℝ × ℝ)) (v : ℝ × ℝ → X) : Prop where
  isStripSolution : IsStripSolution Tβ Tα (fun z => J z.1) D v
  mem : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K
  dirichlet_le : dirichletIntegral (e ∘ v) univ ≤ ENNReal.ofReal A

/-- The Dirichlet integral does not see finitely many points. -/
theorem dirichletIntegral_eq_of_finite {X : Type*} {e : X → W} {Z : Set (ℝ × ℝ)} (hZ : Z.Finite)
    {w w' : ℝ × ℝ → X} (hww : EqOn w' w Zᶜ) :
    dirichletIntegral (e ∘ w') univ = dirichletIntegral (e ∘ w) univ := by
  have h0 : (volume : Measure (ℝ × ℝ)) Z = 0 :=
    hZ.measure_zero ((volume : Measure ℝ).prod (volume : Measure ℝ))
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 h0] with z hz
  have h1 : e ∘ w' =ᶠ[𝓝 z] e ∘ w := by
    filter_upwards [hZ.isClosed.isOpen_compl.mem_nhds hz] with y hy using congrArg e (hww hy)
  rw [h1.fderiv_eq]

/-- Solutions, made constant off an open set with null frontier, have the energy on this set. -/
theorem exists_isStripIn {D O : Set (ℝ × ℝ)} (hO : IsOpen O) (hfr : volume (frontier O) = 0)
    (hOD : O ⊆ D) {v : ℝ × ℝ → X} (hv : IsStripSolution Tβ Tα (fun z => J z.1) D v)
    (hvK : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, v z ∈ K) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D)
    (hA : ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ ∩ O, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2) ≤
      ENNReal.ofReal A) : ∃ v', EqOn v' v O ∧ IsStripIn Tα Tβ K J e A O v' := by
  classical
  set v' : ℝ × ℝ → X := O.piecewise v fun _ => v z₀
  have heq : EqOn v' v O := piecewise_eqOn _ _ _
  have heq' : EqOn v' (fun _ => v z₀) Oᶜ := piecewise_eqOn_compl _ _ _
  refine ⟨v', heq, (hv.mono hO hOD).congr_strip fun z hz => heq hz.1, fun z hz => ?_, ?_⟩
  · by_cases hz' : z ∈ O
    · rw [heq hz']
      exact hvK z ⟨hz, hOD hz'⟩
    · rw [heq' hz']
      exact hvK _ hz₀
  have hsmall : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), ENNReal.ofReal (‖fderiv ℝ (e ∘ v') z‖ ^ 2) ≤
      O.indicator (fun z => ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2)) z := by
    filter_upwards [compl_mem_ae_iff.2 hfr] with z hz
    by_cases hzO : z ∈ O
    · have hev : e ∘ v' =ᶠ[𝓝 z] e ∘ v :=
        eventually_of_mem (hO.mem_nhds hzO) fun p hp => congrArg e (heq hp)
      rw [hev.fderiv_eq, indicator_of_mem hzO]
    · have hev : e ∘ v' =ᶠ[𝓝 z] fun _ => e (v z₀) := by
        have h1 : z ∈ (closure O)ᶜ := fun h0 => hz ⟨h0, fun h1 => hzO (interior_subset h1)⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with p hp using
          congrArg e (heq' fun h0 => hp (subset_closure h0))
      simp [hev.fderiv_eq]
  refine (lintegral_mono_ae (ae_restrict_of_ae hsmall)).trans ?_
  rwa [lintegral_indicator hO.measurableSet, Measure.restrict_restrict hO.measurableSet, inter_comm]

/-- The strip off the squares of radius `r` about the points `0` and `1` of its edges. -/
def outerPart (r : ℝ) : Set (ℝ × ℝ) := (closedBall (0, 0) r ∪ closedBall (1, 0) r)ᶜ

theorem isOpen_outerPart (r : ℝ) : IsOpen (outerPart r) :=
  (isClosed_closedBall.union isClosed_closedBall).isOpen_compl

theorem eventually_subset_outerPart {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) : ∀ ρ > 0,
    ∀ᶠ n in atTop, {z : ℝ × ℝ | ∀ p ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)), ρ < dist z p} ⊆
      outerPart (r n) := fun ρ hρ => by
  filter_upwards [hr.eventually_lt_const hρ] with n hn z hz
  rintro (h | h)
  · exact absurd (mem_closedBall.1 h) (not_le.2 (hn.trans (hz _ (by simp))))
  · exact absurd (mem_closedBall.1 h) (not_le.2 (hn.trans (hz _ (by simp))))

/-- The set `Z` is the limit of the translates of `P` back in time by `τ n`.  It is empty if these
leave every bounded set. -/
def IsTranslateLimit (P : Set (ℝ × ℝ)) (τ : ℕ → ℝ) (Z : Set (ℝ × ℝ)) : Prop :=
  Tendsto (fun n => |τ n|) atTop atTop ∧ Z = ∅ ∨
    ∃ a : ℝ, Tendsto τ atTop (𝓝 a) ∧ Z = (fun z => z + (0, a)) ⁻¹' P

namespace IsTranslateLimit

variable {P Z : Set (ℝ × ℝ)} {τ : ℕ → ℝ}

theorem comp (h : IsTranslateLimit P τ Z) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsTranslateLimit P (τ ∘ ψ) Z :=
  h.imp (fun h => ⟨h.1.comp hψ.tendsto_atTop, h.2⟩) fun ⟨a, h, h'⟩ =>
    ⟨a, h.comp hψ.tendsto_atTop, h'⟩

theorem eq_empty (h : IsTranslateLimit P τ Z) (hτ : Tendsto (fun n => |τ n|) atTop atTop) :
    Z = ∅ := by
  obtain h | ⟨a, h, -⟩ := h
  · exact h.2
  · exact absurd h.abs (not_tendsto_nhds_of_tendsto_atTop hτ _)

theorem eq_of_zero (h : IsTranslateLimit P (fun _ => 0) Z) : Z = P := by
  obtain h | ⟨a, h, rfl⟩ := h
  · exact absurd h.1 (by simpa using not_tendsto_const_atTop _ _)
  · simp [(tendsto_nhds_unique h tendsto_const_nhds : a = 0), Prod.mk_zero_zero]

theorem exists_mem (h : IsTranslateLimit P τ Z) {z : ℝ × ℝ} (hz : z ∈ Z) : ∃ p ∈ P, p.1 = z.1 := by
  obtain ⟨-, rfl⟩ | ⟨a, -, rfl⟩ := h
  · exact absurd hz (notMem_empty z)
  · exact ⟨_, hz, by simp⟩

theorem finite (h : IsTranslateLimit P τ Z) (hP : P.Finite) : Z.Finite := by
  obtain ⟨-, rfl⟩ | ⟨a, -, rfl⟩ := h
  · exact finite_empty
  · exact hP.preimage (add_left_injective _).injOn

end IsTranslateLimit

/-- **Translates of a compact set** have a limit along a subsequence, and leave every point off the
limit. -/
theorem exists_subseq_translate {P : Set (ℝ × ℝ)} (hP : IsCompact P) (τ : ℕ → ℝ) :
    ∃ (χ : ℕ → ℕ) (Z : Set (ℝ × ℝ)), StrictMono χ ∧ IsTranslateLimit P (τ ∘ χ) Z ∧
      ∀ z ∉ Z, ∃ ρ > 0, ∀ᶠ n in atTop, ∀ y ∈ closedBall z ρ, ∀ p ∈ P,
        ρ < dist (y + (0, τ (χ n))) p := by
  obtain ⟨a, -, χ, hχ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => (τ n : EReal)) fun _ => mem_univ _
  by_cases ha : a ≠ ⊥ ∧ a ≠ ⊤
  · have hτ : Tendsto (τ ∘ χ) atTop (𝓝 a.toReal) :=
      ((EReal.tendsto_toReal ha.2 ha.1).comp hlim).congr fun n => by simp
    refine ⟨χ, _, hχ, .inr ⟨_, hτ, rfl⟩, fun z hz => ?_⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hP.isClosed.isOpen_compl _ hz
    refine ⟨ρ / 3, by positivity, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 hτ _ (by positivity : 0 < ρ / 3)] with n h1 y hy p hp
    by_contra! h2
    refine hball (mem_ball.2 ?_) hp
    have h3 : dist (y + (0, τ (χ n))) (z + (0, a.toReal)) ≤ dist y z + dist (τ (χ n)) a.toReal := by
      refine (dist_add_add_le _ _ _ _).trans (add_le_add le_rfl (le_of_eq ?_))
      simp [Prod.dist_eq]
    have h4 : dist (τ (χ n)) a.toReal < ρ / 3 := h1
    linarith [dist_triangle_left p (z + (0, a.toReal)) (y + (0, τ (χ n))), mem_closedBall.1 hy]
  · have hτ : Tendsto (fun n => |τ (χ n)|) atTop atTop := by
      rcases eq_or_ne a ⊥ with rfl | hb
      · exact tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.1 hlim)
      · obtain rfl : a = ⊤ := by
          by_contra h
          exact ha ⟨hb, h⟩
        exact tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.1 hlim)
    refine ⟨χ, ∅, hχ, .inl ⟨hτ, rfl⟩, fun z _ => ⟨1, one_pos, ?_⟩⟩
    obtain ⟨M, hM⟩ := (hP.image continuous_snd).isBounded.exists_norm_le
    filter_upwards [hτ.eventually_gt_atTop (|z.2| + 2 + M)] with n h1 y hy p hp
    have h2 : |p.2| ≤ M := hM _ (mem_image_of_mem _ hp)
    have h3 : |y.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hy)
    have h4 : |y.2 + τ (χ n) - p.2| ≤ dist (y + (0, τ (χ n))) p := by
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      simp [Real.dist_eq]
    have h5 : |τ (χ n)| ≤ |y.2 + τ (χ n) - p.2| + |y.2 - z.2| + |z.2| + |p.2| := by
      have h6 : τ (χ n) = y.2 + τ (χ n) - p.2 - (y.2 - z.2) - z.2 + p.2 := by ring
      calc |τ (χ n)| = |y.2 + τ (χ n) - p.2 - (y.2 - z.2) - z.2 + p.2| := by rw [← h6]
        _ ≤ |y.2 + τ (χ n) - p.2 - (y.2 - z.2) - z.2| + |p.2| := abs_add_le _ _
        _ ≤ |y.2 + τ (χ n) - p.2 - (y.2 - z.2)| + |z.2| + |p.2| := by gcongr; exact abs_sub _ _
        _ ≤ _ := by gcongr; exact abs_sub _ _
    linarith

namespace IsExactPair

variable (h : IsExactPair Tα Tβ J e θ gα gβ K) {J' : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (hJ' : ∀ n, IsTamedPath Tα Tβ (J' n)) (hlim : Tendsto J' atTop (𝓝 J))

include h hJ' hlim

/-- **Structures that converge to a tamed one are tamed** with one constant. -/
theorem exists_eventually_taming_le : ∃ C > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
    ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      ‖derivAt e x a‖ ^ 2 ≤ C * taming e θ (J' n s x) a := by
  have hθ : ContDiff ℝ 1 θ := h.contDiff_form.of_le (by simp)
  obtain ⟨C, hC, hCJ⟩ := exists_taming_le h.contMDiff hθ h.tamedPath.1 h.isCompact h.taming_pos
  refine ⟨2 * C, by positivity, ?_⟩
  set Q : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) := {J | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J}
  have hact := PathSpace.continuous_action (Q := Q) fun A hA =>
    (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hA).2
  have hd := continuous_derivAt h.contMDiff
  have hf : Continuous fun q : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
      2 * C * taming e θ (q.1.1.1 q.1.2 q.2.1) q.2.2 - ‖derivAt e q.2.1 q.2.2‖ ^ 2 := by
    have h1 : Continuous fun q : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        fderiv ℝ θ (e q.2.1) := (hθ.continuous_fderiv one_ne_zero).comp
      (h.contMDiff.continuous.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd))
    have h2 := hd.comp hact
    have h3 := hd.comp (continuous_snd (X := Q × Icc (0 : ℝ) 1)
      (Y := TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
    exact (continuous_const.mul (((h1.clm_apply h3).clm_apply h2).sub
      ((h1.clm_apply h2).clm_apply h3))).sub (h3.norm.pow 2)
  have hsmul : ∀ (a : Q × Icc (0 : ℝ) 1) (x : X) (c : ℝ) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      2 * C * taming e θ (a.1.1 a.2 x) (c • v) - ‖derivAt e x (c • v)‖ ^ 2 =
        c ^ 2 * (2 * C * taming e θ (a.1.1 a.2 x) v - ‖derivAt e x v‖ ^ 2) := fun a x c v => by
    simp only [taming, curl, map_smul, smul_apply, smul_eq_mul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have hlim' : Tendsto (fun n => (⟨J' n, (hJ' n).1⟩ : Q)) atTop (𝓝 ⟨J, h.tamedPath.1⟩) :=
    tendsto_subtype_rng.2 hlim
  have hev := (isCompact_univ.prod h.isCompact).eventually_forall_of_forall_eventually
    (x₀ := (⟨J, h.tamedPath.1⟩ : Q)) (P := fun (A : Q) (c : Icc (0 : ℝ) 1 × X) =>
      ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) c.2, v ≠ 0 →
        0 < 2 * C * taming e θ (A.1 c.1 c.2) v - ‖derivAt e c.2 v‖ ^ 2) fun c hc => by
    have hcont : Continuous fun z : Q × (Icc (0 : ℝ) 1 × X) => ((z.1, z.2.1), z.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    refine (hcont.tendsto (_, c)).eventually (eventually_forall_pos (a₀ := (_, c.1)) (x₀ := c.2)
      (f := fun a x v => 2 * C * taming e θ (a.1.1 a.2 x) v - ‖derivAt e x v‖ ^ 2) hf hsmul
        fun v hv => ?_)
    have h1 := hCJ c.1 c.1.2 c.2 hc.2 v
    have h2 : 0 < ‖derivAt e c.2 v‖ := norm_pos_iff.2 fun h0 =>
      hv (h.isStripTarget.injective_mfderiv c.2 (h0.trans (map_zero _).symm))
    nlinarith [pow_pos h2 2]
  filter_upwards [hlim'.eventually hev] with n hn s hs x hx v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [taming, curl]
  · exact (sub_pos.1 (hn (⟨s, hs⟩, x) ⟨mem_univ _, hx⟩ v hv)).le

/-- The structures converge in charts. -/
theorem tendsto_chartCoeff (a : X) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {b : Fin d → ℂ} (hb : b ∈ (chartAt (Fin d → ℂ) a).target) :
    Tendsto (fun p : ℕ × (Fin d → ℂ) =>
      chartCoeff (chartAt (Fin d → ℂ) a) (fun z => J' p.1 z.1) (z, p.2)) (atTop ×ˢ 𝓝 b)
      (𝓝 (chartCoeff (chartAt (Fin d → ℂ) a) (fun z => J z.1) (z, b))) := by
  obtain ⟨P, hPn, hP0⟩ : ∃ P : OnePoint ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ n : ℕ, P n = J' n) ∧ P OnePoint.infty = J := ⟨fun i => i.elim J J', fun _ => rfl, rfl⟩
  have hP : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (P i) := fun i => by
    cases i with
    | infty => exact hP0 ▸ h.tamedPath.1
    | coe n => exact hPn n ▸ (hJ' n).1
  have h1 := continuousOn_chartCoeff_pathFamily ((OnePoint.continuous_iff_from_nat _).2 (by
    simpa only [hPn, hP0] using hlim)) hP (IsManifold.chart_mem_maximalAtlas a) z.2
    (OnePoint.infty, (z.1, b)) ⟨mem_univ _, hz.1, hb⟩
  have h2 : Tendsto (fun p : ℕ × (Fin d → ℂ) => ((p.1 : OnePoint ℕ), (z.1, p.2))) (atTop ×ˢ 𝓝 b)
      (𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (chartAt (Fin d → ℂ) a).target)] (OnePoint.infty, (z.1, b))) :=
    tendsto_nhdsWithin_iff.2 ⟨Tendsto.prodMk_nhds
      (((OnePoint.continuous_iff_from_nat fun x => x).1 continuous_id).comp tendsto_fst)
      (tendsto_const_nhds.prodMk_nhds tendsto_snd), by
        filter_upwards [tendsto_snd.eventually ((chartAt (Fin d → ℂ) a).open_target.mem_nhds hb)]
          with p hp using ⟨mem_univ _, hz.1, hp⟩⟩
  have h3 := h1.tendsto.comp h2
  have hfam : ∀ n : ℕ, pathFamily P n = fun z => J' n z.1 := fun n =>
    funext fun z => congrFun (hPn n) z.1
  have hfam0 : pathFamily P OnePoint.infty = fun z => J z.1 := funext fun z => congrFun hP0 z.1
  simp only [Function.comp_def, hfam, hfam0] at h3
  exact h3

omit hJ' hlim in
/-- The compact set contains the value of a solution at a point if it contains the others. -/
theorem mem_of_isStripSolution {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → X}
    (hw : IsStripSolution Tβ Tα (fun z => J z.1) D w) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
    (hwK : ∀ z ∈ (D \ {z₀}) ∩ Icc (0 : ℝ) 1 ×ˢ univ, w z ∈ K) :
    ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, w z ∈ K := fun z hz => by
  rcases eq_or_ne z z₀ with rfl | hne
  · have : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
    have hline : Continuous fun t : ℝ => (z.1, t) := by fun_prop
    have hD : ∀ᶠ t in 𝓝[≠] z.2, (z.1, t) ∈ D :=
      ((hline.tendsto z.2).eventually (hw.isOpen.mem_nhds hz.1)).filter_mono nhdsWithin_le_nhds
    refine h.isCompact.isClosed.mem_of_tendsto ((hw.contMDiffOn.continuousOn z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(hline.tendsto z.2).mono_left nhdsWithin_le_nhds,
        hD.mono fun t ht => ⟨ht, hz.2.1, mem_univ _⟩⟩)) ?_
    filter_upwards [hD, self_mem_nhdsWithin] with t ht ht'
    exact hwK _ ⟨⟨ht, fun h0 => ht' (congrArg Prod.snd h0)⟩, hz.2.1, mem_univ _⟩
  · exact hwK z ⟨⟨hz.1, hne⟩, hz.2⟩

/-- Bounds on the derivatives of solutions on parts of the strip. -/
theorem exists_deriv_bound_of_parts {C : ℝ} (hC0 : 0 < C) (hC : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x, ‖derivAt e x a‖ ^ 2 ≤ C * taming e θ (J' n s x) a)
    {D : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ × ℝ → X}
    (hu : ∀ n, IsStripSolution Tβ Tα (fun z => J' n z.1) (D n) (u n))
    (huK : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, u n z ∈ K) {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    ∃ B, ∀ n z, closedBall z ρ ⊆ D n → ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ closedBall z (ρ / 4),
      ‖iteratedFDerivWithin ℝ k (e ∘ u n) (Icc (0 : ℝ) 1 ×ˢ univ) p‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_deriv_bound_on_parts h.isStripTarget (h.contDiff_form.of_le (by simp))
    (h.contDiff_zero.of_le (WithTop.coe_le_coe.2 le_top))
    (h.contDiff_one.of_le (WithTop.coe_le_coe.2 le_top)) h.isPrimitiveOn_zero h.isPrimitiveOn_one
    (h.straight.isStructureFamily hJ' h.tamedPath hlim) h.isCompact hC0
    (fun n z hz => hC n z.1 hz.1) hu (fun n z hz => huK n z hz.2) (half_pos hρ) k
  exact ⟨B, fun n z hz p hp => hB n p hp.1 ((closedBall_subset_closedBall' (by
    linarith [mem_closedBall.1 hp.2])).trans hz)⟩

omit hJ' hlim in
/-- **Finitely many points are filled in.** -/
theorem exists_isStripIn_of_compl {Z : Set (ℝ × ℝ)} (hZ : Z.Finite)
    (hZS : Z ⊆ Icc (0 : ℝ) 1 ×ˢ univ) {w : ℝ × ℝ → X}
    (hw : IsStripSolution Tβ Tα (fun z => J z.1) Zᶜ w)
    (hwK : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ univ) \ Z, w z ∈ K)
    (hE : dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A) :
    ∃ w', IsStripIn Tα Tβ K J e A univ w' ∧ EqOn w' w Zᶜ := by
  classical
  induction Z, hZ using Set.Finite.induction_on generalizing w with
  | empty => exact ⟨w, ⟨by simpa using hw, by simpa using hwK, hE⟩, fun _ _ => rfl⟩
  | @insert z₀ Z h0 hZ ih =>
    have hz₀ : z₀ ∈ Zᶜ ∩ Icc (0 : ℝ) 1 ×ˢ univ := ⟨h0, hZS (mem_insert _ _)⟩
    have hZ1 : (insert z₀ Z)ᶜ = Zᶜ \ {z₀} := by
      ext z
      simp [and_comm]
    rw [hZ1] at hw
    obtain ⟨p, hp⟩ := IsStripSolution.exists_isStripSolution_update h.isStripTarget
      (h.straight.isStructureFamily (J := fun _ => J) (fun _ => h.tamedPath) h.tamedPath
        tendsto_const_nhds) (i := 0) hZ.isClosed.isOpen_compl hz₀ hw h.isCompact
      (fun z hz => hwK z ⟨hz.2, hZ1.ge hz.1⟩) one_pos
      (((lintegral_mono_set inter_subset_left).trans hE).trans_lt ENNReal.ofReal_lt_top).ne
    have hup : EqOn (Function.update w z₀ p) w {z₀}ᶜ := fun z hz => Function.update_of_ne hz _ _
    obtain ⟨w', hw', hww⟩ := ih ((subset_insert _ _).trans hZS) hp
      (fun z hz => h.mem_of_isStripSolution hp hz₀ (fun z hz => by
        rw [hup hz.1.2]
        exact hwK z ⟨hz.2, hZ1.ge hz.1⟩) z ⟨hz.2, hz.1⟩)
      ((dirichletIntegral_eq_of_finite (finite_singleton z₀) hup).trans_le hE)
    exact ⟨w', hw', fun z hz => (hww fun h1 => hz (Or.inr h1)).trans (hup fun h1 => hz (Or.inl h1))⟩

/-- **Limits of strips off finitely many points.**  The parts `D n` of the strip contain, in the
limit, all points but those of the finite set `P`. -/
theorem exists_subseq_outer [FiniteDimensional ℝ W] {P : Set (ℝ × ℝ)} (hP : P.Finite)
    (hPS : P ⊆ Icc (0 : ℝ) 1 ×ˢ univ) {D : ℕ → Set (ℝ × ℝ)}
    (hD : ∀ ρ > 0, ∀ᶠ n in atTop, {z | ∀ p ∈ P, ρ < dist z p} ⊆ D n)
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripIn Tα Tβ K (J' n) e A (D n) (v n)) (τ : ℕ → ℝ) :
    ∃ (ψ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (w : ℝ × ℝ → X), StrictMono ψ ∧
      IsTranslateLimit P (τ ∘ ψ) Z ∧
      IsStripIn Tα Tβ K J e A univ w ∧
      TendstoLocallyUniformlyOn (fun n z => e (v (ψ n) (z.1, z.2 + τ (ψ n)))) (e ∘ w) atTop
        ((Icc (0 : ℝ) 1 ×ˢ univ) \ Z) ∧
      TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (fun z =>
        e (v (ψ n) (z.1, z.2 + τ (ψ n)))) (Icc (0 : ℝ) 1 ×ˢ univ))
        (fderivWithin ℝ (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ)) atTop ((Icc (0 : ℝ) 1 ×ˢ univ) \ Z) := by
  classical
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨C, hC0, hC⟩ := h.exists_eventually_taming_le hJ' hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  obtain ⟨χ₀, Z, hχ₀, hZ, hfar⟩ := exists_subseq_translate hP.isCompact τ
  have hZS : Z ⊆ S := fun z hz => by
    obtain ⟨p, hp, hpz⟩ := hZ.exists_mem hz
    exact ⟨hpz ▸ (hPS hp).1, mem_univ _⟩
  have hZf := hZ.finite hP
  set χ : ℕ → ℕ := fun n => χ₀ (n + N) with hχdef
  have hχ : StrictMono χ := hχ₀.comp (strictMono_id.add_const N)
  have hχN : ∀ n, N ≤ χ n := fun n => (Nat.le_add_left N n).trans (hχ₀.le_apply)
  have hz0 : ∀ (z : ℝ × ℝ) (a : ℝ), z + (0, a) = (z.1, z.2 + a) := fun z a => by
    ext <;> simp
  let D' : ℕ → Set (ℝ × ℝ) := fun n => (fun z => z + (0, τ (χ n))) ⁻¹' D (χ n)
  let u : ℕ → ℝ × ℝ → X := fun n z => v (χ n) (z.1, z.2 + τ (χ n))
  have hball : ∀ z ∉ Z, ∃ ρ > 0, ∀ᶠ n in atTop, closedBall z ρ ⊆ D' n := fun z hz => by
    obtain ⟨ρ, hρ, h0⟩ := hfar z hz
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [(tendsto_add_atTop_nat N).eventually h0, hχ.tendsto_atTop.eventually (hD ρ hρ)]
      with n h1 h2 y hy
    exact h2 (h1 y hy)
  have hu : ∀ n, IsStripSolution Tβ Tα (fun z => J' (χ n) z.1) (D' n) (u n) := fun n => by
    have h1 := (hv (χ n)).isStripSolution.translate_preimage (τ (χ n))
    simp only [hz0] at h1
    simpa only [D', hz0] using h1
  have huK : ∀ n, ∀ z ∈ S, u n z ∈ K := fun n z hz => (hv (χ n)).mem _ ⟨hz.1, mem_univ _⟩
  have huA : ∀ n, dirichletIntegral (e ∘ u n) univ ≤ ENNReal.ofReal A := fun n =>
    (dirichletIntegral_shift (e ∘ v (χ n)) (τ (χ n)) univ).trans_le
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (hv (χ n)).dirichlet_le)
  have hlimχ := hlim.comp hχ.tendsto_atTop
  have hinf : (Zᶜ ∩ S).Infinite := by
    rw [inter_comm, ← sdiff_eq]
    exact (Infinite.prod_right infinite_univ ⟨0, by simp⟩).sdiff hZf
  obtain ⟨ψ, B, w, hψ, -, hBS, hw, hval, hder, hconc, hE⟩ :=
    h.isStripTarget.exists_subseq_punctured_on (J := fun n z => J' (χ n) z.1) (J' := fun z => J z.1)
      (v := u) (D' := D') (fun a z hz b hb =>
        h.tendsto_chartCoeff (J' := J' ∘ χ) (fun n => hJ' _) hlimχ a hz hb) hu
      (D := Zᶜ) hZf.isClosed.isOpen_compl hinf (fun z hz => hball z hz.1)
      (q := max A 0 + 1) (by positivity) huA
      fun k ρ hρ => (h.exists_deriv_bound_of_parts (J' := J' ∘ χ) (fun n => hJ' _) hlimχ hC0
        (fun n => hN _ (hχN n)) hu huK hρ k).imp fun C hC n z hz _ => hC n z hz
  obtain rfl : B = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n, hn⟩ := (hconc z hz 1 one_pos).exists
    have h1 := hn.trans ((lintegral_mono_set inter_subset_left).trans (huA _))
    rw [ENNReal.ofReal_le_ofReal_iff'] at h1
    rcases h1 with h1 | h1
    · linarith [le_max_left A 0]
    · linarith [le_max_right A 0]
  rw [sdiff_empty, inter_comm, ← sdiff_eq] at hval hder
  rw [sdiff_empty] at hw
  have hwK : ∀ z ∈ S \ Z, w z ∈ K := fun z hz => by
    obtain ⟨x, hx, hxw⟩ :=
      (h.isCompact.image h.isClosedEmbedding.continuous).isClosed.mem_of_tendsto
        (hval.tendsto_at hz) (Eventually.of_forall fun n => mem_image_of_mem e (huK (ψ n) z hz.1))
    exact h.isClosedEmbedding.injective hxw ▸ hx
  have h0 : (volume : Measure (ℝ × ℝ)) Z = 0 :=
    hZf.measure_zero ((volume : Measure ℝ).prod (volume : Measure ℝ))
  obtain ⟨w', hw', hww⟩ := h.exists_isStripIn_of_compl hZf hZS hw hwK ((setLIntegral_congr
    (sdiff_null_ae_eq_self h0).symm).trans_le hE)
  have hev : ∀ z ∈ Zᶜ, e ∘ w' =ᶠ[𝓝 z] e ∘ w := fun z hz => by
    filter_upwards [hZf.isClosed.isOpen_compl.mem_nhds hz] with y hy using congrArg e (hww hy)
  exact ⟨χ ∘ ψ, Z, w', hχ.comp hψ, hZ.comp ((strictMono_id.add_const N).comp hψ), hw',
    hval.congr_right fun z hz =>
    ((hev z hz.2).eq_of_nhds).symm, hder.congr_right fun z hz =>
      (((hev z hz.2).filter_mono nhdsWithin_le_nhds).fderivWithin_eq (hev z hz.2).eq_of_nhds).symm⟩

end IsExactPair

end SeidelSmith
