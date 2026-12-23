/-
Strips on shorter and shorter necks over a positive path.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.PlainCount
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.UniformTaming

/-!
# Strips of low index on shorter and shorter necks

Over a path of structures whose non-constant discs have positive index let the bands of a sequence
of short necks shrink and let strips be given on them that turn as discs of the diagram.  Off small
squares their points outside are solutions for the given path, so they tend to a chain of discs of
positive index, and the squares take nothing off the index.  If the index outside is at most zero,
some of the domains outside are zero.

## Main result

* `FurtherProofs.FloerNaturality.exists_outer_domain_eq_zero`: the domains outside.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {κ : Type*} [TopologicalSpace κ] [CompactSpace κ]
  {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  (hP : Continuous P) (hstr : ∀ i, IsTorusStructure (P i)) {S : Set D.Generator} (hJ : A.IsPath J)
  (hpos : IsPositivePath S J) (hk : D.k = 1) (hU : AngleTorus.mk 1 1 ∈ U) {x y : D.Generator}

include hP hstr hJ hpos hk hU

/-- **Strips of low index** on necks whose bands shrink have no domain outside. -/
theorem exists_outer_domain_eq_zero (hx : x ∈ S) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {i : ℕ → κ} {M : ∀ n, ShortNeck N A J U K (b n) (P (i n))} {δ₀ δ₁ : Circle → AngleTorus}
    {q r : AngleTorus} {k B : ℕ}
    {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (M n).marking.Carrier (D.d + 1)}
    (hv : ∀ n, IsNeckStrip (M n) δ₀ δ₁ x y q r k B (v n))
    -- the squares
    {l : ℕ} {Z : ℕ → Fin l → ℝ × ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (H : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, ε n < dist z (Z n i)) →
      v n z ∈ (M n).split.target ∧ (M n).IsProductAt J z.1 (v n z))
    -- the classes
    {g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hg : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (g n))
    {f : ℕ → D.Surface → ℤ}
    (hf : ∀ n, IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g n, hg n⟩) (f n))
    {μ m : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g n, hg n⟩) (μ n))
    (hμ0 : ∀ n, μ n + 2 * m n ≤ 0) (hturn : ∀ n, (M n).TurnsAs x y (g n) (v n))
    {q₀ : D.Surface} (hq₀ : q₀ ∈ (N.coord.coord 0).source) (hfk : ∀ n, f n q₀ + m n = k) :
    ∃ n, x = y ∧ μ n + 2 * m n = 0 ∧
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f n p + m n = 0 := by
  obtain ⟨A', hA', hdisc⟩ := exists_isPath_nearDiagonal hJ hU hb M
  obtain ⟨E, e, T⟩ := A'.toNearlySymmetricData.exists_isStripTarget
  obtain ⟨C, hC0, hC⟩ := exists_sq_norm_fderiv_le hJ T.contMDiff
  obtain ⟨c, hc, htame⟩ := exists_forall_le_im hP hstr
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  obtain ⟨V₁, V₂, hV₁, hV₂, hV⟩ := exists_dual_circleMaps_eq_one (D := D) ⟨0, hk ▸ one_pos⟩
    (N.coord.coord 0) N.target (N.disjoint.mono_right subset_union_left)
  choose G hG hGe hGg using fun n i => hturn n (Sum.elim V₁ V₂ i)
    fun a ha ha' => i.rec (fun i => (hV i a ha ha').1) fun i => (hV i a ha ha').2
  have hfar : ∀ n, ∀ z ∉ ⋃ i, ball (Z n i) (|ε n| + 1 / (n + 1)), ∀ i, ε n < dist z (Z n i) :=
    fun n z hz i => ((le_abs_self _).trans_lt (lt_add_of_pos_right _ (by positivity))).trans_le
      (not_lt.1 fun hlt => hz (mem_iUnion.2 ⟨i, hlt⟩))
  have hO : ∀ n, IsOpen {z : ℝ × ℝ | ∀ i, ε n < dist z (Z n i)} := fun n => by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.dist
      continuous_const)
  have hball : ∀ n, ∀ z ∉ ⋃ i, closedBall (Z n i) (|ε n| + 1 / (n + 1)), ∀ i,
      ε n < dist z (Z n i) := fun n z hz => hfar n z fun h =>
    hz (iUnion_mono (fun i => ball_subset_closedBall) h)
  have hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) {z | ∀ i, ε n < dist z (Z n i)} fun z => (M n).outerPoints (v n z) :=
    fun n => (M n).isStripSolution_outerPoints (hv n).notMem_zero (hv n).notMem_one
      ((hv n).isStripSolution.mono (hO n) (subset_univ _)) (fun z hz => (H n z hz.2 hz.1).1)
      fun z hz => (H n z hz.2 hz.1).2
  have hdir : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (|ε n| + 1 / (n + 1)),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ fun z => (M n).outerPoints (v n z)) z‖ ^ 2) ≤
      ENNReal.ofReal (C * (K * B)) := fun n => by
    refine (hv n).lintegral_le hC0
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall).isOpen_compl fun w hw hwO hn => ?_
    have hz := hball n _ hwO
    have hs := (H n _ ⟨by simpa using Ioo_subset_Icc_self hw, mem_univ _⟩ hz).1
    have hzO : Complex.equivRealProdCLM w ∈ {z | ∀ i, ε n < dist z (Z n i)} ∩
        Ioo (0 : ℝ) 1 ×ˢ univ := ⟨hz, by simpa using hw, mem_univ _⟩
    have heq := (hsol n).equation _ hzO
    simp only [Complex.equivRealProdCLM_apply] at heq
    exact (hC _ w (Ioo_subset_Icc_self hw) ((hsol n).mdifferentiableAt hzO)
      ((nodup_split_iff _ _ _ hs).1 hn) heq).2.trans (mul_le_mul_of_nonneg_left
        ((M n).sq_norm_torusPoint_le hw (hv n).isStripSolution (mem_univ _) hs hn hc
          (htame _)).2.2 hC0)
  have hcount : ∀ q ∈ (N.coord.coord 0).source ∩
      N.coord.coord 0 ⁻¹' {ζ : ℂ | 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 1}, ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | z ∉ ⋃ i, closedBall (Z n i) (|ε n| + 1 / (n + 1)) ∧
          q ∈ points ((M n).outerPoints (v n z))}.Finite ∧
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
          z ∉ ⋃ i, closedBall (Z n i) (|ε n| + 1 / (n + 1)) ∧
          q ∈ points ((M n).outerPoints (v n z))}.ncard ≤ k := by
    rintro q ⟨hq, hq1, hq2⟩
    filter_upwards [hb.eventually_lt_const one_half_pos] with n hn
    have h1 := (hv n).ncard_outerPoints_le hq (hn.trans hq1) hq2
      (T := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) |
        z ∉ ⋃ i, closedBall (Z n i) (|ε n| + 1 / (n + 1))}) (sep_subset _ _) fun z hz =>
          (H n z ⟨Ioo_subset_Icc_self hz.1.1, mem_univ _⟩ (hball n z hz.2)).1
    simpa only [mem_ofPred_eq, and_assoc] using h1
  have hne : (3 / 4 : ℂ) ∈ (N.coord.coord 0).target := by
    rw [N.target]
    norm_num
  have hends := fun n => exists_forall_dist_lt T.contMDiff.continuous (hv n).tendsto_parts.1.1
    (hv n).tendsto_parts.1.2
  exact hpos.exists_domain_eq_zero hA' hk T hx (V := Sum.elim V₁ V₂) hV₁ hV₂ (Z := Z)
    (δ := fun n => |ε n| + 1 / (n + 1)) (by
      simpa using hε.abs.add tendsto_one_div_add_atTop_nhds_zero_nat)
    (O := fun n => {z | ∀ i, ε n < dist z (Z n i)})
    (v := fun n z => (M n).outerPoints (v n z)) (fun n z hz => hfar n z hz.2) hsol hdir
    (fun n => (hends n).1) (fun n => (hends n).2) hg hf hμ hμ0
    (fun n i z hz hd => hG n i z hz (H n z hz fun j => ((le_abs_self _).trans
      (le_add_of_nonneg_right (by positivity))).trans_lt (hd j)).1) hGe hGg (p₀ := q₀)
    ((N.coord.coord 0).isOpen_inter_preimage (s := {ζ : ℂ | 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 1})
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))
    ⟨(N.coord.coord 0).symm (3 / 4), (N.coord.coord 0).map_target hne, by
      rw [mem_preimage, (N.coord.coord 0).right_inv hne]
      norm_num⟩ (fun q hq => N.source_subset hq₀ hq.1) (fun q hq => hdisc q hq.1 hq.2.2) hfk hcount

end FurtherProofs.FloerNaturality
