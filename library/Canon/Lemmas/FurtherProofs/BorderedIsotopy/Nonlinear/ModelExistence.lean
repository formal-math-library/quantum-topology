/-
Existence of a model of the maps near a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelExistence
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Centre
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Model
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelFacts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.SourceCharts

/-!
# Models near a twisted curve exist

A centre close enough to a twisted curve gives a model of the maps near it: at the ends the centre
is constant, at a crossing that the twist far up and down fixes.

## Main results

* `BorderedFloer.Isotopy.IsCentre.eastChartData`: the data of the equation at east infinity.
* `BorderedFloer.Isotopy.IsSimpleCurve.exists_curveModel_radius`: the model.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X}

variable {r : ℝ} {C : SourceCover H.toAnalyticBorderedDiagram u v Pm Pp E r} {u₀ : X → H.Surface}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Jf : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {V : Set H.Surface} {T : B → ℂ → ℂ}
  {U : Set B} {b₀ : B} {χ : ℝ × ℝ → ℝ} {R : ℝ}

/-- A centre at east infinity gives the data of the equation there. -/
theorem IsCentre.eastChartData [BorderedRiemannSurface X] {J : H.StructureFamily}
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hu₀ : IsCentre C u₀) (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {i : Fin C.size} (hi : ¬ Disjoint (C.nbhd i) E)
    (hV : ∀ a ∈ H.endChart.source, ‖H.endChart a‖ < r → a ∈ V)
    (hopen : IsOpen U ∧ b₀ ∈ U)
    (hTs : ∀ b ∈ U, ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      ContDiffAt ℝ ∞ (fun q : B × ℂ => pulledStructure (T q.1) q.2) (b, toC a))
    (hhol : ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), wirtingerBar (T b₀) (toC a) = 0)
    (hTnear : ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      chartPoint (C.chart i) a ∈ E → ∀ᶠ z in 𝓝[HeegaardFloer.strip ∩ chartPart (C.chart i)] a,
        ∀ b ∈ U, wirtingerBar (T b) (toC z) = 0)
    (hχ : ContDiff ℝ ∞ χ ∧ (∀ a, χ a ∈ Icc (0 : ℝ) 1) ∧
      tsupport χ ∩ HeegaardFloer.strip ⊆ chartPart (C.chart i))
    (hχ0 : ∀ a : ℝ × ℝ, R ≤ |a.2| → χ a = 0) (hR : 0 ≤ R) :
    EastChartData T U b₀ (fun a => H.endChart (u₀ (chartPoint (C.chart i) a)))
      (chartPart (C.chart i)) χ R := by
  have := h.source.2
  obtain ⟨hopenW, hπ, hπn⟩ := C.chartPoint_facts h.isStripMap i
  obtain ⟨hsrc, h0, -, -, -⟩ := H.endChart_spec
  have hne := not_disjoint_iff_nonempty_inter.1 hi
  have heast : ∀ p ∈ C.nbhd i,
      u₀ p = u p ∧ u p ∈ H.endChart.source ∧ ‖H.endChart (u p)‖ < r := fun p hp =>
    ⟨hu₀.eqOn_east i hne hp, C.image_east i hne hp⟩
  set c := C.chart i with hc
  set A := fun a => H.endChart (u₀ (chartPoint c a))
  have hsrcA : ∀ a ∈ HeegaardFloer.strip ∩ chartPart c,
      u₀ (chartPoint c a) ∈ H.endChart.source := fun a ha => by
    obtain ⟨h1, h2, -⟩ := heast _ (hπn a ha)
    rw [h1]
    exact h2
  have hzero : ∀ a ∈ HeegaardFloer.strip ∩ chartPart c, (A a = 0 ↔ chartPoint c a ∈ E) :=
    fun a ha => by
      rw [← hu₀.eq_puncture_iff]
      exact ⟨fun hA => H.endChart.injOn (hsrcA a ha) hsrc (hA.trans h0.symm),
        fun hA => (congrArg _ hA).trans h0⟩
  have hcA : ContinuousOn A (HeegaardFloer.strip ∩ chartPart c) :=
    H.endChart.continuousOn.comp (hu₀.continuous.comp_continuousOn hπ.continuousOn) hsrcA
  refine ⟨hopen, hTs, hhol, hopenW,
    ⟨hcA, contMDiffOn_iff_contDiffOn.1 fun a ha => ?_⟩, fun a ha hA => ?_, hχ, hχ0, hR⟩
  · exact ((((contMDiffOn_endChart (H := H.toAnalyticBorderedDiagram)).1.contMDiffAt
    (H.endChart.open_source.mem_nhds
      (hsrcA a ha.1))).comp _ (hu₀.smooth _ fun hE' => ha.2 ((hzero a ha.1).2 hE'))
        ).comp_contMDiffWithinAt a (hπ a ha.1)).mono inter_subset_left
  filter_upwards [hTnear a ha ((hzero a ha).1 hA), self_mem_nhdsWithin] with z hz1 hz
  refine ⟨hz1, fun hz0 => ?_⟩
  obtain ⟨hfS, -, -, heq⟩ := h.endReading_equation hJ c (C.disjoint_source i)
  set S := {a : ℝ × ℝ | toC a ∈ c.target ∧ c.invFun (toC a) ∉ E ∧
    u (c.invFun (toC a)) ∈ H.endChart.source}
  obtain ⟨-, h2, h3⟩ := heast _ (hπn z hz)
  have hzS : z ∈ S := ⟨mem_target_of_mem_chartPart _ hz, fun hE' => hz0 ((hzero z hz).2 hE'), h2⟩
  have hS : S ∈ 𝓝[HeegaardFloer.strip ∩ chartPart c] z := by
    filter_upwards [(hcA z hz).eventually_ne hz0, self_mem_nhdsWithin] with t ht0 ht
    exact ⟨mem_target_of_mem_chartPart _ ht, fun hE' => ht0 ((hzero t ht).2 hE'),
      (heast _ (hπn t ht)).2.1⟩
  have hud : UniqueDiffWithinAt ℝ (HeegaardFloer.strip ∩ chartPart c) z :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter hopenW z hz
  have hfd : fderivWithin ℝ A (HeegaardFloer.strip ∩ chartPart c) z =
      fderivWithin ℝ (fun a => H.endChart (u (c.invFun (toC a)))) S z := by
    rw [fderivWithin_congr' (fun t ht => congrArg _ (heast _ (hπn t ht)).1) hz]
    exact fderivWithin_of_mem_nhdsWithin hS hud ((hfS z hzS).differentiableWithinAt (by simp))
  rw [hfd]
  exact heq z hzS (hV _ h2 h3)

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Far up and down the twist is the identity near the centre. -/
theorem IsCentre.exists_still (hu₀ : IsCentre C u₀) (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (i : Fin C.size) : ∃ R : ℝ, ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i),
      (R < a.2 → ∀ᶠ b in 𝓝 (u₀ (chartPoint (C.chart i) a)), ∀ z, H.twist.top z b = b) ∧
        (a.2 < -R → ∀ᶠ b in 𝓝 (u₀ (chartPoint (C.chart i) a)), ∀ z, H.twist.bot z b = b) := by
  have := h.source.2
  have him : ∀ a : ℝ × ℝ, (toC a).im = a.2 := fun a => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hmem : ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), toC a ∈ closedStrip :=
    fun a ha => by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using ha.1.1
  obtain ⟨R₁, hR₁⟩ : ∃ R : ℝ, ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), R < a.2 →
      ∀ᶠ b in 𝓝 (u₀ (chartPoint (C.chart i) a)), ∀ z, H.twist.top z b = b := by
    rcases C.exists_high h.isStripMap i with ⟨R, hR⟩ | ⟨q, ⟨-, hq⟩, hhigh⟩
    · exact ⟨R, fun a ha hlt => absurd (hR _ ha.2) (by rw [him]; exact hlt.not_ge)⟩
    · obtain ⟨R, hR⟩ := hhigh _ (hu₀.eventually_const q (.inr hq))
      refine ⟨R, fun a ha hlt => ?_⟩
      have h1 : u₀ (chartPoint (C.chart i) a) = u q :=
        (hR (toC a) (hmem a ha) (by rw [him]; exact hlt)).2
      exact h1 ▸ h.fixed.2 q hq
  obtain ⟨R₂, hR₂⟩ : ∃ R : ℝ, ∀ a ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), a.2 < -R →
      ∀ᶠ b in 𝓝 (u₀ (chartPoint (C.chart i) a)), ∀ z, H.twist.bot z b = b := by
    rcases C.exists_low h.isStripMap i with ⟨R, hR⟩ | ⟨q, ⟨-, hq⟩, hlow⟩
    · exact ⟨R, fun a ha hlt => absurd (hR _ ha.2) (by rw [him]; exact hlt.not_ge)⟩
    · obtain ⟨R, hR⟩ := hlow _ (hu₀.eventually_const q (.inl hq))
      refine ⟨-R, fun a ha hlt => ?_⟩
      have h1 : u₀ (chartPoint (C.chart i) a) = u q :=
        (hR (toC a) (hmem a ha) (by rw [him, ← neg_neg R]; exact hlt)).2
      exact h1 ▸ h.fixed.1 q hq
  exact ⟨max R₁ R₂, fun a ha => ⟨fun hlt => hR₁ a ha ((le_max_left _ _).trans_lt hlt),
    fun hlt => hR₂ a ha (by linarith [le_max_right R₁ R₂])⟩⟩

/-- **Models near a simple curve with one radius.**  There is a radius such that, for every
bound, a model with this radius has a centre so close to the curve that below the bound small
changes of frame keep the points and the values near the curve are points of smaller vectors.
So models at two curves that are to be glued can have readings below both radii. -/
theorem IsSimpleCurve.exists_curveModel_radius (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hV : V ∈ 𝓝 H.puncture)
    (hJf : ∀ x₀, ContDiffOn ℝ ∞
      (fun q : P × (ℝ × ℂ) => PathCoefficients.coefficients (Jf q.1) x₀ q.2)
      (U₀ ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU₀ : IsOpen U₀) (hp₀ : p₀ ∈ U₀) (hsplit : ∀ q ∈ U₀, Jf q ∈ H.structuresSplitOver V)
    (e : FlatSystem H.toAnalyticBorderedDiagram) (D : DeformationData v ι κ)
    (hbump : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, D.centre l = v q)
    (hD : ∀ l, ∃ b, IsFlatChart H.toAnalyticBorderedDiagram b ∧ u '' D.core l ⊆ b.source ∧
      ∀ q ∈ b.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b q))
    {G₀ : Set H.Surface} (hG₀ : IsOpen G₀) (hG₀x : ∀ q ∈ Pm ∪ Pp, u q ∈ G₀) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ M : CurveModel H V Jf U₀ p₀ u v Pm Pp E ι κ,
      M.radius = ρ ∧ M.data = D ∧ M.system = e ∧
        (∀ p, M.centre =ᶠ[𝓝 p] u ∨ u p ∈ G₀ ∧ M.centre p ∈ G₀) ∧
        (∀ i, ∀ q ∈ (Pm ∪ Pp) ∩ M.cover.nbhd i, M.cover.readingChart i = flatChartAt
          H.toAnalyticBorderedDiagram (u q)) ∧
        ∃ δ > (0 : ℝ), δ ≤ ε ∧ δ ≤ M.radius ∧
        (∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
          ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
            M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w) ∧
        ∃ η > (0 : ℝ), ∀ i, Disjoint (M.cover.nbhd i) E → ∀ p ∈ closure (M.cover.nbhd i),
          let c := M.cover.readingChart i
          u p ∈ c.source ∧ (M.centre p, u p) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u p)‖ < η →
            z ∈ c.target ∧ (M.centre p, c.symm z) ∈ M.system.domain ∧
              ‖flatDifference M.system c (M.centre p) (c.symm z)‖ < δ / 2 ∧
              M.expMap i (c (M.centre p))
                (flatDifference M.system c (M.centre p) (c.symm z)) = z := by
  classical
  have := h.source.1
  have := h.source.2
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hv := h.isStripMap
  obtain ⟨hsrc, h0, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨εe, hεe, heast⟩ := e.exists_near_puncture
  obtain ⟨rV, hrV, hinV⟩ : ∃ rV > (0 : ℝ), ∀ a ∈ H.endChart.source,
      ‖H.endChart a‖ < rV → a ∈ V := by
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), H.endChart.symm z ∈ V := by
      rw [← h0]
      exact (H.endChart.tendsto_symm hsrc).eventually hV
    obtain ⟨rV, hrV, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨rV, hrV, fun a ha hlt => H.endChart.left_inv ha ▸ hball (by simpa using hlt)⟩
  set m := min εe (min (1 / 2 : ℝ) rV)
  have hm : 0 < m := lt_min hεe (lt_min (by norm_num) hrV)
  set r := m / Real.exp 1 with hr_def
  have hr : 0 < r := div_pos hm (Real.exp_pos 1)
  have hrm : r ≤ m := div_le_self hm.le (Real.one_le_exp zero_le_one)
  have hrexp : ∀ ρ : ℝ, ρ ≤ 1 → r * Real.exp ρ ≤ m := fun ρ hρ => by
    calc r * Real.exp ρ ≤ r * Real.exp 1 := by gcongr
      _ = m := div_mul_cancel₀ m (Real.exp_pos 1).ne'
  have hr1 : r < 1 :=
    (hrm.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by norm_num)
  obtain ⟨C, f, hf, hdisc, hother, hflat⟩ := h.exists_adaptedCover D hr hD
  choose hcore hnb s hs hseq using hdisc
  obtain ⟨U, R₀, hUo, hU0, hR₀, hfacts⟩ := h.exists_chartModel_facts C D hf
    (fun l => ⟨hcore l, hnb l, hs l, hseq l⟩) hother hbump hE
  obtain ⟨χ, R₁, hR₁, hχ⟩ := h.exists_chartCutoffs C
  -- compact parts of the reading charts and the exponential maps on them
  obtain ⟨W₀, K₀, hW₀, hW₀d, hK₀⟩ := C.exists_nhds_fibreReading e one_pos
  set K : Fin C.size → Set H.Surface := fun i =>
    if Disjoint (C.nbhd i) E then K₀ i else H.endChart.symm '' closedBall 0 r with hKdef
  have hrt : closedBall (0 : ℂ) r ⊆ H.endChart.target := by
    rw [htgt]
    exact closedBall_subset_ball hr1
  have hK : ∀ i, IsCompact (K i) ∧ K i ⊆ (C.readingChart i).source := fun i => by
    by_cases hi : Disjoint (C.nbhd i) E
    · simp only [hKdef, if_pos hi]
      exact ⟨(hK₀ i hi).1, (hK₀ i hi).2.1⟩
    · simp only [hKdef, if_neg hi, C.readingChart_east hi]
      exact ⟨(isCompact_closedBall _ _).image_of_continuousOn
        (H.endChart.continuousOn_symm.mono hrt),
        image_subset_iff.2 fun z hz => H.endChart.map_target (hrt hz)⟩
  obtain ⟨F, ρ₀, hρ₀, hexp⟩ := C.exists_exponentials e (K := K) fun i _ => hK i
  set ρ := min ρ₀ (min 1 (e.gap / 2))
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min one_pos (half_pos e.gap_pos))
  have hρle : ρ ≤ ρ₀ := min_le_left _ _
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  -- the points of small vectors, and how near they stay
  obtain ⟨G, hG, hGeq⟩ := C.exists_pointMap F (fun i => (hK i).2)
    fun i hi a ha => ⟨((hexp i hi).2.2 a ha).1, ((hexp i hi).2.2 a ha).2.1⟩
  obtain ⟨δ₀, hδ₀, hδ⟩ : ∃ δ₀ > (0 : ℝ), ∀ w ∈ ball (0 : ℂ) δ₀, ∀ i j, ∀ a ∈ K i ∩ K j,
      G i (w, a) ∈ (C.readingChart j).source ∧
        ‖C.readingChart j (G i (w, a)) - C.readingChart j a‖ < ρ :=
    Metric.eventually_nhds_iff_ball.1 <| eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_near_compact ((hK i).1.inter_right (hK j).1.isClosed)
        (inter_subset_right.trans (hK j).2) (fun a ha => (hG i a ha.1).1)
        (fun a ha => (hG i a ha.1).2) hρ
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  set δ := min ε (min δ₀ ρ)
  have hδpos : 0 < δ := lt_min hε (lt_min hδ₀ hρ)
  have hnear : ∀ i, Disjoint (C.nbhd i) E → ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ a ∈ K i, ∀ z : ℂ,
      let c := C.readingChart i
      ‖z - c a‖ < η → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
        ‖flatDifference e c a (c.symm z)‖ < ε ∧
        F i (c a) (flatDifference e c a (c.symm z)) = z := fun i hi ε hε =>
    exists_small_difference e (C.isFlatChart_readingChart hi) (hK i).1 (hK i).2 hρ₀
      (fun a ha => ((hexp i hi).2.2 a ha).2.2.2) hε
  obtain ⟨η₁, hη₁, hclose⟩ : ∃ η₁ > (0 : ℝ), ∀ i, Disjoint (C.nbhd i) E → ∀ a ∈ K i, ∀ z : ℂ,
      let c := C.readingChart i
      ‖z - c a‖ < η₁ → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
        ‖flatDifference e c a (c.symm z)‖ < δ / 2 ∧
        F i (c a) (flatDifference e c a (c.symm z)) = z := by
    have hex : ∀ i, ∃ η > (0 : ℝ), Disjoint (C.nbhd i) E → ∀ a ∈ K i, ∀ z : ℂ,
        let c := C.readingChart i
        ‖z - c a‖ < η → z ∈ c.target ∧ (a, c.symm z) ∈ e.domain ∧
          ‖flatDifference e c a (c.symm z)‖ < δ / 2 ∧
          F i (c a) (flatDifference e c a (c.symm z)) = z := fun i => by
      by_cases hi : Disjoint (C.nbhd i) E
      · obtain ⟨η, hη, h'⟩ := hnear i hi (δ / 2) (half_pos hδpos)
        exact ⟨η, hη, fun _ => h'⟩
      · exact ⟨1, one_pos, fun h' => absurd h' hi⟩
    choose η hη hη' using hex
    obtain ⟨η₁, hη₁, hle⟩ : ∃ η₁ > (0 : ℝ), ∀ i, η₁ ≤ η i :=
      (eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hη i)))).exists
          (f := 𝓝[>] (0 : ℝ))
    exact ⟨η₁, hη₁, fun i hi a ha z hz => hη' i hi a ha z (hz.trans_le (hle i))⟩
  -- the centre
  obtain ⟨W₁, K₁, hW₁, hW₁d, hK₁⟩ := C.exists_nhds_fibreReading e (half_pos hη₁)
  obtain ⟨u₀, hu₀, hu₀W, hu₀G⟩ := h.exists_isCentre hJ C hr1 (hW₀.inter hW₁)
    (fun a => ⟨hW₀d a, hW₁d a⟩) hG₀ hG₀x
  have heastc : ∀ i, ¬ Disjoint (C.nbhd i) E → ∀ p ∈ C.nbhd i,
      u₀ p = u p ∧ u p ∈ H.endChart.source ∧ ‖H.endChart (u p)‖ < r := fun i hi p hp =>
    ⟨hu₀.eqOn_east i (not_disjoint_iff_nonempty_inter.1 hi) hp,
      C.image_east i (not_disjoint_iff_nonempty_inter.1 hi) hp⟩
  have hcent : ∀ i, MapsTo u₀ (C.nbhd i) (K i) := fun i p hp => by
    by_cases hi : Disjoint (C.nbhd i) E
    · simp only [hKdef, if_pos hi]
      exact ((hK₀ i hi).2.2 u₀ p hp (hu₀W p).1).2.1
    · obtain ⟨h1, h2, h3⟩ := heastc i hi p hp
      simp only [hKdef, if_neg hi]
      exact ⟨_, mem_closedBall_zero_iff.2 h3.le, by rw [h1, H.endChart.left_inv h2]⟩
  have hstat : ∀ i, ∃ R : ℝ, Disjoint (C.nbhd i) E →
      (∃ a, F i a 0 = a ∧ ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), R < x.2 →
        C.readingChart i (u₀ (chartPoint (C.chart i) x)) = a) ∧
      ∃ a, F i a 0 = a ∧ ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), x.2 < -R →
        C.readingChart i (u₀ (chartPoint (C.chart i) x)) = a := fun i => by
    by_cases hi : Disjoint (C.nbhd i) E
    · obtain ⟨R, hR⟩ := hu₀.exists_static hv (hcent i)
        (fun a ha => ((hexp i hi).2.2 a ha).1) (hexp i hi).1
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose Rc hRc using hstat
  choose Rt hRt using IsCentre.exists_still hu₀ h
  obtain ⟨R, hR0, hR1, hR2, hR3⟩ :
      ∃ R : ℝ, R₀ ≤ R ∧ R₁ ≤ R ∧ (∀ i, Rc i ≤ R ∧ Rt i ≤ R) ∧ H.twist.height ≤ R :=
    ((eventually_ge_atTop R₀).and ((eventually_ge_atTop R₁).and ((eventually_all.2 fun i =>
      (eventually_ge_atTop (Rc i)).and (eventually_ge_atTop (Rt i))).and
        (eventually_ge_atTop _)))).exists
  have hchart : ∀ i ∉ range f, EqOn (C.chart i).toFun v (C.chart i).source ∧
      ∀ l, Disjoint (C.nbhd i) (D.core l) := hother
  have hstatic : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1, (∀ t, R < t → χ i (a, t) = χ i (a, R + 1)) ∧
      ∀ t, t < -R → χ i (a, t) = χ i (a, -(R + 1)) := fun i a ha => by
    obtain ⟨h1, h2⟩ := (hχ i).2.1 a ha
    exact ⟨fun t ht => (h1 t (hR1.trans_lt ht)).trans (h1 (R + 1) (by linarith)).symm,
      fun t ht => (h2 t (by linarith)).trans (h2 (-(R + 1)) (by linarith)).symm⟩
  have hflatdata : ∀ i, Disjoint (C.nbhd i) E →
      FlatChartData H (C.readingChart i) V Jf U₀ (chartModel D f s i) U (p₀, (0 : D.Parameter))
        (F i) ρ (fun x => C.readingChart i (u₀ (chartPoint (C.chart i) x)))
        (chartPart (C.chart i)) (χ i) R := fun i hi => by
    obtain ⟨f1, f2, f3, f4, f5, -⟩ := hfacts i
    obtain ⟨-, ⟨O, hO, hO'⟩, -⟩ := hexp i hi
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hRc i hi
    have hinv : ∀ x ∈ HeegaardFloer.strip ∩ chartPart (C.chart i), (C.readingChart i).symm
        (C.readingChart i (u₀ (chartPoint (C.chart i) x))) = u₀ (chartPoint (C.chart i) x) :=
      fun x hx => (C.readingChart i).left_inv ((hK i).2 (hcent i (C.mem_nbhd
        ((C.chart i).map_target' (mem_target_of_mem_chartPart _ hx)))))
    refine ⟨hu₀.flatChartData hv hi (hK i).2 (hcent i) hρ
      ⟨O, (Set.prod_mono Subset.rfl (ball_subset_ball hρle)).trans hO, hO'⟩ hJf (hsplit p₀ hp₀)
      ⟨hU₀, hUo, hp₀, hU0⟩ f1 f2 f3 f4 (fun x hx hlt b hb => ?_) (hχ i).1
      (hstatic i) ⟨a, ha, fun x hx hlt => ha' x hx ((hR2 i).1.trans_lt hlt)⟩
      ⟨b, hb, fun x hx hlt => hb' x hx (by linarith [(hR2 i).1])⟩, hR3, fun x hx hlt => ?_,
      fun x hx hlt => ?_, fun x hx hlt => f5 x hx (hR0.trans_lt hlt)⟩
    · have hev := f5 x hx (hR0.trans_lt hlt) b hb
      refine ⟨?_, by rw [hev.self_of_nhds]; simp [Complex.equivRealProdCLM_symm_apply]⟩
      rw [(wirtinger_congr hev).2]
      exact (wirtinger_of_differentiableAt differentiableAt_id).2
    · rw [hinv x hx]
      exact (hRt i x hx).1 ((hR2 i).2.trans_lt hlt)
    · rw [hinv x hx]
      exact (hRt i x hx).2 (by linarith [(hR2 i).2])
  have heastdata : ∀ i, ¬ Disjoint (C.nbhd i) E →
      EastChartData (chartModel D f s i) U (0 : D.Parameter)
        (fun x => H.endChart (u₀ (chartPoint (C.chart i) x)))
        (chartPart (C.chart i)) (χ i) R := fun i hi => by
    obtain ⟨-, f2, -, f4, -, f6⟩ := hfacts i
    have hpp : Disjoint (C.nbhd i) (Pm ∪ Pp) := by
      obtain ⟨q, hqi, hqE⟩ := not_disjoint_iff.1 hi
      exact disjoint_left.2 fun p hp hpP => disjoint_left.1 h.punctures.2.2.2 hpP
        (C.puncture_single i ⟨.inl hpP, hp⟩ ⟨.inr hqE, hqi⟩ ▸ hqE)
    exact IsCentre.eastChartData hu₀ h hJ hi
      (fun a ha hlt => hinV a ha
        (hlt.trans_le (hrm.trans ((min_le_right _ _).trans (min_le_right _ _)))))
      ⟨hUo, hU0⟩ f2 f4 f6 (hχ i).1 (fun x hx => (hχ i).2.2.1 hpp x (hR1.trans hx))
      (hR₁.trans hR1)
  have hspec : ∀ i, Disjoint (C.nbhd i) E → ∀ p ∈ (C.chart i).source,
      u₀ p ∈ K i ∧ u₀ p ∈ (C.readingChart i).source := fun i _ p hp =>
    ⟨hcent i (C.mem_nbhd hp), (hK i).2 (hcent i (C.mem_nbhd hp))⟩
  let M : CurveModel H V Jf U₀ p₀ u v Pm Pp E ι κ :=
    { data := D, size := r, cover := C, disc := f, scale := s, system := e, centre := u₀
      expMap := F, radius := ρ, params := U, cutoff := χ, height := R
      isCentre := hu₀
      centre_compact := fun i => ⟨K i, (hK i).1, (hK i).2, hcent i⟩
      disc_injective := hf
      disc_chart := fun l => ⟨hcore l, hnb l, hs l, hseq l⟩
      other_chart := hchart
      radius_pos := hρ
      flat_data := fun i hi => (hflatdata i hi).toFlatChartData
      east_data := heastdata
      split := hsplit
      isOpen_params := ⟨hU₀, hp₀, hUo, hU0⟩
      cutoff_one := fun i => (hχ i).2.2.2
      expMap_spec := fun i hi p hp w hw => by
        obtain ⟨hK', hs'⟩ := hspec i hi p hp
        obtain ⟨h1, -, h3, -⟩ := (hexp i hi).2.2 _ hK'
        exact ⟨h1, h3 w (ball_subset_ball hρle hw)⟩
      expMap_small := fun i hi ε hε => by
        obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_near_compact
          (hK i).1 (hK i).2 (fun a ha => (hG i a ha).1) (fun a ha => (hG i a ha).2) hε)
        refine ⟨min d ρ₀, lt_min hd hρ₀, fun p hp w hw => ?_⟩
        obtain ⟨hK', hs'⟩ := hspec i hi p hp
        obtain ⟨-, hlt⟩ := hd' w (ball_subset_ball (min_le_left _ _) hw) _ hK'
        rw [(hGeq i _).1 hi] at hlt
        rwa [(C.readingChart i).right_inv
          (((hexp i hi).2.2 _ hK').2.2.1 w (ball_subset_ball (min_le_right _ _) hw)).1] at hlt
      expMap_near := fun i hi ε hε => by
        obtain ⟨η, hη, h'⟩ := hnear i hi ε hε
        exact ⟨η, hη, fun p hp z => h' _ (hspec i hi p hp).1 z⟩
      east_spec := by
        refine ⟨((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self e.gap_pos),
          hρ1.trans_lt (by linarith [Real.pi_gt_three]),
          ((hrexp ρ hρ1).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
            (by norm_num),
          fun a ha hlt => hinV a ha (hlt.trans_le ((hrexp ρ hρ1).trans
            ((min_le_right _ _).trans (min_le_right _ _)))),
          fun i hi p hp hne z => ?_⟩
        obtain ⟨h1, h2, h3⟩ := heastc i hi p hp
        rw [← h1] at h2 h3
        have h4 : ‖H.endChart (u₀ p)‖ < εe := h3.trans_le (hrm.trans (min_le_left _ _))
        rw [SourceCover.fibreReading, SourceCover.readingFactor, if_neg hi,
          C.readingChart_east hi, (heast _ h2 hne h4).1, fderiv_change_self h2,
          ContinuousLinearMap.id_apply, ← mul_assoc,
          inv_mul_cancel₀ (FlatSystem.endChart_ne_zero h2 hne), one_mul]
      twist_data := hflatdata }
  refine ⟨M, rfl, rfl, rfl, hu₀G, fun i q hq => ?_, δ, hδpos, min_le_left _ _,
    (min_le_right _ _).trans (min_le_right _ _),
    fun i j q hq hqE w hw => ?_, η₁ / 2, half_pos hη₁, fun i hi p hp => ?_⟩
  · show C.readingChart i = _
    rw [SourceCover.readingChart, if_pos (disjoint_left.2 fun p hp hpE => disjoint_left.1
      h.punctures.2.2.2 hq.1 (C.puncture_single i ⟨.inl hq.1, hq.2⟩ ⟨.inr hpE, hp⟩ ▸ hpE))]
    exact hflat i q hq
  · have hwρ : ‖w‖ < M.radius := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hai := hcent i (C.mem_nbhd hq.1)
    have haj := hcent j (C.mem_nbhd hq.2)
    obtain ⟨w', hw', hpt⟩ : ∃ w' : ℂ, ‖w'‖ < δ ∧ M.point i q w = G i (w', u₀ q) := by
      by_cases hi : Disjoint (C.nbhd i) E
      · exact ⟨_, (M.norm_factor_mul hi q w).trans_lt hw, by
          rw [(hGeq i _).1 hi]; simp only [CurveModel.point, M, if_pos hi]⟩
      · exact ⟨scalarEquiv w, (norm_le_pi_norm w 0).trans_lt hw, by
          rw [(hGeq i _).2 hi]; simp only [CurveModel.point, M, if_neg hi]⟩
    obtain ⟨hzs, hzlt⟩ := hδ w'
      (mem_ball_zero_iff.2 (hw'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) i j _
      ⟨hai, haj⟩
    rw [← hpt] at hzs hzlt
    have hne := M.centre_ne_puncture hqE
    conv_lhs => rw [← M.fibreReading_point hq.1 hqE hwρ]
    rw [SourceCover.frameChange_fibreReading ((hK j).2 haj) ((hK i).2 hai) hne]
    by_cases hj : Disjoint (C.nbhd j) E
    · obtain ⟨-, -, -, hinv⟩ := (hexp j hj).2.2 _ haj
      obtain ⟨-, -, h3⟩ := hinv _ (hzlt.trans_le hρle)
      rw [(C.readingChart j).left_inv hzs] at h3
      rw [CurveModel.point, if_pos hj, SourceCover.fibreReading,
        ContinuousLinearEquiv.apply_symm_apply, ← mul_assoc,
        mul_inv_cancel₀ (SourceCover.readingFactor_ne_zero ((hK j).2 haj) hne), one_mul]
      exact (congrArg _ h3).trans ((C.readingChart j).left_inv hzs)
    · obtain ⟨η', -, h'⟩ := M.point_fibreReading j
      exact h' q hq.2 hqE _ hzs (M.point_ne_puncture hq.1 hqE hwρ) fun hd => absurd hd hj
  · set c := C.readingChart i with hc_def
    have hsrc_p : u p ∈ K₀ i ∧ u₀ p ∈ K i := by
      refine ⟨?_, ?_⟩
      · exact ((hK₀ i hi).1.isClosed.closure_subset_iff.2 (image_subset_iff.2 fun q hq =>
          ((hK₀ i hi).2.2 u₀ q hq (hu₀W q).1).1)) (image_closure_subset_closure_image
            h.continuous.1 (mem_image_of_mem u hp))
      · exact ((hK i).1.isClosed.closure_subset_iff.2 (hcent i).image_subset)
          (image_closure_subset_closure_image hu₀.continuous (mem_image_of_mem u₀ hp))
    have hup : u p ∈ c.source := (hK₀ i hi).2.1 hsrc_p.1
    have hlt : ‖c (u₀ p) - c (u p)‖ ≤ η₁ / 2 := by
      have := mem_closure_iff_nhdsWithin_neBot.1 hp
      refine le_of_tendsto (x := 𝓝[C.nbhd i] p)
        ((((c.continuousAt ((hK i).2 hsrc_p.2)).comp hu₀.continuous.continuousAt).sub
          ((c.continuousAt hup).comp h.continuous.1.continuousAt)).norm.tendsto.mono_left
            nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((hK₁ i hi).2.2 u₀ q hq (hu₀W q).2).2.2.2.1.le
    obtain ⟨-, hdom, -⟩ := hclose i hi _ hsrc_p.2 (c (u p))
      (by rw [norm_sub_rev]; exact hlt.trans_lt (half_lt_self hη₁))
    rw [c.left_inv hup] at hdom
    refine ⟨hup, hdom, fun z hz => hclose i hi _ hsrc_p.2 z ?_⟩
    calc ‖z - C.readingChart i (u₀ p)‖
        ≤ ‖z - C.readingChart i (u p)‖ + ‖C.readingChart i (u p) - C.readingChart i (u₀ p)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < η₁ / 2 + η₁ / 2 := add_lt_add_of_lt_of_le hz (by rwa [norm_sub_rev])
      _ = η₁ := add_halves η₁

end BorderedFloer.Isotopy
