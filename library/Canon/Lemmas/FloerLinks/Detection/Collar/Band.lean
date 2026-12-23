/-
Lemmas only: a band below the rounding in which a map stays transversal to the levels.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Boundary
import Canon.Lemmas.FloerLinks.Detection.Collar.Region

/-!
# The band below the rounding

Between the sheets the points with smoothed indicator in a closed interval inside `(7/8, 1)` form
a compact set.  So where a complex map is transversal to the levels on the level of the rounding,
it is so in a band below it.

## Main results

* `FloerLinks.Lattice.isCompact_band`: the compactness.
* `FloerLinks.Lattice.exists_band`: the band.
-/

open Grid.Cubical Finset Set
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ}

/-- **The bands are compact.** -/
theorem isCompact_band (hac : ∀ u, IsAcuteAt sheets u) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {b c : ℝ} (hb : 7 / 8 < b) (hc : c < 1) :
    IsCompact {p ∈ openCells sheets R | cellValue sheets κ p ∈ Icc b c} := by
  classical
  obtain ⟨ρ, -, hρ⟩ := exists_radius hfin
  refine (isCompact_closedBall (0 : ℝ × ℝ × ℝ) ρ).of_isClosed_subset
    (isClosed_of_closure_subset fun p hp => ?_) fun p hp => ?_
  · set v := nearestVertex p
    have hnear := eventually_isNear (isNear_nearestVertex p)
    let T : Finset Octant := univ.filter fun a => octantCube v a ∈ R
    have hcl : IsClosed (⋃ a ∈ T, {z | b ≤ sectorFun sheets v a (magnify κ v z)}) :=
      isClosed_biUnion_finset fun a _ => isClosed_le continuous_const
        (contDiff_sectorFun.comp (contDiff_magnify κ v)).continuous
    have hmem : p ∈ ⋃ a ∈ T, {z | b ≤ sectorFun sheets v a (magnify κ v z)} := by
      have hp' : p ∈ closure ({z | IsNear v z} ∩ {p ∈ openCells sheets R |
          cellValue sheets κ p ∈ Icc b c}) := by
        rw [mem_closure_iff_nhds] at hp ⊢
        intro t ht
        obtain ⟨z, ⟨hzt, hzn⟩, hz⟩ := hp _ (Filter.inter_mem ht hnear)
        exact ⟨z, hzt, hzn, hz⟩
      refine closure_minimal (fun z hz => ?_) hcl hp'
      obtain ⟨hzn, hzU, hzb, -⟩ := hz
      obtain ⟨a, ha⟩ := exists_octantCube_mem hzn
      rw [cellValue_eq hac hκ hκ₁ hzU hzn ha] at hzb
      exact Set.mem_biUnion (show a ∈ T by simpa [T] using hzU.1 ha) hzb
    obtain ⟨a, ha, hpa⟩ := Set.mem_iUnion₂.1 hmem
    have hpU : p ∈ openCells sheets R := by_contra fun hn =>
      absurd (sectorFun_magnify_le hac hR hκ (isNear_nearestVertex p) (mem_filter.1 ha).2 hn)
        (not_le.2 (hb.trans_le hpa))
    refine ⟨hpU, ?_⟩
    have := ((contDiffOn_cellValue hac hκ hκ₁).continuousOn.continuousAt
      ((isOpen_openCells sheets R).mem_nhds hpU)).continuousWithinAt.mem_closure_image hp
    exact closure_minimal (Set.image_subset_iff.2 fun z hz => hz.2) isClosed_Icc this
  · rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hn
    have := (far_from_sheets (κ := κ) (hρ p (not_le.1 hn))).2
    linarith [hp.2.2]

/-- Transversality to a function is an open condition. -/
theorem eventually_surjective_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ × ℝ} {U : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : E} (hp : p ∈ U)
    (hs : Function.Surjective (fderiv ℝ F p)) :
    ∀ᶠ q in 𝓝 p, Function.Surjective (fderiv ℝ F q) := by
  obtain ⟨u, hu⟩ := hs (1, 0)
  obtain ⟨w, hw⟩ := hs (0, 1)
  have hc : ∀ x, ContinuousAt (fun q => fderiv ℝ F q x) p := fun x =>
    ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hp)).clm_apply
      continuousAt_const
  have hdet : ∀ᶠ q in 𝓝 p, (fderiv ℝ F q u).1 * (fderiv ℝ F q w).2 -
      (fderiv ℝ F q w).1 * (fderiv ℝ F q u).2 ≠ 0 :=
    ((((hc u).fst).mul ((hc w).snd)).sub (((hc w).fst).mul ((hc u).snd))).eventually_ne
      (by simp [hu, hw])
  filter_upwards [hdet] with q hq
  rintro ⟨a, b⟩
  generalize hgu : fderiv ℝ F q u = A at hq
  generalize hgw : fderiv ℝ F q w = B at hq
  refine ⟨((a * B.2 - b * B.1) / (A.1 * B.2 - B.1 * A.2)) • u +
    ((b * A.1 - a * A.2) / (A.1 * B.2 - B.1 * A.2)) • w, ?_⟩
  rw [map_add, map_smul, map_smul, hgu, hgw]
  refine Prod.ext ?_ ?_ <;>
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hq]
    ring

/-- The radial retraction to the circle. -/
def unitValue (z : ℂ) : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z

/-- The radial retraction has values on the circle. -/
theorem norm_unitValue {z : ℂ} (h : z ≠ 0) : ‖unitValue z‖ = 1 := by
  simp [unitValue, h]

/-- The radial retraction fixes the circle. -/
theorem unitValue_eq_self {z : ℂ} (h : ‖z‖ = 1) : unitValue z = z := by
  simp [unitValue, h]

/-- Composed with a smooth map without zeros the radial retraction is smooth. -/
theorem contDiffOn_unitValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℂ}
    {s : Set E} (hg : ContDiffOn ℝ ∞ g s) (h : ∀ p ∈ s, g p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p => unitValue (g p)) s :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((hg.norm ℝ h).inv fun p hp => norm_ne_zero_iff.2 (h p hp))).mul hg

/-- At a real value on the circle the radial retraction keeps the differential of the imaginary
part. -/
theorem fderiv_im_unitValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℂ}
    {p : E} (hg : ContDiffAt ℝ ∞ g p) (h : g p = 1) :
    fderiv ℝ (fun q => (unitValue (g q)).im) p = fderiv ℝ (fun q => (g q).im) p := by
  have hd : DifferentiableAt ℝ g p := hg.differentiableAt (by simp)
  have hn : DifferentiableAt ℝ (fun q => ‖g q‖⁻¹) p :=
    ((hg.norm ℝ (by simp [h])).differentiableAt (by simp)).inv (by simp [h])
  have e : (fun q => (unitValue (g q)).im) = fun q => ‖g q‖⁻¹ * (g q).im := by
    funext q
    simp [unitValue]
  have him : DifferentiableAt ℝ (fun q => (g q).im) p :=
    Complex.imCLM.differentiableAt.comp p hd
  rw [e, (hn.hasFDerivAt.fun_mul him.hasFDerivAt).fderiv]
  simp [h]

/-- **The band.**  A map that is on the circle at the level `c` and transversal to the levels at
its zeros there has no zero value and is transversal to them in a band below `c`; if it avoids `-1`
at the level, so does its radial retraction in the band. -/
theorem exists_band (hac : ∀ u, IsAcuteAt sheets u) (hfin : sheets.Finite)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {c : ℝ} (hc₀ : 29 / 32 < c) (hc : c < 1) {g : ℝ × ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g)
    (hnorm : ∀ p ∈ openCells sheets R, cellValue sheets κ p = c → ‖g p‖ = 1)
    (htr : ∀ p ∈ openCells sheets R, cellValue sheets κ p = c → g p = 1 →
      Function.Surjective (fderiv ℝ (fun q => (cellValue sheets κ q, (g q).im)) p)) :
    ∃ b, 29 / 32 ≤ b ∧ b < c ∧ ∀ p ∈ openCells sheets R, b < cellValue sheets κ p →
      cellValue sheets κ p ≤ c → g p ≠ 0 ∧ (unitValue (g p) = 1 → Function.Surjective
        (fderiv ℝ (fun q => (cellValue sheets κ q, (unitValue (g q)).im)) p)) ∧
        ((∀ q ∈ openCells sheets R, cellValue sheets κ q = c → g q ≠ -1) →
          unitValue (g p) ≠ -1) := by
  set U := openCells sheets R
  set f := cellValue sheets κ
  set u := fun q => unitValue (g q) with hu
  set D := {p ∈ U | f p ∈ Icc (29 / 32) c} with hD
  have hcomp : IsCompact D := isCompact_band hac hfin hR hκ hκ₁ (by norm_num) hc
  set A := ∀ q ∈ U, f q = c → g q ≠ -1 with hA
  set Γ := {p ∈ U | g p ≠ 0 ∧ (u p = 1 → Function.Surjective
    (fderiv ℝ (fun q => (f q, (u q).im)) p)) ∧ (A → u p ≠ -1)} with hΓ
  set U' := U ∩ g ⁻¹' {(0 : ℂ)}ᶜ
  have hU' : IsOpen U' :=
    (isOpen_openCells sheets R).inter (isOpen_compl_singleton.preimage hg.continuous)
  have hus : ContDiffOn ℝ ∞ u U' := contDiffOn_unitValue hg.contDiffOn fun p hp => hp.2
  have hpair : ContDiffOn ℝ ∞ (fun q => (f q, (u q).im)) U' :=
    ((contDiffOn_cellValue hac hκ hκ₁).mono Set.inter_subset_left).prodMk
      (Complex.imCLM.contDiff.comp_contDiffOn hus)
  have hΓo : IsOpen Γ := by
    refine isOpen_iff_eventually.2 fun p hp => ?_
    have hp' : p ∈ U' := ⟨hp.1, hp.2.1⟩
    have hne : ∀ᶠ q in 𝓝 p, A → u q ≠ -1 := by
      by_cases h : A
      · exact ((hus.continuousOn.continuousAt (hU'.mem_nhds hp')).eventually_ne (hp.2.2.2 h)).mono
          fun q hq _ => hq
      · exact Filter.Eventually.of_forall fun q hq => absurd hq h
    by_cases h1 : u p = 1
    · filter_upwards [hU'.mem_nhds hp', eventually_surjective_fderiv hU' hpair hp' (hp.2.2.1 h1),
        hne] with q hq hqs hq2
      exact ⟨hq.1, hq.2, fun _ => hqs, hq2⟩
    · filter_upwards [hU'.mem_nhds hp',
        (hus.continuousOn.continuousAt (hU'.mem_nhds hp')).eventually_ne h1, hne] with q hq hq1 hq2
      exact ⟨hq.1, hq.2, fun h => absurd h hq1, hq2⟩
  have htop : ∀ p ∈ D \ Γ, f p < c := fun p hp => lt_of_le_of_ne hp.1.2.2 fun h => hp.2 <| by
    have hn := hnorm p hp.1.1 h
    have h0 : g p ≠ 0 := fun e => by simp [e] at hn
    refine ⟨hp.1.1, h0, fun h1 => ?_, fun hA' => by
      rw [hu]
      simp only [unitValue_eq_self hn]
      exact hA' p hp.1.1 h⟩
    have hg1 : g p = 1 := by rw [← unitValue_eq_self hn]; exact h1
    have hfd : DifferentiableAt ℝ f p := ((contDiffOn_cellValue hac hκ hκ₁).contDiffAt
      ((isOpen_openCells sheets R).mem_nhds hp.1.1)).differentiableAt (by simp)
    have hud : DifferentiableAt ℝ (fun q => (u q).im) p :=
      ((Complex.imCLM.contDiff.comp_contDiffOn hus).contDiffAt
        (hU'.mem_nhds ⟨hp.1.1, h0⟩)).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ (fun q => (g q).im) p :=
      ((Complex.imCLM.contDiff.comp hg).differentiable (by simp)) p
    have := htr p hp.1.1 h hg1
    rw [hfd.fderiv_prodMk hgd] at this
    rw [hfd.fderiv_prodMk hud, hu, fderiv_im_unitValue hg.contDiffAt hg1]
    exact this
  obtain ⟨b, hb₀, hbc, hb⟩ : ∃ b, 29 / 32 ≤ b ∧ b < c ∧ ∀ p ∈ D \ Γ, f p ≤ b := by
    rcases Set.eq_empty_or_nonempty (D \ Γ) with h | h
    · exact ⟨29 / 32, le_rfl, hc₀, fun p hp => absurd hp (h ▸ Set.notMem_empty p)⟩
    · obtain ⟨p, hp, hmax⟩ := (hcomp.diff hΓo).exists_isMaxOn h
        ((contDiffOn_cellValue hac hκ hκ₁).continuousOn.mono fun p hp => hp.1.1)
      exact ⟨f p, hp.1.2.1, htop p hp, fun q hq => hmax hq⟩
  refine ⟨b, hb₀, hbc, fun p hpU hlo hhi => ?_⟩
  by_contra hn
  exact absurd (hb p ⟨⟨hpU, hb₀.trans hlo.le, hhi⟩, fun h => hn h.2⟩) (not_le.2 hlo)

end FloerLinks.Lattice
