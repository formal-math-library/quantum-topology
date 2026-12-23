/-
The orbits into the saddles of a band.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Levels
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Coordinates

/-!
# The orbits into the saddles

Where the zeros of a band have index one or two, the orbits tending to one of them pass through a
circle in its stable plane.  So they are met by countably many curves: most directions out of a
saddle of index one lead up to the upper level, and in the lower end the points whose orbits come
up form a connected set.

## Main definitions

* `FloerTheory.NegativeDefinite.stableCircle i r θ`: the circle.

## Main results

* `FloerTheory.NegativeDefinite.exists_unstable_reach`: a direction leading up.
* `FloerTheory.NegativeDefinite.isPreconnected_reach`: the points of the lower end that come up.
-/

noncomputable section

open Set Function Filter Canon HandleCalculus.GeneralPosition
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

/-- A closed curve in the stable space of a linear zero of index `i`: a circle for two or more,
a segment for one. -/
def stableCircle (i : ℕ) (r θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[r * Real.cos θ, if 2 ≤ i then r * Real.sin θ else 0, 0, 0]

/-- The curve is smooth. -/
theorem contDiff_stableCircle (i : ℕ) (r : ℝ) : ContDiff ℝ ∞ (stableCircle i r) := by
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l <;> simp only [stableCircle]
  · exact contDiff_const.mul Real.contDiff_cos
  · by_cases h : 2 ≤ i
    · simpa [h] using (contDiff_const (c := r)).mul Real.contDiff_sin
    · simpa [h] using contDiff_const (c := (0 : ℝ))
  · simpa using contDiff_const (c := (0 : ℝ))
  · simpa using contDiff_const (c := (0 : ℝ))

/-- The curve is in the cube. -/
theorem stableCircle_mem_coordBox {i : ℕ} {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    stableCircle i r θ ∈ coordBox r := fun l => by
  have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hr
  have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hr
  fin_cases l <;> simp only [stableCircle]
  · simpa [abs_mul, abs_of_nonneg hr] using hc
  · by_cases h : 2 ≤ i
    · simpa [h, abs_mul, abs_of_nonneg hr] using hs
    · simpa [h] using hr
  · simpa using hr
  · simpa using hr

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
  [IsManifold (𝓡 4) ∞ D] [T2Space D]
  {f : D → ℝ} {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D}

/-- An orbit tending to a zero of index one or two meets its curve. -/
theorem exists_flow_eq_stableCircle {z x : D} {i : ℕ} (hi : i = 1 ∨ i = 2)
    {χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))} (hc : IsLinearChart X z i χ)
    (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) D))
    {r : ℝ} (hr0 : 0 < r) (hr : coordBox r ⊆ χ.target) (hx : x ≠ z)
    (hlim : Tendsto (fun t => φ t x) atTop (𝓝 z)) :
    ∃ θ a, χ.symm (stableCircle i r θ) = φ a x := by
  obtain ⟨t, hs, hbox, hzero⟩ := (hc.tendsto_atTop_iff hφ hX hr0 hr).1 hlim
  set y := χ (φ t x) with hy
  have hge : ∀ l : Fin 4, i ≤ (l : ℕ) → y l = 0 := fun l hl =>
    hzero l (by simp [morseSign, hl.not_gt])
  set u : ℂ := ⟨y 0, y 1⟩
  have h2 : y 2 = 0 := hge 2 (by rcases hi with rfl | rfl <;> simp)
  have h3 : y 3 = 0 := hge 3 (by rcases hi with rfl | rfl <;> simp)
  have hu : u ≠ 0 := fun hu => by
    have hy0 : y = 0 := by
      ext l
      fin_cases l
      exacts [congrArg Complex.re hu, congrArg Complex.im hu, h2, h3]
    have he : φ t x = z := χ.injOn hs hc.mem_source (by rw [hc.map_center, ← hy, hy0])
    have := congrArg (φ (-t)) he
    rw [hφ.neg_apply, hc.flow_center hφ hX] at this
    exact hx this
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hlin : ∀ s, linFlow i s y = Real.exp (-s) • y := fun s => by
    ext l
    by_cases hl : (l : ℕ) < i
    · simp [morseSign, hl]
    · simp [hge l (not_lt.1 hl)]
  have hcirc : linFlow i (Real.log (‖u‖ / r)) y = stableCircle i r u.arg := by
    rw [hlin, Real.exp_neg, Real.exp_log (div_pos hun hr0)]
    have hre := Complex.norm_mul_cos_arg u
    have him := Complex.norm_mul_sin_arg u
    ext l
    fin_cases l <;> simp only [stableCircle]
    · simp only [PiLp.smul_apply, smul_eq_mul, inv_div]
      simp
      rw [show y 0 = u.re from rfl, ← hre]
      field_simp
    · by_cases h : 2 ≤ i
      · simp [h]
        rw [show y 1 = u.im from rfl, ← him]
        field_simp
      · have h1 : y 1 = 0 := hge 1 (by rcases hi with rfl | rfl <;> simp at h ⊢)
        simp [h, h1]
    · simp [h2]
    · simp [h3]
  refine ⟨u.arg, Real.log (‖u‖ / r) + t, ?_⟩
  rw [hφ.map_add, hc.flow_eq hφ hX hr hs hbox (hcirc ▸ stableCircle_mem_coordBox hr0.le _), hcirc]

variable [CompactSpace D] {O : Set D} {b c : ℝ}
  (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f) (hX : IsGradientLike f X)
  (hband : HandleCalculus.IsHeightBand 4 f O b c)
  (hidx : ∀ z ∈ O, IsCriticalPoint (𝓡 4) f z → IsLinearZero X z 1 ∨ IsLinearZero X z 2)
include hφ hf hX hband hidx

omit hφ [IsManifold (𝓡 4) ∞ D] [T2Space D] [CompactSpace D] hf hX hband in
/-- Charts and radii at the zeros of the band. -/
theorem exists_charts (z : {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z}) :
    ∃ (i : ℕ) (χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))) (r : ℝ),
      (i = 1 ∨ i = 2) ∧ IsLinearChart X z.1 i χ ∧ 0 < r ∧ coordBox r ⊆ χ.target := by
  obtain ⟨i, hi, hz⟩ : ∃ i, (i = 1 ∨ i = 2) ∧ IsLinearZero X z.1 i :=
    (hidx z.1 z.2.1 z.2.2).elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨2, .inr rfl, h⟩
  obtain ⟨χ, hχ⟩ := hz.exists_chart
  obtain ⟨r, hr, hbox⟩ := exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  exact ⟨i, χ, r, hi, hχ, hr, hbox⟩

/-- Some direction in the unstable space of a zero of index one leads to the upper level. -/
theorem exists_unstable_reach {L : Type*} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] {jN : L → D}
    (hrN : range jN = {x ∈ closure O | f x = c}) {p : D} (hp : p ∈ O)
    {χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))} (hχ : IsLinearChart X p 1 χ) :
    ∃ v : EuclideanSpace ℝ (Fin 4), v 0 = 0 ∧ v ≠ 0 ∧ ∀ s ≤ (0 : ℝ),
      Real.exp s • v ∈ χ.target ∧ χ.symm (Real.exp s • v) ∈ range (orbitMap φ jN) := by
  have h0t : (0 : EuclideanSpace ℝ (Fin 4)) ∈ χ.target :=
    hχ.map_center ▸ χ.map_source hχ.mem_source
  have hp0 : χ.symm (0 : EuclideanSpace ℝ (Fin 4)) = p := by
    rw [← hχ.map_center, χ.left_inv hχ.mem_source]
  obtain ⟨r, hr, hbox⟩ := exists_coordBox_subset
    (inter_mem (χ.open_target.mem_nhds h0t)
      ((χ.continuousAt_symm h0t).preimage_mem_nhds (hband.isOpen.mem_nhds (hp0.symm ▸ hp))))
  choose I C R hI hC hR hCR using exists_charts hidx
  let P : Fin 4 → Prop := fun l => 1 ≤ (l : ℕ)
  let E := EuclideanSpace ℝ {l : Fin 4 // P l}
  have : Finite {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z} :=
    (hf.finite_setOf_isCriticalPoint.subset fun z (hz : z ∈ O ∧ _) => hz.2).to_subtype
  let dom : {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z} × ℚ → Set (ℝ × ℝ) := fun a =>
    {q | φ a.2 ((C a.1).symm (stableCircle (I a.1) (R a.1) q.2)) ∈ χ.source}
  let g : {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z} × ℚ → ℝ × ℝ → E := fun a q =>
    q.1 • coordProj P (χ (φ a.2 ((C a.1).symm (stableCircle (I a.1) (R a.1) q.2))))
  have hg : ∀ a, ∀ q ∈ dom a, ContDiffAt ℝ 1 (g a) q := fun a q hq => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ∞
        (fun q : ℝ × ℝ => φ a.2 ((C a.1).symm (stableCircle (I a.1) (R a.1) q.2))) q :=
      ((hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).comp q
        (((contMDiffOn_symm_of_mem_maximalAtlas (hC a.1).mem_atlas).contMDiffAt
          ((C a.1).open_target.mem_nhds
            (hCR a.1 (stableCircle_mem_coordBox (hR a.1).le q.2)))).comp q
          ((contDiff_stableCircle _ _).comp contDiff_snd).contMDiff.contMDiffAt)
    have h2 : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ => χ (φ a.2 ((C a.1).symm (stableCircle (I a.1) (R a.1) q.2)))) q :=
      contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_of_mem_maximalAtlas hχ.mem_atlas hq).comp q h1)
    exact (contDiffAt_fst.smul ((coordProj P).contDiff.contDiffAt.comp q h2)).of_le (by simp)
  have hdense : Dense (⋃ a, g a '' dom a)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    have hE : Module.finrank ℝ E = 3 := finrank_coord_ge 4 1
    rw [dimH_iUnion, hE]
    refine lt_of_le_of_lt (iSup_le fun a => dimH_image_le_of_contDiffAt (hg a)) ?_
    rw [Module.finrank_prod, Module.finrank_self]
    norm_num
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ (finrank_coord_ge 4 1)
  obtain ⟨v, hvg, hv⟩ := hdense.exists_mem_open
    (Metric.isOpen_ball.sdiff isClosed_singleton (s := Metric.ball (0 : E) r) (t := {0})) (by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨(r / (2 * ‖v‖)) • v, mem_ball_zero_iff.2 (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity)),
          div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_pos_iff.2 hv]), by simp [hr.ne', hv, (norm_pos_iff.2 hv).ne']⟩)
  set y := coordIncl P v with hydef
  have hy0 : y 0 = 0 := by simp [y, P]
  have hyne : y ≠ 0 := fun h => hv.2 <| by
    rw [mem_singleton_iff, ← coordProj_coordIncl (p := P) v, ← hydef, h, map_zero]
  have hyb : y ∈ coordBox r := fun l => by
    by_cases hl : P l
    · rw [hydef, coordIncl_apply, dif_pos hl]
      exact (PiLp.norm_apply_le v _).trans (mem_ball_zero_iff.1 hv.1).le
    · rw [hydef, coordIncl_apply, dif_neg hl, abs_zero]
      exact hr.le
  set x := χ.symm y
  have hlin : ∀ s, linFlow 1 s y = Real.exp s • y := fun s => by
    ext l
    by_cases hl : (l : ℕ) < 1
    · obtain rfl : l = 0 := by ext; simpa using hl
      simp [hy0]
    · simp [morseSign, hl]
  have hback : ∀ s ≤ 0, linFlow 1 s y ∈ coordBox r := fun s hs l => by
    rw [hlin, PiLp.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 hs)).trans (hyb l)
  have hflow : ∀ s ≤ 0, φ s x = χ.symm (Real.exp s • y) := fun s hs => by
    rw [← hlin]
    exact hχ.flow_symm hφ hX.1 (fun w hw => (hbox hw).1) hyb (hback s hs)
  suffices hreach : x ∈ range (orbitMap φ jN) from ⟨y, hy0, hyne, fun s hs =>
    ⟨hlin s ▸ (hbox (hback s hs)).1, hflow s hs ▸ flow_mem_range_orbitMap hφ hreach s⟩⟩
  by_contra hno
  obtain ⟨z, hzO, hzc, hlim⟩ := tendsto_atTop_of_not_reach hφ hf hX hband hrN (hbox hyb).2 hno
  have hxz : x ≠ z := fun hxz => by
    have h := hflow (-1) (by norm_num)
    rw [hxz, hX.flow_eq_self hφ hzc, ← hxz] at h
    have he := χ.symm.injOn (hbox hyb).1 (hbox (hlin (-1) ▸ hback (-1) (by norm_num))).1 h
    have : (1 - Real.exp (-1)) • y = 0 := by rw [sub_smul, one_smul, ← he, sub_self]
    rcases smul_eq_zero.1 this with h' | h'
    · linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]
    · exact hyne h'
  obtain ⟨θ, a, hθ⟩ := exists_flow_eq_stableCircle (hI ⟨z, hzO, hzc⟩) (hC _) hφ hX.1 (hR _)
    (hCR _) hxz hlim
  obtain ⟨τ, hτ⟩ := exists_rat_lt (-a)
  have hlt : (τ : ℝ) + a ≤ 0 := by linarith
  have hmem : linFlow 1 ((τ : ℝ) + a) y ∈ χ.target := (hbox (hback _ hlt)).1
  refine hvg (mem_iUnion.2 ⟨(⟨z, hzO, hzc⟩, τ), (Real.exp (-((τ : ℝ) + a)), θ), ?_, ?_⟩)
  · show φ τ ((C _).symm _) ∈ χ.source
    rw [hθ, ← hφ.map_add, hflow _ hlt, ← hlin]
    exact χ.map_target hmem
  · show Real.exp _ • coordProj P (χ (φ τ ((C _).symm _))) = v
    rw [hθ, ← hφ.map_add, hflow _ hlt, χ.right_inv (hlin _ ▸ hmem), map_smul, smul_smul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, hydef, coordProj_coordIncl]

/-- The points of the lower end whose orbits come up to the upper end form a preconnected set. -/
theorem isPreconnected_reach {L L' : Type*} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [TopologicalSpace L']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L'] [IsManifold (𝓡 3) ∞ L'] [PreconnectedSpace L']
    [Nonempty L'] {jN : L → D} {jM : L' → D} (hjM : Injective jM)
    (hrN : range jN = {x ∈ closure O | f x = c})
    (hrM : range jM = {x ∈ closure O | f x = b})
    (hlN : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jN))
    (hlM : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jM)) :
    IsPreconnected (jM ⁻¹' range (orbitMap φ jN)) := by
  choose I C R hI hC hR hCR using exists_charts hidx
  have : Finite {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z} :=
    (hf.finite_setOf_isCriticalPoint.subset fun z (hz : z ∈ O ∧ _) => hz.2).to_subtype
  have hjc : Continuous jM := by
    refine (hlM.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id : Continuous fun y : L' => ((0 : ℝ), y))).congr
      fun y => ?_
    exact hφ.map_zero _
  have hU : IsOpen (range (orbitMap φ jM)) := hlM.isOpenMap.isOpen_range
  let s : {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z} → Set ℝ := fun z =>
    {θ | (C z).symm (stableCircle (I z) (R z) θ) ∈ range (orbitMap φ jM)}
  let γ : {z // z ∈ O ∧ IsCriticalPoint (𝓡 4) f z} → ℝ → L' := fun z θ =>
    levelPoint φ jM ((C z).symm (stableCircle (I z) (R z) θ))
  refine (compl_compl (jM ⁻¹' range (orbitMap φ jN))) ▸ isPreconnected_compl_of_subset_curves
    (I := 𝓡 3) (γ := γ) (s := s) (by simp) (fun z θ hθ => ?_)
    ((hlN.isOpenMap.isOpen_range.preimage hjc).isClosed_compl) fun m hm => ?_
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞
        (fun θ => (C z).symm (stableCircle (I z) (R z) θ)) θ :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (hC z).mem_atlas).contMDiffAt
        ((C z).open_target.mem_nhds (hCR z (stableCircle_mem_coordBox (hR z).le θ)))).comp θ
        (contDiff_stableCircle _ _).contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ z) θ :=
      ContMDiffAt.comp (g := levelPoint φ jM) θ
        (contMDiffAt_levelPoint hφ hf hX hband (.inl rfl) hrM hjM hlM hθ) h1
    exact h2.of_le (by simp)
  · obtain ⟨t, htO⟩ := (eventually_mem_band_low hφ hf hX hband hrM hlM m).exists
    obtain ⟨z, hzO, hzc, hlim⟩ := tendsto_atTop_of_not_reach hφ hf hX hband hrN htO fun h => hm
      (by simpa [hφ.neg_apply] using flow_mem_range_orbitMap hφ h (-t))
    have hne : φ t (jM m) ≠ z := fun h => by
      have h' := hX.flow_eq_self hφ hzc (-t)
      rw [← h, hφ.neg_apply] at h'
      exact not_isCriticalPoint_level hband (.inl rfl) hrM m (by rw [h', h]; exact hzc)
    obtain ⟨θ, a, hθ⟩ := exists_flow_eq_stableCircle (hI ⟨z, hzO, hzc⟩) (hC _) hφ hX.1 (hR _)
      (hCR _) hne hlim
    rw [← hφ.map_add] at hθ
    refine mem_iUnion.2 ⟨⟨z, hzO, hzc⟩, θ, ?_, ?_⟩
    · exact ⟨(a + t, m), hθ.symm⟩
    · show levelPoint φ jM _ = m
      rw [hθ, levelPoint_flow hφ hf hX hband (.inl rfl) hrM hjM]

end FloerTheory.NegativeDefinite
