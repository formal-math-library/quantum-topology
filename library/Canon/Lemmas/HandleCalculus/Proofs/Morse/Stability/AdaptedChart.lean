/-
Charts at critical points in which the second derivative is the standard form of the index.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability

/-!
# Adapted charts

An adapted chart of a function at a critical point is a normal chart in which the second
derivative at the centre is twice the standard form of its index.  For a smooth family with a
fixed critical point such a chart of one member is, on a smaller domain, a normal chart of all
nearby members, which have the same index there.

## Main definitions

* `HandleCalculus.IsAdaptedChart f p i e`: such a chart.

## Main results

* `HandleCalculus.exists_isAdaptedChart`: there is one at every critical point of a Morse function;
* `HandleCalculus.IsAdaptedChart.eventually_isNormalChart`: it is normal for nearby members;
* `HandleCalculus.IsAdaptedChart.eventually_exists_isAdaptedChart`: nearby members keep the index.
-/

noncomputable section

open Set Filter Function Metric Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ}

/-- The coordinate space of a chart in dimension `n`. -/
abbrev Coords (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The linear field of index `i` as a linear map. -/
def linFieldCLM (i : ℕ) : (Coords n) →L[ℝ] (Coords n) :=
  LinearMap.toContinuousLinearMap
    { toFun := linField i
      map_add' := fun u v => PiLp.ext fun l => by simp [linField_apply, mul_add]
      map_smul' := fun a u => PiLp.ext fun l => by simp [linField_apply, mul_left_comm] }

/-- The linear map of index `i` is the linear field. -/
theorem linFieldCLM_apply (i : ℕ) (y : (Coords n)) : linFieldCLM i y = linField i y := rfl

/-- A form whose pairing of each vector with its linear field is positive keeps this under small
changes. -/
theorem eventually_forall_apply_linField_pos {H₀ : (Coords n) →L[ℝ] (Coords n) →L[ℝ] ℝ} {i : ℕ}
    (h : ∀ u, u ≠ 0 → 0 < H₀ u (linField i u)) :
    ∀ᶠ H : (Coords n) →L[ℝ] (Coords n) →L[ℝ] ℝ in 𝓝 H₀, ∀ u, u ≠ 0 → 0 < H u (linField i u) := by
  have hc : Continuous fun q : ((Coords n) →L[ℝ] (Coords n) →L[ℝ] ℝ) × (Coords n) =>
      q.1 q.2 (linFieldCLM i q.2) :=
    (continuous_fst.clm_apply continuous_snd).clm_apply
      ((linFieldCLM i).continuous.comp continuous_snd)
  refine ((isCompact_sphere (0 : (Coords n)) 1).eventually_forall_of_forall_eventually
    (P := fun H u => 0 < H u (linFieldCLM i u)) fun u hu => (hc.tendsto (H₀, u)).eventually
      (eventually_gt_nhds (h u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)))).mono fun H hH u hu => ?_
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have := hH (‖u‖⁻¹ • u) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  exact pos_of_mul_pos_right (pos_of_mul_pos_right this (inv_pos.2 hn).le) (inv_pos.2 hn).le

/-- Two forms that agree up to a linear change, one pairing each vector with its linear field of
index `i` non-negatively, the other standard of index `j`, have `i = j`. -/
theorem index_eq_of_apply_linField_nonneg {H : (Coords n) →L[ℝ] (Coords n) →L[ℝ] ℝ} {i j : ℕ}
    (hi : i ≤ n)
    (hj : j ≤ n) {A : (Coords n) ≃L[ℝ] (Coords n)} (hA : ∀ v, H v v = 2 * morseForm j (A v))
    (hH : ∀ u, 0 ≤ H u (linField i u)) : i = j := by
  classical
  have hlo : ∀ m, m ≤ n → finrank ℝ (coordSubspace {l : Fin n | (l : ℕ) < m}) = m := fun m hm => by
    rw [finrank_coordSubspace, Fintype.card_congr (β := Fin m) ⟨fun l => ⟨l.1, l.2⟩,
      fun l => ⟨⟨l, by omega⟩, l.2⟩, fun l => rfl, fun l => rfl⟩, Fintype.card_fin]
  have hhi : ∀ m, m ≤ n → finrank ℝ (coordSubspace {l : Fin n | m ≤ (l : ℕ)}) = n - m := by
    intro m hm
    let e : {l : Fin n | m ≤ (l : ℕ)} ≃ Fin (n - m) :=
      { toFun := fun l => ⟨(l.1 : ℕ) - m, by have : m ≤ (l.1 : ℕ) := l.2; omega⟩
        invFun := fun l => ⟨⟨m + l, by omega⟩, Nat.le_add_right m l⟩
        left_inv := fun l => by
          have : m ≤ (l.1 : ℕ) := l.2
          exact Subtype.ext (Fin.ext (show m + ((l.1 : ℕ) - m) = l.1 by omega))
        right_inv := fun l => Fin.ext (show m + (l : ℕ) - m = l by omega) }
    rw [finrank_coordSubspace, Fintype.card_congr e, Fintype.card_fin]
  -- no vector is in a space where the sign of one form contradicts that of the other
  have key : ∀ (N P : Submodule ℝ (Coords n)), (∀ v ∈ N, v ∈ P → v = 0) →
      finrank ℝ N + finrank ℝ P ≤ n := fun N P h => by
    have hb : N ⊓ P = ⊥ := eq_bot_iff.2 fun v hv => by simpa using h v hv.1 hv.2
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq N P
    have h2 := Submodule.finrank_le (N ⊔ P)
    rw [finrank_euclideanSpace_fin] at h2
    rw [hb, finrank_bot] at h1
    omega
  have hmap : ∀ s : Set (Fin n), finrank ℝ ((coordSubspace s).map A.symm.toLinearMap) =
      finrank ℝ (coordSubspace s) := fun s =>
    (Submodule.equivMapOfInjective A.symm.toLinearMap A.symm.injective _).finrank_eq.symm
  have hneg : ∀ {m : ℕ} {v : (Coords n)}, v ∈ coordSubspace {l : Fin n | (l : ℕ) < m} →
      linField m v = -v ∧ morseForm m v ≤ 0 ∧ (v ≠ 0 → morseForm m v ≠ 0) := by
    intro m v hv
    have e : ∀ l : Fin n, morseSign m l * v l ^ 2 = -v l ^ 2 := fun l => by
      rcases lt_or_ge (l : ℕ) m with h | h
      · simp [morseSign, h]
      · simp [hv l (by simp [h])]
    refine ⟨PiLp.ext fun l => ?_, Finset.sum_nonpos fun l _ => ?_, fun hne h0 => hne ?_⟩
    · rcases lt_or_ge (l : ℕ) m with h | h
      · simp [linField_apply, morseSign, h]
      · simp [linField_apply, hv l (by simp [h])]
    · rcases lt_or_ge (l : ℕ) m with h | h
      · simp [morseSign, h, sq_nonneg]
      · simp [hv l (by simp [h])]
    · simp only [morseForm, e, Finset.sum_neg_distrib, neg_eq_zero] at h0
      exact PiLp.ext fun l => by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (v l)).1 h0 l
          (Finset.mem_univ l)
  have hpos : ∀ {m : ℕ} {v : (Coords n)}, v ∈ coordSubspace {l : Fin n | m ≤ (l : ℕ)} →
      linField m v = v ∧ 0 ≤ morseForm m v ∧ (v ≠ 0 → morseForm m v ≠ 0) := by
    intro m v hv
    have e : ∀ l : Fin n, morseSign m l * v l ^ 2 = v l ^ 2 := fun l => by
      rcases lt_or_ge (l : ℕ) m with h | h
      · simp [hv l (by simp [h])]
      · simp [morseSign, not_lt.2 h]
    refine ⟨PiLp.ext fun l => ?_, Finset.sum_nonneg fun l _ => ?_, fun hne h0 => hne ?_⟩
    · rcases lt_or_ge (l : ℕ) m with h | h
      · simp [linField_apply, hv l (by simp [h])]
      · simp [linField_apply, morseSign, not_lt.2 h]
    · rcases lt_or_ge (l : ℕ) m with h | h
      · simp [hv l (by simp [h])]
      · simp [morseSign, not_lt.2 h, sq_nonneg]
    · simp only [morseForm, e] at h0
      exact PiLp.ext fun l => by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (v l)).1 h0 l
          (Finset.mem_univ l)
  have h1 := key (coordSubspace {l : Fin n | (l : ℕ) < i})
    ((coordSubspace {l : Fin n | j ≤ (l : ℕ)}).map A.symm.toLinearMap) fun v hv hv' => by
      obtain ⟨w, hw, rfl⟩ := hv'
      by_contra hne
      have h := hH (A.symm.toLinearMap w)
      rw [(hneg hv).1, map_neg] at h
      have h' := hA (A.symm w)
      rw [A.apply_symm_apply] at h'
      have := (hpos hw).2.1
      change 0 ≤ -(H (A.symm w) (A.symm w)) at h
      exact (hpos hw).2.2 (fun e => hne (by simp [e])) (by linarith)
  have h2 := key (coordSubspace {l : Fin n | i ≤ (l : ℕ)})
    ((coordSubspace {l : Fin n | (l : ℕ) < j}).map A.symm.toLinearMap) fun v hv hv' => by
      obtain ⟨w, hw, rfl⟩ := hv'
      by_contra hne
      have h := hH (A.symm.toLinearMap w)
      rw [(hpos hv).1] at h
      have h' := hA (A.symm w)
      rw [A.apply_symm_apply] at h'
      have := (hneg hw).2.1
      change 0 ≤ H (A.symm w) (A.symm w) at h
      exact (hneg hw).2.2 (fun e => hne (by simp [e])) (by linarith)
  rw [hmap, hlo i hi, hhi j hj] at h1
  rw [hmap, hhi i hi, hlo j hj] at h2
  omega

/-- The rate of a first derivative along a segment to the origin is given by the second one. -/
theorem hasDerivAt_fderiv_apply_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → ℝ} {s : ℝ} {w v : V} (hh : ContDiffAt ℝ 2 h (s • w)) :
    HasDerivAt (fun r : ℝ => fderiv ℝ h (r • w) v) (fderiv ℝ (fderiv ℝ h) (s • w) w v) s := by
  have h3 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (s • w)) (s • w) :=
    ((hh.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasDerivAt (fun r : ℝ => r • w) w s := by simpa using (hasDerivAt_id s).smul_const w
  have h5 : HasDerivAt (fun r : ℝ => fderiv ℝ h (r • w)) (fderiv ℝ (fderiv ℝ h) (s • w) w) s :=
    h3.comp_hasDerivAt s h4
  simpa using h5.clm_apply (hasDerivAt_const s v)

/-- A family of functions with a critical point at the origin whose second derivative pairs each
vector with its linear field positively increases along that field near the origin. -/
theorem eventually_fderiv_linField_pos {g : ℝ × (Coords n) → ℝ} {t₀ : ℝ} {i : ℕ}
    (hg : ∀ᶠ q in 𝓝 (t₀, (0 : (Coords n))), ContDiffAt ℝ 2 g q)
    (h0 : ∀ᶠ t in 𝓝 t₀, fderiv ℝ (fun y => g (t, y)) 0 = 0)
    (hH : ∀ u, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun y => g (t₀, y)) 0 u (linField i u)) :
    ∀ᶠ q : ℝ × (Coords n) in 𝓝 (t₀, (0 : (Coords n))),
      q.2 ≠ 0 → 0 < fderiv ℝ (fun y => g (q.1, y)) q.2 (linField i q.2) := by
  have hev : ∀ᶠ q : ℝ × (Coords n) in 𝓝 (t₀, (0 : (Coords n))), ContDiffAt ℝ 2 g q ∧ ∀ u, u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ fun y => g (q.1, y)) q.2 u (linField i u) :=
    hg.and ((continuousAt_fderiv_slice hg.self_of_nhds).snd.eventually
      (eventually_forall_apply_linField_pos hH))
  rw [nhds_prod_eq] at hev
  obtain ⟨pt, hpt, py, hpy, hboth⟩ := eventually_prod_iff.1 hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpy
  filter_upwards [continuousAt_fst.eventually (hpt.and h0),
    continuousAt_snd.eventually (ball_mem_nhds (0 : (Coords n)) hr)] with q hq hqb hne
  obtain ⟨hqt, hq0⟩ := hq
  set w := q.2
  set φ : ℝ → ℝ := fun s => fderiv ℝ (fun y => g (q.1, y)) (s • w) (linField i w)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, py (s • w) := fun s hs => hball (by
    rw [dist_zero_right] at hqb
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hqb)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (fderiv ℝ (fderiv ℝ fun y => g (q.1, y)) (s • w) w (linField i w)) s := by
    intro s hs
    exact hasDerivAt_fderiv_apply_segment
      ((hboth hqt (hmem s hs)).1.comp (s • w) (contDiffAt_const.prodMk contDiffAt_id))
  have hmono : StrictMonoOn φ (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      rw [(hd s hs').deriv]
      exact (hboth hqt (hmem s hs')).2 w hne
  have := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simpa [φ, w, hq0] using this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}

/-- A normal chart of index `i` in which the second derivative at the centre is twice the standard
form of index `i`. -/
structure IsAdaptedChart (f : M → ℝ) (p : M) (i : ℕ) (e : OpenPartialHomeomorph M (Coords n)) : Prop
    extends IsNormalChart f p i e where
  le : i ≤ n
  hessian : ∀ v, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 v v = 2 * morseForm i v

/-- At a critical point a chart centred there reads the differential as zero. -/
theorem fderiv_comp_symm_eq_zero_iff {e : OpenPartialHomeomorph M (Coords n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {x : M}
    (hx : x ∈ e.source) : IsCriticalPoint (𝓡 n) f x ↔ fderiv ℝ (f ∘ e.symm) (e x) = 0 := by
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero he hx BoundarylessManifold.isInteriorPoint
    (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
  simp [comp_def]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A smooth function read in a chart is twice continuously differentiable on the target. -/
theorem contDiffAt_comp_symm (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {e : OpenPartialHomeomorph M (Coords n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {y : (Coords n)} (hy : y ∈ e.target) :
    ContDiffAt ℝ 2 (f ∘ e.symm) y :=
  ((hf.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas he hy)).contDiffAt).of_le
    (WithTop.coe_le_coe.2 le_top)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The pairing of a vector with its linear field in an adapted chart. -/
theorem IsAdaptedChart.apply_linField {i : ℕ} {e : OpenPartialHomeomorph M (Coords n)}
    (h : IsAdaptedChart f p i e) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (u : (Coords n)) :
    fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 u (linField i u) = 2 * ‖u‖ ^ 2 := by
  refine apply_linField_self (fun a b => ?_) h.hessian u
  exact ((contDiffAt_comp_symm hf h.mem_atlas
    (h.map_center ▸ e.map_source h.mem_source)).isSymmSndFDerivAt (by simp)).eq a b

/-- For a smooth family with a fixed critical point, an adapted chart of one member is a normal
chart of the nearby ones on a smaller domain. -/
theorem IsAdaptedChart.eventually_isNormalChart {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {t₀ : ℝ} {i : ℕ}
    {e : OpenPartialHomeomorph M (Coords n)} (h : IsAdaptedChart (G t₀) p i e)
    (hp : ∀ᶠ t in 𝓝 t₀, IsCriticalPoint (𝓡 n) (G t) p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ᶠ t in 𝓝 t₀, IsNormalChart (G t) p i (e.restr U) := by
  set g : ℝ × (Coords n) → ℝ := fun q => G q.1 (e.symm q.2)
  have h0t : (0 : (Coords n)) ∈ e.target := h.map_center ▸ e.map_source h.mem_source
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ e.target) := isOpen_univ.prod e.open_target
  have hgs : ∀ᶠ q in 𝓝 (t₀, (0 : (Coords n))), ContDiffAt ℝ 2 g q :=
    (hopen.eventually_mem ⟨trivial, h0t⟩).mono fun q hq =>
      ((contDiffOn_familyInChart hG h.mem_atlas).contDiffAt (hopen.mem_nhds hq)).of_le
        (WithTop.coe_le_coe.2 le_top)
  have hg0 : ∀ᶠ t in 𝓝 t₀, fderiv ℝ (fun y => g (t, y)) 0 = 0 := hp.mono fun t ht => by
    have := (fderiv_comp_symm_eq_zero_iff h.mem_atlas (contMDiff_member hG t) h.mem_source).1 ht
    rwa [h.map_center] at this
  have key := eventually_fderiv_linField_pos hgs hg0 (i := i) fun u hu => by
    change 0 < fderiv ℝ (fderiv ℝ (G t₀ ∘ e.symm)) 0 u (linField i u)
    rw [h.apply_linField (contMDiff_member hG t₀) u]
    positivity
  rw [nhds_prod_eq] at key
  obtain ⟨pt, hpt, py, hpy, hboth⟩ := eventually_prod_iff.1 key
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 hpy
  refine ⟨e.source ∩ e ⁻¹' V, e.isOpen_inter_preimage hVo,
    ⟨h.mem_source, by rw [mem_preimage, h.map_center]; exact h0V⟩, hpt.mono fun t ht => ?_⟩
  have hpos : ∀ x ∈ (e.restr (e.source ∩ e ⁻¹' V)).source, x ≠ p →
      0 < fderiv ℝ (G t ∘ e.symm) (e x) (linField i (e x)) := fun x hx hne => by
    rw [e.restr_source' _ (e.isOpen_inter_preimage hVo)] at hx
    exact hboth ht (hV _ hx.2.2) fun h0' =>
      hne (e.injOn hx.1 h.mem_source (h0'.trans h.map_center.symm))
  refine ⟨restr_mem_maximalAtlas _ h.mem_atlas (e.isOpen_inter_preimage hVo), ?_, h.map_center,
    fun x hx hne hc => ?_, hpos⟩
  · rw [e.restr_source' _ (e.isOpen_inter_preimage hVo)]
    exact ⟨h.mem_source, h.mem_source, by rw [mem_preimage, h.map_center]; exact h0V⟩
  · have h1 := hpos x hx hne
    have hx' : x ∈ e.source := by
      rw [e.restr_source' _ (e.isOpen_inter_preimage hVo)] at hx
      exact hx.1
    rw [(fderiv_comp_symm_eq_zero_iff h.mem_atlas (contMDiff_member hG t) hx').1 hc] at h1
    exact lt_irrefl _ h1

/-- A non-degenerate critical point of a smooth function has an adapted chart. -/
theorem exists_isAdaptedChart_of_nondegenerate (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : IsNondegenerateCriticalPoint (𝓡 n) f p) (hp : IsCriticalPoint (𝓡 n) f p) :
    ∃ (i : ℕ) (e : OpenPartialHomeomorph M (Coords n)), IsAdaptedChart f p i e := by
  set χ := chartAt (Coords n) p
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas p
  set c := χ p
  have hc : c ∈ χ.target := χ.map_source (mem_chart_source (Coords n) p)
  obtain ⟨i, A, hi, hA⟩ := exists_linearEquiv_morseForm _ hnd.chartHessian_symm
    ((injective_iff_map_eq_zero _).2 fun u hu => hnd.2.2.2 u fun v => by simp [hu])
  set T : (Coords n) ≃ₜ (Coords n) := (Homeomorph.addRight (-c)).trans A.toHomeomorph
  set φ : (Coords n) → (Coords n) := fun y => A.symm y + c
  have hT : ∀ y, T.symm y = φ y := fun y => by
    change A.symm y + - -c = A.symm y + c
    rw [neg_neg]
  set e := χ.transHomeomorph T
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hχ T
      (A.contDiff.comp (contDiff_id.add contDiff_const))
      (by rw [show (T.symm : (Coords n) → (Coords n)) = φ from funext hT]
          exact A.symm.contDiff.add contDiff_const)
  have hps : p ∈ e.source := mem_chart_source (Coords n) p
  have hp0 : e p = 0 := by simp [e, T, c]
  have hg : f ∘ e.symm = (f ∘ χ.symm) ∘ φ := by
    funext y
    simp [e, ← hT]
  have hφd : ∀ y, HasFDerivAt φ (A.symm : (Coords n) →L[ℝ] (Coords n)) y :=
    fun y => A.symm.hasFDerivAt.add_const c
  have hφ0 : φ 0 = c := by simp [φ]
  have hH : ∀ v, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 v v = 2 * morseForm i v := fun v => by
    have hc2 : ContDiffAt ℝ 2 (f ∘ χ.symm) (φ 0) := by
      rw [hφ0]
      exact contDiffAt_comp_symm hf hχ hc
    have hc1 : fderiv ℝ (f ∘ χ.symm) (φ 0) = 0 := by
      rw [hφ0]
      exact (fderiv_comp_symm_eq_zero_iff hχ hf (mem_chart_source (Coords n) p)).1 hp
    rw [hg, fderiv_fderiv_comp_apply hc2 (A.symm.contDiff.add contDiff_const).contDiffAt hc1,
      (hφd 0).fderiv, hφ0]
    have h2 := hA (A.symm v)
    rw [A.apply_symm_apply] at h2
    change fderiv ℝ (fderiv ℝ (f ∘ χ.symm)) c (A.symm v) (A.symm v) = _
    have h3 : chartHessian (𝓡 n) f p = fderiv ℝ (fderiv ℝ (f ∘ χ.symm)) c := by
      simp [chartHessian, χ, c, comp_def]
    rw [← h3, h2]
    ring
  -- on a small domain the chart is normal
  have hg2 : ContDiffAt ℝ 2 (f ∘ e.symm) 0 :=
    contDiffAt_comp_symm hf he (hp0 ▸ e.map_source hps)
  have hpos : ∀ᶠ y : (Coords n) in 𝓝 0, y ≠ 0 → 0 < fderiv ℝ (f ∘ e.symm) y (linField i y) := by
    have key := eventually_fderiv_linField_pos (g := fun q : ℝ × (Coords n) => (f ∘ e.symm) q.2)
      (t₀ := 0)
      (i := i) ?_ ?_ fun u hu => ?_
    · exact ((Continuous.prodMk_right (0 : ℝ)).continuousAt (x := (0 : (Coords n)))).eventually key
    · refine (continuousAt_snd.eventually (hg2.eventually (by simp))).mono fun q hq => ?_
      exact hq.comp q contDiffAt_snd
    · refine .of_forall fun t => ?_
      have := (fderiv_comp_symm_eq_zero_iff he hf hps).1 hp
      rwa [hp0] at this
    · change 0 < fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 u (linField i u)
      rw [apply_linField_self (fun a b => (hg2.isSymmSndFDerivAt (by simp)).eq a b) hH]
      positivity
  obtain ⟨V, hV, hVo, h0V⟩ := _root_.eventually_nhds_iff.1 hpos
  have hUo : IsOpen (e.source ∩ e ⁻¹' V) := e.isOpen_inter_preimage hVo
  have hp' : ∀ x ∈ (e.restr (e.source ∩ e ⁻¹' V)).source, x ≠ p →
      0 < fderiv ℝ (f ∘ e.symm) (e x) (linField i (e x)) := fun x hx hne => by
    rw [e.restr_source' _ hUo] at hx
    exact hV _ hx.2.2 fun h0' => hne (e.injOn hx.1 hps (h0'.trans hp0.symm))
  refine ⟨i, e.restr (e.source ∩ e ⁻¹' V), ⟨restr_mem_maximalAtlas _ he hUo, ?_, hp0,
    fun x hx hne hx0 => ?_, hp'⟩, hi, hH⟩
  · rw [e.restr_source' _ hUo]
    exact ⟨hps, hps, by rw [mem_preimage, hp0]; exact h0V⟩
  · have h1 := hp' x hx hne
    have hx' : x ∈ e.source := by rw [e.restr_source' _ hUo] at hx; exact hx.1
    rw [(fderiv_comp_symm_eq_zero_iff he hf hx').1 hx0] at h1
    exact lt_irrefl _ h1

/-- A critical point of a Morse function has an adapted chart. -/
theorem exists_isAdaptedChart (hf : IsMorseFunction (𝓡 n) f) (hp : IsCriticalPoint (𝓡 n) f p) :
    ∃ (i : ℕ) (e : OpenPartialHomeomorph M (Coords n)), IsAdaptedChart f p i e :=
  exists_isAdaptedChart_of_nondegenerate hf.1 (hf.2 p hp) hp

/-- For a smooth family with a fixed critical point the nearby members have there the index of
the given one. -/
theorem IsAdaptedChart.eventually_exists_isAdaptedChart {G : ℝ → M → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {t₀ : ℝ} {i : ℕ}
    {e : OpenPartialHomeomorph M (Coords n)} (h : IsAdaptedChart (G t₀) p i e)
    (hm : IsMorseFunction (𝓡 n) (G t₀)) (hp : ∀ᶠ t in 𝓝 t₀, IsCriticalPoint (𝓡 n) (G t) p) :
    ∀ᶠ t in 𝓝 t₀, ∃ e' : OpenPartialHomeomorph M (Coords n), IsAdaptedChart (G t) p i e' := by
  have h0t : (0 : (Coords n)) ∈ e.target := h.map_center ▸ e.map_source h.mem_source
  have hpair : ∀ᶠ t in 𝓝 t₀, ∀ u, u ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (G t ∘ e.symm)) 0 u (linField i u) := by
    have hg := ((contDiffOn_familyInChart hG h.mem_atlas).contDiffAt
      ((isOpen_univ.prod e.open_target).mem_nhds (x := (t₀, (0 : Coords n))) ⟨trivial, h0t⟩)).of_le
        (m := 2) (WithTop.coe_le_coe.2 le_top)
    refine (Continuous.prodMk_left (0 : (Coords n))).continuousAt.eventually
      ((continuousAt_fderiv_slice hg).snd.eventually
        (eventually_forall_apply_linField_pos fun u hu => ?_))
    change 0 < fderiv ℝ (fderiv ℝ (G t₀ ∘ e.symm)) 0 u (linField i u)
    rw [h.apply_linField (contMDiff_member hG t₀) u]
    positivity
  have hnd : ∀ᶠ t in 𝓝 t₀,
      IsCriticalPoint (𝓡 n) (G t) p → IsNondegenerateCriticalPoint (𝓡 n) (G t) p :=
    (Continuous.prodMk_left p).continuousAt.eventually
      ((isOpen_setOf_critical_imp_nondegenerate hG).mem_nhds (x := (t₀, p)) (hm.2 p))
  filter_upwards [hpair, hp, hnd] with t hpos hpt hnt
  obtain ⟨j, e', he'⟩ :=
    exists_isAdaptedChart_of_nondegenerate (contMDiff_member hG t) (hnt hpt) hpt
  have hf2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 (G t) p :=
    (contMDiff_member hG t).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas h.mem_atlas h.mem_source hf2 hpt
  obtain ⟨T', hT'⟩ := exists_chartHessian_eq_of_mem_maximalAtlas he'.mem_atlas he'.mem_source
    hf2 hpt
  have hij : i = j := index_eq_of_apply_linField_nonneg h.le he'.le
    (A := T.symm.trans T') (fun v => by
      have h1 := hT (T.symm v) (T.symm v)
      rw [T.apply_symm_apply, h.map_center] at h1
      rw [← h1, hT', he'.map_center, he'.hessian]
      rfl) fun u => (eq_or_ne u 0).elim (fun e => by simp [e]) fun hu => (hpos u hu).le
  exact ⟨e', hij ▸ he'⟩

end HandleCalculus
