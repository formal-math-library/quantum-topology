/-
Narrow boxes at the zeros of a pseudo-gradient.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Narrow boxes at the zeros of a pseudo-gradient

A linear chart read in coordinates which split off the contracting directions is a box.  Where
the height leaves the value of the zero along the expanding plane an orbit cannot come back, so a
box scaled down is met by every orbit in one segment only, and the orbits which tend to the zero
are those which reach it on one of its two planes.

## Main results

* `HandleCalculus.exists_isFlowBox_chart`: the box of a linear chart in split coordinates;
* `HandleCalculus.exists_narrowBox`: the scaled box with one segment on each orbit;
* `HandleCalculus.IsNarrowBox.tendsto_atBot_iff`, `tendsto_atTop_iff`: the orbits of the zero.
-/

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : E × F → M} {p : M} {f : M → ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- A point of the box stays there when scaled down. -/
theorem smul_mem_boxDomain {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : E × F} (hq : q ∈ boxDomain) :
    s • q ∈ (boxDomain : Set (E × F)) := by
  constructor <;> simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs.1]
  · exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hq.1
  · exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hq.2

/-- A box scaled down is a box. -/
theorem isFlowBox_smul (hc : IsFlowBox φ c) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    IsFlowBox φ fun q => c (s • q) where
  isLocalDiffeomorphAt q hq :=
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E × F)
      (Units.mk0 s hs.1.ne')).toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := M) (g := c)
        (hg := hc.isLocalDiffeomorphAt _ (smul_mem_boxDomain (Ioc_subset_Icc_self hs) hq))
  injOn := hc.injOn.comp (smul_right_injective (E × F) hs.1.ne').injOn fun _ hq =>
    smul_mem_boxDomain (Ioc_subset_Icc_self hs) hq
  flow_eq q hq t ht := by
    show φ t (c (s • q)) = c (s • boxFlow t q)
    rw [← map_smul (boxFlow t) s q]
    exact hc.flow_eq _ (smul_mem_boxDomain (Ioc_subset_Icc_self hs) hq) t
      (by rw [map_smul]; exact smul_mem_boxDomain (Ioc_subset_Icc_self hs) ht)

variable [IsManifold (𝓡 4) ∞ M]

/-- A linear chart read in coordinates splitting the contracting from the expanding directions,
and scaled down, is a box centred at the zero. -/
theorem exists_isFlowBox_chart [T2Space M]
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) {i : ℕ} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (he : IsLinearChart X p i e) (L : (E × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (hL : ∀ t q, linFlow i t (L q) = L (boxFlow t q)) :
    ∃ c : E × F → M, IsFlowBox φ c ∧ c 0 = p := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ e.target := he.map_center ▸ e.map_source he.mem_source
  obtain ⟨r, hr, hrs⟩ := exists_coordBox_subset (e.open_target.mem_nhds h0)
  obtain ⟨C, hC, hCL⟩ := L.toContinuousLinearMap.bound
  set s := r / (2 * C) with hsdef
  have hs : 0 < s := by positivity
  have hmem : ∀ q ∈ (boxDomain : Set (E × F)), L (s • q) ∈ coordBox r := fun q hq l => by
    refine ((PiLp.norm_apply_le (L (s • q)) l).trans (hCL (s • q))).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs.le, Prod.norm_def]
    calc C * (s * max ‖q.1‖ ‖q.2‖) ≤ C * (s * 2) := by
          gcongr; exact max_le hq.1.le hq.2.le
      _ = r := by rw [hsdef]; field_simp
  let A : (E × F) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E × F) (Units.mk0 s hs.ne')).trans L
  have hA : ∀ t q, linFlow i t (A q) = A (boxFlow t q) := fun t q => by
    show linFlow i t (L (s • q)) = L (s • boxFlow t q)
    rw [hL, map_smul (boxFlow t)]
  refine ⟨fun q => e.symm (A q), ⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun q hq t ht => ?_⟩,
    ?_⟩
  · exact (A.toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := M) (g := e.symm)
      (hg := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he.mem_atlas (hrs (hmem q hq)))
  · exact A.injective (e.symm.injOn (hrs (hmem q hq)) (hrs (hmem q' hq')) h)
  · show φ t (e.symm (A q)) = e.symm (A (boxFlow t q))
    rw [he.flow_symm hφ hX hrs (show A q ∈ coordBox r from hmem q hq)
      (by rw [hA]; exact hmem _ ht), hA]
  · show e.symm (A 0) = p
    rw [map_zero, ← he.map_center, e.left_inv he.mem_source]

/-- A box centred at `p` which every orbit meets in one segment only. -/
structure IsNarrowBox (φ : ℝ → M → M) (c : E × F → M) (p : M) : Prop where
  /-- It is a box. -/
  isFlowBox : IsFlowBox φ c
  /-- It is centred at the zero. -/
  center : c 0 = p
  /-- An orbit meets it in one segment. -/
  eq_boxFlow : ∀ q ∈ boxDomain, ∀ q' ∈ boxDomain, ∀ t, φ t (c q) = c q' → q' = boxFlow t q

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- The centre lies in the domain of a box. -/
theorem zero_mem_boxDomain : (0 : E × F) ∈ boxDomain := by simp [boxDomain]

/-- Along the expanding plane the height is above the value at the zero. -/
theorem lt_height_expanding [T2Space M] (hP : IsPseudoGradient f X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hφ : IsFlowOf φ X) (hc : IsFlowBox φ c) {y : F}
    (hy : y ≠ 0) (hy2 : ‖y‖ < 2) : f (c 0) < f (c (0, y)) := by
  have hmem : ∀ s ≤ (0 : ℝ), boxFlow s ((0, y) : E × F) ∈ boxDomain := fun s hs => by
    refine ⟨by simp, ?_⟩
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hs)).trans_lt hy2
  have h0 : ((0, y) : E × F) ∈ boxDomain := ⟨by simp, hy2⟩
  have heq : ∀ s ≤ (0 : ℝ), φ s (c (0, y)) = c (boxFlow s (0, y)) := fun s hs =>
    hc.flow_eq _ h0 s (hmem s hs)
  have hnc : ¬IsCriticalPoint (𝓡 4) f (c (0, y)) := fun h => by
    have h1 := hP.flow_eq_self hφ h (-1)
    rw [heq _ (by norm_num)] at h1
    have h2 : Real.exp (-1) • y = (1 : ℝ) • y := by
      simpa using congrArg Prod.snd (hc.injOn (hmem _ (by norm_num)) h0 h1)
    exact absurd (smul_left_injective ℝ hy h2) (by simp)
  have hsm := hP.strictMono_height hφ hf hnc
  have hlim : Tendsto (fun s => boxFlow s ((0, y) : E × F)) atBot (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (0 : E)) (f := atBot (α := ℝ))).prodMk_nhds
      (Real.tendsto_exp_atBot.smul_const y)
    simpa [Prod.mk_zero_zero] using h
  have hl : Tendsto (fun s => f (φ s (c (0, y)))) atBot (𝓝 (f (c 0))) := by
    refine ((hf.continuous.continuousAt.comp (hc.isLocalDiffeomorphAt 0
      zero_mem_boxDomain).contMDiffAt.continuousAt).tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    rw [comp_apply, comp_apply, heq s hs]
  have h1 : f (c 0) ≤ f (φ (-1) (c (0, y))) :=
    le_of_tendsto hl ((eventually_le_atBot (-1 : ℝ)).mono fun s hs => hsm.monotone hs)
  have h2 := hsm (show (-1 : ℝ) < 0 by norm_num)
  simp only [hφ.map_zero] at h2
  exact h1.trans_lt h2

/-- **Narrow boxes.**  At the centre of a box of a pseudo-gradient a scaled down box is narrow. -/
theorem exists_narrowBox [T2Space M] [FiniteDimensional ℝ F] (hP : IsPseudoGradient f X)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hφ : IsFlowOf φ X) (hc : IsFlowBox φ c) (hp : c 0 = p) :
    ∃ s ∈ Ioc (0 : ℝ) 1, IsNarrowBox φ (fun q => c (s • q)) p := by
  have hcont : ∀ q ∈ (boxDomain : Set (E × F)), ContinuousAt (f ∘ c) q := fun q hq =>
    hf.continuous.continuousAt.comp (hc.isLocalDiffeomorphAt q hq).contMDiffAt.continuousAt
  -- on the unit sphere of the expanding plane the height is too large
  have hev : ∀ᶠ z : E × E × F in 𝓝 0, ∀ y ∈ sphere (0 : F) 1, f (c z.2) < f (c (z.1, y)) := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun y hy => ?_
    rw [mem_sphere_zero_iff_norm] at hy
    have h1 : ContinuousAt (fun a : (E × E × F) × F => (f ∘ c) a.1.2) (0, y) :=
      (hcont 0 zero_mem_boxDomain).comp_of_eq (x := ((0, y) : (E × E × F) × F))
        (continuous_snd.comp continuous_fst).continuousAt rfl
    have h2 : ContinuousAt (fun a : (E × E × F) × F => (f ∘ c) (a.1.1, a.2)) (0, y) :=
      (hcont (0, y) ⟨by simp, by linarith⟩).comp_of_eq (x := ((0, y) : (E × E × F) × F))
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt rfl
    exact h1.eventually_lt h2
      (lt_height_expanding hP hf hφ hc (norm_pos_iff.1 (hy ▸ one_pos)) (by linarith))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set s := min (η / 3) (1 / 3)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨s, ⟨hs, hs1⟩, isFlowBox_smul hc ⟨hs, hs1⟩, by simp [hp], ?_⟩
  have hsm : ∀ a ∈ (boxDomain : Set (E × F)), ‖(s • a).1‖ < η ∧ ‖(s • a).2‖ < η ∧
      ‖(s • a).2‖ ≤ 1 ∧ s • a ∈ boxDomain := fun a ha => by
    have h3 := min_le_left (η / 3) (1 / 3)
    have h4 := min_le_right (η / 3) (1 / 3)
    have e1 : ‖(s • a).1‖ = s * ‖a.1‖ := by rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg hs.le]
    have e2 : ‖(s • a).2‖ = s * ‖a.2‖ := by rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hs.le]
    refine ⟨?_, ?_, ?_, smul_mem_boxDomain ⟨hs.le, hs1⟩ ha⟩
    · rw [e1]; nlinarith [ha.1, norm_nonneg a.1]
    · rw [e2]; nlinarith [ha.2, norm_nonneg a.2]
    · rw [e2]; nlinarith [ha.2, norm_nonneg a.2]
  have key : ∀ q ∈ (boxDomain : Set (E × F)), ∀ q' ∈ boxDomain, ∀ t, 0 ≤ t →
      φ t (c (s • q)) = c (s • q') → q' = boxFlow t q := by
    intro q hq q' hq' t ht h
    obtain ⟨hx, -, hy1, hqd⟩ := hsm q hq
    obtain ⟨hx', hy', -, hqd'⟩ := hsm q' hq'
    set a := s • q
    by_cases hlt : Real.exp t * ‖a.2‖ < 2
    · have hmem : boxFlow t a ∈ boxDomain := by
        refine ⟨?_, by simpa [norm_smul] using hlt⟩
        simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.2 (by linarith))).trans_lt hqd.1
      rw [hc.flow_eq a hqd t hmem] at h
      have e := hc.injOn hmem hqd' h
      rw [map_smul] at e
      exact (smul_right_injective (E × F) hs.ne' e).symm
    exfalso
    rw [not_lt] at hlt
    have hpos : 0 < ‖a.2‖ := (pos_iff_pos_of_mul_pos (zero_lt_two.trans_le hlt)).1 (Real.exp_pos t)
    set u := -Real.log ‖a.2‖ with hu
    have hu0 : 0 ≤ u := neg_nonneg.2 (Real.log_nonpos hpos.le hy1)
    have heu : Real.exp u * ‖a.2‖ = 1 := by
      rw [hu, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
    have hut : u ≤ t := Real.exp_le_exp.1 (le_of_mul_le_mul_right (by linarith) hpos)
    have hn2 : ‖Real.exp u • a.2‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, heu]
    have hn1 : ‖Real.exp (-u) • a.1‖ ≤ ‖a.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
    have hmem : boxFlow u a ∈ boxDomain :=
      ⟨hn1.trans_lt hqd.1, by rw [boxFlow_apply, hn2]; norm_num⟩
    have hle : f (c (boxFlow u a)) ≤ f (c (s • q')) := by
      rw [← hc.flow_eq a hqd u hmem, ← h]
      exact hP.monotone_height hφ hf (c a) hut
    refine hle.not_gt (hball (y := ((Real.exp (-u) • a.1, s • q') : E × E × F)) ?_
      (Real.exp u • a.2) (mem_sphere_zero_iff_norm.2 hn2))
    rw [dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_lt (hn1.trans_lt hx) (max_lt hx' hy')
  intro q hq q' hq' t h
  rcases le_total 0 t with ht | ht
  · exact key q hq q' hq' t ht h
  · have h' := key q' hq' q hq (-t) (neg_nonneg.2 ht)
      (by rw [← hφ.neg_apply t (c (s • q))]; exact congrArg (φ (-t)) h.symm)
    rw [h', ← boxFlow_add, add_neg_cancel]
    simp

namespace IsNarrowBox

variable (h : IsNarrowBox φ c p) (hφ : IsFlowOf φ X)
include h hφ

omit hφ [IsManifold (𝓡 4) ∞ M] in
/-- The centre has the image of the box as a neighbourhood. -/
theorem image_mem_nhds : c '' boxDomain ∈ 𝓝 p := by
  obtain ⟨Φ, hmem, heq⟩ := h.isFlowBox.isLocalDiffeomorphAt 0 zero_mem_boxDomain
  have hU : IsOpen (Φ.toOpenPartialHomeomorph.source ∩ boxDomain) :=
    Φ.open_source.inter isOpen_boxDomain
  refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hU
    inter_subset_left).mem_nhds ⟨0, ⟨hmem, zero_mem_boxDomain⟩, ?_⟩) ?_
  · exact (heq hmem).symm.trans h.center
  · rintro _ ⟨q, ⟨hq, hqd⟩, rfl⟩
    exact ⟨q, hqd, heq hq⟩

/-- An orbit comes from the centre exactly if it reaches the box on the expanding plane. -/
theorem tendsto_atBot_iff {x : M} : Tendsto (fun t => φ t x) atBot (𝓝 p) ↔
    ∃ t, ∃ q ∈ boxDomain, q.1 = 0 ∧ φ t x = c q := by
  constructor
  · intro hx
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hx.eventually h.image_mem_nhds)
    obtain ⟨q, hq, e⟩ := hT T le_rfl
    refine ⟨T, q, hq, by_contra fun hne => ?_, e.symm⟩
    set u := |Real.log (2 / ‖q.1‖)|
    obtain ⟨q', hq', e'⟩ := hT (T - u) (by simp [u])
    have hb := h.eq_boxFlow q' hq' q hq u
      (by rw [e', e, ← hφ.map_add, add_sub_cancel])
    have hn := congrArg (fun z : E × F => ‖z.1‖) hb
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp] at hn
    have h2 : 2 / ‖q.1‖ ≤ Real.exp u := by
      calc 2 / ‖q.1‖ = Real.exp (Real.log (2 / ‖q.1‖)) :=
            (Real.exp_log (div_pos two_pos (norm_pos_iff.2 hne))).symm
        _ ≤ Real.exp u := Real.exp_le_exp.2 (le_abs_self _)
    rw [div_le_iff₀ (norm_pos_iff.2 hne), hn, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul] at h2
    linarith [hq'.1]
  · rintro ⟨T, ⟨a, b⟩, hq, rfl : a = 0, e⟩
    have hlim : Tendsto (fun t => boxFlow (t - T) ((0, b) : E × F)) atBot (𝓝 0) := by
      have := (tendsto_const_nhds (x := (0 : E)) (f := atBot (α := ℝ))).prodMk_nhds
        ((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-T) tendsto_id)).smul_const
          b)
      simpa [sub_eq_add_neg, Prod.mk_zero_zero] using this
    rw [← h.center]
    refine ((h.isFlowBox.isLocalDiffeomorphAt 0
      zero_mem_boxDomain).contMDiffAt.continuousAt.tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    have hmem : boxFlow (t - T) ((0, b) : E × F) ∈ boxDomain := by
      refine ⟨by simp, ?_⟩
      simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans_lt
        hq.2
    rw [comp_apply, ← h.isFlowBox.flow_eq _ hq _ hmem, ← e, ← hφ.map_add, sub_add_cancel]

/-- An orbit tends to the centre exactly if it reaches the box on the contracting plane. -/
theorem tendsto_atTop_iff {x : M} : Tendsto (fun t => φ t x) atTop (𝓝 p) ↔
    ∃ t, ∃ q ∈ boxDomain, q.2 = 0 ∧ φ t x = c q := by
  constructor
  · intro hx
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hx.eventually h.image_mem_nhds)
    obtain ⟨q, hq, e⟩ := hT T le_rfl
    refine ⟨T, q, hq, by_contra fun hne => ?_, e.symm⟩
    set u := |Real.log (2 / ‖q.2‖)|
    obtain ⟨q', hq', e'⟩ := hT (T + u) (by simp [u])
    have hb := h.eq_boxFlow q hq q' hq' u
      (by rw [e', e, ← hφ.map_add, add_comm])
    have hn := congrArg (fun z : E × F => ‖z.2‖) hb
    simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp] at hn
    have h2 : 2 / ‖q.2‖ ≤ Real.exp u := by
      calc 2 / ‖q.2‖ = Real.exp (Real.log (2 / ‖q.2‖)) :=
            (Real.exp_log (div_pos two_pos (norm_pos_iff.2 hne))).symm
        _ ≤ Real.exp u := Real.exp_le_exp.2 (le_abs_self _)
    rw [div_le_iff₀ (norm_pos_iff.2 hne), ← hn] at h2
    linarith [hq'.2]
  · rintro ⟨T, ⟨a, b⟩, hq, rfl : b = 0, e⟩
    have hlim : Tendsto (fun t => boxFlow (t - T) ((a, 0) : E × F)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-(t - T)) • a) atTop (𝓝 0) := by
        simpa [sub_eq_add_neg] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_atTop_add_const_right _ (-T) tendsto_id)).smul_const a)
      simpa [Prod.mk_zero_zero] using h1.prodMk_nhds (tendsto_const_nhds (x := (0 : F)))
    rw [← h.center]
    refine ((h.isFlowBox.isLocalDiffeomorphAt 0
      zero_mem_boxDomain).contMDiffAt.continuousAt.tendsto.comp hlim).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    have hmem : boxFlow (t - T) ((a, 0) : E × F) ∈ boxDomain := by
      refine ⟨?_, by simp⟩
      simp only [boxFlow_apply, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by linarith))).trans_lt
        hq.1
    rw [comp_apply, ← h.isFlowBox.flow_eq _ hq _ hmem, ← e, ← hφ.map_add, sub_add_cancel]

end IsNarrowBox

end HandleCalculus

end
