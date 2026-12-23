/-
Discs across a flow with radii in general position.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Lines
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Reverse

/-!
# Radii in general position

Given finitely many discs across a flow, the radii can be changed such that the orbits from
countably many given points of the rims meet no other rim in a given time.  If every orbit soon
comes to the inside of a disc, so do these, before they meet the rim of another one.

## Main definitions

* `RimField.FlowDiscs.withRadii`: discs with other radii;
* `RimField.FlowDiscs.HasRimLine`: the orbit from a point of a rim comes to the inside of a disc.

## Main results

* `RimField.FlowDiscs.exists_radii`: the radii;
* `RimField.FlowDiscs.hasRimLine`: the orbits from the given points.
-/

noncomputable section

open Set Filter Topology
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Three-space stretched sideways. -/
def stretch {a : ℝ} (ha : a ≠ 0) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[a⁻¹ * y 0, a⁻¹ * y 1, y 2]
      invFun := fun y => !₂[a * y 0, a * y 1, y 2]
      map_add' := fun y z => by ext l; fin_cases l <;> simp [mul_add]
      map_smul' := fun b y => by ext l; fin_cases l <;> simp <;> ring
      left_inv := fun y => by ext l; fin_cases l <;> simp [ha]
      right_inv := fun y => by ext l; fin_cases l <;> simp [ha] }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}

namespace FlowDiscs

/-- The discs with other radii: the radius `s i` becomes the radius one of the `i`-th chart. -/
def withRadii (D : FlowDiscs M N) (s : Fin N → ℝ) (hs : ∀ i, s i ∈ Ioo (1 / 2) 1) :
    FlowDiscs M N :=
  have h0 i : s i ≠ 0 := (half_pos one_pos |>.trans (hs i).1).ne'
  have hmem i : (D.chart i).transHomeomorph (stretch (h0 i)).toHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    ((D.chart i).transHomeomorph _).mem_maximalAtlas_of_contMDiffOn
      ((stretch (h0 i)).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas (D.chart_mem i)))
      ((contMDiffOn_symm_of_mem_maximalAtlas (D.chart_mem i)).comp
        (stretch (h0 i)).symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy)
  { field := D.field
    flow := D.flow
    chart := fun i => (D.chart i).transHomeomorph (stretch (h0 i)).toHomeomorph
    halfHeight := D.halfHeight
    isFlow := D.isFlow
    contMDiff_field := D.contMDiff_field
    chart_mem := hmem
    disjoint := D.disjoint
    vertical := fun i x hx => by
      have hx' : MDifferentiableAt (𝓡 3) (𝓡 3) (D.chart i) x :=
        (contMDiffAt_of_mem_maximalAtlas (D.chart_mem i) hx).mdifferentiableAt (by simp)
      change mfderiv (𝓡 3) (𝓡 3) (stretch (h0 i) ∘ D.chart i) x (D.field x) = _
      rw [mfderiv_comp x (stretch (h0 i)).differentiableAt.mdifferentiableAt hx', mfderiv_eq_fderiv,
        (stretch (h0 i)).fderiv]
      refine (congrArg (stretch (h0 i)) (D.vertical i x hx)).trans ?_
      ext l
      fin_cases l <;> simp [stretch]
    halfHeight_pos := D.halfHeight_pos
    disc_subset := fun i y hy => by
      refine D.disc_subset i (a := (stretch (h0 i)).symm y) ⟨?_, hy.2⟩
      have h1 : ((stretch (h0 i)).symm y) 0 ^ 2 + ((stretch (h0 i)).symm y) 1 ^ 2 =
          s i ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
        change (s i * y 0) ^ 2 + (s i * y 1) ^ 2 = _
        ring
      rw [h1]
      have h2 : s i ^ 2 ≤ 1 := pow_le_one₀ (by linarith [(hs i).1]) (hs i).2.le
      nlinarith [hy.1, sq_nonneg (y 0), sq_nonneg (y 1)] }

/-- The point of the plane of the `i`-th disc with the coordinate `z`. -/
def planePoint (D : FlowDiscs M N) (i : Fin N) (z : ℂ) : M := (D.chart i).symm !₂[z.re, z.im, 0]

/-- The orbit from the point `w` of the `i`-th rim comes to the inside of a disc up to the time `τ`,
and meets no disc before. -/
def HasRimLine (D : FlowDiscs M N) (τ : ℝ) (i : Fin N) (w : ℂ) : Prop :=
  ∃ t ∈ Ioc 0 τ, ∃ j, D.flow t (D.planePoint i w) ∈ D.openDisc j ∧
    ∀ u ∈ Ioo 0 t, ∀ k, D.flow u (D.planePoint i w) ∉ D.disc k

variable (D : FlowDiscs M N) {i j : Fin N} {z z' w : ℂ}

theorem mem_target_of_norm_le (hz : ‖z‖ ≤ 2) :
    (!₂[z.re, z.im, 0] : Space) ∈ (D.chart i).target := by
  refine D.disc_subset i ⟨?_, by simp [D.halfHeight_pos.le]⟩
  have h1 : ‖z‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
  simpa [sq] using by linarith

theorem planePoint_mem_source (hz : ‖z‖ ≤ 2) : D.planePoint i z ∈ (D.chart i).source :=
  (D.chart i).map_target (D.mem_target_of_norm_le hz)

theorem chart_planePoint (hz : ‖z‖ ≤ 2) : D.chart i (D.planePoint i z) = !₂[z.re, z.im, 0] :=
  (D.chart i).right_inv (D.mem_target_of_norm_le hz)

theorem continuousOn_planePoint (i : Fin N) :
    ContinuousOn (D.planePoint i) (Metric.closedBall 0 2) := by
  have hj : Continuous fun u : ℂ => (!₂[u.re, u.im, 0] : Space) := by fun_prop
  exact (D.chart i).continuousOn_symm.comp hj.continuousOn fun u hu =>
    D.mem_target_of_norm_le (mem_closedBall_zero_iff.1 hu)

variable [T2Space M]

/-- An orbit is in the plane of a disc only once in a short time. -/
theorem eq_of_flow_planePoint {t : ℝ} (hz : ‖z‖ ≤ 2) (hz' : ‖z'‖ ≤ 2) (ht : |t| ≤ D.halfHeight)
    (h : D.flow t (D.planePoint i z) = D.planePoint i z') : z = z' := by
  have h0 := D.chart_planePoint (i := i) hz
  obtain ⟨-, h1⟩ := D.chart_flow (D.planePoint_mem_source (i := i) hz) (by
    have h1 : ‖z‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    rw [h0]
    simpa [sq] using by linarith) (by simp [h0, D.halfHeight_pos.le]) (u := t) (by simpa [h0])
  rw [h, D.chart_planePoint hz', h0] at h1
  refine Complex.ext ?_ ?_
  · simpa using (congrArg (fun y : Space => y 0) h1).symm
  · simpa using (congrArg (fun y : Space => y 1) h1).symm

/-- **Radii in general position**: the orbits from countably many given points of the rims meet no
rim of another disc. -/
theorem exists_forall_flow_planePoint_ne {W : Set ℂ} (hW : W.Countable) (hW1 : ∀ w ∈ W, ‖w‖ = 1) :
    ∃ s : Fin N → ℝ, (∀ i, s i ∈ Ioo (1 / 2) 1) ∧ ∀ i j, i ≠ j → ∀ w ∈ W, ∀ t v, ‖v‖ = 1 →
      D.flow t (D.planePoint i (s i * w)) ≠ D.planePoint j (s j * v) := by
  have hδ := D.halfHeight_pos
  have := hW.to_subtype
  -- the radii for which a given point comes to a given rim in a given time
  set S : ℤ → Set ((Fin N → ℝ) × ℝ × ℂ) := fun m => (univ.pi fun _ => Icc (1 / 2) 1) ×ˢ
    Icc (m * D.halfHeight) ((m + 1) * D.halfHeight) ×ˢ Metric.sphere 0 1
  have hS m : IsCompact (S m) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_Icc.prod (isCompact_sphere _ _))
  have hs {m} {x} (hx : x ∈ S m) {w : ℂ} (hw : ‖w‖ = 1) (i) : ‖(x.1 i : ℂ) * w‖ ≤ 2 := by
    have h := hx.1 i (mem_univ i)
    rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  set f : Fin N × Fin N × W × ℤ → (Fin N → ℝ) × ℝ × ℂ → M := fun q x =>
    D.flow x.2.1 (D.planePoint q.1 (x.1 q.1 * q.2.2.1))
  set g : Fin N × Fin N × W × ℤ → (Fin N → ℝ) × ℝ × ℂ → M := fun q x =>
    D.planePoint q.2.1 (x.1 q.2.1 * x.2.2)
  have hK q : IsClosed (Prod.fst '' (S q.2.2.2 ∩ {x | f q x = g q x})) := by
    refine (IsCompact.image ?_ continuous_fst).isClosed
    refine (hS _).of_isClosed_subset ?_ inter_subset_left
    have hf : ContinuousOn (f q) (S q.2.2.2) := by
      refine D.isFlow.contMDiff.continuous.comp_continuousOn (continuousOn_snd.fst.prodMk
        ((D.continuousOn_planePoint q.1).comp (by fun_prop) fun x hx => ?_))
      exact mem_closedBall_zero_iff.2 (hs hx (hW1 _ q.2.2.1.2) _)
    have hg : ContinuousOn (g q) (S q.2.2.2) :=
      (D.continuousOn_planePoint q.2.1).comp (by fun_prop) fun x hx =>
        mem_closedBall_zero_iff.2 (hs hx (mem_sphere_zero_iff_norm.1 hx.2.2) _)
    exact (hf.prodMk hg).preimage_isClosed_of_isClosed (hS _).isClosed isClosed_diagonal
  have hd (q) (hq : q.1 ≠ q.2.1) : Dense (Prod.fst '' (S q.2.2.2 ∩ {x | f q x = g q x}))ᶜ := by
    refine dense_iff_inter_open.2 fun U hU ⟨s, hsU⟩ => ?_
    by_cases hsK : s ∈ Prod.fst '' (S q.2.2.2 ∩ {x | f q x = g q x})
    swap
    · exact ⟨s, hsU, hsK⟩
    obtain ⟨⟨s, t, v⟩, ⟨hx, he⟩, rfl⟩ := hsK
    have h1 : ∀ᶠ c in 𝓝 (s q.2.1), Function.update s q.2.1 c ∈ U := by
      refine (continuous_const.update q.2.1 continuous_id).continuousAt.eventually
        (hU.mem_nhds ?_)
      simpa using hsU
    obtain ⟨c, hcU, hc⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {s q.2.1}ᶜ))).exists
    refine ⟨_, hcU, ?_⟩
    rintro ⟨⟨s', t', v'⟩, ⟨hx', he'⟩, rfl⟩
    have hv := mem_sphere_zero_iff_norm.1 hx.2.2
    have hv' := mem_sphere_zero_iff_norm.1 hx'.2.2
    have h2 : D.flow (t' - t) (D.planePoint q.2.1 (s q.2.1 * v)) = D.planePoint q.2.1 (c * v') := by
      have h3 : D.flow t' (D.planePoint q.1 (s q.1 * q.2.2.1)) = D.planePoint q.2.1 (c * v') := by
        simpa [f, g, Function.update_of_ne hq] using he'
      rw [← show D.flow t (D.planePoint q.1 (s q.1 * q.2.2.1)) = D.planePoint q.2.1 (s q.2.1 * v)
        from he, ← D.isFlow.map_add, sub_add_cancel, h3]
    have h3 := congrArg norm (D.eq_of_flow_planePoint (hs hx hv _) (by
      simpa using hs hx' hv' q.2.1) (by
        have h5 := hx.2.1
        have h6 := hx'.2.1
        rw [abs_le]
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]) h2)
    rw [norm_mul, norm_mul, hv, hv', mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs] at h3
    have h5 := (hx.1 q.2.1 (mem_univ _)).1
    have h6 := (hx'.1 q.2.1 (mem_univ _)).1
    simp only [Function.update_self] at h5 h6
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
    exact hc h3.symm
  obtain ⟨s, hs1, hs2⟩ := (dense_iInter_of_isOpen
    (fun q : {q : Fin N × Fin N × W × ℤ // q.1 ≠ q.2.1} => (hK q).isOpen_compl) fun q =>
      hd q q.2).inter_open_nonempty (univ.pi fun _ => Ioo (1 / 2) 1)
        (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo) ⟨fun _ => 3 / 4, fun _ _ => by norm_num⟩
  refine ⟨s, fun i => hs1 i (mem_univ i), fun i j hij w hw t v hv he => ?_⟩
  exact mem_iInter.1 hs2 ⟨(i, j, ⟨w, hw⟩, ⌊t / D.halfHeight⌋), hij⟩ ⟨(s, t, v),
    ⟨⟨fun k _ => Ioo_subset_Icc_self (hs1 k (mem_univ k)),
      ⟨(le_div_iff₀ hδ).1 (Int.floor_le _), ((div_lt_iff₀ hδ).1 (Int.lt_floor_add_one _)).le⟩,
      mem_sphere_zero_iff_norm.2 hv⟩, he⟩, rfl⟩

/-- An orbit that starts on a disc and comes to a disc later comes to a first one. -/
theorem exists_first_disc {x : M} (hx : x ∈ D.disc i) {t : ℝ} (ht : 0 < t)
    (h : D.flow t x ∈ D.disc j) : ∃ t' ∈ Ioc 0 t, ∃ k, D.flow t' x ∈ D.disc k ∧
      ∀ u ∈ Ioo 0 t', ∀ l, D.flow u x ∉ D.disc l := by
  have hδ := D.halfHeight_pos
  have hsoon : ∀ s, 0 < s → s ≤ D.halfHeight → ∀ k, D.flow s x ∉ D.disc k := fun s hs hs' =>
    flow_notMem_disc hx hs.ne' (by rwa [abs_of_pos hs])
  set S : Set ℝ := Icc D.halfHeight t ∩ ⋃ k, {s | D.flow s x ∈ D.disc k}
  have htS : t ∈ S := ⟨⟨not_lt.1 fun h1 => hsoon t ht h1.le j h, le_rfl⟩, mem_iUnion.2 ⟨j, h⟩⟩
  have hcont : Continuous fun t => D.flow t x :=
    D.isFlow.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_iUnion_of_finite fun k => (isClosed_disc k).preimage hcont)
  obtain ⟨hc, hk⟩ := hS.sInf_mem ⟨t, htS⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hk
  refine ⟨sInf S, ⟨by linarith [hc.1], hc.2⟩, k, hk, fun u hu l hl => ?_⟩
  rcases le_or_gt u D.halfHeight with h1 | h1
  · exact hsoon u hu.1 h1 l hl
  · exact hu.2.not_ge (csInf_le hS.bddBelow ⟨⟨h1.le, hu.2.le.trans hc.2⟩, mem_iUnion.2 ⟨l, hl⟩⟩)

omit [T2Space M] in
theorem exists_eq_planePoint {x : M} (hx : x ∈ D.disc i) (h : x ∉ D.openDisc i) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ x = D.planePoint i v := by
  refine ⟨⟨D.chart i x 0, D.chart i x 1⟩, ?_, ?_⟩
  · have h1 : D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 = 1 :=
      hx.2.1.eq_of_not_lt fun h1 => h ⟨hx.1, h1, hx.2.2⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      ← sq, ← sq, h1, one_pow]
  · refine ((D.chart i).left_inv hx.1).symm.trans (congrArg (D.chart i).symm ?_)
    ext l
    fin_cases l
    · rfl
    · rfl
    · exact hx.2.2

omit [T2Space M] in
theorem planePoint_reverse : D.reverse.planePoint i z = D.planePoint i z := by
  refine congrArg (D.chart i).symm ?_
  ext l
  fin_cases l <;> simp [flip]

omit [T2Space M] in
theorem disc_reverse : D.reverse.disc i = D.disc i :=
  ext fun _ => and_congr_right fun _ => and_congr_right fun _ => neg_eq_zero

omit [T2Space M] in
theorem openDisc_reverse : D.reverse.openDisc i = D.openDisc i :=
  ext fun _ => and_congr_right fun _ => and_congr_right fun _ => neg_eq_zero

/-- An orbit that starts on a rim, and later meets discs only in their insides, comes to the inside
of a disc first. -/
theorem hasRimLine_of {τ : ℝ} (hw : ‖w‖ = 1)
    (hit : ∃ t ∈ Ioc 0 τ, ∃ j, D.flow t (D.planePoint i w) ∈ D.disc j)
    (hgen : ∀ t ∈ Ioc 0 τ, ∀ j, D.flow t (D.planePoint i w) ∈ D.disc j →
      D.flow t (D.planePoint i w) ∈ D.openDisc j) : D.HasRimLine τ i w := by
  obtain ⟨t, ht, j, hj⟩ := hit
  have h2 : ‖w‖ ≤ 2 := by linarith
  have hx : D.planePoint i w ∈ D.disc i := by
    refine ⟨D.planePoint_mem_source h2, ?_, by simp [D.chart_planePoint h2]⟩
    rw [D.chart_planePoint h2]
    have h1 := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at h1
    simpa [sq] using by linarith
  obtain ⟨t', ht', k, hk, hno⟩ := D.exists_first_disc hx ht.1 hj
  exact ⟨t', ⟨ht'.1, ht'.2.trans ht.2⟩, k, hgen t' ⟨ht'.1, ht'.2.trans ht.2⟩ k hk, hno⟩

/-- If every orbit comes to the inside of a disc up to the time `τ`, then an orbit from a point of a
rim that meets no other rim up to this time comes to the inside of a disc first, in both directions
of time. -/
theorem hasRimLine {τ : ℝ} (hw : ‖w‖ = 1) (hit : ∀ x, ∃ t ∈ Icc 0 τ, ∃ j, D.flow t x ∈ D.openDisc j)
    (hgen : ∀ t, |t| ≤ τ → ∀ j, D.flow t (D.planePoint i w) ∈ D.disc j →
      t = 0 ∨ D.flow t (D.planePoint i w) ∈ D.openDisc j) :
    D.HasRimLine τ i w ∧ D.reverse.HasRimLine τ i w := by
  have h0 {t : ℝ} {j} (h : D.flow t (D.planePoint i w) ∈ D.openDisc j) : t ≠ 0 := by
    rintro rfl
    have h2 : ‖w‖ ≤ 2 := by linarith
    rw [D.isFlow.map_zero] at h
    obtain rfl : j = i := by_contra fun hne =>
      disjoint_left.1 (D.disjoint hne) h.1 (D.planePoint_mem_source h2)
    have h1 := Complex.normSq_eq_norm_sq w
    rw [hw, Complex.normSq_apply] at h1
    have h3 := h.2.1
    rw [D.chart_planePoint h2] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    linarith
  constructor
  · refine D.hasRimLine_of hw ?_ fun t ht j hj =>
      (hgen t (by rw [abs_of_pos ht.1]; exact ht.2) j hj).resolve_left ht.1.ne'
    obtain ⟨t, ht, j, hj⟩ := hit (D.planePoint i w)
    exact ⟨t, ⟨ht.1.lt_of_ne' (h0 hj), ht.2⟩, j, openDisc_subset hj⟩
  · refine D.reverse.hasRimLine_of hw ?_ fun t ht j hj => ?_
    · obtain ⟨t, ht, j, hj⟩ := hit (D.flow (-τ) (D.planePoint i w))
      rw [← D.isFlow.map_add] at hj
      refine ⟨τ - t, ⟨sub_pos.2 (ht.2.lt_of_ne fun h => h0 hj (by rw [h, add_neg_cancel])),
        sub_le_self τ ht.1⟩, j, ?_⟩
      rw [planePoint_reverse, disc_reverse]
      change D.flow (-(τ - t)) _ ∈ _
      rw [neg_sub, sub_eq_add_neg]
      exact openDisc_subset hj
    · rw [planePoint_reverse, disc_reverse] at hj
      rw [planePoint_reverse, openDisc_reverse]
      exact (hgen (-t) (by rw [abs_neg, abs_of_pos ht.1]; exact ht.2) j hj).resolve_left
        (neg_ne_zero.2 ht.1.ne')

/-- **Radii in general position**: let no orbit come back to its disc up to the time `τ`.  After a
change of the radii the orbits from countably many given points of the rims meet no rim up to this
time, in both directions of time. -/
theorem exists_radii {τ : ℝ}
    (hret : ∀ i, ∀ x ∈ (D.chart i).source, ∀ t, |t| ≤ τ → D.flow t x ∈ (D.chart i).source →
      D.chart i (D.flow t x) 2 = D.chart i x 2 + t)
    {W : Set ℂ} (hW : W.Countable) (hW1 : ∀ w ∈ W, ‖w‖ = 1) :
    ∃ (s : Fin N → ℝ) (hs : ∀ i, s i ∈ Ioo (1 / 2) 1), ∀ i, ∀ w ∈ W, ∀ t, |t| ≤ τ → ∀ j,
      D.flow t ((D.withRadii s hs).planePoint i w) ∈ (D.withRadii s hs).disc j →
        t = 0 ∨ D.flow t ((D.withRadii s hs).planePoint i w) ∈ (D.withRadii s hs).openDisc j := by
  obtain ⟨s, hs, hne⟩ := D.exists_forall_flow_planePoint_ne hW hW1
  refine ⟨s, hs, fun i w hw t ht j hj => or_iff_not_imp_left.2 fun h0 => by_contra fun hno => ?_⟩
  have hpoint (j) (v : ℂ) : (D.withRadii s hs).planePoint j v = D.planePoint j (s j * v) := by
    refine congrArg (D.chart j).symm ?_
    ext l
    fin_cases l <;> simp [stretch]
  have hle (j) {v : ℂ} (hv : ‖v‖ = 1) : ‖(s j : ℂ) * v‖ ≤ 2 := by
    rw [norm_mul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;>
      linarith [(hs j).1, (hs j).2]
  obtain ⟨v, hv, h⟩ := (D.withRadii s hs).exists_eq_planePoint hj hno
  rw [hpoint, hpoint] at h
  rcases eq_or_ne i j with rfl | hij
  · have h1 := hret i _ (D.planePoint_mem_source (hle i (hW1 w hw))) t ht
      (h ▸ D.planePoint_mem_source (hle i hv))
    rw [h, D.chart_planePoint (hle i hv), D.chart_planePoint (hle i (hW1 w hw))] at h1
    exact h0 (by simpa using h1.symm)
  · exact hne i j hij w hw t v hv h

end FlowDiscs

end FurtherProofs.TautFoliation.RimField
