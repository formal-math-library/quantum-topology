import Canon.Lemmas.HigherFusion.Ribbon.Bundles.BoxCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FlatCharts
import Mathlib.Analysis.Calculus.Darboux

/-!
# Link maps are folds over the walls

A link map of manifolds with walls that is a fibre bundle over the walls is a fold at every point of
the walls, and over the wall the charts of the fold are compatible.

## Main results

* `HigherFusion.WalledFamily.IsLinkMap.isFoldAt`
-/

open Set Filter Topology Topology.Fold
open scoped ContDiff

noncomputable section

namespace HigherFusion

/-- A function that vanishes at zero, and whose derivative does not vanish later, grows in absolute
value. -/
theorem mul_pos_of_hasDerivAt_ne_zero {k k' : ℝ → ℝ} (h0 : k 0 = 0) (hc : ContinuousAt k 0)
    (hd : ∀ r ∈ Ioc (0 : ℝ) 1, HasDerivAt k (k' r) r ∧ k' r ≠ 0) : 0 < k 1 * k' 1 := by
  obtain ⟨r, hr, h1⟩ := exists_hasDerivAt_eq_slope k k' one_pos (fun r hr => by
    rcases hr.1.eq_or_lt with rfl | h
    exacts [hc.continuousWithinAt, (hd r ⟨h, hr.2⟩).1.continuousAt.continuousWithinAt])
      fun r hr => (hd r (Ioo_subset_Ioc_self hr)).1
  rw [h0, sub_zero, sub_zero, div_one] at h1
  rw [← h1]
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioc 0 1)
    (fun r hr => (hd r hr).1.hasDerivWithinAt) fun r hr => (hd r hr).2 with h | h
  · exact mul_pos_of_neg_of_neg (h r (Ioo_subset_Ioc_self hr)) (h 1 ⟨one_pos, le_rfl⟩)
  · exact mul_pos (h r (Ioo_subset_Ioc_self hr)) (h 1 ⟨one_pos, le_rfl⟩)

/-- A height that vanishes on the wall, and whose derivative does not vanish on a ray, grows with
the distance from the wall. -/
theorem mul_fderiv_pos {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E × ℝ → ℝ}
    {z : E × ℝ} (h0 : H (z.1, 0) = 0)
    (hH : ∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ H (z.1, r * z.2))
    (hd : ∀ r ∈ Ioc (0 : ℝ) 1, z.2 * fderiv ℝ H (z.1, r * z.2) (0, 1) ≠ 0) :
    0 < z.2 * H z * fderiv ℝ H z (0, 1) := by
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun r => H (z.1, r * z.2))
      (z.2 * fderiv ℝ H (z.1, r * z.2) (0, 1)) r := fun r hr => by
    have h2 : HasDerivAt (fun r => (z.1, r * z.2)) ((0, z.2) : E × ℝ) r := by
      have h3 := (hasDerivAt_id r).mul_const z.2
      rw [one_mul] at h3
      exact (hasDerivAt_const r z.1).prodMk h3
    have h3 := (hH r hr).hasFDerivAt.comp_hasDerivAt r h2
    rwa [show ((0, z.2) : E × ℝ) = z.2 • (0, 1) by simp, map_smul, smul_eq_mul] at h3
  have h2 := mul_pos_of_hasDerivAt_ne_zero (k := fun r => H (z.1, r * z.2)) (by simpa using h0)
    (h1 0 (left_mem_Icc.2 zero_le_one)).continuousAt
      fun r hr => ⟨h1 r (Ioc_subset_Icc_self hr), hd r hr⟩
  simp only [one_mul] at h2
  linarith

namespace WalledFamily

variable {Q : ParameterSpace} {W W' : WalledFamily Q} {q : Q.Point} {x : Fin W.dim → ℝ}
  {b : Fin W'.dim → ℝ} {f : Q.Points W.dim → Fin W'.dim → ℝ} {m m' : Set ℝ × Set ℝ}
  {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}
  {φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ' : (Fin 3 → ℝ) × Q.Vec → Fin W'.dim → ℝ}

/-- In suitable charts of a point over a wall a link map is a fold, if in charts of the manifold it
keeps the first two coordinates and the sides, and if its fibres over the wall keep the heights. -/
theorem IsLinkMap.exists_isFoldChart (hf : W.IsLinkMap W' id {q} f) (hW : W.IsManifold {q})
    (hW' : W'.IsManifold {q}) (hfs : Q.IsSmoothOn f W.space) (hx : (x, q) ∈ W.space)
    (hxb : f (x, q) = b) (hxw : (b, q) ∈ W'.wall) (h : (W.withFrame 0).IsChartAt {q} (x, q) m φ κ)
    (h0 : φ (x, Q.vec q) 2 = 0) (h' : (W'.withFrame 0).IsChartAt {q} (b, q) m' φ' κ')
    {e : SignType → SignType} {τ : Q.Points W.dim → Fin W.dim → ℝ}
    (hφ : ∀ᶠ z in 𝓝[W.space] (x, q), φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧
      φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1 ∧
        SignType.sign (φ' (Q.toVec (f z, z.2)) 2) = e (SignType.sign (φ (Q.toVec z) 2)) ∧
          ((f z, z.2) ∈ W'.wall → κ (![φ' (b, Q.vec q) 0, φ' (b, Q.vec q) 1,
            φ (Q.toVec z) 2], Q.vec q) = τ z)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (C : Chart (EuclideanSpace ℝ (Fin 2)) (Fin W.dim → ℝ)) (δ : ℝ), 0 < δ ∧
      IsFoldChart {y | (y, q) ∈ W.space} {y | (y, q) ∈ W.wall} (fun y => f (y, q))
        {k | ((k : ℤ) : ℝ) ∈ m'.1} δ₀
          (fun z => κ' (ofBox (φ' (b, Q.vec q)) z, Q.vec q)) δ C ∧ C.param 0 = x ∧
      (∀ u v t, (u, t) ∈ sideBox _ C.sides δ → C.height (u, t) = 0 → ‖v‖ < δ →
        C.height (v, t) = 0) ∧
        ∀ z ∈ sideBox _ C.sides δ, C.height z = 0 → C.param (0, z.2) = τ (C.param z, q) := by
  subst hxb
  obtain ⟨g, hg, hfg⟩ := hfs _ hx
  let a : Fin 3 → ℝ := φ (x, Q.vec q)
  have hφ2 := hφ.mono fun z hz => And.intro hz.1 hz.2.1
  have h1 : Tendsto (fun z => (ofBox a z, Q.vec q)) (𝓝 0) (𝓝 (a, Q.vec q)) :=
    (contDiff_ofBox.continuous.tendsto' _ _ (ofBox_zero h0)).prodMk_nhds tendsto_const_nhds
  have h2 : Tendsto (fun z => (κ (ofBox a z, Q.vec q), q)) (𝓝 0) (𝓝 (x, q)) := by
    refine ((tendsto_chart h hx).comp h1).congr fun z => ?_
    exact Prod.ext rfl (Q.retract_vec q)
  have hfw : Tendsto (fun z => (f z, z.2)) (𝓝[W.space] (x, q)) (𝓝 (f (x, q), q)) :=
    (hfs.continuousOn _ hx).tendsto.prodMk_nhds continuous_snd.continuousWithinAt
  let c : EuclideanSpace ℝ (Fin 2) × ℝ → Fin W.dim → ℝ := fun z => κ (ofBox a z, Q.vec q)
  let H : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z => inCharts κ φ' g (ofBox a z, Q.vec q) 2
  have hm : (0 : ℝ) ∈ m.1 := by
    have h3 := (h.mem_space.self_of_nhds.1 hx).2.1
    rwa [show φ (Q.toVec (x, q)) 2 = 0 from h0] at h3
  have hI := eventually_inCharts h hx hfg hφ2
  have hH : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ H z := by
    filter_upwards [h1.eventually
      (eventually_contDiffAt_inCharts h h' hx hg (hfg.self_of_nhdsWithin hx))] with z hz
    exact contDiffAt_pi.1 (ContDiffAt.comp z (g := inCharts κ φ' g) hz
      (contDiff_ofBox.contDiffAt.prodMk contDiffAt_const)) 2
  have hall : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ H z ∧ (z.2 ∈ m.1 → H z ∈ m'.1 ∧
      f (c z, q) = κ' (ofBox (φ' (f (x, q), Q.vec q)) (z.1, H z), Q.vec q) ∧
        SignType.sign (H z) = e (SignType.sign z.2) ∧ (H z ≠ 0 → fderiv ℝ H z (0, 1) ≠ 0) ∧
          (H z = 0 → c (0, z.2) = τ (c z, q))) := by
    have h3 := hφ.self_of_nhdsWithin hx
    filter_upwards [hH, h1.eventually hI,
      h1.eventually (hf.eventually_hasDerivAt hW.subset hW'.subset h h' hx hg hfg hφ2),
      h2.eventually (eventually_nhdsWithin_iff.1 hφ),
      h2.eventually (eventually_nhdsWithin_iff.1 (hfw.eventually (h'.mem_space.and
        (eventually_mem_wall_iff h' hxw))))] with z h4 ⟨h5, h6⟩ h7 h8 h9
    refine ⟨h4, fun hz => ?_⟩
    obtain ⟨h6, h10⟩ := h6 q rfl rfl
    obtain ⟨h10, h11, h12⟩ := h10 hz
    have hcz : (c z, q) ∈ W.space := h6.2 hz
    obtain ⟨h9, h13⟩ := h9 hcz
    have hfz := hf.mapsTo _ hcz rfl
    obtain ⟨-, h14, h15⟩ := h9.1 hfz
    obtain ⟨-, -, h16, h17⟩ := h8 hcz
    have h18 : φ (Q.toVec (κ (ofBox a z, Q.vec q), q)) = ofBox a z := h5
    have h19 : φ' (f (c z, q), Q.vec q) 2 = H z := (congrFun h10 2).symm
    rw [h18] at h16 h17
    refine ⟨h19 ▸ h14, h15.symm.trans (congrArg (fun a => κ' (a, Q.vec q)) (funext fun i => ?_)),
      (congrArg _ h19).symm.trans h16, fun hHz => ?_, fun hHz => ?_⟩
    · fin_cases i
      · exact (congrFun h10 0).symm.trans (h11.trans (congrArg (· + z.1 0) h3.1))
      · exact (congrFun h10 1).symm.trans (h12.trans (congrArg (· + z.1 1) h3.2.1))
      · exact h19
    · obtain ⟨d, hd, h20⟩ := h7 q rfl rfl hz hHz
      have h21 : HasDerivAt (fun s => H (z.1, s)) (fderiv ℝ H z (0, 1)) z.2 :=
        HasFDerivAt.comp_hasDerivAt z.2 (l := H) (l' := fderiv ℝ H z)
          (h4.differentiableAt (by simp)).hasFDerivAt
            ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
      have h22 : ∀ s, Function.update (ofBox a z) 2 s = ofBox a (z.1, s) := fun s => by
        funext i
        fin_cases i <;> rfl
      simp only [h22] at h20
      exact (h21.unique h20) ▸ hd
    · refine Eq.trans (congrArg (fun a => κ (a, Q.vec q)) (funext fun i => ?_))
        (h17 ((h13 hfz).2 (h19.trans hHz)))
      fin_cases i
      · exact (add_zero _).trans h3.1
      · exact (add_zero _).trans h3.2.1
      · rfl
  have he0 : e 0 = 0 := by
    have h3 := (hφ.self_of_nhdsWithin hx).2.2.1
    rwa [show φ (Q.toVec (x, q)) 2 = 0 from h0, sign_zero, eq_comm,
      sign_eq_zero_iff.2 (((eventually_mem_wall_iff h' hxw).self_of_nhds
        (hW'.subset hxw)).1 hxw)] at h3
  have hH0 : H 0 = 0 := by
    have h3 := (hall.self_of_nhds.2 hm).2.2.1
    rwa [Prod.snd_zero, sign_zero, he0, sign_eq_zero_iff] at h3
  have hHc : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 2) × ℝ), |H z| < δ₀ := by
    have h3 := (continuous_abs.tendsto _).comp hH.self_of_nhds.continuousAt.tendsto
    rw [hH0, abs_zero] at h3
    exact h3.eventually_lt_const hδ₀
  obtain ⟨δ, ⟨hc, hδ⟩, hδ0, hδδ₀⟩ := (((eventually_isBoxChart h hx h0).and
    (eventually_forall_mem_box (hHc.and hall))).and (Ioo_mem_nhdsGT hδ₀)).exists
  have hside : ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin 2)) {k | ((k : ℤ) : ℝ) ∈ m.1} δ, z.2 ∈ m.1 :=
    fun z hz => (mem_range_height_iff_of_mem_wallModels h.mem_wallModels).1 hz.2
  refine ⟨⟨_, _, _, H⟩, δ, hδ0, ⟨hc, fun z hz => (hδ z hz).2.1.contDiffWithinAt, fun z hz => ?_,
    fun u hu => ?_, fun ε _ => ?_⟩, ?_, fun u v t hu hut hv => ?_, fun z hz hHz => ?_⟩
  · obtain ⟨h3, -, h4⟩ := hδ z hz.1
    obtain ⟨h5, h6, -⟩ := h4 (hside z hz)
    exact ⟨⟨⟨hz.1.1.trans hδδ₀, h3⟩,
      (mem_range_height_iff_of_mem_wallModels h'.mem_wallModels).2 h5⟩, h6⟩
  · have h3 := ((hδ (u, 0) ⟨hu, by simpa using hδ0⟩).2.2 hm).2.2.1
    rwa [sign_zero, he0, sign_eq_zero_iff] at h3
  · have hsg : ∀ t : ℝ, 0 < ((ε : ℤ) : ℝ) * t → SignType.sign t = SignType.sign ((ε : ℤ) : ℝ) :=
      fun t ht => by
        rcases Int.units_eq_one_or ε with rfl | rfl
        · rw [sign_pos (by simpa using ht), sign_pos (by simp)]
        · rw [sign_neg (by simpa using ht), sign_neg (by simp)]
    by_cases hε : e (SignType.sign ((ε : ℤ) : ℝ)) = 0
    · left
      intro z hz hzε
      have h3 := ((hδ z hz.1).2.2 (hside z hz)).2.2.1
      rwa [hsg _ hzε, hε, sign_eq_zero_iff] at h3
    · right
      intro z hz hzε
      have hz0 : z.2 ≠ 0 := fun h => by simp [h] at hzε
      refine mul_fderiv_pos ?_ (fun r hr => ?_) fun r hr => ?_
      · have h3 := ((hδ (z.1, 0) ⟨hz.1.1, by simpa using hδ0⟩).2.2 hm).2.2.1
        rwa [sign_zero, he0, sign_eq_zero_iff] at h3
      · refine (hδ (z.1, r * z.2) ⟨hz.1.1, ?_⟩).2.1.differentiableAt (by simp)
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans_lt hz.1.2
      · have h3 := stretch_mem_sideBox hr.1 le_rfl (mul_le_of_le_one_left hδ0.le hr.2) hz
        obtain ⟨-, -, h4, h5, -⟩ := (hδ _ h3.1).2.2 (hside _ h3)
        refine mul_ne_zero hz0 (h5 fun h6 => hε ?_)
        rw [h6, sign_zero, hsg _ (by rw [mul_left_comm]; exact mul_pos hr.1 hzε)] at h4
        exact h4.symm
  · exact (congrArg (fun a => κ (a, Q.vec q)) (ofBox_zero h0)).trans
      (h.mem_space.self_of_nhds.1 hx).2.2
  · have ht : t ∈ m.1 := hside _ hu
    have h3 := ((hδ (u, t) hu.1).2.2 ht).2.2.1
    have h4 := ((hδ (v, t) ⟨hv, hu.1.2⟩).2.2 ht).2.2.1
    rw [show H (u, t) = 0 from hut, sign_zero] at h3
    exact sign_eq_zero_iff.1 (h4.trans h3.symm)
  · exact ((hδ z hz.1).2.2 (hside z hz)).2.2.2.2 hHz

/-- **Over the walls link maps that are fibre bundles are folds.** -/
theorem IsLinkMap.isFoldAt [FiniteDimensional ℝ Q.Vec] (hf : W.IsLinkMap W' id {q} f)
    (hW : W.IsManifold {q}) (hW' : W'.IsManifold {q})
    (hfs : Q.IsSmoothOn f W.space)
    (hc : ((W.withFrame 0).fibres f).IsFibreBundle {z | (z.1, z.2) ∈ W'.wall ∧ z.2 ∈ ({q} : Set _)})
    (hb : (b, q) ∈ W'.wall) :
    IsFoldAt (EuclideanSpace ℝ (Fin 2)) {y | (y, q) ∈ W'.space} {y | (y, q) ∈ W'.wall}
      {y | (y, q) ∈ W.space} {y | (y, q) ∈ W.wall} (fun y => f (y, q)) b := by
  obtain ⟨m', φ', κ', h'⟩ := hW'.exists_isChartAt _ (hW'.subset hb)
  have h0' : φ' (b, Q.vec q) 2 = 0 :=
    ((eventually_mem_wall_iff h' hb).self_of_nhds (hW'.subset hb)).1 hb
  obtain ⟨τ, hτ, H⟩ := hf.exists_flat_charts hW hW' hfs hc hb h'
  let c₀ : EuclideanSpace ℝ (Fin 2) × ℝ → Fin W'.dim → ℝ :=
    fun z => κ' (ofBox (φ' (b, Q.vec q)) z, Q.vec q)
  have hc₀ : Tendsto (fun z => (c₀ z, q)) (𝓝 0) (𝓝 (b, q)) := by
    have h1 : Tendsto (fun z => (ofBox (φ' (b, Q.vec q)) z, Q.vec q)) (𝓝 0)
        (𝓝 (φ' (b, Q.vec q), Q.vec q)) :=
      (contDiff_ofBox.continuous.tendsto' _ _ (ofBox_zero h0')).prodMk_nhds tendsto_const_nhds
    refine ((tendsto_chart h' (hW'.subset hb)).comp h1).congr fun z => ?_
    exact Prod.ext rfl (Q.retract_vec q)
  have hc0 : c₀ 0 = b := (congrArg (fun a => κ' (a, Q.vec q)) (ofBox_zero h0')).trans
    (h'.mem_space.self_of_nhds.1 (hW'.subset hb)).2.2
  obtain ⟨δ₀, ⟨hbox, hinj⟩, hδ₀⟩ := (((eventually_isBoxChart h' (hW'.subset hb) h0').and
    (eventually_forall_mem_box (hc₀.eventually (eventually_nhdsWithin_iff.1 hτ)))).and
      self_mem_nhdsWithin).exists
  have hwall : ∀ z ∈ sideBox (EuclideanSpace ℝ (Fin 2)) {k | ((k : ℤ) : ℝ) ∈ m'.1} δ₀,
      (c₀ z, q) ∈ W'.wall ↔ z.2 = 0 :=
    hbox.mem_wall.resolve_right fun h1 => h1.2 0 (zero_mem_sideBox hδ₀) (by
      change (c₀ 0, q) ∈ W'.wall
      rwa [hc0])
  have key := fun x : {x ∈ {y | (y, q) ∈ W.space} | f (x, q) = b} =>
    (H x.1 x.2.1 x.2.2).elim fun m h => h.elim fun φ h => h.elim fun κ h => h.elim fun e h =>
      hf.exists_isFoldChart hW hW' hfs x.2.1 x.2.2 hb h.1 h.2.1 h' h.2.2 hδ₀
  choose C δ hδ hC hCx hCv hCτ using key
  refine ⟨_, δ₀, c₀, _, C, δ, hδ₀, hbox, hc0, hwall, fun x => ⟨hδ x, hC x, hCx x⟩,
    fun x y u t t' hu hu' h0 heq v hv hv' => ?_⟩
  have hu0 : (C y).height (u, t') = 0 := by
    obtain ⟨h1, h2⟩ := (hC x).map_eq _ hu
    obtain ⟨h3, h4⟩ := (hC y).map_eq _ hu'
    have h5 := h4.symm.trans ((congrArg (fun y => f (y, q)) heq).symm.trans h2)
    have h6 := congrArg (fun y => toBox (φ' (b, Q.vec q)) (φ' (y, Q.vec q))) h5
    exact (congrArg Prod.snd ((hbox.left_inv _ h3).symm.trans
      (h6.trans (hbox.left_inv _ h1)))).trans h0
  have h1 : (v, t) ∈ sideBox _ (C x).sides (δ x) := ⟨⟨hv, hu.1.2⟩, hu.2⟩
  have h2 : (v, t') ∈ sideBox _ (C y).sides (δ y) := ⟨⟨hv', hu'.1.2⟩, hu'.2⟩
  have h3 := hCv x u v t hu h0 hv
  have h4 := hCv y u v t' hu' hu0 hv'
  obtain ⟨h5, h6⟩ := (hC x).map_eq _ h1
  obtain ⟨-, h7⟩ := (hC y).map_eq _ h2
  rw [h3] at h5 h6
  rw [h4] at h7
  have h8 : ∀ x, ∀ z ∈ sideBox _ (C x).sides (δ x), ((C x).param z, q) ∈ W.space := fun x z hz => by
    obtain ⟨O, -, hO⟩ := (hC x).isBoxChart.exists_isOpen
    exact (hO.ge (mem_image_of_mem _ hz)).1
  refine congrArg Prod.fst (hinj (v, 0) h5.1 ((hwall _ h5).2 rfl) _ (h8 x _ h1) _ (h8 y _ h2)
    (Prod.ext h6 rfl) (Prod.ext h7 rfl) ?_)
  rw [← hCτ x _ h1 h3, ← hCτ y _ h2 h4]
  exact (hCτ x _ hu h0).trans ((congrArg (fun y => τ (y, q)) heq).trans (hCτ y _ hu' hu0).symm)

end WalledFamily

end HigherFusion

end
