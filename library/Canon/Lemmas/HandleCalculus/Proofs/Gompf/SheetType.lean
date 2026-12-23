/-
The zero set of the function of a sheet with a handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TorusSheet
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeUnion

/-!
# The type of a surface with a handle

A disc of a surface of finite type is replaced by a small level set of the function of a sheet with
a handle.  This adds one to the genus.

## Main results

* `HandleCalculus.Gompf.isOfType_range_union`: a disc is replaced by a torus with a hole.
* `HandleCalculus.Gompf.isOfType_sheet`: the surface with a handle.
-/

open Set Function Filter Topology Metric Complex
open Surface (IsOfType IsPlanarAt)
open scoped ComplexConjugate Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The boundary circle of a hole consists of points that are not planar. -/
theorem not_isPlanarAt_compl_image_ball {S : Type*} [TopologicalSpace S]
    {d : EuclideanSpace ℝ (Fin 2) → S} (hd : IsOpenEmbedding d) {x : ↥(d '' ball 0 1)ᶜ}
    (hx : (x : S) ∈ d '' sphere 0 1) : ¬ IsPlanarAt x := by
  obtain ⟨v, hv, he⟩ := hx
  refine Surface.not_isPlanarAt_of_mem_closure_compl x.2
    (he ▸ (Surface.isPlanarAt_euclideanSpace v).map hd) ?_
  rw [compl_compl, ← he]
  refine image_closure_subset_closure_image hd.continuous (mem_image_of_mem d ?_)
  rw [closure_ball 0 one_ne_zero]
  exact sphere_subset_closedBall hv

/-- **A disc of a surface is replaced by a torus with a hole.** -/
theorem isOfType_range_union {X : Type*} [TopologicalSpace X] [T2Space X] {S : Type*}
    [TopologicalSpace S] {g b : ℕ} (hS : IsOfType S g b 0) {d : EuclideanSpace ℝ (Fin 2) → S}
    (hd : IsOpenEmbedding d) {D : EuclideanSpace ℝ (Fin 2) → Circle × Circle}
    (hD : IsOpenEmbedding D) {φ : ↥(d '' ball 0 1)ᶜ → X} (hφ : Continuous φ) (hφi : Injective φ)
    {τ : ↥(D '' ball 0 1)ᶜ → X} (hτ : Continuous τ) (hτi : Injective τ) {γ : Circle → X}
    (hγ : Continuous γ) (hγi : Injective γ) (hr : range φ ∩ range τ = range γ)
    (h1 : ∀ x, φ x ∈ range γ → (x : S) ∈ d '' sphere 0 1)
    (h2 : ∀ x, τ x ∈ range γ → (x : Circle × Circle) ∈ D '' sphere 0 1) :
    IsOfType ↥(range φ ∪ range τ) (g + 1) b 0 := by
  have := hS.compactSpace
  have : CompactSpace ↥(d '' ball 0 1)ᶜ :=
    isCompact_iff_compactSpace.1 (hd.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have : CompactSpace ↥(D '' ball 0 1)ᶜ :=
    isCompact_iff_compactSpace.1 (hD.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  let e := (hφ.isClosedEmbedding hφi).isEmbedding.toHomeomorph
  let e' := (hτ.isClosedEmbedding hτi).isEmbedding.toHomeomorph
  refine IsOfType.union_of_inter_eq_range (n₂ := 0)
    ((hS.compl_image_ball hd fun v => (Surface.isPlanarAt_euclideanSpace v).map hd).of_homeomorph e)
    ((Surface.isOfType_compl_image_ball Surface.torusHomeomorphStandard hD).of_homeomorph e')
    hγ hγi hr (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨z, rfl⟩ := e.surjective x
    rw [Surface.isPlanarAt_homeomorph_iff]
    exact not_isPlanarAt_compl_image_ball hd (h1 z hx)
  · obtain ⟨z, rfl⟩ := e'.surjective x
    rw [Surface.isPlanarAt_homeomorph_iff]
    exact not_isPlanarAt_compl_image_ball hD (h2 z hx)

/-- The point of the torus with given angles. -/
def torusPoint (x : ℂ) : Circle × Circle :=
  (Circle.exp x.re, Circle.exp x.im)

theorem torusPoint_arg (z : Circle × Circle) : torusPoint (arg z.1 + arg z.2 * I) = z := by
  simp [torusPoint, Circle.exp_arg]

theorem torusPoint_eq_iff {x x' : ℂ} :
    torusPoint x = torusPoint x' ↔ ∃ m n : ℤ, x = x' + 2 * π * (m + n * I) := by
  simp only [torusPoint, Prod.mk.injEq, Circle.exp_eq_exp, Complex.ext_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨m, n, by simp [hm, mul_comm], by simp [hn, mul_comm]⟩
  · rintro ⟨m, n, hm, hn⟩
    exact ⟨⟨m, by simpa [mul_comm] using hm⟩, n, by simpa [mul_comm] using hn⟩

theorem isOpenQuotientMap_torusPoint : IsOpenQuotientMap torusPoint where
  surjective z := ⟨_, torusPoint_arg z⟩
  continuous := (Circle.exp.continuous.comp continuous_re).prodMk
    (Circle.exp.continuous.comp continuous_im)
  isOpenMap := (isLocalHomeomorph_circleExp.isOpenMap.prodMap
    isLocalHomeomorph_circleExp.isOpenMap).comp equivRealProdCLM.toHomeomorph.isOpenMap

/-- The plane embeds in a disc of radius two so that the unit circles correspond. -/
theorem exists_planeChart : ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℂ, IsOpenEmbedding ψ ∧
    (∀ v, ‖ψ v‖ < 2) ∧ ψ '' ball 0 1 = ball 0 1 ∧ sphere 0 1 ⊆ ψ '' sphere 0 1 := by
  let u := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  let e := Complex.orthonormalBasisOneI.repr.symm
  have h3 : (√3)⁻¹ ≠ 0 := by positivity
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => (2 : ℝ) • u ((√3)⁻¹ • e v)
  have hn : ∀ v, ‖ψ v‖ ^ 2 * (3 + ‖v‖ ^ 2) = 4 * ‖v‖ ^ 2 := fun v => by
    have h : ‖(√3)⁻¹ • e v‖ ^ 2 = ‖v‖ ^ 2 / 3 := by
      rw [norm_smul, e.norm_map, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by norm_num), inv_mul_eq_div]
    simp only [ψ, u]
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_smul, mul_pow, mul_pow, h,
      norm_inv, inv_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hs : ∀ x, ‖x‖ < 2 → ∃ v, ψ v = x := fun x hx => by
    have hx' : (2 : ℝ)⁻¹ • x ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul]
      norm_num
      linarith
    refine ⟨e.symm (√3 • u.symm ((2 : ℝ)⁻¹ • x)), ?_⟩
    simp only [ψ]
    rw [e.apply_symm_apply, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      u.right_inv hx', smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  refine ⟨ψ, ?_, fun v => ?_, ?_, fun x hx => ?_⟩
  · exact (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding.comp
      ((u.isOpenEmbedding rfl).comp ((Homeomorph.smulOfNeZero (√3)⁻¹ h3).isOpenEmbedding.comp
        e.toHomeomorph.isOpenEmbedding))
  · by_contra h
    have h1 : (2 : ℝ) ^ 2 ≤ ‖ψ v‖ ^ 2 := by gcongr; exact not_lt.1 h
    nlinarith [hn v, sq_nonneg ‖v‖]
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)] at hv ⊢
      by_contra h
      nlinarith [hn v, not_lt.1 h]
    · rw [mem_ball_zero_iff] at hx
      obtain ⟨v, rfl⟩ := hs x (by linarith)
      refine ⟨v, ?_, rfl⟩
      rw [← sq_lt_one_iff₀ (norm_nonneg _)] at hx
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _)]
      nlinarith [hn v, sq_nonneg ‖v‖]
  · rw [mem_sphere_zero_iff_norm] at hx
    obtain ⟨v, rfl⟩ := hs x (by linarith)
    have h := hn v
    rw [hx] at h
    refine ⟨v, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero]
    linarith

/-- The height of the sheet over a point of the first plane far out, as a multiple of the value. -/
def sheetHeight (x : ℂ) : ℝ :=
  ‖x‖ ^ 2 / sheetScale (‖x‖ ^ 2)

theorem sheetHeight_eq_one {x : ℂ} (hx : ‖x‖ = 1 ∨ 2 ≤ ‖x‖) : sheetHeight x = 1 := by
  rcases hx with hx | hx
  · rw [sheetHeight, hx, one_pow, sheetScale_eq_one le_rfl, div_one]
  · have h : (4 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
    rw [sheetHeight, sheetScale_eq_self h, div_self (by linarith)]

theorem continuous_sheetHeight : Continuous sheetHeight :=
  (continuous_norm.pow 2).div (contDiff_sheetScale.continuous.comp (continuous_norm.pow 2))
    fun _ => (one_pos.trans_le (one_le_sheetScale _)).ne'

variable {x y : ℂ}

/-- The sheet far out. -/
theorem gauge_sheetHeight (hy : ‖y‖ < 1 / 8) (hx : 1 ≤ ‖x‖) :
    gauge (x, sheetHeight x • y) = ‖x‖ ^ 2 := by
  refine gauge_eq_of_le ?_
  have h1 := one_le_sheetScale (‖x‖ ^ 2)
  have hx2 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx
  have hy2 : ‖y‖ ^ 2 ≤ (1 / 8) ^ 2 := by gcongr
  have h0 : 0 ≤ sheetHeight x := by unfold sheetHeight; positivity
  rw [norm_smul, Real.norm_of_nonneg h0, mul_pow]
  rcases le_total ‖x‖ 2 with h | h
  · have h2 : sheetHeight x ≤ ‖x‖ ^ 2 := div_le_self (by positivity) h1
    have h3 : ‖x‖ ^ 2 ≤ 4 := by nlinarith
    have h4 : sheetHeight x ^ 2 ≤ 4 * ‖x‖ ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖y‖]
  · rw [sheetHeight_eq_one (.inr h)]
    nlinarith

theorem mem_sheetDomain_sheetHeight (hy : ‖y‖ < 1 / 8) (hx : 1 ≤ ‖x‖) :
    (x, sheetHeight x • y) ∈ sheetDomain ∧ sheet (x, sheetHeight x • y) = y := by
  have hg := gauge_sheetHeight hy hx
  have hx2 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx
  have h1 := one_le_sheetScale (‖x‖ ^ 2)
  obtain ⟨h2, h3⟩ := mem_sheetDomain_of_one_le (p := (x, sheetHeight x • y)) (hg ▸ hx2)
  refine ⟨h2, ?_⟩
  rw [h3, hg, smul_smul, sheetHeight, div_mul_div_cancel₀ (by positivity), div_self (by positivity),
    one_smul]

theorem eq_sheetHeight {p : ℂ × ℂ} (hy : ‖y‖ < 1 / 8) (hg : 1 ≤ gauge p) (hp : sheet p = y) :
    1 ≤ ‖p.1‖ ∧ p = (p.1, sheetHeight p.1 • y) := by
  have h1 := gauge_eq_of_le (three_mul_lt_of_norm_sheet_lt hg (hp ▸ by linarith)).le
  have h2 : 1 ≤ ‖p.1‖ ^ 2 := h1 ▸ hg
  have h3 := one_le_sheetScale (‖p.1‖ ^ 2)
  refine ⟨(one_le_sq_iff₀ (norm_nonneg _)).1 h2, Prod.ext rfl ?_⟩
  rw [← hp, (mem_sheetDomain_of_one_le hg).2, h1, smul_smul, sheetHeight,
    div_mul_div_cancel₀ (by positivity), div_self (by positivity), one_smul]

theorem gauge_eq_norm_sq (hy : ‖y‖ < 1 / 8) (hx : 1 ≤ ‖x‖) : gauge (x, y) = ‖x‖ ^ 2 :=
  gauge_eq_of_le (by nlinarith [norm_nonneg y])

theorem gauge_lt_one (hy : ‖y‖ < 1 / 8) (hx : ‖x‖ < 1) : gauge (x, y) < 1 := by
  rcases le_total (3 * ‖y‖ ^ 2) (‖x‖ ^ 2) with h | h
  · rw [gauge_eq_of_le h]
    exact pow_lt_one₀ (norm_nonneg _) hx two_ne_zero
  · have h1 := gauge_le (x, y)
    have h2 : ‖y‖ ^ 2 ≤ (1 / 8) ^ 2 := by gcongr
    linarith

/-- The torus near the origin. -/
theorem exists_torusChart_eq (h : gauge (torusChart (x, y)) ≤ 1) :
    ∃ x', torusPoint x' = torusPoint x ∧ torusChart (x, y) = (x', y) := by
  have h1 : ‖torusChart (x, y)‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 ((norm_sq_le_gauge _).trans h)
  obtain ⟨h2, h3⟩ := torusChart_eq_iff.1 (torusChart_eq h1).symm
  exact ⟨_, (torusPoint_eq_iff.2 h3).symm, Prod.ext rfl h2.symm⟩

/-- The inversion on the unit circle. -/
theorem invert_of_norm_eq_one (hy : ‖y‖ < 1 / 8) (hx : ‖x‖ = 1) :
    invert (x, y) = (conj x, y) := by
  rw [invert, gauge_eq_norm_sq hy hx.ge, hx, one_pow, inv_one, one_smul]
  rfl

theorem torusPoint_injOn : InjOn torusPoint {x | ‖x‖ < 2} := fun x hx x' hx' h => by
  have hπ := Real.pi_gt_three
  have h1 : ∀ a b : ℝ, |a| < 2 → |b| < 2 → Circle.exp a = Circle.exp b → a = b :=
    fun a b ha hb h => by
    rw [abs_lt] at ha hb
    rw [← Circle.arg_exp (x := a) (by linarith) (by linarith), h,
      Circle.arg_exp (by linarith) (by linarith)]
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
  exact Complex.ext (h1 _ _ ((abs_re_le_norm x).trans_lt hx) ((abs_re_le_norm x').trans_lt hx') h2)
    (h1 _ _ ((abs_im_le_norm x).trans_lt hx) ((abs_im_le_norm x').trans_lt hx') h3)

theorem torusChart_eq_of_norm_le (hy : ‖y‖ < 1 / 8) (hx : ‖x‖ ≤ 1) :
    torusChart (x, y) = (x, y) :=
  torusChart_eq (max_le hx (by linarith))

/-- **The surface with a handle.** -/
theorem isOfType_sheet {X : Type*} [TopologicalSpace X] [T2Space X] {j : ℂ × ℂ → X}
    (hj : IsOpenEmbedding j) {F : Set X} {g b : ℕ} (hF : IsOfType ↥F g b 0) (hy : ‖y‖ < 1 / 8)
    (hFj : ∀ p, j p ∈ F ↔ p.2 = y) :
    IsOfType ↥(F \ range j ∪ j '' {p | p ∈ sheetDomain ∧ sheet p = y}) (g + 1) b 0 := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  -- the disc
  let d : EuclideanSpace ℝ (Fin 2) → F := fun v => ⟨j (e v, y), (hFj _).2 rfl⟩
  have hdj : ∀ z : F, (z : X) ∈ range j → ∃ v, d v = z := by
    rintro ⟨_, hz⟩ ⟨p, rfl⟩
    refine ⟨e.symm p.1, Subtype.ext (congrArg j (Prod.ext (e.apply_symm_apply _) ?_))⟩
    exact ((hFj p).1 hz).symm
  have hd : IsOpenEmbedding d := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      (hj.isEmbedding.comp ((isEmbedding_prodMkLeft y).comp e.toHomeomorph.isEmbedding)), ?_⟩
    have h : range d = Subtype.val ⁻¹' range j := by
      ext z
      exact ⟨by rintro ⟨v, rfl⟩; exact mem_range_self _, hdj z⟩
    rw [h]
    exact hj.isOpen_range.preimage continuous_subtype_val
  -- the surface far out
  let φ : F → X := fun z =>
    if (z : X) ∈ range j then j ((invFun j z).1, sheetHeight (invFun j z).1 • y) else z
  have hφd : ∀ v, φ (d v) = j (e v, sheetHeight (e v) • y) := fun v => by
    simp only [φ, d, mem_range_self, if_true, leftInverse_invFun hj.injective (e v, y)]
  have hφ0 : ∀ z : F, (z : X) ∉ range j → φ z = z := fun z hz => if_neg hz
  have hφr : ∀ z : F, φ z ∈ range j → (z : X) ∈ range j := fun z hz => by
    by_contra h
    exact h (hφ0 z h ▸ hz)
  have hφi : Injective φ := fun z z' h => by
    by_cases hz : (z : X) ∈ range j
    · obtain ⟨v, rfl⟩ := hdj z hz
      obtain ⟨v', rfl⟩ := hdj z' (hφr z' (h ▸ hφd v ▸ mem_range_self _))
      rw [hφd v, hφd v'] at h
      exact congrArg d (e.injective (congrArg Prod.fst (hj.injective h)))
    · have hz' : (z' : X) ∉ range j := fun hz' => by
        obtain ⟨v', rfl⟩ := hdj z' hz'
        exact hz (hφr z (h ▸ hφd v' ▸ mem_range_self _))
      exact Subtype.ext (by rw [← hφ0 z hz, h, hφ0 z' hz'])
  have hφc : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : (z : X) ∈ range j
    · obtain ⟨v, rfl⟩ := hdj z hz
      refine hd.continuousAt_iff.1 (Continuous.continuousAt ?_)
      rw [show φ ∘ d = fun v => j (e v, sheetHeight (e v) • y) from funext hφd]
      exact hj.continuous.comp (e.continuous.prodMk
        ((continuous_sheetHeight.comp e.continuous).smul continuous_const))
    · have hC : IsClosed (j '' (closedBall 0 2 ×ˢ {y})) :=
        (((isCompact_closedBall 0 2).prod isCompact_singleton).image hj.continuous).isClosed
      refine continuous_subtype_val.continuousAt.congr ?_
      filter_upwards [(hC.isOpen_compl.preimage continuous_subtype_val).mem_nhds
        fun h => hz (image_subset_range _ _ h)] with w hw
      by_cases hwj : (w : X) ∈ range j
      · obtain ⟨v, rfl⟩ := hdj w hwj
        have h2 : 2 ≤ ‖e v‖ := le_of_lt (not_le.1 fun h =>
          hw ⟨(e v, y), ⟨mem_closedBall_zero_iff.2 h, rfl⟩, rfl⟩)
        rw [hφd, sheetHeight_eq_one (.inr h2), one_smul]
      · exact (hφ0 w hwj).symm
  -- the torus
  let T : Circle × Circle → ℂ × ℂ := fun z => torusChart (arg z.1 + arg z.2 * I, y)
  have hT : ∀ x, T (torusPoint x) = torusChart (x, y) := fun x =>
    torusChart_eq_iff.2 ⟨rfl, torusPoint_eq_iff.1 (torusPoint_arg _)⟩
  have hTi : Injective T := fun z z' h => by
    rw [← torusPoint_arg z, ← torusPoint_arg z']
    exact torusPoint_eq_iff.2 (torusChart_eq_iff.1 h).2
  have hTc : Continuous T := isOpenQuotientMap_torusPoint.isQuotientMap.continuous_iff.2 (by
    rw [show T ∘ torusPoint = fun x => torusChart (x, y) from funext hT]
    exact contDiff_torusChart.continuous.comp (.prodMk_left y))
  obtain ⟨ψ, hψ, hψ2, hψb, hψs⟩ := exists_planeChart
  let D : EuclideanSpace ℝ (Fin 2) → Circle × Circle := torusPoint ∘ ψ
  have hD : IsOpenEmbedding D := .of_continuous_injective_isOpenMap
    (isOpenQuotientMap_torusPoint.continuous.comp hψ.continuous)
    (fun v w h => hψ.injective (torusPoint_injOn (hψ2 v) (hψ2 w) h))
    (isOpenQuotientMap_torusPoint.isOpenMap.comp hψ.isOpenMap)
  have hDb : ∀ z, z ∈ D '' ball 0 1 ↔ gauge (T z) < 1 := fun z => by
    rw [image_comp, hψb]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff] at hx
      rw [hT, torusChart_eq_of_norm_le hy hx.le]
      exact gauge_lt_one hy hx
    · intro h
      obtain ⟨x, rfl⟩ := isOpenQuotientMap_torusPoint.surjective z
      rw [hT] at h
      obtain ⟨x', hx', he⟩ := exists_torusChart_eq h.le
      refine ⟨x', mem_ball_zero_iff.2 (not_le.1 fun h1 => ?_), hx'⟩
      rw [he, gauge_eq_norm_sq hy h1] at h
      exact absurd (one_le_pow₀ h1) (not_le.2 h)
  let τ : ↥(D '' ball 0 1)ᶜ → X := fun z => j (invert (T z))
  have hg : ∀ z : ↥(D '' ball 0 1)ᶜ, 1 ≤ gauge (T z) := fun z => not_lt.1 fun h => z.2 ((hDb _).2 h)
  have hT0 : ∀ z : ↥(D '' ball 0 1)ᶜ, T z ≠ 0 := fun z h => by
    have := hg z
    rw [h] at this
    norm_num [gauge] at this
  have hτ : Continuous τ := hj.continuous.comp (continuous_iff_continuousAt.2 fun z =>
    (contDiffAt_invert (hT0 z)).continuousAt.comp (f := T ∘ Subtype.val)
      (hTc.comp continuous_subtype_val).continuousAt)
  have hτi : Injective τ := fun z z' h => Subtype.ext (hTi (by
    rw [← invert_invert (T z), hj.injective h, invert_invert]))
  have hdb : ∀ v, d v ∈ (d '' ball 0 1)ᶜ ↔ 1 ≤ ‖v‖ := fun v => by
    rw [mem_compl_iff, hd.injective.mem_set_image, mem_ball_zero_iff, not_lt]
  have hset : F \ range j ∪ j '' {p | p ∈ sheetDomain ∧ sheet p = y} =
      range (fun z : ↥(d '' ball 0 1)ᶜ => φ z) ∪ range τ := by
    refine Subset.antisymm (union_subset (fun x hx => .inl ?_) ?_) (union_subset ?_ ?_)
    · refine ⟨⟨⟨x, hx.1⟩, ?_⟩, hφ0 _ hx.2⟩
      rintro ⟨v, -, hv⟩
      exact hx.2 ⟨_, congrArg Subtype.val hv⟩
    · rintro _ ⟨p, ⟨hp, hps⟩, rfl⟩
      rcases lt_or_ge (gauge p) 1 with h | h
      · obtain ⟨h0, q, hq⟩ := hp
        rw [sheet, sheetScale_eq_one h.le, one_smul, ← hq, torusValue_torusChart] at hps
        have hTq : T (torusPoint q.1) = invert p := by rw [hT, ← hps, ← hq]
        refine .inr ⟨⟨torusPoint q.1, fun hz => ?_⟩, ?_⟩
        · rw [hDb, hTq, gauge_invert, inv_lt_one₀ (gauge_pos h0)] at hz
          linarith
        · simp only [τ, hTq, invert_invert]
      · obtain ⟨h1, h2⟩ := eq_sheetHeight hy h hps
        refine .inl ⟨⟨d (e.symm p.1), (hdb _).2 (by rwa [e.symm.norm_map])⟩, (hφd _).trans ?_⟩
        rw [e.apply_symm_apply, ← h2]
    · rintro _ ⟨⟨z, hz⟩, rfl⟩
      by_cases hzj : (z : X) ∈ range j
      · obtain ⟨v, rfl⟩ := hdj z hzj
        refine .inr ⟨_, mem_sheetDomain_sheetHeight hy ?_, (hφd v).symm⟩
        rw [e.norm_map]
        exact (hdb v).1 hz
      · refine .inl (?_ : φ z ∈ F \ range j)
        rw [hφ0 z hzj]
        exact ⟨z.2, hzj⟩
    · rintro _ ⟨z, rfl⟩
      refine .inr ⟨_, ⟨⟨invert_ne_zero (hT0 z), ?_⟩, ?_⟩, rfl⟩
      · rw [invert_invert]
        exact mem_range_self _
      · rw [sheet, invert_invert, gauge_invert, sheetScale_eq_one (inv_le_one_of_one_le₀ (hg z)),
          one_smul]
        exact torusValue_torusChart _
  rw [hset]
  refine isOfType_range_union hF hd hD (hφc.comp continuous_subtype_val)
    (hφi.comp Subtype.val_injective) hτ hτi (γ := fun z : Circle => j (z, y))
    (hj.continuous.comp (by fun_prop))
    (fun z z' h => Subtype.ext (congrArg Prod.fst (hj.injective h))) ?_ ?_ ?_
  · ext x
    constructor
    · rintro ⟨⟨⟨z, hz⟩, rfl⟩, w, hw⟩
      obtain ⟨v, rfl⟩ := hdj z (hφr z ⟨_, hw⟩)
      have h1 : 1 ≤ ‖e v‖ := by rw [e.norm_map]; exact (hdb v).1 hz
      have h2 := congrArg gauge (hj.injective (hw.trans (hφd v)))
      rw [gauge_invert, gauge_sheetHeight hy h1] at h2
      have h3 : ‖e v‖ = 1 := le_antisymm
        ((sq_le_one_iff₀ (norm_nonneg _)).1 (h2 ▸ inv_le_one_of_one_le₀ (hg w))) h1
      refine ⟨⟨e v, mem_sphere_zero_iff_norm.2 h3⟩, Eq.trans ?_ (hφd v).symm⟩
      rw [sheetHeight_eq_one (.inl h3), one_smul]
    · rintro ⟨z, rfl⟩
      have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      have h2 : ‖conj (z : ℂ)‖ = 1 := by rwa [norm_conj]
      refine ⟨⟨⟨d (e.symm z), (hdb _).2 (by rw [e.symm.norm_map, h1])⟩, (hφd _).trans ?_⟩,
        ⟨torusPoint (conj (z : ℂ)), fun h => ?_⟩, ?_⟩
      · rw [e.apply_symm_apply, sheetHeight_eq_one (.inl h1), one_smul]
      · rw [hDb, hT, torusChart_eq_of_norm_le hy h2.le, gauge_eq_norm_sq hy h2.ge, h2] at h
        norm_num at h
      · simp only [τ]
        rw [hT, torusChart_eq_of_norm_le hy h2.le, invert_of_norm_eq_one hy h2, conj_conj]
  · rintro ⟨z, hz⟩ ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := hdj z (hφr z ⟨_, hw⟩)
    have h1 : (w : ℂ) = e v := congrArg Prod.fst (hj.injective (hw.trans (hφd v)))
    refine ⟨v, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, ← e.norm_map, ← h1, Circle.norm_coe]
  · rintro z ⟨w, hw⟩
    have h2 : ‖conj (w : ℂ)‖ = 1 := by rw [norm_conj]; exact Circle.norm_coe w
    obtain ⟨v, hv, he⟩ := hψs (mem_sphere_zero_iff_norm.2 h2)
    refine ⟨v, hv, hTi ?_⟩
    rw [← invert_invert (T z), ← hj.injective hw, invert_of_norm_eq_one hy (Circle.norm_coe w)]
    simp only [D, comp_apply, he]
    rw [hT, torusChart_eq_of_norm_le hy h2.le]

end HandleCalculus.Gompf
