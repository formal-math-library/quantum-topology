import Canon.Lemmas.HigherFusion.Ribbon.NormalRows
import Canon.Lemmas.HigherFusion.Ribbon.PointMoves
import Canon.Lemmas.HigherFusion.Ribbon.RawFamily

/-!
# Configurations at the rests of a path, and their straightenings

Where a path rests, a simplex of oriented tangles read along it consists of vertical lines over a
configuration of framed points.  Any configuration is joined to one on the middle line with the
standard framing by moving points, so the rests at the two faces can be straightened.

## Main definitions

* `HigherFusion.Ribbon.PointConfig`: configurations of framed points with speeds.
* `HigherFusion.Ribbon.PointConfig.IsAlong`: a family is over some heights the vertical lines over
  a configuration.
* `HigherFusion.Ribbon.IsRest`: a path rests over some heights.

## Main results

* `HigherFusion.Ribbon.IsNormalRows.exists_pointConfig`,
  `HigherFusion.Ribbon.PointConfig.exists_endMoves`.
-/

open Set Filter Topology Function Module
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

/-- A configuration of points of the square with framing vectors and speeds, positive for the
upward ones. -/
structure PointConfig (m : ℕ) where
  /-- The points. -/
  point : Fin m → ℝ × ℝ
  /-- The framing vectors. -/
  frame : Fin m → ℝ × ℝ
  /-- The speeds. -/
  speed : Fin m → ℝ
  point_injective : Injective point
  point_mem : ∀ i, (point i).1 ∈ Ioo (0 : ℝ) 1 ∧ (point i).2 ∈ Ioo (-1 : ℝ) 1
  frame_ne : ∀ i, frame i ≠ 0
  speed_ne : ∀ i, speed i ≠ 0

namespace PointConfig

variable {m : ℕ} (P : PointConfig m)

/-- The point over the `i`-th point at a height. -/
def above (i : Fin m) (h : ℝ) : EuclideanThree :=
  toBox.symm ((P.point i).1, (P.point i).2, h)

/-- Over the heights of `J` the family is the vertical lines over the configuration, run through
with the speeds and framed by the framing vectors. -/
def IsAlong (J : Set ℝ) (M : Set (EuclideanThree × ℝ))
    (v ν : EuclideanThree × ℝ → EuclideanThree) : Prop :=
  (∀ y : EuclideanThree × ℝ, height y.1 ∈ J → (y ∈ M ↔ ∃ i, y.1 = P.above i (height y.1))) ∧
    ∀ y ∈ M, height y.1 ∈ J → ∀ i, y.1 = P.above i (height y.1) →
      v y = P.speed i • toBox.symm (0, 0, 1) ∧
        ν y = toBox.symm ((P.frame i).1, (P.frame i).2, 0)

/-- The configuration on the middle line with the same signs and the standard framing. -/
def line : PointConfig m where
  point i := (((i : ℕ) + 1 : ℝ) / (m + 1), 0)
  frame _ := (0, -1)
  speed := P.speed
  point_injective i j h := by
    have h' := congrArg Prod.fst h
    simp only at h'
    rw [div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at h'
    exact Fin.ext h'
  point_mem i := by
    refine ⟨⟨by positivity, ?_⟩, by norm_num⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast Nat.succ_lt_succ i.isLt
  frame_ne _ := by simp
  speed_ne := P.speed_ne

/-- **Moving a configuration to another.**  Moving points with the speeds of `P` are at `P` up to
the height `a` and at the points and frames of `Q` from the height `b` on. -/
theorem exists_endMoves (Q : PointConfig m) {a b : ℝ} (hab : a < b) :
    ∃ Γ : EndMoves m, (∀ i u, Γ.speed i u = P.speed i) ∧
      (∀ i h u u', Γ.point i (h, u) = Γ.point i (h, u') ∧
        Γ.frame i (h, u) = Γ.frame i (h, u')) ∧
      (∀ i h u, h ≤ a → Γ.point i (h, u) = P.point i ∧ Γ.frame i (h, u) = P.frame i) ∧
      ∀ i h u, b ≤ h → Γ.point i (h, u) = Q.point i ∧ Γ.frame i (h, u) = Q.frame i := by
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let C : Set ℂ := e ⁻¹' (Ioo 0 1 ×ˢ Ioo (-1) 1)
  have hC : IsOpen C := (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous
  have hC' : Convex ℝ C :=
    ((convex_Ioo 0 1).prod (convex_Ioo (-1) 1)).linear_preimage (e : ℂ →ₗ[ℝ] ℝ × ℝ)
  have hne : ∀ w : ℝ × ℝ, w ≠ 0 → 0 < ‖e.symm w‖ := fun w hw =>
    norm_pos_iff.2 fun h => hw (e.symm.injective (h.trans (map_zero e.symm).symm))
  let unit : ∀ R : PointConfig m, Fin m → Circle := fun R i =>
    ⟨(‖e.symm (R.frame i)‖⁻¹ : ℝ) • e.symm (R.frame i), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne _ (R.frame_ne i)).ne'])⟩
  have hmem : ∀ R : PointConfig m, ∀ i, e.symm (R.point i) ∈ C := fun R i => by
    show e (e.symm (R.point i)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
    rw [e.apply_symm_apply]
    exact R.point_mem i
  obtain ⟨γ, w, hγ, hw, hinj, hin, h0, h1⟩ := exists_smooth_framedPointMove hC hC'
    (e.symm.injective.comp P.point_injective) (e.symm.injective.comp Q.point_injective)
    (hmem P) (hmem Q) (unit P) (unit Q)
  let τ : ℝ → ℝ := fun h => (h - a) / (b - a)
  let len : Fin m → ℝ → ℝ := fun i h => ‖e.symm (P.frame i)‖ + Real.smoothTransition (τ h) *
    (‖e.symm (Q.frame i)‖ - ‖e.symm (P.frame i)‖)
  have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.1 :=
    (contDiff_fst.sub contDiff_const).div_const _
  have hlen : ∀ i h, 0 < len i h := fun i h => by
    have A := hne _ (P.frame_ne i)
    have B := hne _ (Q.frame_ne i)
    have c0 := Real.smoothTransition.nonneg (τ h)
    have c1 := Real.smoothTransition.le_one (τ h)
    show 0 < ‖e.symm (P.frame i)‖ + _
    rcases c0.eq_or_lt with hc | hc
    · rw [← hc]
      simpa using A
    · nlinarith [mul_pos hc B, mul_nonneg (sub_nonneg.2 c1) A.le]
  refine ⟨⟨fun i q => e (γ (τ q.1) i), fun i q => e ((len i q.1 : ℝ) • w (τ q.1) i),
    fun i _ => P.speed i, fun i => e.contDiff.comp (((contDiff_apply ℝ ℂ i).comp hγ).comp hτ),
    fun i => e.continuous.comp (Continuous.smul (f := fun q : ℝ × ℝ => len i q.1)
      (g := fun q : ℝ × ℝ => w (τ q.1) i) ?_ ?_), fun i => continuous_const,
    fun i q => ?_, fun i _ => P.speed_ne i, fun q => e.injective.comp (hinj _),
    fun i q => (hin _ i).1⟩, fun i u => rfl, fun i h u u' => ⟨rfl, rfl⟩, fun i h u hh => ?_,
    fun i h u hh => ?_⟩
  · exact continuous_const.add
      ((Real.smoothTransition.continuous.comp hτ.continuous).mul continuous_const)
  · exact (continuous_apply i).comp (hw.continuous.comp hτ.continuous)
  · refine fun h => absurd (e.injective (h.trans (map_zero e).symm))
      (smul_ne_zero (hlen _ _).ne' ?_)
    intro h'
    have := (hin (τ q.1) i).2
    rw [h', norm_zero] at this
    exact zero_ne_one this
  · have ht : τ h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    obtain ⟨hp, hw'⟩ := h0 _ ht
    constructor
    · show e (γ (τ h) i) = _
      rw [hp]
      exact e.apply_symm_apply _
    · show e (len i h • w (τ h) i) = _
      have hl : len i h = ‖e.symm (P.frame i)‖ := by
        simp [len, Real.smoothTransition.zero_of_nonpos ht]
      rw [hw', hl]
      show e (‖e.symm (P.frame i)‖ • (‖e.symm (P.frame i)‖⁻¹ : ℝ) • e.symm (P.frame i)) = _
      rw [smul_smul, mul_inv_cancel₀ (hne _ (P.frame_ne i)).ne', one_smul, e.apply_symm_apply]
  · have ht : 1 ≤ τ h := by
      rw [one_le_div (by linarith)]
      linarith
    obtain ⟨hp, hw'⟩ := h1 _ ht
    constructor
    · show e (γ (τ h) i) = _
      rw [hp]
      exact e.apply_symm_apply _
    · show e (len i h • w (τ h) i) = _
      have hl : len i h = ‖e.symm (Q.frame i)‖ := by
        simp [len, Real.smoothTransition.one_of_one_le ht]
      rw [hw', hl]
      show e (‖e.symm (Q.frame i)‖ • (‖e.symm (Q.frame i)‖⁻¹ : ℝ) • e.symm (Q.frame i)) = _
      rw [smul_smul, mul_inv_cancel₀ (hne _ (Q.frame_ne i)).ne', one_smul, e.apply_symm_apply]

end PointConfig

variable {k : Fin 3 → ℕ} {l : ℕ} {I : ∀ i, IntSimplex (k i) l} {D : PathChart l}

/-- Over the heights of `J` the path rests at its value over `p₀`. -/
def IsRest (D : PathChart l) (J : Set ℝ) (p₀ : ℝ × ℝ) : Prop :=
  ∀ u, ∀ t ∈ J, D.level (u, t) = D.level p₀ ∧ D.point (u, t) = D.point p₀ ∧
    D.speed (u, t) = 0 ∧ ∀ j, D.left j (u, t) = D.left j p₀ ∧ D.width j (u, t) = D.width j p₀

/-- The points of a family of curves on a face are finitely many in each fibre. -/
theorem IsCurveFamily.finite_face {M : Set (EuclideanThree × ℝ)}
    {v : EuclideanThree × ℝ → EuclideanThree} (hM : IsCurveFamily M height 0 1 (-1) 2)
    (hv : IsFibreField M v) (s : ℝ) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1) :
    (slice M s ∩ {x | height x = t₀}).Finite := by
  obtain ⟨P⟩ := hM.nonempty_slice_slabCurves hv (w := toBox.symm (0, 0, 1))
    (by rw [← toBox_snd_snd, toBox.apply_symm_apply]) s
  refine ((Set.finite_range fun i => P.arc i 0).union
    (Set.finite_range fun i => P.arc i 1)).subset fun x hx => ?_
  have hh : height x ∈ Icc (0 : ℝ) 1 := by
    rw [show height x = t₀ from hx.2]
    rcases ht₀ with rfl | rfl <;> simp
  have hout : height x ∉ Ioo (0 : ℝ) 1 := by
    rw [show height x = t₀ from hx.2]
    rcases ht₀ with rfl | rfl <;> simp
  rcases P.isParam.union_eq.symm.subset ⟨hx.1, hh⟩ with h | h
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact .inl ⟨i, rfl⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact .inr ⟨i, rfl⟩
    · exact absurd (P.isParam.arc_inside i t ⟨h0, h1⟩) hout
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
    exact absurd (P.isParam.circle_inside j t) hout

namespace IsNormalRows

variable {σ : PBordSimplex 0 1 3 k l} {r : Total 0 3 l → Fin 2 → Fin 3 → ℝ}

/-- A simplex read along a path is a family in the box. -/
theorem isRawFamily (hr : IsNormalRows σ r) (hg : IsPathChart I D) (hI : I = σ.I) :
    IsRawFamily (chartFamily D σ.M) (rowTangent D σ r) (rowFraming D r) :=
  ⟨hg.isCurveFamily hI, fun _ hy => hg.inside hI hy, hr.isFibreField hg hI,
    hr.continuousOn_rowFraming hg hI, fun _ hy => hr.rowFraming_ne hg hI hy⟩

/-- **Configurations at rests.**  Where the path rests next to a face, the family is the vertical
lines over a configuration. -/
theorem exists_pointConfig (hr : IsNormalRows σ r) (hg : IsPathChart I D) (hI : I = σ.I)
    {J : Set ℝ} (hJ : IsOpen J) (hJ' : J ⊆ Ioo (-1) 2) {t₀ : ℝ} (ht₀ : t₀ = 0 ∨ t₀ = 1)
    (htJ : t₀ ∈ J) (hrest : IsRest D J (0, t₀)) :
    ∃ (m : ℕ) (P : PointConfig m),
      P.IsAlong J (chartFamily D σ.M) (rowTangent D σ r) (rowFraming D r) := by
  have hfin := (hg.isCurveFamily hI).finite_face (hr.isFibreField hg hI) 0 ht₀
  obtain ⟨m, x, hxinj, hx⟩ : ∃ (m : ℕ) (x : Fin m → EuclideanThree), Injective x ∧
      range x = slice (chartFamily D σ.M) 0 ∩ {x | height x = t₀} := by
    refine ⟨hfin.toFinset.card, fun i => (hfin.toFinset.equivFin.symm i : EuclideanThree),
      Subtype.val_injective.comp hfin.toFinset.equivFin.symm.injective, ?_⟩
    rw [show (fun i => (hfin.toFinset.equivFin.symm i : EuclideanThree)) =
      Subtype.val ∘ hfin.toFinset.equivFin.symm from rfl, range_comp, Equiv.range_eq_univ,
      image_univ, Subtype.range_coe_subtype]
    ext z
    simp
  have hx0 : ∀ i, (x i, (0 : ℝ)) ∈ chartFamily D σ.M ∧ height (x i) = t₀ := fun i => by
    have h := hx.subset (mem_range_self i)
    exact ⟨h.1, h.2⟩
  -- the data at a height of the rest are those at the face
  have hdata : ∀ y z : EuclideanThree × ℝ, height y.1 ∈ J → height z.1 ∈ J →
      y.1 0 = z.1 0 → y.1 1 = z.1 1 →
      boxTotal D y = boxTotal D z ∧ pathFactor D y = pathFactor D z := by
    intro y z hy hz e0 e1
    obtain ⟨a1, a2, a3, a4⟩ := hrest y.2 _ hy
    obtain ⟨b1, b2, b3, b4⟩ := hrest z.2 _ hz
    have hp : ∀ w : EuclideanThree × ℝ, paramHeight w = (w.2, height w.1) := fun _ => rfl
    refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_), funext fun i => ?_⟩
    · show boxCoord D i y = boxCoord D i z
      simp only [boxCoord, hp, a1, b1, (a4 _).1, (a4 _).2, (b4 _).1, (b4 _).2, e0, e1]
    · show D.point (paramHeight y) = D.point (paramHeight z)
      rw [hp, hp, a2, b2]
    · simp only [pathFactor, hp, a3, b3, (a4 _).2, (b4 _).2]
  let pt : Fin m → ℝ × ℝ := fun i => ((toBox (x i)).1, (toBox (x i)).2.1)
  let ez : EuclideanThree := toBox.symm (0, 0, 1)
  have hez : ∀ j : Fin 3, ez j = ![0, 0, 1] j := fun j => by fin_cases j <;> simp [ez, toBox]
  -- vertical lines are tangent
  have htan : ∀ y ∈ chartFamily D σ.M, height y.1 ∈ J →
      IsTangent (chartFamily D σ.M) y (ez, 0) := by
    intro y hy hyJ
    refine (hg.isTangent_iff hI hy _).2 ?_
    have hzero : chartVelocity D y (ez, 0) = 0 := by
      have hline : HasDerivAt (fun s : ℝ => y + s • ((ez, 0) : EuclideanThree × ℝ)) (ez, 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const
          ((ez, 0) : EuclideanThree × ℝ) |>.const_add y
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), boxTotal D (y + s • (ez, 0)) = boxTotal D y := by
        have hc : Tendsto (fun s : ℝ => height (y + s • ((ez, 0) : EuclideanThree × ℝ)).1) (𝓝 0)
            (𝓝 (height y.1)) := by
          simpa [comp_def] using ((height.continuous.comp continuous_fst).tendsto _).comp
            hline.continuousAt.tendsto
        filter_upwards [hc.eventually (hJ.mem_nhds hyJ)] with s hs
        exact (hdata _ _ hs hyJ (by simp [hez]) (by simp [hez])).1
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
      · refine ((((hg.contDiff_boxCoord i).differentiable (by simp) y).hasFDerivAt)
          |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
        exact (hasDerivAt_const (0 : ℝ) (boxCoord D i y)).congr_of_eventuallyEq
          (hev.mono fun s hs => congrFun (congrArg (fun t : Total 0 3 l => t.2.1) hs) i)
      · refine ((hg.smooth_point.differentiable (by simp) (paramHeight y)).hasFDerivAt.comp
          y paramHeight.hasFDerivAt |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
        exact (hasDerivAt_const (0 : ℝ) (D.point (paramHeight y)).1).congr_of_eventuallyEq
          (hev.mono fun s hs => congrArg (fun t : Total 0 3 l => t.2.2.1) hs)
    intro c F _
    rw [hzero, map_zero]
  have hyJ : ∀ i, height (x i) ∈ J := fun i => (hx0 i).2 ▸ htJ
  have hφ : ∀ i, rowCovector D r (x i, 0) ez ≠ 0 := fun i h =>
    absurd (hr.eq_zero_of_rowCovector hg hI (hx0 i).1 (htan _ (hx0 i).1 (hyJ i)) h)
      fun e => by simpa [hez] using congrArg (fun z : EuclideanThree => z 2) e
  let fr : Fin m → ℝ × ℝ := fun i =>
    ((toBox (rowFraming D r (x i, 0))).1, (toBox (rowFraming D r (x i, 0))).2.1)
  -- the framing is horizontal
  have hhor : ∀ i, rowFraming D r (x i, 0) = toBox.symm ((fr i).1, (fr i).2, 0) := by
    intro i
    refine toBox.injective ?_
    rw [toBox.apply_symm_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have h3 : D.speed (paramHeight (x i, (0 : ℝ))) = 0 := (hrest 0 _ (hyJ i)).2.2.1
    show rowFraming D r (x i, 0) 2 = 0
    simp [rowFraming, chartRow, pathFactor, h3, cross_apply]
  refine ⟨m, ⟨pt, fr, fun i => (rowCovector D r (x i, 0) ez)⁻¹, fun i j h => hxinj ?_,
    fun i => hg.inside hI (hx0 i).1, fun i h => ?_, fun i => inv_ne_zero (hφ i)⟩, ?_, ?_⟩
  · exact toBox.injective (Prod.ext (congrArg (fun p : ℝ × ℝ => p.1) h :)
      (Prod.ext (congrArg (fun p : ℝ × ℝ => p.2) h :) ((hx0 i).2.trans (hx0 j).2.symm)))
  · refine hr.rowFraming_ne hg hI (hx0 i).1 0 ?_
    rw [hhor i, h, zero_smul, Prod.fst_zero, Prod.snd_zero]
    exact map_zero toBox.symm
  · intro y hy
    let z : EuclideanThree × ℝ := (toBox.symm ((toBox y.1).1, (toBox y.1).2.1, t₀), 0)
    have hz : height z.1 = t₀ := by rw [← toBox_snd_snd, toBox.apply_symm_apply]
    have hd : boxTotal D y = boxTotal D z :=
      (hdata y z hy (hz.symm ▸ htJ) (by simp [z, toBox]; rfl) (by simp [z, toBox]; rfl)).1
    have hiff : y ∈ chartFamily D σ.M ↔ z ∈ chartFamily D σ.M := by
      refine and_congr (by rw [hd]) (iff_of_true (hJ' hy) (hJ' (hz.symm ▸ htJ)))
    rw [hiff]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hx.symm.subset ⟨h, hz⟩
      refine ⟨i, toBox.injective ?_⟩
      rw [PointConfig.above, toBox.apply_symm_apply]
      simp only [pt, hi, toBox.apply_symm_apply]
      rfl
    · rintro ⟨i, hi⟩
      have hzx : z = (x i, 0) := by
        refine Prod.ext (toBox.injective ?_) rfl
        show toBox (toBox.symm _) = _
        rw [toBox.apply_symm_apply, hi, PointConfig.above, toBox.apply_symm_apply]
        exact Prod.ext rfl (Prod.ext rfl (hx0 i).2.symm)
      exact hzx ▸ (hx0 i).1
  · intro y hy hyh i hi
    obtain ⟨hd, hf⟩ := hdata y (x i, 0) hyh (hyJ i)
      (by rw [hi]; simp [PointConfig.above, pt, toBox]; rfl)
      (by rw [hi]; simp [PointConfig.above, pt, toBox]; rfl)
    have hrow : chartRow D r y = chartRow D r (x i, 0) := by
      funext j a
      simp only [chartRow, hd, hf]
    have hcov : rowCovector D r y = rowCovector D r (x i, 0) := by
      simp only [rowCovector, hrow]
    refine ⟨(((hg.isCurveFamily hI).eq_unitTangent (hr.orientsFibres hg hI) hy ?_ ?_)).symm, ?_⟩
    · intro c F hF
      rw [show (((rowCovector D r (x i, 0) ez)⁻¹ • ez, 0) : EuclideanThree × ℝ) =
        (rowCovector D r (x i, 0) ez)⁻¹ • (ez, 0) by simp, map_smul,
        htan y hy hyh c F hF, smul_zero]
    · rw [map_smul, hcov, smul_eq_mul, inv_mul_cancel₀ (hφ i)]
    · rw [← hhor i]
      simp only [rowFraming, hrow]

end IsNormalRows

end HigherFusion.Ribbon
