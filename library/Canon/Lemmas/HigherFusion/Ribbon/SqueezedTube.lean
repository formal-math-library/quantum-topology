/-
Tubes into the cell of one point, squeezed.
-/
import Canon.Lemmas.HigherFusion.Ribbon.SpreadTube

/-!
# Squeezing a tube into the cell of one point

For a smooth family of powers `c` in `[0, 1]` over the parameters, a tube into the cell of one
point is squeezed to the radius `2 ^ (-c)`: the normal coordinates are multiplied by `2 ^ c`, and
the height is moved by the share `c` of the way to `-2`.

## Main definitions

* `HigherFusion.squeezeMap`: the squeezed map.
* `HigherFusion.TubeMap.squeeze`: the squeezed tube.
-/

open scoped ContDiff Matrix Topology
open Set HigherBord

noncomputable section

namespace HigherFusion

variable {J : Cell}

/-- The squeezed map of a map into space. -/
def squeezeMap {l : ℕ} (c : ExtSimplex l → ℝ) (ψ : SpacePoint l → Fin 3 → ℝ) (x : SpacePoint l) :
    Fin 3 → ℝ :=
  ![Real.exp (c x.2 * Real.log 2) * ψ x 0, Real.exp (c x.2 * Real.log 2) * ψ x 1,
    (1 - c x.2) * ψ x 2 - 2 * c x.2]

/-- The points that a squeezed tube keeps. -/
def squeezeSet (f : TubeMap J pointCell) (c : ExtSimplex J.dim → ℝ) : Set (SpacePoint J.dim) :=
  {x ∈ f.U | ‖normalPart f x‖ < Real.exp (-(c x.2 * Real.log 2))}

namespace TubeMap

variable (f : TubeMap J pointCell) {c : ExtSimplex J.dim → ℝ}

/-- The squeezed set is open. -/
theorem isOpen_squeezeSet (hc : Continuous c) : IsOpen (squeezeSet f c) := by
  have h : ContinuousOn (fun x => ‖normalPart f x‖ - Real.exp (-(c x.2 * Real.log 2))) f.U :=
    (isSpreadTube_of_tubeMap f).continuousOn.norm.sub
      (Real.continuous_exp.comp_continuousOn
        (((hc.comp' continuous_snd).mul continuous_const).neg).continuousOn)
  convert h.isOpen_inter_preimage f.isOpen (isOpen_Iio (a := (0 : ℝ))) using 1
  ext x
  simp [squeezeSet]

/-- The derivative of the squeezed map. -/
theorem spaceJacobian_squeezeMap (hc : Continuous c) {x : SpacePoint J.dim}
    (hx : x ∈ squeezeSet f c) :
    spaceJacobian ((squeezeSet f c).indicator (squeezeMap c f.ψ)) x =
      Matrix.diagonal ![Real.exp (c x.2 * Real.log 2), Real.exp (c x.2 * Real.log 2), 1 - c x.2] *
        spaceJacobian f.ψ x := by
  let D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := LinearMap.toContinuousLinearMap (Matrix.toLin'
    (Matrix.diagonal ![Real.exp (c x.2 * Real.log 2), Real.exp (c x.2 * Real.log 2), 1 - c x.2]))
  have he : (fun y => (squeezeSet f c).indicator (squeezeMap c f.ψ) (y, x.2)) =ᶠ[𝓝 x.1]
      fun y => D (f.ψ (y, x.2)) + ![0, 0, -(2 * c x.2)] := by
    refine Filter.eventually_of_mem (((f.isOpen_squeezeSet hc).preimage
      (continuous_id.prodMk continuous_const)).mem_nhds
      (show (x.1, x.2) ∈ squeezeSet f c from hx)) fun y hy => ?_
    refine (indicator_of_mem (s := squeezeSet f c) hy _).trans (funext fun i => ?_)
    fin_cases i <;> simp [D, squeezeMap, Matrix.mulVec_diagonal]
    ring
  have hd := ((D.hasFDerivAt (x := f.ψ (x.1, x.2))).comp x.1
    (f.differentiableAt_slice (hx.1)).hasFDerivAt).add_const ![0, 0, -(2 * c x.2)]
  rw [spaceJacobian, (hd.congr_of_eventuallyEq he).fderiv]
  ext i j
  simp [D, spaceJacobian, LinearMap.toMatrix'_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.mulVec_diagonal]

/-- The squeezed map satisfies the conditions on a tube. -/
theorem isTubeMap_squeeze (hc : ∀ s, c s ∈ Icc (0 : ℝ) 1)
    (hs : ContDiff ℝ ∞ fun v : Fin (J.dim + 1) → ℝ => c (retractToSimplex v)) :
    IsTubeMap J pointCell (OrderHom.const _ 0) (squeezeSet f c)
      ((squeezeSet f c).indicator (squeezeMap c f.ψ)) := by
  have hcont : Continuous c := (hs.continuous.comp' continuous_subtype_val).congr
    fun s => congrArg c (retractToSimplex_val s)
  have hk : ∀ x : SpacePoint J.dim, 0 < Real.exp (c x.2 * Real.log 2) := fun x => Real.exp_pos _
  have hrow : ∀ x ∈ squeezeSet f c, ∀ v,
      spaceJacobian ((squeezeSet f c).indicator (squeezeMap c f.ψ)) x *ᵥ v =
        fun i => ![Real.exp (c x.2 * Real.log 2), Real.exp (c x.2 * Real.log 2), 1 - c x.2] i *
          (spaceJacobian f.ψ x *ᵥ v) i := fun x hx v => by
    rw [f.spaceJacobian_squeezeMap hcont hx, ← Matrix.mulVec_mulVec]
    exact funext fun i => Matrix.mulVec_diagonal _ _ i
  have hmem : ∀ x ∈ squeezeSet f c,
      ((squeezeSet f c).indicator (squeezeMap c f.ψ) x,
        ExtSimplex.map (OrderHom.const _ (0 : Fin (pointCell.dim + 1))) x.2) ∈
          pointCell.tubeSpace := fun x hx => by
    obtain ⟨-, -, h2, h3⟩ := mem_tubeSpace_pointCell.1 (f.mapsTo x hx.1)
    have hn := (pi_norm_lt_iff (Real.exp_pos _)).1 hx.2
    have hb : ∀ i : Fin 2, |Real.exp (c x.2 * Real.log 2) * f.ψ x i.castSucc| < 1 := fun i => by
      have := hn i
      rw [Real.norm_eq_abs, Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)] at this
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact this
    rw [indicator_of_mem hx]
    exact mem_tubeSpace_pointCell.2 ⟨by simpa [squeezeMap] using hb 0,
      by simpa [squeezeMap] using hb 1,
      by simp [squeezeMap]; nlinarith [(hc x.2).1, (hc x.2).2],
      by simp [squeezeMap]; nlinarith [(hc x.2).1, (hc x.2).2]⟩
  have hslab : ∀ {x}, x ∈ squeezeSet f c → pointCell.InSlab 2
      ((squeezeSet f c).indicator (squeezeMap c f.ψ) x,
        ExtSimplex.map (OrderHom.const _ (0 : Fin (pointCell.dim + 1))) x.2) := fun {x} hx => by
    obtain ⟨-, -, h2, h3⟩ := mem_tubeSpace_pointCell.1 (hmem x hx)
    refine ⟨0, ?_, ?_⟩
    · change 4 * ((0 : ℕ) : ℝ) - 3 ≤ _
      norm_num
      linarith
    · change _ ≤ 4 * ((0 : ℕ) : ℝ) - 1
      norm_num
      linarith
  have hscale : ∀ {x}, x ∈ squeezeSet f c → ∀ {v} {w : Fin 3 → ℝ},
      (spaceJacobian f.ψ x *ᵥ v) 0 = w 0 / Real.exp (c x.2 * Real.log 2) →
      (spaceJacobian f.ψ x *ᵥ v) 1 = w 1 / Real.exp (c x.2 * Real.log 2) →
        (spaceJacobian ((squeezeSet f c).indicator (squeezeMap c f.ψ)) x *ᵥ v) 0 = w 0 ∧
          (spaceJacobian ((squeezeSet f c).indicator (squeezeMap c f.ψ)) x *ᵥ v) 1 = w 1 :=
    fun {x} hx {v w} h0 h1 => by
      rw [hrow x hx v]
      simp [h0, h1, mul_div_cancel₀ _ (hk x).ne']
  dsimp only [IsTubeMap]
  refine ⟨f.isOpen_squeezeSet hcont, fun x hx => f.subset hx.1,
    fun x hx => indicator_of_notMem hx _, hmem, ?smooth, fun x hx w => ?sub, fun x hx => ?det,
    fun x hx hd => ⟨hslab hx, fun v => ?sing⟩,
    fun x hx hJ => ⟨hslab hx, fun v hv => ?cut, fun w => ?cut'⟩, ?bounded, ?proper⟩
  case smooth =>
    have hcv : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
        c (spaceRetract v).2 := hs.comp contDiff_snd
    have hψ := f.smooth.mono fun v (hv : v ∈ spaceRetract ⁻¹' squeezeSet f c) => hv.1
    refine (contDiffOn_pi.2 fun i => ?_ : ContDiffOn ℝ ∞
      (fun v => squeezeMap c f.ψ (spaceRetract v))
      (spaceRetract ⁻¹' squeezeSet f c)).congr fun v hv =>
        indicator_of_mem (s := squeezeSet f c) hv _
    have hi := fun i : Fin 3 => contDiffOn_pi.1 hψ i
    fin_cases i
    · exact (((hcv.mul contDiff_const).exp).contDiffOn.mul (hi 0) :)
    · exact (((hcv.mul contDiff_const).exp).contDiffOn.mul (hi 1) :)
    · exact (((contDiff_const.sub hcv).contDiffOn.mul (hi 2)).sub
        (contDiff_const.mul hcv).contDiffOn :)
  case sub =>
    obtain ⟨v, h0, h1⟩ := f.submersion x hx.1
      ![w 0 / Real.exp (c x.2 * Real.log 2), w 1 / Real.exp (c x.2 * Real.log 2), 0]
    exact ⟨v, hscale hx h0 h1⟩
  case det =>
    rw [f.spaceJacobian_squeezeMap hcont hx, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by
      fin_cases i <;> simp [(hk x).le, sub_nonneg.2 (hc x.2).2]) (f.det_nonneg x hx.1)
  case sing =>
    rw [f.spaceJacobian_squeezeMap hcont hx, Matrix.det_mul, Matrix.det_diagonal,
      mul_eq_zero] at hd
    rw [hrow x hx v]
    rcases hd with hd | hd
    · rw [Fin.prod_univ_three] at hd
      simp [(hk x).ne'] at hd
      simp [hd]
    · simp [(f.singular x hx.1 hd).2 v]
  case cut =>
    rw [hrow x hx v]
    simp [(f.cut x hx.1 hJ).2.1 v hv]
  case cut' =>
    obtain ⟨v, hv, h0, h1⟩ := (f.cut x hx.1 hJ).2.2
      ![w 0 / Real.exp (c x.2 * Real.log 2), w 1 / Real.exp (c x.2 * Real.log 2), 0]
    exact ⟨v, hv, hscale hx h0 h1⟩
  case bounded =>
    intro L hL hLc
    obtain ⟨L', hL', hLc', h'⟩ := f.bounded L hL hLc
    let g : SpacePoint pointCell.dim × ℝ × (Fin 2 → ℝ) → SpacePoint pointCell.dim := fun z =>
      (![z.2.2 0, z.2.2 1, (1 - z.2.1) * z.1.1 2 - 2 * z.2.1], z.1.2)
    refine ⟨g '' (L' ×ˢ (Icc 0 1 ×ˢ Metric.closedBall 0 1)), ?_,
      (hLc'.prod (isCompact_Icc.prod (isCompact_closedBall _ _))).image ?_, fun x hx hxL => ?_⟩
    · rintro _ ⟨⟨l, t, u⟩, ⟨hl, ht, hu⟩, rfl⟩ i
      have hu' : ∀ i : Fin 2, |u i| ≤ 1 := fun i => (Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm u i).trans (mem_closedBall_zero_iff.1 hu))
      have hl2 : 4 * ((0 : ℕ) : ℝ) - 3 < l.1 2 ∧ l.1 2 < 4 * ((0 : ℕ) : ℝ) - 1 := hL' hl 2
      have h0 := abs_le.1 (hu' 0)
      have h1 := abs_le.1 (hu' 1)
      norm_num at hl2
      fin_cases i
      · change 4 * ((0 : ℕ) : ℝ) - 3 < u 0 ∧ u 0 < 4 * ((1 : ℕ) : ℝ) - 1
        norm_num
        constructor <;> linarith
      · change 4 * ((0 : ℕ) : ℝ) - 3 < u 1 ∧ u 1 < 4 * ((1 : ℕ) : ℝ) - 1
        norm_num
        constructor <;> linarith
      · change 4 * ((0 : ℕ) : ℝ) - 3 < (1 - t) * l.1 2 - 2 * t ∧
          (1 - t) * l.1 2 - 2 * t < 4 * ((0 : ℕ) : ℝ) - 1
        norm_num
        constructor <;> nlinarith [ht.1, ht.2]
    · refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_snd.comp continuous_fst)
      fin_cases i <;> simp <;> fun_prop
    · obtain ⟨ha, hb, -, -⟩ := mem_tubeSpace_pointCell.1 (hmem x hx)
      rw [indicator_of_mem hx] at ha hb ⊢
      refine ⟨((f.ψ x, ExtSimplex.map f.param x.2), c x.2, ![squeezeMap c f.ψ x 0,
        squeezeMap c f.ψ x 1]), ⟨h' x hx.1 hxL, hc x.2, mem_closedBall_zero_iff.2
          ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)⟩, Prod.ext ?_ ?_⟩
      · fin_cases i
        · simpa using ha.le
        · simpa using hb.le
      · funext i
        fin_cases i <;> simp [g, squeezeMap]
      · exact Subsingleton.elim (α := ExtSimplex 0) _ _
  case proper =>
    intro L hL hLc W hW hWc
    obtain ⟨L', hL', hLc', h'⟩ := f.bounded L hL hLc
    obtain ⟨r, hr1, hr⟩ : ∃ r < (1 : ℝ), ∀ y ∈ W, ∀ i : Fin 2, |y.1 i.castSucc| ≤ r := by
      rcases W.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, fun _ h => h.elim⟩
      · obtain ⟨y, hy, hmax⟩ := hWc.exists_isMaxOn hne (f := fun y : SpacePoint pointCell.dim =>
          max |y.1 0| |y.1 1|) (by fun_prop)
        obtain ⟨h0, h1, -, -⟩ := mem_tubeSpace_pointCell.1 (hW hy)
        refine ⟨max |y.1 0| |y.1 1|, max_lt h0 h1, fun z hz i => ?_⟩
        refine le_trans ?_ (hmax hz)
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
    let g : SpacePoint pointCell.dim × (Fin 2 → ℝ) → SpacePoint pointCell.dim := fun z =>
      (![z.2 0, z.2 1, z.1.1 2], z.1.2)
    let W' := g '' (L' ×ˢ {u | ∀ i, |u i| ≤ r})
    have hW'c : IsCompact W' := by
      refine (hLc'.prod ?_).image ?_
      · convert isCompact_Icc (a := fun _ : Fin 2 => -r) (b := fun _ => r) using 1
        ext u
        simp [abs_le, Pi.le_def, forall_and]
      · refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_snd.comp continuous_fst)
        fin_cases i <;> simp <;> fun_prop
    have hW' : W' ⊆ pointCell.tubeSpace := by
      rintro _ ⟨⟨l, u⟩, ⟨hl, hu⟩, rfl⟩
      have hl2 : 4 * ((0 : ℕ) : ℝ) - 3 < l.1 2 ∧ l.1 2 < 4 * ((0 : ℕ) : ℝ) - 1 := hL' hl 2
      norm_num at hl2
      exact mem_tubeSpace_pointCell.2 ⟨(hu 0).trans_lt hr1, (hu 1).trans_lt hr1,
        by simpa [g] using hl2.1, by simpa [g] using hl2.2⟩
    have hK := f.proper L hL hLc W' hW' hW'c
    let G : SpacePoint J.dim → SpacePoint pointCell.dim := fun x =>
      (squeezeMap c f.ψ x, ExtSimplex.map (OrderHom.const _ 0) x.2)
    have hGc : ContinuousOn G f.U := by
      have hψ : ContinuousOn (fun x => f.ψ x) f.U := continuousOn_of_contDiffOn f.smooth
      have hi : ∀ i : Fin 3, ContinuousOn (fun x => f.ψ x i) f.U := fun i =>
        (continuous_apply i).comp_continuousOn hψ
      have hcx : Continuous fun x : SpacePoint J.dim => c x.2 := hcont.comp' continuous_snd
      refine ContinuousOn.prodMk (continuousOn_pi.2 fun i => ?_)
        ((ExtSimplex.continuous_map _).comp' continuous_snd).continuousOn
      fin_cases i
      · exact ((hcx.mul continuous_const).rexp.continuousOn.mul (hi 0) :)
      · exact ((hcx.mul continuous_const).rexp.continuousOn.mul (hi 1) :)
      · exact (((continuous_const.sub hcx).continuousOn.mul (hi 2)).sub
          (continuous_const.mul hcx).continuousOn :)
    have hclosed : IsCompact ({x ∈ f.U | x ∈ L ∧ (f.ψ x, ExtSimplex.map f.param x.2) ∈ W'} ∩
        G ⁻¹' W) :=
      hK.of_isClosed_subset ((hGc.mono fun x hx => hx.1).preimage_isClosed_of_isClosed hK.isClosed
        hWc.isClosed) inter_subset_left
    convert hclosed using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      rw [indicator_of_mem hx] at hxW
      refine ⟨⟨hx.1, hxL, ((f.ψ x, ExtSimplex.map f.param x.2), fun i : Fin 2 => f.ψ x i.castSucc),
        ⟨h' x hx.1 hxL, fun i => ?_⟩, Prod.ext (funext fun i => ?_) rfl⟩, hxW⟩
      · refine le_trans ?_ (hr _ hxW i)
        have h1 : 1 ≤ Real.exp (c x.2 * Real.log 2) :=
          Real.one_le_exp (mul_nonneg (hc x.2).1 (Real.log_nonneg one_le_two))
        fin_cases i <;> simp [squeezeMap, abs_mul] <;>
          exact le_mul_of_one_le_left (abs_nonneg _) h1
      · fin_cases i <;> rfl
    · rintro ⟨⟨hxU, hxL, -⟩, hxW⟩
      have hx : x ∈ squeezeSet f c := by
        refine ⟨hxU, (pi_norm_lt_iff (Real.exp_pos _)).2 fun i => ?_⟩
        have := (hr _ hxW i).trans_lt hr1
        rw [Real.exp_neg, Real.norm_eq_abs, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
        fin_cases i <;> simpa [G, squeezeMap, abs_mul, mul_comm, normalPart] using this
      exact ⟨hx, hxL, by rw [indicator_of_mem hx]; exact hxW⟩

/-- The squeezed tube. -/
def squeeze (hc : ∀ s, c s ∈ Icc (0 : ℝ) 1)
    (hs : ContDiff ℝ ∞ fun v : Fin (J.dim + 1) → ℝ => c (retractToSimplex v)) :
    TubeMap J pointCell :=
  ⟨(OrderHom.const _ 0, squeezeSet f c, (squeezeSet f c).indicator (squeezeMap c f.ψ)),
    f.isTubeMap_squeeze hc hs⟩

end TubeMap

end HigherFusion

end
