/-
Polar charts along the strands of a smooth string link.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.LinkHomotopy.Config
import Canon.Lemmas.LinkHomotopy.Parallel.Chart
import Canon.Lemmas.LinkHomotopy.Parallel.MonotoneInverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Polar charts along a smooth string link

Near an interior point a strand is a graph over its tangent line.  Near an end it meets every
small half sphere about the end once, and a Möbius map of the disc moves that point to the
centre.  So every point of a strand has arbitrarily small polar charts of the complement, with
circles arbitrarily close to the nearby points of the strand.

## Main results

* `LinkHomotopy.exists_interiorChart`, `LinkHomotopy.exists_endChart`.
* `LinkHomotopy.exists_strandChart`: charts at every point of every strand.
-/

open Set Metric Filter
open scoped Topology unitInterval ComplexConjugate ContDiff
open DiscStringLink (cylinder complement IsSmoothStringLink)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ}

/-- Linear coordinates in which a nonzero vector points along the first axis. -/
theorem exists_axisCoords {T : ℂ × ℝ} (hT : T ≠ 0) :
    ∃ e : (ℂ × ℝ) ≃L[ℝ] (ℝ × ℂ), e T = (1, 0) := by
  rcases eq_or_ne T.2 0 with h | h
  · have h1 : T.1 ≠ 0 := fun e => hT (Prod.ext e h)
    let e : (ℂ × ℝ) ≃ₗ[ℝ] (ℝ × ℂ) :=
      { toFun := fun x => ((x.1 / T.1).re, ⟨(x.1 / T.1).im, x.2⟩)
        invFun := fun z => ((⟨z.1, z.2.re⟩ : ℂ) * T.1, z.2.im)
        map_add' := fun x y => Prod.ext (by simp [add_div])
          (Complex.ext (by simp [add_div]) (by simp))
        map_smul' := fun r x => Prod.ext (by simp [Complex.real_smul, mul_div_assoc])
          (Complex.ext (by simp [Complex.real_smul, mul_div_assoc]) (by simp [Complex.real_smul]))
        left_inv := fun x => Prod.ext (by simp [Complex.eta, div_mul_cancel₀ _ h1]) rfl
        right_inv := fun z => by simp [mul_div_assoc, div_self h1] }
    exact ⟨e.toContinuousLinearEquiv, Prod.ext (by simp [e, div_self h1])
      (Complex.ext (by simp [e, div_self h1]) (by simp [e, h]))⟩
  · let e : (ℂ × ℝ) ≃ₗ[ℝ] (ℝ × ℂ) :=
      { toFun := fun x => (x.2 / T.2, x.1 - (x.2 / T.2) • T.1)
        invFun := fun z => (z.2 + z.1 • T.1, z.1 * T.2)
        map_add' := fun x y => Prod.ext (by simp [add_div]) (by simp [add_div, add_smul]; abel)
        map_smul' := fun r x => Prod.ext (by simp [mul_div_assoc])
          (by simp [mul_div_assoc, smul_sub, mul_assoc])
        left_inv := fun x => Prod.ext (by simp) (by simp [div_mul_cancel₀ _ h])
        right_inv := fun z => by simp [mul_div_assoc, div_self h] }
    exact ⟨e.toContinuousLinearEquiv, Prod.ext (by simp [e, div_self h])
      (by simp [e, div_self h, Complex.ofReal_ne_zero.2 h])⟩

/-- Near a point of a strand there is nothing else of the link than nearby points of the
strand. -/
theorem exists_ball_inter_subset (hL : IsSmoothStringLink p L) (i : Fin n) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) {V : Set ℝ} (hV : V ∈ 𝓝 s₀) :
    ∃ ε > 0, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, dist (L j s) (L i s₀) < ε → j = i ∧ s ∈ V := by
  classical
  obtain ⟨O, hOV, hO, hsO⟩ := _root_.mem_nhds_iff.1 hV
  let R : Set (ℂ × ℝ) := ⋃ j, L j '' (Icc (0 : ℝ) 1 \ if j = i then O else ∅)
  have hR : IsCompact R := isCompact_iUnion fun j => by
    refine (isCompact_Icc.diff ?_).image_of_continuousOn ((hL.1 j).continuousOn.mono sdiff_subset)
    split_ifs
    · exact hO
    · exact isOpen_empty
  have hnot : L i s₀ ∉ R := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨s, ⟨hs, hsn⟩, e⟩ := hj
    obtain ⟨rfl, rfl⟩ := hL.2.2.2.2 j i s hs s₀ hs₀ e
    rw [if_pos rfl] at hsn
    exact hsn hsO
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hR.isClosed.isOpen_compl _ hnot
  refine ⟨ε, hε, fun j s hs hd => ?_⟩
  have h := hball hd
  simp only [R, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and] at h
  by_contra hc
  refine h j s ⟨hs, ?_⟩ rfl
  split_ifs with hj
  · exact fun ho => hc ⟨hj, hOV ho⟩
  · exact notMem_empty s

/-- An interior point of a strand has arbitrarily small charts. -/
theorem exists_interiorChart (hL : IsSmoothStringLink p L) (i : Fin n) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : PolarChart (complement L), K.W ⊆ ball (L i s₀) ε ∧ K.W ∈ 𝓝 (L i s₀) ∧
      (∃ τ r, (τ, r, (0 : ℝ)) ∈ K.dom) ∧
      ∀ᶠ s in 𝓝 s₀, ∀ U ∈ 𝓝 (L i s), ∃ τ r, ∃ h : (τ, r, (0 : ℝ)) ∈ K.dom,
        ∀ t, K.circle h t ∈ U := by
  obtain ⟨hsm, hder, -, hint, hinj⟩ := id hL
  set T := derivWithin (L i) (Icc 0 1) s₀
  obtain ⟨e, he⟩ := exists_axisCoords (hder i s₀ (Ioo_subset_Icc_self hs₀))
  let ℓ : (ℂ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℂ).comp e.toContinuousLinearMap
  have hdc : ContinuousOn (fun s => ℓ (derivWithin (L i) (Icc 0 1) s)) (Icc 0 1) :=
    ℓ.continuous.comp_continuousOn
      ((hsm i).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  have hpos : ∀ᶠ s in 𝓝 s₀, 0 < ℓ (derivWithin (L i) (Icc 0 1) s) := by
    refine (hdc.continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)).eventually (eventually_gt_nhds ?_)
    show 0 < (e T).1
    rw [he]; exact one_pos
  obtain ⟨η, hη, hηd⟩ := Metric.eventually_nhds_iff.1
    (hpos.and (Ioo_mem_nhds hs₀.1 hs₀.2))
  set a := s₀ - η / 2 with ha
  set b := s₀ + η / 2 with hb
  have hab : ∀ s ∈ Icc a b, 0 < ℓ (derivWithin (L i) (Icc 0 1) s) ∧ s ∈ Ioo (0 : ℝ) 1 :=
    fun s hs => hηd (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  let f : ℝ → ℝ := fun s => ℓ (L i s)
  have hfc : ContinuousOn f (Icc a b) :=
    ℓ.continuous.comp_continuousOn ((hsm i).continuousOn.mono fun s hs =>
      Ioo_subset_Icc_self (hab s hs).2)
  have hfm : StrictMonoOn f (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hfc
      (f' := fun s => ℓ (derivWithin (L i) (Icc 0 1) s)) (fun s hs => ?_)
      fun s hs => (hab s (interior_subset hs)).1
    have hs' := (hab s (interior_subset hs)).2
    have hd := (((hsm i).differentiableOn (by simp)) s (Ioo_subset_Icc_self hs')).hasDerivWithinAt
    exact (ℓ.hasFDerivAt.comp_hasDerivAt s
      (hd.hasDerivAt (Icc_mem_nhds hs'.1 hs'.2))).hasDerivWithinAt
  obtain ⟨ν, hνc, hνab, hνl, hνr⟩ := exists_monotone_inverse (by linarith) hfc hfm
  have hgc : Continuous fun τ => L i (ν τ) :=
    (hsm i).continuousOn.comp_continuous hνc fun τ => Ioo_subset_Icc_self (hab _ (hνab τ)).2
  let Y : ℝ → ℂ := fun τ => (e (L i (ν τ))).2
  have hY : Continuous Y := continuous_snd.comp (e.continuous.comp hgc)
  let param : ℝ × ℂ → ℂ × ℝ := fun z => e.symm (z.1, Y z.1 + z.2)
  let coord : ℂ × ℝ → ℝ × ℂ := fun x => ((e x).1, (e x).2 - Y (e x).1)
  have hparam : Continuous param := e.symm.continuous.comp (by fun_prop)
  have hcoord : Continuous coord := by fun_prop
  have hpc : ∀ x, param (coord x) = x := fun x => by simp [param, coord]
  have hcp : ∀ z, coord (param z) = z := fun z => by simp [param, coord]
  have hcL : ∀ s ∈ Icc a b, coord (L i s) = (f s, 0) := fun s hs => by
    have : ν ((e (L i s)).1) = s := hνl s hs
    simp [coord, Y, this, f, ℓ]
  have hs₀ab : s₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨ε₁, hε₁, hsep⟩ := exists_ball_inter_subset hL i (Ioo_subset_Icc_self hs₀)
    (V := Ioo a b) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 isOpen_innerCylinder _ (hint i s₀ hs₀)
  set ε' := min ε (min ε₁ ε₂)
  have hε' : 0 < ε' := lt_min hε (lt_min hε₁ hε₂)
  have hev : ∀ᶠ z in 𝓝 (f s₀, (0 : ℂ)), dist (param z) (L i s₀) < ε' ∧ z.1 ∈ Ioo (f a) (f b) := by
    refine ((hparam.tendsto' _ _ ?_).eventually (Metric.ball_mem_nhds _ hε')).and ?_
    · rw [← hcL s₀ hs₀ab, hpc]
    · exact continuous_fst.continuousAt.eventually (Ioo_mem_nhds
        (hfm (left_mem_Icc.2 (by linarith)) hs₀ab (by linarith))
        (hfm hs₀ab (right_mem_Icc.2 (by linarith)) (by linarith)))
  obtain ⟨δ, hδ, hδd⟩ := Metric.eventually_nhds_iff.1 hev
  let W : Set (ℂ × ℝ) := coord ⁻¹' (ball (f s₀, 0) δ)
  have hW : ∀ x ∈ W, dist x (L i s₀) < ε' := fun x hx => by
    have := (hδd (mem_ball.1 hx)).1
    rwa [hpc] at this
  have hWC : ∀ x ∈ W, x ∈ complement L ↔ (coord x).2 ≠ 0 := by
    intro x hx
    constructor
    · intro hC h0
      have h1 := (hδd (mem_ball.1 hx)).2
      refine hC.2 (mem_iUnion.2 ⟨i, ν (coord x).1, Ioo_subset_Icc_self (hab _ (hνab _)).2, ?_⟩)
      rw [← hpc (L i (ν _)), hcL _ (hνab _), hνr _ (Ioo_subset_Icc_self h1), ← hpc x]
      exact congrArg param (Prod.ext (by simp [hpc]) (by simp [h0]))
    · intro h0
      refine ⟨innerCylinder_subset (hball ((hW x hx).trans_le
        ((min_le_right _ _).trans (min_le_right _ _)))), fun hX => h0 ?_⟩
      obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hX
      obtain ⟨rfl, hsab⟩ := hsep j s hs ((hW _ hx).trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))
      rw [hcL s (Ioo_subset_Icc_self hsab)]
  have hball' : ∀ z : ℝ × ℂ, z ∈ ball (f s₀, (0 : ℂ)) δ ↔
      z.1 ∈ ball (f s₀) δ ∧ ‖z.2‖ < δ := fun z => by
    rw [← ball_prod_same, mem_prod, mem_ball_zero_iff]
  let K : PolarChart (complement L) :=
    { W := W
      levels := ball (f s₀) δ
      radii := Ioo 0 δ
      param := param
      coord := coord
      convex_levels := convex_ball _ _
      convex_radii := convex_Ioo _ _
      radii_pos := fun r hr => hr.1
      continuousOn_param := hparam.continuousOn
      mapsTo_param := fun z hz => by
        have hzW : param z ∈ W := by
          show coord (param z) ∈ ball (f s₀, (0 : ℂ)) δ
          rw [hcp]; exact (hball' z).2 ⟨hz.1, hz.2.2⟩
        refine ⟨hzW, (hWC _ hzW).2 ?_⟩
        rw [hcp]; exact norm_pos_iff.1 hz.2.1
      continuousOn_coord := hcoord.continuousOn
      mapsTo_coord := fun x hx => by
        have h := (hball' _).1 hx.1
        exact ⟨h.1, norm_pos_iff.2 ((hWC x hx.1).1 hx.2), h.2⟩
      param_coord := fun x _ => hpc x }
  refine ⟨K, fun x hx => (hW x hx).trans_le (min_le_left _ _), ?_,
    ⟨f s₀, δ / 2, mem_ball_self hδ, ⟨half_pos hδ, half_lt_self hδ⟩, mem_univ _⟩, ?_⟩
  · refine (isOpen_ball.preimage hcoord).mem_nhds ?_
    show coord (L i s₀) ∈ ball (f s₀, (0 : ℂ)) δ
    rw [hcL s₀ hs₀ab]; exact mem_ball_self hδ
  · have hfs : ContinuousAt f s₀ := hfc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [hfs.eventually (Metric.ball_mem_nhds _ hδ),
      Ioo_mem_nhds (show a < s₀ by linarith) (show s₀ < b by linarith)] with s hs hsab U hU
    have hp0 : param (f s, 0) = L i s := by
      rw [← hcL s (Ioo_subset_Icc_self hsab), hpc]
    have hU' : param ⁻¹' U ∈ 𝓝 (f s, (0 : ℂ)) := hparam.continuousAt (hp0.symm ▸ hU)
    obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 hU'
    have hr : 0 < min r₀ δ / 2 := half_pos (lt_min hr₀ hδ)
    refine ⟨f s, min r₀ δ / 2, ⟨hs, ⟨hr, by linarith [min_le_right r₀ δ, lt_min hr₀ hδ]⟩,
      mem_univ _⟩, fun t => ?_⟩
    obtain ⟨w, hw, e'⟩ := K.circle_mem (τ := f s) _ t
    refine Set.mem_of_eq_of_mem e' (hsub ?_)
    rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, hw]
    exact max_lt hr₀ (by linarith [min_le_left r₀ δ, lt_min hr₀ hδ])

/-- The Euclidean distance of a point of space to a point of the bottom plane. -/
def endRadius (q : ℂ) (x : ℂ × ℝ) : ℝ :=
  Real.sqrt (Complex.normSq (x.1 - q) + x.2 ^ 2)

/-- The radius is continuous. -/
theorem continuous_endRadius (q : ℂ) : Continuous (endRadius q) :=
  ((Complex.continuous_normSq.comp (continuous_fst.sub continuous_const)).add
    (continuous_snd.pow 2)).sqrt

/-- The square of the radius. -/
theorem sq_endRadius (q : ℂ) (x : ℂ × ℝ) :
    endRadius q x ^ 2 = Complex.normSq (x.1 - q) + x.2 ^ 2 :=
  Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _))

/-- The radius bounds the distance. -/
theorem dist_le_endRadius (q : ℂ) (x : ℂ × ℝ) : dist x (q, 0) ≤ endRadius q x := by
  have h := sq_endRadius q x
  have h0 : 0 ≤ endRadius q x := Real.sqrt_nonneg _
  rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq, sub_zero]
  refine max_le (abs_le_of_sq_le_sq' ?_ h0).2 (abs_le.2 (abs_le_of_sq_le_sq' ?_ h0))
  · rw [← Complex.normSq_eq_norm_sq]; nlinarith [sq_nonneg x.2]
  · nlinarith [Complex.normSq_nonneg (x.1 - q)]

/-- The radius grows along the beginning of a strand. -/
theorem exists_strictMonoOn_endRadius (hL : IsSmoothStringLink p L) (i : Fin n) :
    ∃ η ∈ Ioo (0 : ℝ) 1, StrictMonoOn (fun s => endRadius (p i) (L i s)) (Icc 0 η) := by
  obtain ⟨hsm, hder, hends, -, -⟩ := hL
  set f := L i
  set D := fun s => derivWithin f (Icc 0 1) s
  have h0 : f 0 = (p i, 0) := (hends i).1
  let B : ℂ × ℝ → ℂ × ℝ → ℝ := fun x y => x.1.re * y.1.re + x.1.im * y.1.im + x.2 * y.2
  have hB : 0 < B (D 0) (D 0) := by
    have hne : D 0 ≠ 0 := hder i 0 (left_mem_Icc.2 zero_le_one)
    rcases eq_or_ne (D 0).1 0 with h | h
    · have : (D 0).2 ≠ 0 := fun h' => hne (Prod.ext h h')
      simp only [B, h, Complex.zero_re, Complex.zero_im]
      nlinarith [mul_self_pos.2 this]
    · have := Complex.normSq_pos.2 h
      rw [Complex.normSq_apply] at this
      simp only [B]
      nlinarith [mul_self_nonneg (D 0).2]
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (D s) (Icc 0 1) s := fun s hs =>
    (((hsm i).differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Icc_mem_nhdsGT_of_mem (left_mem_Ico.2 zero_lt_one)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2 hnhds)
  have hslope : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 (D 0)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
      ((hd 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin hnhds)
  have hDc : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (D 0)) :=
    (((hsm i).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)) 0
      (left_mem_Icc.2 zero_le_one)).mono_left hle
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < B (slope f 0 s) (D s) :=
    ((show Continuous fun z : (ℂ × ℝ) × (ℂ × ℝ) => B z.1 z.2 by fun_prop).tendsto
      (D 0, D 0)).comp (hslope.prodMk_nhds hDc) |>.eventually (eventually_gt_nhds hB)
  obtain ⟨η, hη, hηd⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hev.and (Ioo_mem_nhdsGT zero_lt_one))
  have hη1 : η / 2 < 1 := (hηd ⟨half_pos hη, half_lt_self hη⟩).2.2
  refine ⟨η / 2, ⟨half_pos hη, hη1⟩, ?_⟩
  have hsub : Icc 0 (η / 2) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hη1.le
  let Q : ℝ → ℝ := fun s =>
    (((f s).1.re - (p i).re) ^ 2 + ((f s).1.im - (p i).im) ^ 2) + (f s).2 ^ 2
  have hQeq : ∀ s, endRadius (p i) (f s) = Real.sqrt (Q s) := fun s => by
    simp only [endRadius, Q, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]
  have hQm : StrictMonoOn Q (Icc 0 (η / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (ContinuousOn.mono (s := Icc (0 : ℝ) 1) (by
        have := (hsm i).continuousOn
        fun_prop) hsub) (f' := fun s => 2 * s * B (slope f 0 s) (D s)) (fun s hs => ?_)
      fun s hs => ?_
    · rw [interior_Icc] at hs
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hη1⟩
      have hd' := (hd s (Ioo_subset_Icc_self hs1)).hasDerivAt (Icc_mem_nhds hs1.1 hs1.2)
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hd')
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hd')
      have hh := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt s hd'
      refine ((((hre.sub_const (p i).re).pow 2).add ((him.sub_const (p i).im).pow 2)).add
        (hh.pow 2)).hasDerivWithinAt.congr_deriv ?_
      simp only [B, slope, vsub_eq_sub, h0, sub_zero, Function.comp_apply, Prod.smul_fst,
        Prod.smul_snd, Complex.smul_re, Complex.smul_im, Prod.fst_sub, Prod.snd_sub,
        Complex.sub_re, Complex.sub_im, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply]
      field_simp
      rw [mul_div_cancel_right₀ _ hs.1.ne']
    · rw [interior_Icc] at hs
      exact mul_pos (mul_pos two_pos hs.1) (hηd ⟨hs.1, hs.2.trans (half_lt_self hη)⟩).1
  intro s hs t ht hst
  show endRadius (p i) (f s) < endRadius (p i) (f t)
  rw [hQeq, hQeq]
  exact Real.sqrt_lt_sqrt (by positivity) (hQm hs ht hst)

/-- The Möbius map of the disc that moves the centre to `z`. -/
def discShift (z w : ℂ) : ℂ :=
  (w + z) / (1 + conj z * w)

/-- The shift is defined on the closed disc. -/
theorem one_add_conj_mul_ne_zero {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj z * w ≠ 0 := fun h => by
  have : ‖conj z * w‖ = 1 := by
    rw [show conj z * w = -1 by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at this
  nlinarith [norm_nonneg z, norm_nonneg w]

/-- The shift preserves the closed disc. -/
theorem norm_discShift_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) : ‖discShift z w‖ ≤ 1 := by
  rw [discShift, norm_div, div_le_one (norm_pos_iff.2 (one_add_conj_mul_ne_zero hz hw))]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have e : Complex.normSq (1 + conj z * w) - Complex.normSq (w + z) =
      (1 - Complex.normSq w) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have h1 : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have h2 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The opposite shift is the inverse. -/
theorem discShift_neg {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) :
    discShift z (discShift (-z) w) = w := by
  have h1 := one_add_conj_mul_ne_zero (z := -z) (by rwa [norm_neg]) hw
  have h2 : 1 - conj z * z ≠ 0 := sub_ne_zero.2 fun e => by
    have : ‖conj z * z‖ = 1 := by rw [← e, norm_one]
    rw [norm_mul, Complex.norm_conj] at this
    nlinarith [norm_nonneg z]
  rw [map_neg, neg_mul] at h1
  simp only [discShift, map_neg, neg_mul]
  rw [div_add' _ _ _ h1, mul_div_assoc', one_add_div h1, div_div_div_cancel_right₀ h1,
    div_eq_iff (by
      rw [show 1 + -(conj z * w) + conj z * (w + -z) = 1 - conj z * z by ring]; exact h2)]
  ring

/-- The beginning of a strand has arbitrarily small charts, which meet the bottom face in round
discs. -/
theorem exists_endChart (hL : IsSmoothStringLink p L) (i : Fin n) (hp : ‖p i‖ < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ K : PolarChart (complement L), K.W ⊆ ball (L i 0) ε ∧
      K.W ∈ 𝓝[cylinder] (L i 0) ∧
      (∃ τ r, ∃ h : (τ, r, (0 : ℝ)) ∈ K.dom, ∀ t, (K.circle h t).2 = 0) ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ U ∈ 𝓝[cylinder] (L i s),
        ∃ τ r, ∃ h : (τ, r, (0 : ℝ)) ∈ K.dom, ∀ t, K.circle h t ∈ U) ∧
      ∃ R > 0, ∀ z : ℂ, (z, (0 : ℝ)) ∈ K.W ↔ ‖z - p i‖ < R := by
  obtain ⟨hsm, -, hends, hint, -⟩ := id hL
  obtain ⟨η, ⟨hη, hη1⟩, hRm⟩ := exists_strictMonoOn_endRadius hL i
  set q := p i with hq
  set R := fun s => endRadius q (L i s) with hR
  have hsub : Icc 0 η ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hη1.le
  have hRc : ContinuousOn R (Icc 0 η) :=
    (continuous_endRadius q).comp_continuousOn ((hsm i).continuousOn.mono hsub)
  have h0 : L i 0 = (q, 0) := (hends i).1
  have hR0 : R 0 = 0 := by simp [hR, h0, endRadius]
  obtain ⟨ν, hνc, hνab, hνl, hνr⟩ := exists_monotone_inverse hη.le hRc hRm
  have hRη : 0 < R η := hR0 ▸ hRm (left_mem_Icc.2 hη.le) (right_mem_Icc.2 hη.le) hη
  obtain ⟨ε₁, hε₁, hsep⟩ := exists_ball_inter_subset hL i (left_mem_Icc.2 zero_le_one)
    (V := Iio η) (Iio_mem_nhds hη)
  set R₀ := min (min ε ε₁) (min (R η) (min (1 - ‖q‖) 1))
  have hR₀ : 0 < R₀ := lt_min (lt_min hε hε₁) (lt_min hRη (lt_min (sub_pos.2 hp) one_pos))
  have hR₀η : R₀ ≤ R η := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀q : R₀ ≤ 1 - ‖q‖ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR₀1 : R₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the crossing point on the half sphere
  let z : ℝ → ℂ := fun ρ => ((L i (ν ρ)).1 - q) / (ρ : ℂ)
  have hν01 : ∀ ρ, ν ρ ∈ Icc (0 : ℝ) 1 := fun ρ => hsub (hνab ρ)
  have hzc : ContinuousOn z (Ioi 0) :=
    (((continuous_fst.comp ((hsm i).continuousOn.comp_continuous hνc hν01)).sub
      continuous_const).continuousOn).div Complex.continuous_ofReal.continuousOn
      fun ρ hρ => Complex.ofReal_ne_zero.2 hρ.ne'
  have hRν : ∀ ρ ∈ Ioo 0 R₀, R (ν ρ) = ρ := fun ρ hρ =>
    hνr ρ ⟨hR0.symm ▸ hρ.1.le, hρ.2.le.trans hR₀η⟩
  have hh : ∀ ρ ∈ Ioo 0 R₀, 0 < (L i (ν ρ)).2 := fun ρ hρ => by
    have hs0 : 0 < ν ρ := lt_of_le_of_ne (hνab ρ).1 fun e => by
      have := hRν ρ hρ
      rw [← e, hR0] at this
      exact hρ.1.ne this
    exact (hint i _ ⟨hs0, (hνab ρ).2.trans_lt hη1⟩).2.1
  have hzsq : ∀ ρ ∈ Ioo 0 R₀, Complex.normSq (z ρ) * ρ ^ 2 = ρ ^ 2 - (L i (ν ρ)).2 ^ 2 := by
    intro ρ hρ
    have h := sq_endRadius q (L i (ν ρ))
    rw [show endRadius q (L i (ν ρ)) = ρ from hRν ρ hρ] at h
    simp only [z, map_div₀, Complex.normSq_ofReal]
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hρ.1.ne' hρ.1.ne')]
    nlinarith
  have hz1 : ∀ ρ ∈ Ioo 0 R₀, ‖z ρ‖ < 1 := fun ρ hρ => by
    have h := hzsq ρ hρ
    rw [Complex.normSq_eq_norm_sq] at h
    by_contra hge
    push Not at hge
    nlinarith [hh ρ hρ, mul_le_mul_of_nonneg_right (show 1 ≤ ‖z ρ‖ ^ 2 by nlinarith) (sq_nonneg ρ)]
  -- the parametrisation of the half ball
  let dirOf : ℝ × ℂ → ℂ := fun w => discShift (z w.1) w.2
  let param : ℝ × ℂ → ℂ × ℝ := fun w =>
    (q + (w.1 : ℂ) * dirOf w, w.1 * Real.sqrt (1 - Complex.normSq (dirOf w)))
  let coord : ℂ × ℝ → ℝ × ℂ := fun x =>
    (endRadius q x, discShift (-z (endRadius q x)) ((x.1 - q) / (endRadius q x : ℂ)))
  have hdir : ∀ w : ℝ × ℂ, w.1 ∈ Ioo 0 R₀ → ‖w.2‖ ≤ 1 → Complex.normSq (dirOf w) ≤ 1 :=
    fun w h1 h2 => by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) (norm_discShift_le (hz1 _ h1) h2)
  have hrad : ∀ w : ℝ × ℂ, w.1 ∈ Ioo 0 R₀ → ‖w.2‖ ≤ 1 → endRadius q (param w) = w.1 := by
    intro w h1 h2
    simp only [endRadius, param, add_sub_cancel_left, map_mul, Complex.normSq_ofReal, mul_pow,
      Real.sq_sqrt (sub_nonneg.2 (hdir w h1 h2))]
    rw [show w.1 * w.1 * Complex.normSq (dirOf w) + w.1 ^ 2 * (1 - Complex.normSq (dirOf w)) =
      w.1 ^ 2 by ring, Real.sqrt_sq h1.1.le]
  have haxis : ∀ ρ ∈ Ioo 0 R₀, param (ρ, 0) = L i (ν ρ) := by
    intro ρ hρ
    have hd0 : dirOf (ρ, 0) = z ρ := by simp [dirOf, discShift]
    refine Prod.ext ?_ ?_
    · simp only [param, hd0, z]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.1.ne'), add_sub_cancel]
    · simp only [param, hd0]
      refine (pow_left_inj₀ (mul_nonneg hρ.1.le (Real.sqrt_nonneg _)) (hh ρ hρ).le two_ne_zero).1 ?_
      have h1 : Complex.normSq (z ρ) ≤ 1 := by
        have := hdir (ρ, 0) hρ (by simp)
        rwa [hd0] at this
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 h1)]
      linarith [hzsq ρ hρ]
  have hpcont : ContinuousOn param (Ioo 0 R₀ ×ˢ closedBall (0 : ℂ) 1) := by
    have hz' : ContinuousOn (fun w : ℝ × ℂ => z w.1) (Ioo 0 R₀ ×ˢ closedBall (0 : ℂ) 1) :=
      hzc.comp continuous_fst.continuousOn fun w hw => hw.1.1
    have hd : ContinuousOn dirOf (Ioo 0 R₀ ×ˢ closedBall (0 : ℂ) 1) :=
      (continuousOn_snd.add hz').div
        (continuousOn_const.add ((Complex.continuous_conj.comp_continuousOn hz').mul
          continuousOn_snd))
        fun w hw => one_add_conj_mul_ne_zero (hz1 _ hw.1) (mem_closedBall_zero_iff.1 hw.2)
    exact (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
      continuousOn_fst).mul hd)).prodMk (continuousOn_fst.mul
        (continuousOn_const.sub (Complex.continuous_normSq.comp_continuousOn hd)).sqrt)
  let W : Set (ℂ × ℝ) := {x | 0 ≤ x.2 ∧ endRadius q x < R₀}
  have hWnear : ∀ x ∈ W, dist x (L i 0) < R₀ := fun x hx =>
    h0.symm ▸ (dist_le_endRadius q x).trans_lt hx.2
  have hWcyl : ∀ x ∈ W, x ∈ cylinder := fun x hx => by
    have h := (dist_le_endRadius q x).trans_lt hx.2
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq, sub_zero] at h
    exact ⟨mem_closedBall_zero_iff.2
      (by linarith [norm_le_norm_add_norm_sub' x.1 q, norm_sub_rev x.1 q]),
      hx.1, by linarith [le_abs_self x.2]⟩
  have hWC : ∀ x ∈ W, x ∈ complement L → endRadius q x ∈ Ioo 0 R₀ ∧
      x ≠ L i (ν (endRadius q x)) := by
    intro x hx hC
    have hpos : 0 < endRadius q x := by
      refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => hC.2 (mem_iUnion.2 ⟨i, 0,
        left_mem_Icc.2 zero_le_one, ?_⟩)
      rw [h0]
      exact (dist_le_zero.1 (e ▸ dist_le_endRadius q x)).symm
    exact ⟨⟨hpos, hx.2⟩, fun e => hC.2 (mem_iUnion.2 ⟨i, _, hν01 _, e.symm⟩)⟩
  have hdirx : ∀ x ∈ W, x ∈ complement L → ‖(x.1 - q) / (endRadius q x : ℂ)‖ ≤ 1 := by
    intro x hx hC
    have hpos := (hWC x hx hC).1.1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_one hpos]
    have h := dist_le_endRadius q x
    rw [Prod.dist_eq, dist_eq_norm] at h
    exact (le_max_left _ _).trans h
  have hpc : ∀ x ∈ W, x ∈ complement L → param (coord x) = x := by
    intro x hx hC
    have hρ := (hWC x hx hC).1
    have hd : dirOf (coord x) = (x.1 - q) / (endRadius q x : ℂ) :=
      discShift_neg (hz1 _ hρ) (hdirx x hx hC)
    refine Prod.ext ?_ ?_
    · show q + (endRadius q x : ℂ) * dirOf (coord x) = x.1
      rw [hd, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.1.ne'), add_sub_cancel]
    · show endRadius q x * Real.sqrt (1 - Complex.normSq (dirOf (coord x))) = x.2
      rw [hd, map_div₀, Complex.normSq_ofReal]
      have hsq := sq_endRadius q x
      rw [show 1 - Complex.normSq (x.1 - q) / (endRadius q x * endRadius q x) =
        x.2 ^ 2 / endRadius q x ^ 2 by
        rw [← pow_two, one_sub_div (pow_ne_zero 2 hρ.1.ne'), hsq, add_sub_cancel_left],
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx.1, Real.sqrt_sq hρ.1.le,
        mul_div_cancel₀ _ hρ.1.ne']
  let K : PolarChart (complement L) :=
    { W := W
      levels := Ioo 0 R₀
      radii := Ioc 0 1
      param := param
      coord := coord
      convex_levels := convex_Ioo _ _
      convex_radii := convex_Ioc _ _
      radii_pos := fun r hr => hr.1
      continuousOn_param := hpcont.mono
        (prod_mono subset_rfl fun w hw => mem_closedBall_zero_iff.2 hw.2)
      mapsTo_param := fun w hw => by
        have hr := hrad w hw.1 hw.2.2
        have hW : param w ∈ W := ⟨mul_nonneg hw.1.1.le (Real.sqrt_nonneg _), hr ▸ hw.1.2⟩
        refine ⟨hW, hWcyl _ hW, fun hX => ?_⟩
        obtain ⟨j, s, hs, e⟩ := mem_iUnion.1 hX
        obtain ⟨rfl, hsη⟩ := hsep j s hs ((e ▸ hWnear _ hW).trans_le
          ((min_le_left _ _).trans (min_le_right _ _)))
        have hRs : R s = w.1 := by rw [hR]; simp only [e, hr]
        have hs' : ν w.1 = s := hRs ▸ hνl s ⟨hs.1, (mem_Iio.1 hsη).le⟩
        have h2 : w.2 ≠ 0 := norm_pos_iff.1 hw.2.1
        have hfst := congrArg Prod.fst e
        rw [← hs', ← haxis _ hw.1] at hfst
        simp only [param, add_right_inj, mul_eq_mul_left_iff, Complex.ofReal_eq_zero,
          hw.1.1.ne', or_false] at hfst
        have hd0 : dirOf (w.1, 0) = z w.1 := by simp [dirOf, discShift]
        rw [hd0] at hfst
        simp only [dirOf, discShift,
          eq_div_iff (one_add_conj_mul_ne_zero (hz1 _ hw.1) hw.2.2)] at hfst
        have hz2 : 1 - conj (z w.1) * z w.1 ≠ 0 := sub_ne_zero.2 fun e => by
          have h := congrArg (‖·‖) e
          simp only [norm_one, norm_mul, Complex.norm_conj] at h
          nlinarith [hz1 _ hw.1, norm_nonneg (z w.1)]
        refine h2 ((mul_eq_zero.1 (show (1 - conj (z w.1) * z w.1) * w.2 = 0 by
          linear_combination -hfst)).resolve_left hz2)
      continuousOn_coord := by
        intro x hx
        have hρ := (hWC x hx.1 hx.2).1
        have hzat : ContinuousAt (fun y => z (endRadius q y)) x :=
          ContinuousAt.comp (hzc.continuousAt (Ioi_mem_nhds hρ.1))
            (continuous_endRadius q).continuousAt
        have hdat : ContinuousAt (fun y : ℂ × ℝ => (y.1 - q) / (endRadius q y : ℂ)) x :=
          (continuousAt_fst.sub continuousAt_const).div
            (Complex.continuous_ofReal.comp (continuous_endRadius q)).continuousAt
            (Complex.ofReal_ne_zero.2 hρ.1.ne')
        refine ((continuous_endRadius q).continuousAt.prodMk ?_).continuousWithinAt
        exact (hdat.add hzat.neg).div
          (continuousAt_const.add ((Complex.continuous_conj.continuousAt.comp hzat.neg).mul hdat))
          (one_add_conj_mul_ne_zero (by rw [norm_neg]; exact hz1 _ hρ) (hdirx x hx.1 hx.2))
      mapsTo_coord := fun x hx => by
        obtain ⟨hρ, hne⟩ := hWC x hx.1 hx.2
        refine ⟨hρ, norm_pos_iff.2 fun h => hne ?_, norm_discShift_le (by
          rw [norm_neg]; exact hz1 _ hρ) (hdirx x hx.1 hx.2)⟩
        conv_lhs => rw [← hpc x hx.1 hx.2]
        rw [← haxis _ hρ]
        exact congrArg param (Prod.ext rfl h)
      param_coord := fun x hx => hpc x hx.1 hx.2 }
  refine ⟨K, fun x hx => (hWnear x hx).trans_le ((min_le_left _ _).trans (min_le_left _ _)), ?_,
    ?_, ?_, R₀, hR₀, fun z => ?_⟩
  · rw [h0]
    have hmem : {x : ℂ × ℝ | endRadius q x < R₀} ∈ 𝓝[cylinder] (q, (0 : ℝ)) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_endRadius q) continuous_const).mem_nhds
        (by simp [endRadius, hR₀]))
    filter_upwards [hmem, self_mem_nhdsWithin] with x hx hxc
    exact ⟨hxc.2.1, hx⟩
  · have hρ : R₀ / 2 ∈ Ioo 0 R₀ := ⟨half_pos hR₀, half_lt_self hR₀⟩
    refine ⟨R₀ / 2, 1, ⟨hρ, ⟨one_pos, le_rfl⟩, mem_univ _⟩, fun t => ?_⟩
    obtain ⟨w, hw, e⟩ := K.circle_mem (τ := R₀ / 2) _ t
    refine (congrArg Prod.snd e).trans ?_
    show R₀ / 2 * Real.sqrt _ = 0
    have h1 : Complex.normSq (discShift (z (R₀ / 2)) w) = 1 := by
      rw [discShift, map_div₀, div_eq_one_iff_eq (Complex.normSq_pos.2
        (one_add_conj_mul_ne_zero (hz1 _ hρ) hw.le)).ne']
      have : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im] at this ⊢
      linear_combination (1 - (z (R₀ / 2)).re ^ 2 - (z (R₀ / 2)).im ^ 2) * this
    rw [show dirOf (R₀ / 2, w) = discShift (z (R₀ / 2)) w from rfl, h1]
    simp
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 η ∧ R s < R₀ := by
      refine Eventually.and (Ioo_mem_nhdsGT hη) ?_
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 η] 0 :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.2 (Icc_mem_nhdsGT_of_mem (left_mem_Ico.2 hη)))
      exact ((hRc 0 (left_mem_Icc.2 hη.le)).mono_left hle).eventually
        (eventually_lt_nhds (hR0.symm ▸ hR₀))
    filter_upwards [hev] with s hs U hU
    have hρ : R s ∈ Ioo 0 R₀ :=
      ⟨hR0 ▸ hRm (left_mem_Icc.2 hη.le) (Ioo_subset_Icc_self hs.1) hs.1.1, hs.2⟩
    have hp0 : param (R s, 0) = L i s := by rw [haxis _ hρ, hνl s (Ioo_subset_Icc_self hs.1)]
    have hmem : (R s, (0 : ℂ)) ∈ Ioo 0 R₀ ×ˢ closedBall (0 : ℂ) 1 := ⟨hρ, by simp⟩
    have hmaps : MapsTo param (Ioo 0 R₀ ×ˢ closedBall (0 : ℂ) 1) cylinder := fun w hw =>
      hWcyl _ ⟨mul_nonneg hw.1.1.le (Real.sqrt_nonneg _),
        (hrad w hw.1 (mem_closedBall_zero_iff.1 hw.2)).symm ▸ hw.1.2⟩
    have hU' : param ⁻¹' U ∈ 𝓝[Ioo 0 R₀ ×ˢ closedBall (0 : ℂ) 1] (R s, (0 : ℂ)) :=
      ((hpcont _ hmem).tendsto_nhdsWithin hmaps) (hp0.symm ▸ hU)
    obtain ⟨r₀, hr₀, hsub'⟩ := Metric.mem_nhdsWithin_iff.1 hU'
    have hr : 0 < min r₀ 1 / 2 := half_pos (lt_min hr₀ one_pos)
    refine ⟨R s, min r₀ 1 / 2, ⟨hρ, ⟨hr, by linarith [min_le_right r₀ 1]⟩, mem_univ _⟩, fun t => ?_⟩
    obtain ⟨w, hw, e⟩ := K.circle_mem (τ := R s) _ t
    refine Set.mem_of_eq_of_mem e
      (hsub' ⟨?_, hρ, mem_closedBall_zero_iff.2 (by linarith [min_le_right r₀ 1])⟩)
    rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, hw]
    exact max_lt hr₀ (by linarith [min_le_left r₀ 1, lt_min hr₀ one_pos])
  · refine (and_iff_right (le_refl (0 : ℝ))).trans ?_
    rw [endRadius, Complex.normSq_eq_norm_sq, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _)]

/-- The reflection of a point of space in the middle level. -/
theorem flip_flip (x : ℂ × ℝ) : Config.flip (Config.flip x) = x :=
  Prod.ext rfl (by simp [Config.flip])

/-- The reflection preserves the cylinder. -/
theorem flip_mem_cylinder {x : ℂ × ℝ} : Config.flip x ∈ cylinder ↔ x ∈ cylinder := by
  simp only [cylinder, Config.flip, ContinuousMap.coe_mk, mem_prod, mem_Icc]
  constructor <;> rintro ⟨h, h1, h2⟩ <;> exact ⟨h, by linarith, by linarith⟩

/-- The reflection of a link run backwards. -/
def reflectLink (L : Fin n → ℝ → ℂ × ℝ) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  Config.flip (L i (1 - s))

/-- The reflection of a smooth string link is one. -/
theorem isSmoothStringLink_reflectLink (hL : IsSmoothStringLink p L) :
    IsSmoothStringLink p (reflectLink L) := by
  obtain ⟨hsm, hder, hends, hint, hinj⟩ := hL
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun i => ?_, fun i s hs => ?_, fun i => ⟨?_, ?_⟩, fun i s hs => ?_,
    fun i j s hs s' hs' e => ?_⟩
  · show ContDiffOn ℝ ∞ (fun s => ((L i (1 - s)).1, 1 - (L i (1 - s)).2)) _
    have h := (hsm i).comp (contDiff_const.sub contDiff_id).contDiffOn
      (fun s hs => h1 s hs : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1))
    exact h.fst.prodMk (contDiffOn_const.sub h.snd)
  · have hd := (((hsm i).differentiableOn (by simp)) (1 - s) (h1 s hs)).hasDerivWithinAt
    set T := derivWithin (L i) (Icc 0 1) (1 - s) with hT
    have hc := hd.scomp s ((hasDerivWithinAt_id s (Icc (0 : ℝ) 1)).const_sub 1)
      (fun u hu => h1 u hu)
    have hf : HasDerivWithinAt (reflectLink L i) ((-1 : ℝ) • T.1, -((-1 : ℝ) • T.2)) (Icc 0 1) s :=
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hc).prodMk
        (((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hc).const_sub 1)
    rw [hf.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    intro h
    exact hder i _ (h1 s hs) (Prod.ext
      (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h))
  · rw [reflectLink, sub_zero, (hends i).2]
    exact Prod.ext rfl (by simp [Config.flip])
  · rw [reflectLink, sub_self, (hends i).1]
    exact Prod.ext rfl (by simp [Config.flip])
  · obtain ⟨ha, hb, hc⟩ := hint i (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨ha, by simp [reflectLink, Config.flip]; linarith,
      by simp [reflectLink, Config.flip]; linarith⟩
  · obtain ⟨a, b⟩ := hinj i j _ (h1 s hs) _ (h1 s' hs') (by
      have := congrArg Config.flip e
      rwa [reflectLink, reflectLink, flip_flip, flip_flip] at this)
    exact ⟨a, by linarith⟩

/-- The complement of the reflected link is the reflected complement. -/
theorem flip_mem_complement {x : ℂ × ℝ} :
    Config.flip x ∈ complement (reflectLink L) ↔ x ∈ complement L := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine and_congr flip_mem_cylinder (not_congr ?_)
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, s, hs, e⟩
    refine ⟨i, 1 - s, h1 s hs, ?_⟩
    have := congrArg Config.flip e
    rwa [reflectLink, flip_flip, flip_flip] at this
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨i, 1 - s, h1 s hs, by rw [reflectLink, sub_sub_cancel]⟩

/-- A chart of the reflected complement, reflected. -/
def PolarChart.reflect (K : PolarChart (complement (reflectLink L))) :
    PolarChart (complement L) where
  W := Config.flip ⁻¹' K.W
  levels := K.levels
  radii := K.radii
  param z := Config.flip (K.param z)
  coord x := K.coord (Config.flip x)
  convex_levels := K.convex_levels
  convex_radii := K.convex_radii
  radii_pos := K.radii_pos
  continuousOn_param := Config.flip.continuous.comp_continuousOn K.continuousOn_param
  mapsTo_param z hz := by
    obtain ⟨h1, h2⟩ := K.mapsTo_param hz
    exact ⟨by rwa [mem_preimage, flip_flip], flip_mem_complement.1 (by rwa [flip_flip])⟩
  continuousOn_coord := K.continuousOn_coord.comp Config.flip.continuous.continuousOn
    fun x hx => ⟨hx.1, flip_mem_complement.2 hx.2⟩
  mapsTo_coord x hx := K.mapsTo_coord ⟨hx.1, flip_mem_complement.2 hx.2⟩
  param_coord x hx := by
    rw [K.param_coord _ ⟨hx.1, flip_mem_complement.2 hx.2⟩, flip_flip]

/-- **Every point of every strand has arbitrarily small charts**, with circles near all nearby
points of the strand; at the bottom there is a circle in the bottom face. -/
theorem exists_strandChart (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) (i : Fin n)
    (s₀ : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : PolarChart (complement L), K.W ⊆ ball (L i s₀) ε ∧
      K.W ∈ 𝓝[cylinder] (L i s₀) ∧ (∃ τ r, (τ, r, (0 : ℝ)) ∈ K.dom) ∧
      (s₀ = 0 → ∃ τ r, ∃ h : (τ, r, (0 : ℝ)) ∈ K.dom, ∀ t, (K.circle h t).2 = 0) ∧
      ∀ᶠ s : I in 𝓝[≠] s₀, ∀ U ∈ 𝓝[cylinder] (L i s),
        ∃ τ r, ∃ h : (τ, r, (0 : ℝ)) ∈ K.dom, ∀ t, K.circle h t ∈ U := by
  rcases eq_or_ne s₀ 0 with rfl | h0
  · obtain ⟨K, h1, h2, ⟨τ, r, h, h3⟩, h4, -⟩ := exists_endChart hL i (hp i) hε
    refine ⟨K, h1, h2, ⟨τ, r, h⟩, fun _ => ⟨τ, r, h, h3⟩, ?_⟩
    have ht : Tendsto (Subtype.val : I → ℝ) (𝓝[≠] (0 : I)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => unitInterval.pos_iff_ne_zero.2 hs⟩
    exact (ht.eventually h4).mono fun s hs => hs
  rcases eq_or_ne s₀ 1 with rfl | h1
  · obtain ⟨K, h2, h3, ⟨τ, r, h, -⟩, h4, -⟩ :=
      exists_endChart (isSmoothStringLink_reflectLink hL) i (hp i) hε
    have e0 : Config.flip (L i 1) = reflectLink L i 0 := by rw [reflectLink, sub_zero]
    have hflip : ∀ x : ℂ × ℝ, Tendsto Config.flip (𝓝[cylinder] x)
        (𝓝[cylinder] (Config.flip x)) := fun x =>
      Config.flip.continuous.continuousWithinAt.tendsto_nhdsWithin
        fun y hy => flip_mem_cylinder.2 hy
    refine ⟨K.reflect, fun x hx => ?_, ?_, ⟨τ, r, h⟩, fun e => absurd e one_ne_zero, ?_⟩
    · have hd := mem_ball.1 (h2 hx)
      rw [← e0, Prod.dist_eq] at hd
      rw [mem_ball, show ((1 : I) : ℝ) = 1 from rfl, Prod.dist_eq]
      refine lt_of_eq_of_lt ?_ hd
      simp only [Config.flip, ContinuousMap.coe_mk, Real.dist_eq]
      rw [← abs_neg (x.2 - _)]
      ring_nf
    · have h3' : K.W ∈ 𝓝[cylinder] (Config.flip (L i 1)) := e0 ▸ h3
      exact hflip _ h3'
    have ht : Tendsto (fun s : I => 1 - (s : ℝ)) (𝓝[≠] (1 : I)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs =>
        show (0 : ℝ) < 1 - (s : ℝ) from
          sub_pos.2 (Subtype.coe_lt_coe.2 (unitInterval.lt_one_iff_ne_one.2 hs))⟩
      exact ((continuous_const.sub continuous_subtype_val).tendsto' _ _ (by simp)).mono_left
        nhdsWithin_le_nhds
    filter_upwards [ht.eventually h4] with s hs U hU
    have e : Config.flip (reflectLink L i (1 - s)) = L i s := by
      rw [reflectLink, flip_flip, sub_sub_cancel]
    obtain ⟨τ', r', h', hc⟩ := hs _ (hflip _ (e.symm ▸ hU))
    exact ⟨τ', r', h', fun t => hc t⟩
  · have hs : (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    obtain ⟨K, h2, h3, h4, h5⟩ := exists_interiorChart hL i hs hε
    refine ⟨K, h2, mem_nhdsWithin_of_mem_nhds h3, h4, fun e => absurd e h0, ?_⟩
    have ht : Tendsto (Subtype.val : I → ℝ) (𝓝[≠] s₀) (𝓝 (s₀ : ℝ)) :=
      continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually h5, ht.eventually (Ioo_mem_nhds hs.1 hs.2)] with s hs' hsI U hU
    refine hs' U ?_
    have hnh : cylinder ∈ 𝓝 (L i s) :=
      mem_of_superset (isOpen_innerCylinder.mem_nhds (hL.2.2.2.1 i s hsI)) innerCylinder_subset
    rwa [nhdsWithin_eq_nhds.2 hnh] at hU

end LinkHomotopy

end
