/-
The loops of a disc family cross the strips of the book.
-/
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PageMotion

/-!
# The loops of a disc family and the strips of the book

The middle arcs of the strips of a book, turned away from the page, sweep columns.  A column meets
the surface of the book in the top of one tunnel and in two half meridians, away from the last lower
circle.  So a loop about a tunnel meets the column of this tunnel in one point of the top and no
other column.  When the surface is moved to the page, the loop crosses the arc there.

## Main results

* `FurtherProofs.ContactClass.BookFrame.exists_inclusion_eq_top`: a loop passes the top.
* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.exists_loopCrossings`: the crossings.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)} {C : Fin B.number → Set X.carrier}

/-- The middle arcs of the strips meet the profiles of the tunnels in the middle lines. -/
theorem strip_mem_arc_iff
    (hC : ∀ i, (fun y => B.strip i (0, y)) '' Icc (-1) 1 = C i \ B.tube.openTube)
    {j k : Fin B.number} {v : ℝ × ℝ} (hv : |v.2| ≤ 1) :
    B.strip k v ∈ C j ↔ j = k ∧ v.1 = 0 := by
  have := X.t2Space
  have h1 : B.strip k v ∉ B.tube.openTube :=
    ((B.isPageTunnels.strip_mem_cutPage_iff k v).1.2 hv).2
  have h2 : B.strip k v ∈ C j ↔ B.strip k v ∈ C j \ B.tube.openTube := by simp [h1]
  rw [h2, ← hC]
  constructor
  · rintro ⟨y, -, hy⟩
    obtain ⟨rfl, rfl⟩ := B.isPageTunnels.strip_eq_strip hy
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact ⟨v.2, abs_le.1 hv, by rw [← h]⟩

/-- A point of a tunnel turned back to the page. -/
theorem turn_neg_tunnel (B : BookFrame S) {k : Fin B.number} {v : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (ha : a ∈ Ioo 0 π) (h : ρ (B.turn (-a) (B.tunnel k v)) = -1) :
    a = Real.arctan (v 0) ∧ B.turn (-a) (B.tunnel k v) = B.strip k (v 1, v 2) := by
  have hP := B.isPageTunnels
  have h1 : B.turn (-a) (B.tunnel k v) = B.turn (-a + Real.arctan (v 0)) (B.strip k (v 1, v 2)) :=
    (hP.turn_add _ _ _).symm
  have h2 := hP.mem_page k (v 1, v 2)
  rw [h1, hP.angle_turn h2.1 h2.2, neg_inj, Circle.coe_eq_one, Circle.exp_add, Circle.exp_neg,
    inv_mul_eq_one] at h
  have h3 : a = Real.arctan (v 0) := by
    rw [← Circle.arg_exp (x := a) (by linarith [ha.1, Real.pi_pos]) ha.2.le, h,
      Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan (v 0), Real.pi_pos])
        (by linarith [Real.arctan_lt_pi_div_two (v 0), Real.pi_pos])]
  refine ⟨h3, ?_⟩
  rw [h1, ← h3, neg_add_cancel]
  exact hP.isPageTurn.2.1 _

/-- **The columns meet the surface off the page**, in the tops of the tunnels and in half
meridians. -/
theorem le_angle_of_turn_mem_arc
    (hC : ∀ i, (fun y => B.strip i (0, y)) '' Icc (-1) 1 = C i \ B.tube.openTube) {j : Fin B.number}
    {p : B.Surface} {a : ℝ} (ha : a ∈ Ioo 0 π) (h : ρ (B.turn (-a) (B.inclusion p)) = -1)
    (hj : B.turn (-a) (B.inclusion p) ∈ C j) : Real.arctan (1 / 2) ≤ a := by
  have := X.t2Space
  have hP := B.isPageTunnels
  rcases B.exists_inclusion_eq p with ⟨⟨b, s, he⟩, hf⟩ | ⟨i, v, hv, he⟩
  · by_contra! hlt
    have h1 : B.turn (-a) (B.inclusion p) ∉ B.tube.openTube := fun hm => by
      rw [he, B.turn_torus, backTube_apply, B.tube.apply_mem_openTube_iff] at hm
      simp at hm
    obtain ⟨y, -, e⟩ := (hC j).symm.subset ⟨hj, h1⟩
    have h2 : Real.arctan (1 / 2) < π / 2 := Real.arctan_lt_pi_div_two _
    have h3 : B.inclusion p = B.tunnel j (WithLp.toLp 2 ![Real.tan a, 0, y]) := by
      simp only [pageTunnel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.arctan_tan (by linarith [ha.1]) (by linarith), show B.strip j (0, y) = _ from e,
        ← hP.turn_add, add_neg_cancel, hP.isPageTurn.2.1]
    have h4 : B.tunnel j (WithLp.toLp 2 ![Real.tan a, 0, y]) ∈ (backTube B.tube).boundaryTorus 0 :=
      h3 ▸ he ▸ ⟨_, ⟨mem_univ _, by simp⟩, rfl⟩
    rw [← mem_preimage, preimage_boundaryTorus B.isTunnelCharts] at h4
    have h5 : Real.tan a < 1 / 2 := by
      rw [← Real.tan_arctan (1 / 2)]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [ha.1]) h2 hlt
    have h6 : 0 < Real.tan a := Real.tan_pos_of_pos_of_lt_pi_div_two ha.1 (by linarith)
    refine hf (h3 ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ ⟨h4, ?_⟩⟩)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · rw [he] at h hj
    obtain ⟨h1, h2⟩ := B.turn_neg_tunnel ha h
    rw [h2, strip_mem_arc_iff hC hv.1.le] at hj
    rw [h1]
    refine Real.arctan_strictMono.monotone (not_lt.1 fun hlt => ?_)
    have h3 : 0 < v 0 := Real.arctan_pos.1 (h1 ▸ ha.1)
    have h4 := Real.smoothTransition_lt_of_lt (sq_nonneg (v 0)) (by norm_num)
      (show v 0 ^ 2 < 1 / 2 by nlinarith)
    have h5 := hv.2
    rw [modelDefect, show v 1 = 0 from hj.2] at h5
    rw [Real.smoothTransition_eq_half_iff.2 rfl] at h4
    have h6 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h6, add_zero] at h5
    nlinarith [sq_nonneg (v 2)]

/-- A point moved to the page, by a turn or along a radius of the tube, is on an arc where the point
turned back is. -/
theorem exists_turn_mem_arc_iff
    (hr : ∀ j t, ∀ s ∈ Icc (0 : ℝ) (3 / 2), B.tube 0 (t, -(s : ℂ)) ∈ C j →
      ∀ s' ∈ Icc (0 : ℝ) (3 / 2), B.tube 0 (t, -(s' : ℂ)) ∈ C j)
    {x y : X.carrier} (hx : (ρ x).im < 0) (hy : ρ y = -1)
    (h : (∃ s ∈ Ioo (-π) 0, y = B.turn s x) ∨ ∃ (t : ℝ) (w : ℂ) (l : ℝ), 0 < l ∧ w ≠ 0 ∧
      ‖w‖ ≤ 3 / 2 ∧ l * ‖w‖ ≤ 3 / 2 ∧ x = B.tube 0 (t, w) ∧
        y = B.tube 0 (t, -(l * ‖w‖ : ℝ))) :
    ∃ a ∈ Ioo 0 π, ρ (B.turn (-a) x) = -1 ∧ ∀ j, y ∈ C j ↔ B.turn (-a) x ∈ C j := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨t, w, l, hl, hw, hw1, hl1, rfl, rfl⟩
  · exact ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by rwa [neg_neg], fun j => by rw [neg_neg]⟩
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h1 : w.arg < 0 := by
      rw [B.isPageTunnels.angle_tube t w hw, Complex.div_ofReal_im] at hx
      exact Complex.arg_neg_iff.2 (neg_of_div_neg_left hx hn.le)
    have h2 : B.turn (-(π + w.arg)) (B.tube 0 (t, w)) = B.tube 0 (t, -(‖w‖ : ℂ)) := by
      rw [B.turn_tube _ _ _ hw1]
      congr 2
      nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I w]
      rw [Circle.coe_exp, mul_left_comm, ← Complex.exp_add]
      push_cast
      rw [show -((π : ℂ) + w.arg) * Complex.I + w.arg * Complex.I = -(π * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    refine ⟨π + w.arg, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_, fun j => ?_⟩
    · rw [h2, B.isPageTunnels.angle_tube _ _ (by simpa using hw)]
      simp [hw]
    · rw [h2]
      exact ⟨fun hj => hr j t _ ⟨by positivity, hl1⟩ hj _ ⟨hn.le, hw1⟩,
        fun hj => hr j t _ ⟨hn.le, hw1⟩ hj _ ⟨by positivity, hl1⟩⟩

/-- The second coordinate of a tunnel along a curve on its side at one height is not critical. -/
theorem deriv_tunnelCoordinate_ne_zero (B : BookFrame S) {γ : ℝ → B.Surface} {u z : ℝ}
    {k : Fin B.number} (hz : |z| ≤ 1) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hu : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ u (1 : ℝ) ≠ 0)
    (h : ∀ᶠ v in 𝓝 u, ∃ s ∈ Ioo (-(π / 2)) (π / 2),
      B.inclusion (γ v) = B.tunnel k (sidePoint z (Circle.exp s))) :
    ContDiffAt ℝ ∞ (fun v => invFun (B.tunnel k) (B.inclusion (γ v)) 1) u ∧
      deriv (fun v => invFun (B.tunnel k) (B.inclusion (γ v)) 1) u ≠ 0 := by
  have := X.t2Space
  have : CompactSpace B.Surface := B.toLevel.symm.toHomeomorph.compactSpace
  obtain ⟨hφ, hi⟩ := B.isTunnelCharts.1 k
  have hι := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
    (isSmoothEmbedding_level_comp B.isCollar.isLocalDiffeomorph B.isCollar.injective B.toLevel)
  obtain ⟨G, hG⟩ : ∃ G, G = fun v => invFun (B.tunnel k) (B.inclusion (γ v)) := ⟨_, rfl⟩
  obtain ⟨s, hs, e⟩ := h.self_of_nhds
  have hGs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ G u := by
    rw [hG]
    exact (Manifold.contMDiffAt_invFun_of_isLocalDiffeomorph hφ hi ⟨_, e.symm⟩).comp u
      (hι.1.comp hγ).contMDiffAt
  have hG' : deriv G u ≠ 0 := fun h0 => by
    have h1 : B.tunnel k ∘ G =ᶠ[𝓝 u] B.inclusion ∘ γ := by
      filter_upwards [h] with v ⟨s, _, hv⟩
      simp only [hG, comp_apply]
      exact invFun_eq ⟨_, hv.symm⟩
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3)
    rw [mfderiv_comp u (hφ.mdifferentiable (by simp) _) (hGs.mdifferentiableAt (by simp)),
      mfderiv_comp u (hι.1.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) _),
      mfderiv_eq_fderiv] at h2
    have h3 : mfderiv (𝓡 3) (𝓡 3) (B.tunnel k) (G u) (fderiv ℝ G u 1) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) B.inclusion (γ u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ u (1 : ℝ)) :=
      congrArg (fun L => L (1 : ℝ)) h2
    rw [fderiv_apply_one_eq_deriv, h0] at h3
    exact hu (hι.2.2 _ (h3.symm.trans ((map_zero _).trans (map_zero _).symm)))
  -- the side in coordinates
  have hGv : ∀ᶠ v in 𝓝 u, G v 2 = z ∧ G v 0 ^ 2 + G v 1 ^ 2 = sideSq z := by
    filter_upwards [h] with v ⟨s, _, hv⟩
    rw [hG]
    simp only [hv, leftInverse_invFun hi _]
    exact ⟨sidePoint_two _ _, sidePoint_sq _ _⟩
  have hG0 : 0 < G u 0 := by
    rw [hG]
    simp only [e, leftInverse_invFun hi _]
    simp only [Surgery.sidePoint, Matrix.cons_val_zero, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
    exact mul_pos (Real.sqrt_pos.2 (sideSq_pos hz)) (Real.cos_pos_of_mem_Ioo hs)
  have hGd : ∀ i, HasDerivAt (fun v => G v i) (deriv G u i) u := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
      (hGs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h2 : deriv G u 2 = 0 := (hGd 2).unique
    ((hasDerivAt_const u z).congr_of_eventuallyEq (hGv.mono fun v hv => hv.1))
  have h3 := (((hGd 0).pow 2).add ((hGd 1).pow 2)).unique
    ((hasDerivAt_const u (sideSq z)).congr_of_eventuallyEq (hGv.mono fun v hv => hv.2))
  have h4 : (fun v => invFun (B.tunnel k) (B.inclusion (γ v)) 1) = fun v => G v 1 := by rw [hG]
  rw [h4, (hGd 1).deriv]
  refine ⟨(contDiffAt_piLp 2).1 hGs.contDiffAt 1, fun h1 => hG' (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · rw [h1] at h3
    simpa [hG0.ne'] using h3
  · exact h1
  · exact h2

/-- **A loop about a tunnel passes its top.**  It lies on the side of the tunnel at one height where
it is not close to the last lower circle. -/
theorem exists_inclusion_eq_top (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    {γ : ℝ → B.Surface} {k : Fin B.number} {z x r : ℝ} (hz : |z| ≤ 1)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hγ' : ∀ u, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ u (1 : ℝ) ≠ 0) (hx : x ∈ Ioo (-(π / 2)) (π / 2))
    (hxr : Real.cos (Real.arctan (√(sideSq z) * Real.cos x)) < r)
    (hxγ : ∃ u ∈ Icc (0 : ℝ) 1, B.inclusion (γ u) = B.tunnel k (sidePoint z (Circle.exp x)))
    (h0 : r ≤ (A (γ 0) : ℂ).re) (h1 : r ≤ (A (γ 1) : ℂ).re)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, (A (γ u) : ℂ).re < r → ∃ s ∈ Ioo (-(π / 2)) (π / 2),
      B.inclusion (γ u) = B.tunnel k (sidePoint z (Circle.exp s))) :
    ∃ u ∈ Ioo (0 : ℝ) 1, B.inclusion (γ u) = B.tunnel k (sidePoint z 1) ∧
      ∀ᶠ v in 𝓝 u, ∃ s ∈ Ioo (-(π / 2)) (π / 2),
        B.inclusion (γ v) = B.tunnel k (sidePoint z (Circle.exp s)) := by
  have := X.t2Space
  have hi := (B.isTunnelCharts.1 k).2
  have hι : Continuous B.inclusion := B.isEmbedding_inclusion.continuous
  have hS : 0 < √(sideSq z) := Real.sqrt_pos.2 (sideSq_pos hz)
  obtain ⟨L, hL⟩ : ∃ L, L = {s : ℝ | ∃ u ∈ Icc (0 : ℝ) 1,
    B.inclusion (γ u) = B.tunnel k (sidePoint z (Circle.exp s))} := ⟨_, rfl⟩
  have hLc : IsClosed L := by
    have h2 : IsCompact ((fun u => B.inclusion (γ u)) '' Icc 0 1) :=
      isCompact_Icc.image (hι.comp hγ.continuous)
    have h3 : Continuous fun s : ℝ => B.tunnel k (sidePoint z (Circle.exp s)) :=
      (continuous_chart B.isTunnelCharts k).comp
        ((continuous_sidePoint.comp (Continuous.prodMk_right z)).comp Circle.exp.continuous)
    rw [hL]
    exact h2.isClosed.preimage h3
  -- the angle on the way to the top
  have hre : ∀ s ∈ uIcc 0 x, ∀ u, B.inclusion (γ u) = B.tunnel k (sidePoint z (Circle.exp s)) →
      (A (γ u) : ℂ).re < r := fun s hs u hu => by
    rw [angle_side hA hu, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    refine lt_of_le_of_lt ?_ hxr
    have h2 : |s| ≤ |x| := by simpa using abs_sub_left_of_mem_uIcc hs
    have h3 : Real.cos x ≤ Real.cos s := by
      rw [← Real.cos_abs x, ← Real.cos_abs s]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (abs_le.2 ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩) h2
    refine Real.cos_le_cos_of_nonneg_of_le_pi (Real.arctan_nonneg.2
      (mul_pos hS (Real.cos_pos_of_mem_Ioo hx)).le)
        (by linarith [Real.arctan_lt_pi_div_two (√(sideSq z) * Real.cos s), Real.pi_pos])
      (Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left h3 hS.le))
  have hside : ∀ s ∈ uIcc 0 x, ∀ u ∈ Icc (0 : ℝ) 1,
      B.inclusion (γ u) = B.tunnel k (sidePoint z (Circle.exp s)) → u ∈ Ioo (0 : ℝ) 1 ∧
        ∀ᶠ v in 𝓝 u, v ∈ Icc (0 : ℝ) 1 ∧ ∃ s ∈ Ioo (-(π / 2)) (π / 2),
          B.inclusion (γ v) = B.tunnel k (sidePoint z (Circle.exp s)) := fun s hs u hu e => by
    have h2 := hre s hs u e
    have hu' : u ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩
      · rintro rfl
        exact h2.not_ge h0
      · rintro rfl
        exact h2.not_ge h1
    have h3 : Continuous fun v => (A (γ v) : ℂ).re := Complex.continuous_re.comp
      (continuous_subtype_val.comp (A.continuous.comp hγ.continuous))
    refine ⟨hu', ?_⟩
    filter_upwards [Ioo_mem_nhds hu'.1 hu'.2, h3.continuousAt.eventually (gt_mem_nhds h2)]
      with v hv hv'
    exact ⟨Ioo_subset_Icc_self hv, h v (Ioo_subset_Icc_self hv) hv'⟩
  have hopen : ∀ s ∈ uIcc 0 x, s ∈ L → s ∈ interior L := fun s hs hsL => by
    rw [hL] at hsL
    obtain ⟨u, hu, e⟩ := hsL
    have h2 := (hside s hs u hu e).2
    obtain ⟨hf, hf'⟩ := B.deriv_tunnelCoordinate_ne_zero hz hγ (hγ' u) (h2.mono fun v hv => hv.2)
    have hval : ∀ v s, B.inclusion (γ v) = B.tunnel k (sidePoint z (Circle.exp s)) →
        invFun (B.tunnel k) (B.inclusion (γ v)) 1 = √(sideSq z) * Real.sin s := fun v s hv => by
      rw [hv, leftInverse_invFun hi]
      simp [Surgery.sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h3 := image_mem_map (m := fun v => invFun (B.tunnel k) (B.inclusion (γ v)) 1) h2
    rw [(hf.hasStrictDerivAt (by simp)).map_nhds_eq hf', hval u s e] at h3
    have h4 : Continuous fun s => √(sideSq z) * Real.sin s := by fun_prop
    have h5 : s ∈ Ioo (-(π / 2)) (π / 2) := by
      have h6 : |s| ≤ |x| := by simpa using abs_sub_left_of_mem_uIcc hs
      exact abs_lt.1 (h6.trans_lt (abs_lt.2 hx))
    rw [mem_interior_iff_mem_nhds, hL]
    filter_upwards [h4.continuousAt.preimage_mem_nhds h3, Ioo_mem_nhds h5.1 h5.2] with t ht ht'
    obtain ⟨v, ⟨hv, s', hs', e'⟩, hvt⟩ := ht
    refine ⟨v, hv, ?_⟩
    have h6 := (hval v s' e').symm.trans hvt
    rw [e', Real.injOn_sin (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht')
      (mul_left_cancel₀ hS.ne' h6)]
  have hsub : uIcc 0 x ⊆ interior L :=
    isPreconnected_uIcc.subset_left_of_subset_union isOpen_interior hLc.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
      (fun s hs => (em (s ∈ L)).imp (hopen s hs) id)
      ⟨x, right_mem_uIcc, hopen x right_mem_uIcc (hL ▸ hxγ)⟩
  have h2 := interior_subset (hsub left_mem_uIcc)
  rw [hL] at h2
  obtain ⟨u, hu, e⟩ := h2
  obtain ⟨h3, h4⟩ := hside 0 left_mem_uIcc u hu e
  exact ⟨u, h3, by rw [e, Circle.exp_zero], h4.mono fun v hv => hv.2⟩

/-- The surface goes to the points of the page where the image of its outside ends. -/
theorem exists_inclusion_eq_of_angle {ψ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} {c : X.carrier → ℝ}
    (hψ : ψ '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ =
      {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < c x})
    {y : X.carrier} (hy : ρ y = -1) (hyK : y ∉ ⋃ i, range (K i)) (hc : c =ᶠ[𝓝 y] 0) :
    ∃ p, ψ (B.inclusion p) = y := by
  have := X.t2Space
  have hP := B.isPageTunnels
  suffices h : ψ.symm y ∈ range B.inclusion from
    h.imp fun p hp => by rw [hp, ψ.apply_symm_apply]
  rw [show range B.inclusion = _ from B.toLevel.surjective.range_comp _, B.isCollar.range_level,
    ← tunnelExterior_inter_tunnelBody B.isTunnelCharts]
  refine ⟨?_, ?_⟩
  · have h1 : y ∈ closure (ψ '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ) := by
      have h2 : Tendsto (fun t => B.turn t y) (𝓝[>] 0) (𝓝 y) :=
        ((hP.isPageTurn.1.comp (Continuous.prodMk_left y)).tendsto' 0 y
          (hP.isPageTurn.2.1 y)).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [h2.eventually hc, Ioo_mem_nhdsGT Real.pi_pos] with t ht ht'
      rw [hψ]
      refine ⟨fun h3 => hyK ?_, ?_⟩
      · rwa [← hP.turn_neg t y, hP.isPageTurn.2.2.1 _ _ h3]
      · rw [hP.angle_turn hy hyK, ht]
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_mem_Ioo ht'
    obtain ⟨x, hx, rfl⟩ := (ψ.toHomeomorph.image_closure _).symm.subset h1
    exact (ψ.symm_apply_apply x).symm ▸ hx
  · by_contra h
    have h1 : y ∈ ψ '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ := ⟨_, h, ψ.apply_symm_apply y⟩
    rw [hψ] at h1
    have h2 := h1.2
    rw [hy, hc.self_of_nhds] at h2
    simp at h2

/-- A curve along which a function is not critical crosses the curves where the function is zero. -/
theorem mfderiv_ne_smul_of_deriv_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {γ : ℝ → M} {f : ℝ × ℝ → M} {Θ : M → ℝ} {u s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ u)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (s, 0))
    (hΘ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) Θ (γ u)) (e : f (s, 0) = γ u)
    (h0 : ∀ᶠ t in 𝓝 s, Θ (f (t, 0)) = 0) (h1 : deriv (Θ ∘ γ) u ≠ 0) (a : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
      a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (s, 0) ((1 : ℝ), (0 : ℝ)) := fun he => by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      ∀ y, y = γ u → L = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Θ y :=
    ⟨mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Θ (γ u), by rintro _ rfl; rfl⟩
  have hΘ' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) Θ (f (s, 0)) := e ▸ hΘ
  have h2 : HasFDerivAt (Θ ∘ f) (fderiv ℝ (Θ ∘ f) (s, 0)) (s, 0) :=
    (hΘ'.comp (s, 0) hf).differentiableAt.hasFDerivAt
  have h3 := (HasFDerivAt.comp_hasDerivAt (f := fun t => (t, (0 : ℝ))) s h2
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h0)
  rw [← mfderiv_eq_fderiv, mfderiv_comp (s, 0) hΘ' hf, ← hL _ e] at h3
  refine h1 ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp u hΘ hγ, ← hL _ rfl]
  exact (congrArg L he).trans ((L.map_smul a _).trans ((congrArg (a • ·) h3).trans (smul_zero a)))

/-- **The loops of a disc family cross the strips of the book.**  Let a diffeomorphism take the part
of the surface below the page to the page, by turns and along the radii of the tube.  If the loops
leave the sides of the tunnels near the last lower circle only, then each loop crosses the middle
arc of its strip in one point and meets no other arc. -/
theorem IsDiscFamily.exists_loopCrossings {V : Fin (B.number + 1) → Circle → B.Surface}
    {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    (hF : B.IsFrame F) (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) :
    ∃ Z : Set B.Surface, IsClosed Z ∧ Disjoint Z (range (F.lower (Fin.last B.number))) ∧
      ∀ (g : Fin B.number → ℝ → B.Surface) (w : B.Surface) (χ : ℂ → B.Surface)
        (a : Fin B.number × Bool → ℂ), IsLoopSystem (E := ℂ) g w χ a T →
        (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (A (g k u) : ℂ).im < 0 ∧
          (g k u ∉ Z ∨ ∃ s ∈ Ioo (-(π / 2)) (π / 2),
            B.inclusion (g k u) = B.tunnel k (sidePoint (h k) (Circle.exp s)))) →
        ∃ η > (0 : ℝ), ∀ (ψ : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (c : X.carrier → ℝ),
          ψ '' (tunnelBody (backTube B.tube) B.tunnel)ᶜ =
            {x | x ∉ (⋃ i, range (K i)) ∧ (ρ x).im < c x} →
          B.MovesToPage c ψ η →
          ∃ (T' : Knot.Tube K) (δ : ℝ) (F' : Fin B.number → ℝ × ℝ → X.carrier)
            (s₀ u₀ : Fin B.number → ℝ), IsStripBook X.orientation T' ρ δ F' ∧
            (∀ k, s₀ k ∈ Ioo (0 : ℝ) 1 ∧ u₀ k ∈ Ioo (0 : ℝ) 1 ∧
              F' k (s₀ k, 0) = ψ (B.inclusion (g k (u₀ k)))) ∧
            (∀ j k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
              F' j (s, 0) = ψ (B.inclusion (g k u)) → j = k ∧ u = u₀ k) ∧
            ∀ k (a : ℝ), (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => ψ (B.inclusion (g k u))) (u₀ k)
              (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠
                a • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F' k) (s₀ k, 0) ((1 : ℝ), (0 : ℝ)) := by
  have := X.t2Space
  have hh : ∀ k, |h k| ≤ 1 := fun k => abs_le.2
    ⟨by linarith [(hV.height_mem k).1], by linarith [(hV.height_mem k).2]⟩
  have hS : ∀ k, 0 < √(sideSq (h k)) := fun k => Real.sqrt_pos.2 (sideSq_pos (hh k))
  -- the set the loops avoid off the sides
  obtain ⟨r, hr1, hr0, hr⟩ : ∃ r < (1 : ℝ), Real.cos (Real.arctan (1 / 2)) ≤ r ∧
      ∀ k, Real.cos (Real.arctan (√(sideSq (h k)) * Real.cos (x k))) < r := by
    have h1 : ∀ y : ℝ, 0 < y → ∀ᶠ r in 𝓝[<] (1 : ℝ), Real.cos (Real.arctan y) < r := fun y hy => by
      have h2 : Real.cos (Real.arctan y) < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (Real.arctan_lt_pi_div_two y).le
          (Real.arctan_pos.2 hy)
      exact (eventually_gt_nhds h2).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, h2, h3, h4⟩ := ((h1 (1 / 2) (by norm_num)).and ((eventually_all.2 fun k =>
      h1 _ (mul_pos (hS k) (Real.cos_pos_of_mem_Ioo (hV.angle_mem k)))).and
        self_mem_nhdsWithin)).exists
    exact ⟨r, h4, h2.le, h3⟩
  have hAc : Continuous fun p => (A p : ℂ) := continuous_subtype_val.comp A.continuous
  refine ⟨{p | (A p : ℂ).re ≤ r}, isClosed_le (Complex.continuous_re.comp hAc) continuous_const,
    disjoint_left.2 fun p hp hl => ?_, fun g w χ a hg hgu => ?_⟩
  · rw [hF.mem_last_iff] at hl
    rw [mem_ofPred_eq, hA, hl] at hp
    simp at hp
    linarith
  -- the vertex is not on the sides
  have hend : Fin B.number → r < (A w : ℂ).re := fun k => by
    obtain ⟨n, hn, -⟩ := B.exists_isOfType_fibration
    have : Nontrivial (Fin B.number) := Fin.nontrivial_iff_two_le.2 (by have := k.pos; omega)
    obtain ⟨j, hj⟩ := exists_ne k
    by_contra! hw
    have h1 : ∀ k, ∃ s : ℝ, B.inclusion w = B.tunnel k (sidePoint (h k) (Circle.exp s)) :=
      fun k => by
        have h2 := (hgu k 0 (by simp)).2
        rw [hg.apply_zero] at h2
        exact (h2.resolve_left (not_not.2 hw)).imp fun s hs => hs.2
    obtain ⟨s, e⟩ := h1 k
    obtain ⟨s', e'⟩ := h1 j
    exact hj (B.eq_of_tunnel_eq (hh j) (e'.symm.trans e)).1
  have htop := fun k => exists_inclusion_eq_top hA (hh k) (hg.contMDiff k) (hg.mfderiv_ne_zero k)
    (hV.angle_mem k) (hr k) ⟨1 / 2, by norm_num, by
      obtain ⟨b, -, hb⟩ := hg.exists_apply_half k
      have h1 := hb.self_of_nhds
      rw [add_zero, mul_zero] at h1
      rw [h1, hV.strip_middle, add_zero]⟩
    (by rw [hg.apply_zero]; exact (hend k).le) (by rw [hg.apply_one]; exact (hend k).le)
    fun u hu hur => (hgu k u hu).2.resolve_left (not_not.2 hur.le)
  choose u₀ hu₀ e₀ hside using htop
  obtain ⟨η, hη, hgη⟩ : ∃ η > (0 : ℝ), ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (A (g k u) : ℂ).im < -η := by
    have h1 : ∀ k, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, (A (g k u) : ℂ).im < -η := fun k => by
      obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
        (Complex.continuous_im.comp (hAc.comp (hg.contMDiff k).continuous)).continuousOn
      filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 (hgu k u hu).1)] with η hη v hv
      exact (hmax hv).trans_lt (lt_neg_of_lt_neg hη.2)
    obtain ⟨η, h2, h3⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    exact ⟨η, h3, h2⟩
  refine ⟨η, hη, fun ψ c hψ hψp => ?_⟩
  obtain ⟨T', δ, F', hF', harc⟩ := B.exists_isStripBook
  obtain ⟨C, hC'⟩ : ∃ C : Fin B.number → Set X.carrier,
    C = fun j => (fun s => F' j (s, 0)) '' Icc 0 1 := ⟨_, rfl⟩
  have hC : ∀ i, (fun y => B.strip i (0, y)) '' Icc (-1) 1 = C i \ B.tube.openTube :=
    fun i => hC' ▸ (harc i).1
  -- the columns
  have hcol : ∀ p, (A p : ℂ).im < -η → ∃ a ∈ Ioo 0 π, ρ (B.turn (-a) (B.inclusion p)) = -1 ∧
      ∀ j, ψ (B.inclusion p) ∈ C j ↔ B.turn (-a) (B.inclusion p) ∈ C j := fun p hp => by
    have h1 : (ρ (B.inclusion p)).im < -η := by simpa [hA] using hp
    obtain ⟨h2, -, -, h3⟩ := hψp p h1.le
    exact exists_turn_mem_arc_iff (fun j => hC' ▸ (harc j).2) (by linarith) h2
      (h3.imp_right fun ⟨t, w, l, h4, _, h5⟩ => ⟨t, w, l, h4, h5⟩)
  have htun : ∀ p k v, |v 2| ≤ 1 → (A p : ℂ).im < -η → B.inclusion p = B.tunnel k v →
      ∀ j, ψ (B.inclusion p) ∈ C j ↔ j = k ∧ v 1 = 0 := fun p k v hv hp e j => by
    obtain ⟨a, ha, h1, h2⟩ := hcol p hp
    rw [e] at h1
    rw [h2, e, (B.turn_neg_tunnel ha h1).2, strip_mem_arc_iff hC hv]
  have hcross : ∀ j k, ∀ u ∈ Icc (0 : ℝ) 1, ψ (B.inclusion (g k u)) ∈ C j ↔ j = k ∧ u = u₀ k := by
    intro j k u hu
    constructor
    · intro hj
      obtain ⟨a, ha, h1, h2⟩ := hcol _ (hgη k u hu)
      have h3 := le_angle_of_turn_mem_arc hC ha h1 ((h2 j).1 hj)
      have h4 : (A (g k u) : ℂ).re ≤ r := by
        have h5 : ρ (B.inclusion (g k u)) = -(Circle.exp a : ℂ) := by
          rw [B.isPageTunnels.isPageTurn.2.2.2 _ _ (notMem_binding (T := S.tube.1) fun hm =>
            B.inclusion_notMem _ (S.tube.1.closedTube_eq.symm.subset (Or.inl hm)))] at h1
          rw [← one_mul (ρ _), ← Circle.coe_one, ← Circle.exp_zero, ← add_neg_cancel a,
            Circle.exp_add, Circle.coe_mul, mul_assoc, h1, mul_neg_one]
        rw [hA, h5, map_neg, neg_neg, Complex.conj_re, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re]
        exact (Real.cos_le_cos_of_nonneg_of_le_pi (Real.arctan_nonneg.2 (by norm_num)) ha.2.le
          h3).trans hr0
      obtain ⟨s, hs, e⟩ := (hgu k u hu).2.resolve_left (not_not.2 h4)
      obtain ⟨rfl, h5⟩ := (htun _ k _ (by rw [sidePoint_two]; exact hh k) (hgη k u hu) e j).1 hj
      refine ⟨rfl, ?_⟩
      have h6 : s = 0 := by
        have h7 : √(sideSq (h j)) * Real.sin s = 0 := by
          simpa [Surgery.sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using h5
        exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hs.1, Real.pi_pos])
          (by linarith [hs.2, Real.pi_pos])).1 ((mul_eq_zero.1 h7).resolve_left (hS j).ne')
      refine ((hg.eq_of_eq j j _ (hu₀ j) u hu (B.injective_inclusion ?_)).2).symm
      rw [e₀, e, h6, Circle.exp_zero]
    · rintro ⟨rfl, rfl⟩
      exact (htun _ j _ (by rw [sidePoint_two]; exact hh j) (hgη j _ hu) (e₀ j) j).2
        ⟨rfl, by simp [Surgery.sidePoint]⟩
  have hs : ∀ k, ∃ s ∈ Icc (0 : ℝ) 1, F' k (s, 0) = ψ (B.inclusion (g k (u₀ k))) := fun k =>
    (hC' ▸ (hcross k k _ (Ioo_subset_Icc_self (hu₀ k))).2 ⟨rfl, rfl⟩ :)
  choose s₀ hs₀ hsu using hs
  have hψu := fun k => hψp (g k (u₀ k)) (by
    simpa [hA] using (hgη k _ (Ioo_subset_Icc_self (hu₀ k))).le)
  have hK : ∀ k, F' k (s₀ k, 0) ∉ ⋃ i, range (K i) := fun k => hsu k ▸ (hψu k).2.1
  have hs₁ : ∀ k, s₀ k ∈ Ioo (0 : ℝ) 1 := fun k => by
    refine ⟨(hs₀ k).1.lt_of_ne fun e => hK k ?_, (hs₀ k).2.lt_of_ne fun e => hK k ?_⟩
    · obtain ⟨j, t, c, m, -, -, -, h1⟩ := hF'.isStripSystem.exists_end_zero k
      rw [← e, h1 0 ⟨le_rfl, hF'.isStripSystem.pos.le⟩ 0 (by norm_num)]
      simp only [mul_zero, neg_zero, Complex.ofReal_zero, T'.core]
      exact mem_iUnion.2 ⟨j, mem_range_self _⟩
    · obtain ⟨j, t, c, m, -, -, -, h1⟩ := hF'.isStripSystem.exists_end_one k
      rw [e, h1 1 ⟨by linarith [hF'.isStripSystem.pos], le_rfl⟩ 0 (by norm_num)]
      simp only [sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T'.core]
      exact mem_iUnion.2 ⟨j, mem_range_self _⟩
  refine ⟨T', δ, F', s₀, u₀, hF', fun k => ⟨hs₁ k, hu₀ k, hsu k⟩, fun j k s hs u hu e =>
    (hcross j k u hu).1 (hC' ▸ ⟨s, hs, e⟩), fun k => ?_⟩
  -- the loop crosses the arc
  obtain ⟨hφ, hi⟩ := B.isTunnelCharts.1 k
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u => ψ (B.inclusion (g k u)) :=
    ψ.contMDiff.comp (((contMDiff_level B.isCollar.isLocalDiffeomorph).comp
      B.toLevel.contMDiff).comp (hg.contMDiff k))
  have hfs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F' k) (s₀ k, 0) :=
    (hF'.isStripSystem.contMDiffOn k).contMDiffAt (prod_mem_nhds
      (Ioo_mem_nhds (hs₁ k).1 (hs₁ k).2) (Ioo_mem_nhds (by norm_num) (by norm_num)))
  have hy : ψ.symm (ψ (B.inclusion (g k (u₀ k)))) = B.tunnel k (sidePoint (h k) 1) := by
    rw [ψ.symm_apply_apply, e₀]
  refine mfderiv_ne_smul_of_deriv_ne_zero (Θ := fun y => invFun (B.tunnel k) (ψ.symm y) 1)
    (hγ.mdifferentiable (by simp) _) (hfs.mdifferentiableAt (by simp)) ?_ (hsu k) ?_ ?_
  · have h1 := (Manifold.contMDiffAt_invFun_of_isLocalDiffeomorph hφ hi ⟨_, hy.symm⟩).comp _
      ψ.symm.contMDiff.contMDiffAt
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contMDiff.contMDiffAt.comp _
      h1).mdifferentiableAt (by simp)
  · have hc : Tendsto (fun t => F' k (t, 0)) (𝓝 (s₀ k)) (𝓝 (ψ (B.inclusion (g k (u₀ k))))) := by
      rw [← hsu]
      exact hfs.continuousAt.tendsto.comp (Continuous.prodMk_left (0 : ℝ)).continuousAt
    have hN : B.tunnel k '' {v | |v 2| < 1 ∧ (ρ (B.tunnel k v)).im < -η} ∈
        𝓝 (ψ.symm (ψ (B.inclusion (g k (u₀ k))))) := by
      rw [hy]
      refine (isOpenEmbedding_chart B.isTunnelCharts k).isOpenMap.image_mem_nhds ?_
      have h1 : Continuous fun v => (ρ (B.tunnel k v)).im := by
        simp_rw [B.angle_tunnel]
        fun_prop
      refine ((isOpen_lt (f := fun v : EuclideanSpace ℝ (Fin 3) => |v 2|) (by fun_prop)
        continuous_const).inter (isOpen_lt h1 continuous_const)).mem_nhds ⟨?_, ?_⟩
      · show |sidePoint (h k) 1 2| < 1
        rw [sidePoint_two, abs_of_pos (hV.height_mem k).1]
        linarith [(hV.height_mem k).2]
      · show (ρ (B.tunnel k (sidePoint (h k) 1))).im < -η
        rw [← e₀]
        simpa [hA] using hgη k _ (Ioo_subset_Icc_self (hu₀ k))
    filter_upwards [hc.eventually (ψ.symm.continuous.continuousAt.preimage_mem_nhds hN),
      Ioo_mem_nhds (hs₁ k).1 (hs₁ k).2, hc.eventually (hψu k).2.2.1.eventuallyEq_nhds]
      with t ⟨v, ⟨hv, hvη⟩, e⟩ ht hct
    obtain ⟨h1, h2⟩ := hF'.isStripSystem.mem_page k (t, 0) ⟨ht, by norm_num⟩
    obtain ⟨p, hp⟩ := exists_inclusion_eq_of_angle hψ h1 h2 hct
    have h3 : B.inclusion p = B.tunnel k v := by rw [e, ← hp, ψ.symm_apply_apply]
    have h4 : (A p : ℂ).im < -η := by
      rw [hA, h3]
      simpa using hvη
    have h5 := (htun p k v hv.le h4 h3 k).1 (by
      rw [hp, hC']
      exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    rw [← e, leftInverse_invFun hi, h5.2]
  · simpa [comp_def] using (B.deriv_tunnelCoordinate_ne_zero (hh k) (hg.contMDiff k)
      (hg.mfderiv_ne_zero k _) (hside k)).2

end FurtherProofs.ContactClass.BookFrame
