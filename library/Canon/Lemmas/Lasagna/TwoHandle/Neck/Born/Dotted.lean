/-
A small dotted sphere about the middle of the arc, moved onto the born sphere.
-/
import Canon.Lemmas.Lasagna.FrameCombination
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Coordinates
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Move
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Surface
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.Resize
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Raise
import Canon.Lemmas.Manifold.LineScale

/-!
# A dotted sphere becomes the born sphere

A dotted sphere centred on a cocore at the middle of the arc, beside a standard body of half the
radius, is moved through transverse fillings onto the born sphere with its bases and framing, and
its dot into the shell `g (r B)` outside half the radius.

The dot is first squeezed into a thin slab over a neighbourhood of the equator.  The length of the
framing is then normalised along the lines which cross the slice, which keeps the slab; the
radial move and the turning of the framing carry the slab into the ball.

## Main definitions and results

* `Lasagna.BornSphere.slabEquiv`: the coordinates of the slice and the height over it.
* `Lasagna.Surface.mem_frames_of_mem_frames`: one common basis gives all bases at its point.
* `Lasagna.HandleChart.exists_bornDotted`: **the move**.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function

noncomputable section

namespace Lasagna

open FoldModel LevelSheet BornSphere

/-- Two surfaces with a common positive basis have the same positive bases at its point. -/
theorem Surface.mem_frames_of_mem_frames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {S S' : Surface I W}
    {p : TangentBundle I W × TangentBundle I W} (hp : p ∈ S.frames) (hp' : p ∈ S'.frames)
    {q : TangentBundle I W × TangentBundle I W} (hq : q ∈ S.frames)
    (hpq : q.1.proj = p.1.proj) : q ∈ S'.frames := by
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, -, hi, -, -, -, -, -, -, hfr, -⟩ := S.exists_parametrization'
  rw [hfr] at hp hq
  obtain ⟨s, e, he, rfl⟩ := hp
  obtain ⟨s', f, hf, rfl⟩ := hq
  obtain rfl : s' = s := hi hpq
  have hdet : 0 < e.det f := (Module.Basis.orientation_eq_iff_det_pos e f).1 (he.trans hf.symm)
  rw [Module.Basis.det_apply, Matrix.det_fin_two] at hdet
  simp only [Module.Basis.toMatrix_apply] at hdet
  have h := S'.mem_frames_of_combination hp' (a := e.repr (f 0) 0) (b := e.repr (f 0) 1)
    (c := e.repr (f 1) 0) (d := e.repr (f 1) 1) (by linarith)
  have hsum : ∀ j, f j = e.repr (f j) 0 • e 0 + e.repr (f j) 1 • e 1 := fun j => by
    conv_lhs => rw [← e.sum_repr (f j), Fin.sum_univ_two]
  simpa only [← map_smul, ← map_add, ← hsum] using h

namespace BornSphere

/-- The slice and the height over it as coordinates of `ℂ × ℂ`. -/
def slabEquiv : (Slice × ℝ) ≃L[ℝ] ℂ × ℂ :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.equivRealProdCLM.symm)

theorem slabEquiv_apply (y : Slice) (u : ℝ) :
    slabEquiv (y, u) = (y.1, (⟨y.2, u⟩ : ℂ)) := by
  refine Prod.ext rfl ?_
  show Complex.equivRealProdCLM.symm (y.2, u) = _
  exact Complex.equivRealProdCLM.symm_apply_eq.2 rfl

theorem slabEquiv_symm_apply (v : ℂ × ℂ) : slabEquiv.symm v = ((v.1, v.2.re), v.2.im) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, slabEquiv_apply]

theorem slabEquiv_zero (y : Slice) : slabEquiv (y, 0) = lift y := by
  rw [slabEquiv_apply, lift_apply]
  exact Prod.ext rfl (Complex.ext rfl rfl)

theorem slabEquiv_normal (c : ℝ) :
    slabEquiv (0, c) = ((0 : ℂ), (c : ℂ) * Complex.I) := by
  rw [slabEquiv_apply]
  exact Prod.ext rfl (Complex.ext (by simp) (by simp))

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {r δ θ : ℝ}

/-- The tube coordinates map the box into the domain of the chart. -/
theorem bornTube_mem (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ) {v : ℂ × ℂ}
    (hv : v ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) : bornTube k i v ∈ handleDomain :=
  ⟨mem_ball_zero_iff.2 (show ‖v.1‖ < 2 by linarith [mem_ball_zero_iff.1 hv.1, hr.1]),
    mem_ball_zero_iff.2 (hbox.norm_lt hv.2)⟩

/-- The differential of the tube coordinates. -/
theorem hasFDerivAt_bornTube (v : ℂ × ℂ) :
    HasFDerivAt (bornTube k i) ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((fderiv ℝ (arcTube k i) v.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) v :=
  hasFDerivAt_fst.prodMk
    (((contDiff_arcTube k i).differentiable (by simp) v.2).hasFDerivAt.comp v hasFDerivAt_snd)

/-- The tube coordinates on vectors of the slice. -/
theorem fderiv_bornTube_lift (q u : Slice) :
    fderiv ℝ (bornTube k i) (lift q) (lift u) = bornVector k i q u := by
  have h1 : HasDerivAt (fun s : ℝ => arcTube k i (s : ℂ))
      (fderiv ℝ (arcTube k i) (q.2 : ℂ) 1) q.2 :=
    (((contDiff_arcTube k i).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq
      q.2 (Complex.ofRealCLM.hasDerivAt (x := q.2)) rfl
  rw [show (fun s : ℝ => arcTube k i (s : ℂ)) = bornArc k i from
    funext (arcTube_ofReal k i)] at h1
  rw [(hasFDerivAt_bornTube _).fderiv]
  refine Prod.ext rfl ?_
  show fderiv ℝ (arcTube k i) (q.2 : ℂ) (u.2 : ℂ) = u.2 • deriv (bornArc k i) q.2
  rw [h1.deriv, ← map_smul]
  simp

theorem bornTube_lift (q : Slice) : bornTube k i (lift q) = bornPoint k i q := by
  simp [bornTube, bornPoint, lift_apply, arcTube_ofReal]

/-- **A slab about the equator which the move carries beyond `‖w‖ = 2 - r`**, all the way through
the second isotopy. -/
theorem exists_equatorSlab (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ) {ρ : ℝ}
    {Θa Θb : ℝ → ℂ × ℂ → ℂ × ℂ} (hΘa : ContDiff ℝ ∞ (Θa 1)) (hΘb : ContDiff ℝ ∞ (uncurry Θb))
    (hinj : Injective (Θb 1)) (hfix : ∀ t, ∀ v ∈ lift '' bornSet r, Θb t v = v)
    (hrad : ∀ y : Slice, ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2 →
      ∃ t : ℝ, 0 < t ∧ bornCentre + t • (y - bornCentre) ∈ bornSet r ∧
        (Θb 1 ∘ Θa 1) (lift y) = lift (bornCentre + t • (y - bornCentre))) :
    ∃ (U : Set Slice) (ε : ℝ), IsOpen U ∧ 0 < ε ∧ ε ≤ θ ∧
      (∀ y : Slice, ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2 → y.2 = 1 / 2 → y ∈ U) ∧
      ∀ y ∈ U, ∀ u : ℝ, |u| < ε → ∀ t ∈ Icc (0 : ℝ) 1,
        Θb t (Θa 1 (slabEquiv (y, u))) ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ ∧
          2 - r < ‖(Θb t (Θa 1 (slabEquiv (y, u)))).1‖ := by
  set O' : Set (ℂ × ℂ) := ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ ∩ {v | 2 - r < ‖v.1‖}
  have hO' : IsOpen O' := (isOpen_ball.prod (isOpen_arcBox δ θ)).inter
    (isOpen_lt continuous_const continuous_fst.norm)
  set G : Set (Slice × ℝ) := {x | ∀ t ∈ Icc (0 : ℝ) 1, Θb t (Θa 1 (slabEquiv x)) ∈ O'}
  have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun x hx =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => by
      have hc : Continuous fun z : (Slice × ℝ) × ℝ => Θb z.2 (Θa 1 (slabEquiv z.1)) :=
        hΘb.continuous.comp (continuous_snd.prodMk
          (hΘa.continuous.comp (slabEquiv.continuous.comp continuous_fst)))
      exact hc.continuousAt.preimage_mem_nhds (hO'.mem_nhds (hx t ht))
  set K : Set Slice := {y | ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2 ∧ y.2 = 1 / 2}
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : ℂ) |ρ|).prod (isCompact_singleton (x := (1 / 2 : ℝ))))
      |>.of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)) ?_
    rintro y ⟨h1, h2⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, h2⟩
    rw [h2, sub_self, zero_pow two_ne_zero, add_zero, sq_eq_sq_iff_abs_eq_abs, abs_norm] at h1
    exact h1.le
  obtain ⟨U, J, hU, hJ, hKU, h0J, hUJ⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : ℝ))) hG fun x hx => by
      obtain ⟨y, u⟩ := x
      obtain ⟨⟨hy, hy2⟩, hu⟩ := hx
      obtain rfl : u = 0 := hu
      intro t _
      obtain ⟨s, hs, hq, hΦ⟩ := hrad y hy
      set q := bornCentre + s • (y - bornCentre)
      have hlq : lift q ∈ lift '' bornSet r := mem_image_of_mem _ hq
      have ha : Θa 1 (lift y) = lift q := hinj (hΦ.trans (hfix 1 _ hlq).symm)
      rw [slabEquiv_zero, ha, hfix t _ hlq]
      have hq2 : q.2 = 1 / 2 := by
        show 1 / 2 + s * (y.2 - 1 / 2) = 1 / 2
        rw [hy2, sub_self, mul_zero, add_zero]
      have hd := depth_eq_one_of_zero hq.1
        (by rw [hq2, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two])
      have hn : ‖q.1‖ = 2 - 3 * r / 4 := by
        unfold bornDepth at hd
        field_simp [hr.1.ne'] at hd
        linarith
      refine ⟨⟨mem_ball_zero_iff.2 (show ‖q.1‖ < _ by linarith [hr.1]), ?_, ?_⟩,
        show 2 - r < ‖q.1‖ by linarith [hr.1]⟩
      · simp only [lift_apply, mem_preimage, Complex.ofReal_re, hq2]
        exact ⟨by linarith [hbox.pos], by linarith [hbox.pos]⟩
      · simp [lift_apply, hbox.thick_pos]
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.1 hJ 0 (h0J rfl)
  refine ⟨U, min ε θ, hU, lt_min hε hbox.thick_pos, min_le_right _ _,
    fun y hy hy2 => hKU ⟨hy, hy2⟩, fun y hy u hu t ht => ?_⟩
  exact hUJ (mk_mem_prod hy (hεJ (mem_ball_zero_iff.2
    (by rw [Real.norm_eq_abs]; exact hu.trans_le (min_le_left _ _))))) t ht

/-- The point of a chart over a point of the slice. -/
def slicePoint (e : ℝ) (c : Space) (y : Slice) : Space :=
  c + !₂[e * y.1.re, y.1.im, e * (y.2 - 1 / 2), 0]

variable {e e' : ℝ} {c : Space}

theorem bornAffine_slicePoint (he : e ^ 2 = 1) (y : Slice) :
    bornAffine e e' c (slicePoint e c y) = lift y := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [bornAffine, slicePoint, lift_apply]
  · linear_combination y.1.re * he
  · linear_combination (y.2 - 1 / 2) * he

theorem norm_slicePoint_sub (he : e ^ 2 = 1) (y : Slice) :
    ‖slicePoint e c y - c‖ ^ 2 = ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  simp [slicePoint]
  linear_combination (y.1.re ^ 2 + (y.2 - 1 / 2) ^ 2) * he

theorem slicePoint_mem_roundSphere (he : e ^ 2 = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) {y : Slice}
    (hy : ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2) : slicePoint e c y ∈ roundSphere c ρ :=
  ⟨(pow_left_inj₀ (norm_nonneg _) hρ two_ne_zero).1 ((norm_slicePoint_sub he y).trans hy),
    by simp [slicePoint]⟩

theorem exists_slicePoint_eq (he : e ^ 2 = 1) {ρ : ℝ} {x : Space} (hx : x ∈ roundSphere c ρ) :
    ∃ y : Slice, ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2 ∧ slicePoint e c y = x := by
  obtain ⟨hn, h3⟩ := hx
  have e1 : slicePoint e c (⟨e * (x 0 - c 0), x 1 - c 1⟩, 1 / 2 + e * (x 2 - c 2)) = x := by
    ext j
    fin_cases j <;> simp [slicePoint, h3]
    · linear_combination (x 0 - c 0) * he
    · linear_combination (x 2 - c 2) * he
  refine ⟨_, ?_, e1⟩
  rw [← norm_slicePoint_sub (c := c) he, e1, hn]

theorem contDiff_slicePoint : ContDiff ℝ ∞ (slicePoint e c) := by
  refine contDiff_const.add (contDiff_euclidean.2 fun j => ?_)
  fin_cases j <;> simp
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · fun_prop
  · exact contDiff_const

/-- A positive pair of vectors tangent to the round sphere of the slice. -/
theorem exists_tangentPair {d : Space} (h3 : d 3 = 0) (hd : d ≠ 0) :
    ∃ u v : Space, inner ℝ d u = 0 ∧ inner ℝ d v = 0 ∧ u 3 = 0 ∧ v 3 = 0 ∧
      0 < sliceTriple d u v := by
  have hinner : ∀ u : Space, inner ℝ d u = d 0 * u 0 + d 1 * u 1 + d 2 * u 2 + d 3 * u 3 :=
    fun u => by simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]
  by_cases h01 : d 0 = 0 ∧ d 1 = 0
  · refine ⟨!₂[1, 0, 0, 0], !₂[0, d 2, 0, 0], by simp [hinner, h01.1], by simp [hinner, h01.2],
      by simp, by simp, ?_⟩
    have h2 : d 2 ≠ 0 := fun h2 => hd (by ext j; fin_cases j <;> simp [h01.1, h01.2, h2, h3])
    simp [sliceTriple, h01.1, h01.2]
    exact h2
  · refine ⟨!₂[-d 1, d 0, 0, 0], !₂[-(d 0 * d 2), -(d 1 * d 2), d 0 * d 0 + d 1 * d 1, 0],
      by simp [hinner]; ring, by simp [hinner, h3]; ring, by simp, by simp, ?_⟩
    have hs : 0 < d 0 * d 0 + d 1 * d 1 := by
      rcases not_and_or.1 h01 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h)
    simp [sliceTriple]
    nlinarith [mul_self_nonneg (d 2), mul_pos hs hs, mul_nonneg hs.le (mul_self_nonneg (d 2))]

end BornSphere

namespace HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {r δ θ : ℝ} {H : HandleChart o g η T}

omit [T2Space W] in
/-- The handle over the tube coordinates is a chart on the box. -/
theorem isLocalDiffeomorphAt_bornTube (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ)
    {v : ℂ × ℂ} (hv : v ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (H i ∘ bornTube k i) v := by
  refine IsLocalDiffeomorphAt.comp (hg := H.isLocalDiffeomorphAt' i _ (bornTube_mem hr hbox hv))
    (hf := ?_)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => (contDiff_bornTube k i).contMDiff y) ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_bornTube v).fderiv]
  exact Bijective.prodMap bijective_id (hbox.bijective_fderiv hv.2)

omit [T2Space W] in
theorem injOn_bornTube (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ) :
    InjOn (H i ∘ bornTube k i) (ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) := fun a ha b hb e => by
  have e' := (H.injective' i i _ (bornTube_mem hr hbox ha) _ (bornTube_mem hr hbox hb) e).2
  exact Prod.ext (congrArg Prod.fst e' :) (hbox.injOn ha.2 hb.2 (congrArg Prod.snd e' :))

omit [T2Space W] in
/-- In the tube coordinates the cocores are the plane `w = 0`. -/
theorem mem_cocore_bornTube_iff (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ)
    {v : ℂ × ℂ} (hv : v ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) (l : Fin m) :
    (∃ z : ℂ, ‖z‖ < 1 ∧ (H i ∘ bornTube k i) v = H l (0, z)) ↔ l = i ∧ v.1 = 0 := by
  constructor
  · rintro ⟨z, hz, e⟩
    obtain ⟨hl, e'⟩ := H.injective' i l _ (bornTube_mem hr hbox hv) _
      ⟨by simp, mem_ball_zero_iff.2 hz⟩ e
    exact ⟨hl.symm, (congrArg Prod.fst e' :)⟩
  · rintro ⟨rfl, h0⟩
    exact ⟨arcTube k l v.2, hbox.norm_lt hv.2, by simp [bornTube, h0]⟩

omit [T2Space W] in
/-- Points of the box beyond `‖w‖ = 2 - r` lie in the ball `g (r B)`. -/
theorem bornTube_mem_image_ball (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ)
    {v : ℂ × ℂ} (hv : v ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) (hw : 2 - r < ‖v.1‖) :
    (H i ∘ bornTube k i) v ∈ g '' ball (0 : EuclideanSpace ℝ (Fin 4)) r := by
  have h2 : ‖v.1‖ < 2 := by linarith [mem_ball_zero_iff.1 hv.1, hr.1]
  refine ⟨_, mem_ball_zero_iff.2 ?_,
    (H.eq_radial' i v.1 (arcTube k i v.2) (by linarith [hr.2]) h2 (hbox.norm_lt hv.2)).symm⟩
  rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_of_mem_sphere, mul_one]
  linarith

/-- A standard filling of half the radius stays out of the box. -/
theorem IsStandard.notMem_bornTube (hm : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hbox : IsArcBox k i δ θ) {D₀ : Diagram Ls (cable T k)}
    {G₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hG : H.IsStandard (r / 2) D₀ G₀)
    {v : ℂ × ℂ} (hv : v ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) :
    (H i ∘ bornTube k i) v ∉ G₀.surface.carrier ∧
      ∀ j, (H i ∘ bornTube k i) v ∉ (G₀.ball j).image := by
  have hin : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g ((r / 2) • p) ≠ (H i ∘ bornTube k i) v := fun p hp e => by
    have hn : ‖(r / 2) • p‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1])]
      exact mul_le_of_le_one_right (by linarith [hr.1]) (mem_closedBall_zero_iff.1 hp)
    obtain ⟨-, -, h⟩ :=
      H.radialTube_of_eq hm i (bornTube_mem hr hbox hv) (by linarith [hr.2]) e.symm
    have h' : ‖v.1‖ = 2 - ‖(r / 2) • p‖ := h
    linarith [mem_ball_zero_iff.1 hv.1]
  refine ⟨fun hx => ?_, fun j hx => ?_⟩
  · rw [hG.2.2.1] at hx
    rcases hx with ⟨a, w, hw, e⟩ | ⟨p, hp, e⟩
    · obtain ⟨hia, e'⟩ := H.injective' i a.1 _ (bornTube_mem hr hbox hv) _
        ⟨mem_ball_zero_iff.2 (show ‖w‖ < 2 by linarith [hr.1]),
          mem_ball_zero_iff.2 a.norm_point_lt⟩ e
      exact hbox.ne_point v.2 hv.2 a hia.symm (congrArg Prod.snd e' :)
    · exact hin p (D₀.carrier_subset' hp) e
  · obtain ⟨p, hp, e⟩ := hx
    rw [hG.2.1 j p hp] at e
    exact hin _ (ball_subset_closedBall (D₀.image_subset' j (mem_image_of_mem _ hp))) e

omit [T2Space W] in
/-- A chart carries vectors of the slice to those of the born sphere. -/
theorem tangentMap_bornTube (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ θ) {v : ℂ × ℂ}
    (hv : v ∈ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ) (w : ℂ × ℂ) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ bornTube k i) ⟨v, w⟩ =
      H.push i (bornTube k i v) (fderiv ℝ (bornTube k i) v w) := by
  rw [tangentMap_comp_at (⟨v, w⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
    ((H.isLocalDiffeomorphAt' i _ (bornTube_mem hr hbox hv)).contMDiffAt.mdifferentiableAt
      (by simp))
    ((contDiff_bornTube k i).differentiable (by simp) v).mdifferentiableAt, HandleChart.push]
  congr 1
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

/-- **The endgame at a cocore: a dotted sphere becomes the born sphere.**  Beside a standard body
of radius `r / 2`, a dotted sphere centred at the middle of the arc is moved through transverse
fillings to the born sphere, its dot into `g (r B)`. -/
theorem exists_bornDotted (hm : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hbox : IsArcBox k i δ θ) {e e' : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) {c : Space}
    {ρ R : ℝ} (hρ : ρ < 1 / 2)
    (hsub : bornAffine e e' c '' ball c R ⊆ ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ)
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
    {G₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {D₀ : Diagram Ls (cable T k)}
    (hG : H.IsStandard (r / 2) D₀ G₀)
    (h : H.IsLensSphere i (H i ∘ bornTube k i ∘ bornAffine e e' c) c ρ R F)
    (hb : IsBody (H i ∘ bornTube k i ∘ bornAffine e e' c) c R G₀ F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls,
      H.TransverseIsotopic F F' ∧
      (∀ j, EqOn (F'.ball (some j)).toFun (G₀.ball j).toFun (closedBall 0 1)) ∧
      (F'.ball none).image ⊆ g '' ball (0 : EuclideanSpace ℝ (Fin 4)) r ∧
      (∀ x, ‖x‖ ≤ r / 2 → g x ∉ (F'.ball none).image) ∧
      Disjoint (F'.ball none).image G₀.surface.carrier ∧
      (F'.ball none).image ∩ H.bornCarrier k i r = (F'.ball none).toFun '' flatDisc ∧
      F'.surface.carrier =
        (G₀.surface.carrier ∪ H.bornCarrier k i r) \ (F'.ball none).toFun '' ball 0 1 ∧
      F'.surface.frames = {p | (p ∈ G₀.surface.frames ∨ p ∈ H.bornFrames k i r) ∧
        p.1.proj ∉ (F'.ball none).toFun '' ball 0 1} ∧
      F'.surface.normal = {v | (v ∈ G₀.surface.normal ∨ v ∈ H.bornNormal k i r) ∧
        v.proj ∉ (F'.ball none).toFun '' ball 0 1} := by
  have hρ0 := h.pos
  set O₀ : Set (ℂ × ℂ) := ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ θ with hO₀
  set A := bornAffine e e' c with hA
  set p : ℂ × ℂ → W := H i ∘ bornTube k i with hp
  set q : Space → W := p ∘ A with hq
  have hO₀o : IsOpen O₀ := isOpen_ball.prod (isOpen_arcBox δ θ)
  have hpd : ∀ v ∈ O₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ p v := fun v hv =>
    isLocalDiffeomorphAt_bornTube hr hbox hv
  have hpi : InjOn p O₀ := injOn_bornTube hr hbox
  have hB : ∀ x ∈ ball c R, A x ∈ O₀ := fun x hx => hsub (mem_image_of_mem _ hx)
  have hSB : roundSphere c ρ ⊆ ball c R := h.toIsDottedSphere.roundSphere_subset
  -- the move and its slab
  obtain ⟨Θa, Θb, hΘa, hΘb, hakeep, hbfix, hΦimg, hΦ⟩ :
      ∃ Θa Θb : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily O₀ Θa ∧
        Manifold.IsSupportedFamily O₀ Θb ∧ _ ∧ _ ∧ _ ∧ _ :=
    exists_bornMove hr hbox ⟨hρ0, hρ⟩ (μ := fun _ => e') contDiff_const
      fun _ _ h0 => by simp [h0] at he'
  obtain ⟨U, ε, hU, hε, hεθ, heq, hslab⟩ := exists_equatorSlab hr hbox (hΘa.contDiff 1) hΘb.1
    (hΘb.bijective 1).1 hbfix fun y hy => (hΦ y hy).1
  set O : Set Space := {x | (slabEquiv.symm (A x)).1 ∈ U ∧ |(slabEquiv.symm (A x)).2| < ε}
  have hO : IsOpen O := (hU.prod (isOpen_lt continuous_abs continuous_const)).preimage
    (slabEquiv.symm.continuous.comp contDiff_bornAffine.continuous)
  have hEO : ∀ x : Space, ‖x - c‖ = ρ → x 2 = c 2 → x 3 = c 3 → x ∈ O := fun x hn h2 h3 => by
    obtain ⟨y, hy, rfl⟩ := exists_slicePoint_eq he ⟨hn, h3⟩
    have hy2 : y.2 = 1 / 2 := by
      have h2' : e * (y.2 - 1 / 2) = 0 := by simpa [slicePoint] using h2
      rcases mul_eq_zero.1 h2' with h0 | h0
      · simp [h0] at he
      · linarith
    simp only [O, hA, mem_ofPred_eq, bornAffine_slicePoint he, ← slabEquiv_zero,
      ContinuousLinearEquiv.symm_apply_apply, abs_zero]
    exact ⟨heq y hy hy2, hε⟩
  obtain ⟨F₁, h₁, hb₁, hdot₁, hiso₁⟩ := h.exists_resized hF hb hρ0 h.two_mul_lt hO hEO
  have hF₁ : H.IsTransverse (fun j => (F₁.ball j).image) F₁.surface.frames :=
    hiso₁.isTransverse.2
  obtain ⟨l, hl, hn⟩ := h₁.exists_normal
  -- the scaling of the framing
  set V : Set Slice := {y | slicePoint e c y ∈ ball c R ∧ 0 < l (slicePoint e c y)} ∩
    {y | ‖y.1‖ < 2 - r / 2 ∧ y.2 ∈ Ioo (-δ) (1 + δ)} with hVdef
  have hlV : IsOpen {y | slicePoint e c y ∈ ball c R ∧ 0 < l (slicePoint e c y)} :=
    (hl.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioi).preimage
      contDiff_slicePoint.continuous
  have hV : IsOpen V := hlV.inter ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd))
  set Sρ : Set Slice := {y | ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2}
  have hS0 : ∀ y ∈ Sρ, slicePoint e c y ∈ roundSphere c ρ := fun y hy =>
    slicePoint_mem_roundSphere he hρ0.le hy
  have hSV : Sρ ⊆ V := fun y hy => by
    refine ⟨⟨hSB (hS0 y hy), (hn _ (hS0 y hy)).1⟩, ?_⟩
    have hm := hB _ (hSB (hS0 y hy))
    rw [hA, bornAffine_slicePoint he] at hm
    exact ⟨mem_ball_zero_iff.1 hm.1, by simpa [lift_apply] using hm.2.1⟩
  have hSc : IsCompact Sρ := by
    refine (isCompact_closedBall (0 : Slice) (|ρ| + 1)).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun y hy => mem_closedBall_zero_iff.2 ?_
    have h1 : ‖y.1‖ ≤ |ρ| := by
      rw [← abs_norm, ← sq_le_sq]
      nlinarith [sq_nonneg (y.2 - 1 / 2), show _ = _ from hy]
    have h2 : |y.2 - 1 / 2| ≤ |ρ| := by
      rw [← sq_le_sq]
      nlinarith [sq_nonneg ‖y.1‖, show _ = _ from hy]
    refine max_le (by linarith [abs_nonneg ρ]) ?_
    rw [Real.norm_eq_abs]
    linarith [abs_le.1 h2, abs_sub_abs_le_abs_sub y.2 (1 / 2),
      abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  obtain ⟨S, hS, hSfst, hSfix, hSder⟩ := Manifold.exists_supportedFamily_scaleNormal slabEquiv
    hSc hV hSV (a := fun y => (l (slicePoint e c y))⁻¹)
    (((hl.comp contDiff_slicePoint.contDiffOn fun y hy => hy.1.1)).inv fun y hy => hy.1.2.ne')
    (fun y hy => inv_pos.2 hy.1.2) hε
  have hSO₀ : slabEquiv '' (V ×ˢ Ioo (-ε) ε) ⊆ O₀ := by
    rintro _ ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
    rw [slabEquiv_apply]
    exact ⟨mem_ball_zero_iff.2 hy.2.1, hy.2.2, ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  have hSslab : ∀ (t : ℝ) (v : ℂ × ℂ), (slabEquiv.symm v).1 ∈ U →
      |(slabEquiv.symm v).2| < ε →
        (slabEquiv.symm (S t v)).1 ∈ U ∧ |(slabEquiv.symm (S t v)).2| < ε := fun t v hv hv' => by
    refine ⟨by rwa [hSfst], ?_⟩
    by_cases hm : v ∈ slabEquiv '' (V ×ˢ Ioo (-ε) ε)
    · obtain ⟨z, hz, e0⟩ := hS.mapsTo t hm
      rw [← e0, ContinuousLinearEquiv.symm_apply_apply]
      exact abs_lt.2 hz.2
    · rwa [hS.eq_of_notMem t hm]
  -- the first isotopy
  have hA₁ := hΘa.comp (hS.mono hSO₀)
  obtain ⟨ψa, hψa, hψa0, hψab, ⟨Ca, hCa, hCaO, -, houta⟩, happa, htana⟩ :=
    exists_isotopy_implant hO₀o hpd hpi subset_rfl hA₁
  obtain ⟨ψb, hψb, hψb0, hψbb, ⟨Cb, hCb, hCbO, -, houtb⟩, happb, htanb⟩ :=
    exists_isotopy_implant hO₀o hpd hpi subset_rfl hΘb
  have hnear : ∀ {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} {C : Set (ℂ × ℂ)}, IsCompact C → C ⊆ O₀ →
      (∀ u, ∀ x ∉ p '' C, ψ u x = x) → ∀ u, ∀ x ∉ p '' O₀, ψ u =ᶠ[𝓝 x] _root_.id :=
    fun {ψ C} hC hCO hout u x hx => by
    have hcl : IsClosed (p '' C) := (hC.image_of_continuousOn fun z hz =>
      (hpd z (hCO hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun hm => hx (image_mono hCO hm)] with y hy
    exact hout u y hy
  have hna := hnear hCa hCaO houta
  have hnb := hnear hCb hCbO houtb
  have hG₀out : ∀ x, (x ∈ G₀.surface.carrier ∨ ∃ j, x ∈ (G₀.ball j).image) → x ∉ p '' O₀ := by
    rintro x hx ⟨v, hv, rfl⟩
    rcases hx with hx | ⟨j, hx⟩
    · exact (hG.notMem_bornTube hm hr hbox hv).1 hx
    · exact (hG.notMem_bornTube hm hr hbox hv).2 j hx
  have hka : ∀ u, H.KeepsCocores (ψa u) := fun u => H.keepsCocores_of_chart (q := p) (U := O₀)
    (fun x hx => (hna u x hx).eq_of_nhds) (happa u) fun v hv l' => by
      rw [mem_cocore_bornTube_iff hr hbox (hA₁.mapsTo u hv),
        mem_cocore_bornTube_iff hr hbox hv, hakeep]
      have := congrArg Prod.fst (hSfst u v)
      simp only [slabEquiv_symm_apply] at this
      rw [this]
  obtain ⟨F₂, hF₂, hball₂, -⟩ := F₁.exists_isIsotopyTo hψa hψa0 hψab
  have hiso₂ := transverseIsotopic_of_keepsCocores hF₂ hka hF₁
  have htr₂ : H.IsTransverse (fun j => (F₂.ball j).image) F₂.surface.frames :=
    hiso₂.isTransverse.2
  obtain ⟨F₃, hF₃, hball₃, -⟩ := F₂.exists_isIsotopyTo hψb hψb0 hψbb
  obtain ⟨-, -, -, -, hc₂, hf₂, hn₂⟩ := id hF₂
  obtain ⟨-, -, -, -, hc₃, hf₃, hn₃⟩ := id hF₃
  -- the composite in the coordinates
  set Φ : ℂ × ℂ → ℂ × ℂ := Θb 1 ∘ Θa 1 with hΦdef
  have happ : ∀ v ∈ O₀, ψb 1 (ψa 1 (p v)) = p (Φ (S 1 v)) := fun v hv => by
    rw [happa 1 v hv]
    exact happb 1 _ (hA₁.mapsTo 1 hv)
  have htan : ∀ v ∈ O₀, ∀ w : ℂ × ℂ, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψa 1)
      (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) p ⟨v, w⟩)) = tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) p
        ⟨Φ (S 1 v), fderiv ℝ Φ (S 1 v) (fderiv ℝ (S 1) v w)⟩ := fun v hv w => by
    refine (congrArg _ (htana 1 v hv w)).trans ((htanb 1 _ (hA₁.mapsTo 1 hv) _).trans ?_)
    refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show fderiv ℝ (Θb 1) (Θa 1 (S 1 v)) (fderiv ℝ (Θa 1 ∘ S 1) v w) = _
    rw [fderiv_comp v ((hΘa.contDiff 1).differentiable (by simp) _)
      ((hS.contDiff 1).differentiable (by simp) v), hΦdef,
      fderiv_comp (S 1 v) ((hΘb.contDiff 1).differentiable (by simp) _)
      ((hΘa.contDiff 1).differentiable (by simp) _)]
    rfl
  have hSlift : ∀ y, S 1 (lift y) = lift y := fun y => by rw [← slabEquiv_zero, hSfix]
  have hfix₀ : ∀ x, (x ∈ G₀.surface.carrier ∨ ∃ j, x ∈ (G₀.ball j).image) →
      ψb 1 (ψa 1 x) = x := fun x hx => by
    rw [(hna 1 x (hG₀out x hx)).eq_of_nhds]
    exact (hnb 1 x (hG₀out x hx)).eq_of_nhds
  have htan₀ : ∀ V : TangentBundle (𝓡∂ 4) W, V.proj ∈ G₀.surface.carrier →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψa 1) V) = V := fun V hV => by
    rw [tangentMap_eq_self_of_eventuallyEq (hna 1 _ (hG₀out _ (Or.inl hV))),
      tangentMap_eq_self_of_eventuallyEq (hnb 1 _ (hG₀out _ (Or.inl hV)))]
  -- the sphere
  have hsphere : ∀ y ∈ Sρ, q (slicePoint e c y) = p (lift y) := fun y _ => by
    rw [hq, comp_apply, hA, bornAffine_slicePoint he]
  have hlO : ∀ y ∈ Sρ, lift y ∈ O₀ := fun y hy => by
    have := hB _ (hSB (hS0 y hy))
    rwa [hA, bornAffine_slicePoint he] at this
  have hqS : q '' roundSphere c ρ = p '' (lift '' Sρ) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := exists_slicePoint_eq he hz
      exact ⟨_, mem_image_of_mem _ hy, (hsphere y hy).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, hS0 y hy, hsphere y hy⟩
  have hpB : p '' (lift '' bornSet r) = H.bornCarrier k i r := by
    rw [image_image]
    exact image_congr fun x _ => congrArg (H i) (bornTube_lift x)
  have hψS : (fun x => ψb 1 (ψa 1 x)) '' (q '' roundSphere c ρ) = H.bornCarrier k i r := by
    rw [hqS, ← hpB, ← hΦimg]
    simp only [image_image]
    exact image_congr fun y hy => by rw [happ _ (hlO y hy), hSlift]
  set ψ : W → W := fun x => ψb 1 (ψa 1 x) with hψdef
  have hψi : Injective ψ := fun a b e0 => (ψa 1).injective ((ψb 1).injective e0)
  have hball : ∀ j x, (F₃.ball j).toFun x = ψ ((F₁.ball j).toFun x) := fun j x => by
    rw [hball₃, hball₂]
  have himg : ∀ (j) (s : Set Space), (F₃.ball j).toFun '' s = ψ '' ((F₁.ball j).toFun '' s) :=
    fun j s => by rw [image_image]; exact image_congr fun x _ => hball j x
  have hdotO₀ : ∀ x ∈ (F₁.ball none).image, ∃ v ∈ O₀, p v = x ∧
      (slabEquiv.symm v).1 ∈ U ∧ |(slabEquiv.symm v).2| < ε := fun x hx => by
    obtain ⟨z, ⟨hzO, hzB⟩, rfl⟩ := hdot₁ hx
    exact ⟨A z, hB z hzB, rfl, hzO.1, hzO.2⟩
  -- the dot along the second isotopy
  have hdotb : ∀ x ∈ (F₁.ball none).image, ∀ t ∈ Icc (0 : ℝ) 1, ∃ v ∈ O₀,
      ψb t (ψa 1 x) = p v ∧ 2 - r < ‖v.1‖ := fun x hx t ht => by
    obtain ⟨v, hv, rfl, hv1, hv2⟩ := hdotO₀ x hx
    obtain ⟨s1, s2⟩ := hSslab 1 v hv1 hv2
    obtain ⟨h1, h2⟩ := hslab _ s1 _ s2 t ht
    simp only [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] at h1 h2
    exact ⟨_, h1, by rw [happa 1 v hv, happb t _ (hA₁.mapsTo 1 hv)], h2⟩
  have hdot : ∀ x ∈ (F₃.ball none).image, ∃ v ∈ O₀, x = p v ∧ 2 - r < ‖v.1‖ := fun x hx => by
    rw [Ball.image, himg] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hdotb z hz 1 ⟨zero_le_one, le_rfl⟩
  have hdotG : Disjoint (F₃.ball none).image G₀.surface.carrier :=
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨v, hv, rfl, -⟩ := hdot x hx
      exact (hG.notMem_bornTube hm hr hbox hv).1 hx'
  have hcar : F₃.surface.carrier =
      (G₀.surface.carrier ∪ H.bornCarrier k i r) \ (F₃.ball none).toFun '' ball 0 1 := by
    have e1 : F₁.surface.carrier =
        G₀.surface.carrier ∪ q '' roundSphere c ρ \ (F₁.ball none).toFun '' ball 0 1 := by
      rw [hb₁.carrier_eq]
      exact (sdiff_union_inter _ _).symm.trans (congrArg _ h₁.carrier_inter)
    rw [← hc₃, ← hc₂, image_image, e1, image_union, image_sdiff hψi, hψS, ← himg,
      union_sdiff_distrib, (EqOn.image_eq fun x hx => hfix₀ x (Or.inl hx) :
        (fun x => ψb 1 (ψa 1 x)) '' G₀.surface.carrier = id '' G₀.surface.carrier), image_id]
    congr 1
    exact (hdotG.symm.mono_right (image_mono ball_subset_closedBall)).sdiff_eq_left.symm
  -- the bases and the framing of the moved sphere
  have hcommon : ∀ x ∈ F₃.surface.carrier, x ∈ H.bornCarrier k i r →
      (∃ P, P ∈ F₃.surface.frames ∧ P ∈ H.bornFrames k i r ∧ P.1.proj = x) ∧
        ∃ V, V ∈ F₃.surface.normal ∧ V ∈ H.bornNormal k i r ∧ V.proj = x := by
    intro x hx hxb
    rw [← hψS] at hxb
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hxb
    have hzc : q z ∈ F₁.surface.carrier := by
      rw [← hc₃, ← hc₂, image_image] at hx
      exact hψi.mem_set_image.1 hx
    obtain ⟨y, hy, rfl⟩ := exists_slicePoint_eq he hz
    obtain ⟨⟨t, -, hq0, hΦy⟩, hnor, hfra⟩ := hΦ y hy
    set q0 := bornCentre + t • (y - bornCentre)
    have hzB : slicePoint e c y ∈ ball c R := hSB hz
    have htq : ∀ w : Space, tangentMap (𝓡 4) (𝓡∂ 4) q ⟨slicePoint e c y, w⟩ =
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) p ⟨lift y, fderiv ℝ A (slicePoint e c y) w⟩ := fun w => by
      rw [hq, tangentMap_comp_at (⟨slicePoint e c y, w⟩ : TangentBundle (𝓡 4) Space)
        ((hpd _ (hB _ hzB)).contMDiffAt.mdifferentiableAt (by simp))
        (contDiff_bornAffine.differentiable (by simp) _).mdifferentiableAt]
      congr 1
      simp only [tangentMap, mfderiv_eq_fderiv]
      exact Bundle.TotalSpace.ext (bornAffine_slicePoint he y) HEq.rfl
    have hpush : ∀ w : Space, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψa 1)
        (tangentMap (𝓡 4) (𝓡∂ 4) q ⟨slicePoint e c y, w⟩)) = H.push i (bornPoint k i q0)
          (fderiv ℝ (bornTube k i) (lift q0) (fderiv ℝ Φ (lift y)
            (fderiv ℝ (S 1) (lift y) (fderiv ℝ A (slicePoint e c y) w)))) := fun w => by
      have h5 := (congrArg _ (congrArg _ (htq w))).trans (htan _ (hlO y hy) _)
      have hb5 : lift q0 ∈ O₀ := hΦy ▸ hΘb.mapsTo 1 (hΘa.mapsTo 1 (hlO y hy))
      refine h5.trans ((congrArg _ (?_ : _ =
        (⟨lift q0, fderiv ℝ Φ (lift y) (fderiv ℝ (S 1) (lift y)
          (fderiv ℝ A (slicePoint e c y) w))⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)))).trans ?_)
      · rw [hSlift]
        exact Bundle.TotalSpace.ext hΦy HEq.rfl
      · refine (tangentMap_bornTube hr hbox hb5 _).trans ?_
        rw [bornTube_lift]
    refine ⟨?_, ?_⟩
    · have hd0 : slicePoint e c y - c ≠ 0 := fun h0 => by
        have := hz.1
        rw [h0, norm_zero] at this
        exact hρ0.ne this
      obtain ⟨u, v, hu, hv, hu3, hv3, hpos⟩ := exists_tangentPair
        (show (slicePoint e c y - c) 3 = 0 by simp [hz.2]) hd0
      have hmem := h₁.mem_frames _ hz hzc u v hu hv hu3 hv3 hpos
      have hlu : ∀ w : Space, w 3 = 0 →
          fderiv ℝ (S 1) (lift y) (fderiv ℝ A (slicePoint e c y) w) =
            lift ((⟨e * w 0, w 1⟩ : ℂ), e * w 2) := fun w hw => by
        have e2 : fderiv ℝ A (slicePoint e c y) w =
            slabEquiv (((⟨e * w 0, w 1⟩ : ℂ), e * w 2), 0) := by
          rw [hA, fderiv_bornAffine_apply, hw, mul_zero, slabEquiv_apply]
        rw [e2, ← slabEquiv_zero y, hSder y hy, mul_zero, slabEquiv_zero]
      have hin : ∀ w : Space, inner ℝ (slicePoint e c y - c) w = 0 →
          y.1.re * (e * w 0) + y.1.im * w 1 + (y.2 - 1 / 2) * (e * w 2) = 0 := fun w hw => by
        simp [PiLp.inner_apply, Fin.sum_univ_four, slicePoint] at hw
        linear_combination hw
      have hdet : 0 < sliceDet (y - bornCentre) ((⟨e * u 0, u 1⟩ : ℂ), e * u 2)
          ((⟨e * v 0, v 1⟩ : ℂ), e * v 2) := by
        refine hpos.trans_eq ?_
        simp [sliceTriple, sliceDet_apply, slicePoint, bornCentre]
        linear_combination (y.1.im * (u 0 * v 2 - u 2 * v 0)) * he
      obtain ⟨q1, hq1, hΦ1, u', v', hu', hv', hGu, hGv, hpos'⟩ :=
        hfra _ _ (hin u hu) (hin v hv) hdet
      obtain rfl : q0 = q1 := lift_injective (hΦy.symm.trans hΦ1)
      refine ⟨(H.push i (bornPoint k i q0) (bornVector k i q0 u'),
        H.push i (bornPoint k i q0) (bornVector k i q0 v')), ?_,
        ⟨q0, hq0, u', v', hGu, hGv, hpos', rfl⟩, ?_⟩
      · refine hf₃.subset ⟨_, hf₂.subset (mem_image_of_mem _ hmem), ?_⟩
        refine Prod.ext ?_ ?_
        · refine (hpush u).trans ?_
          rw [hlu u hu3, hu', fderiv_bornTube_lift]
        · refine (hpush v).trans ?_
          rw [hlu v hv3, hv', fderiv_bornTube_lift]
      · show H i (bornPoint k i q0) = ψb 1 (ψa 1 (q (slicePoint e c y)))
        rw [hsphere y hy, happ _ (hlO y hy), hSlift, ← bornTube_lift, ← hΦy]
        rfl
    · obtain ⟨-, hm3⟩ := hn _ hz
      have hmem := hm3 hzc
      refine ⟨H.push i (bornPoint k i q0) (0, Complex.I), hn₃.subset ⟨_,
        hn₂.subset (mem_image_of_mem _ hmem), (hpush _).trans ?_⟩, mem_image_of_mem _ hq0, ?_⟩
      · congr 1
        have e2 : fderiv ℝ A (slicePoint e c y)
            (l (slicePoint e c y) • EuclideanSpace.single 3 1) =
              slabEquiv (0, e' * l (slicePoint e c y)) := by
          rw [hA, fderiv_bornAffine_apply, slabEquiv_apply]
          refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
        have hl0 := (hn _ hz).1
        refine (congrArg (fun X => fderiv ℝ (bornTube k i) (lift q0) (fderiv ℝ Φ (lift y)
          (fderiv ℝ (S 1) (lift y) X))) e2).trans ?_
        rw [← slabEquiv_zero y, hSder y hy, slabEquiv_zero,
          show (l (slicePoint e c y))⁻¹ * (e' * l (slicePoint e c y)) = e' by field_simp,
          slabEquiv_normal, ← hΦy]
        exact hnor
      · show H i (bornPoint k i q0) = ψb 1 (ψa 1 (q (slicePoint e c y)))
        rw [hsphere y hy, happ _ (hlO y hy), hSlift, ← bornTube_lift, ← hΦy]
        rfl
  obtain ⟨B, hBc, -, hBf, hBn⟩ := H.exists_bornSurface k i hr
  -- the sets of the result
  have hbody : ∀ x ∈ G₀.surface.carrier, x ∉ q '' ball c R := fun x hx hm' =>
    (hb₁.carrier_eq.subset hx).2 hm'
  have hfr : F₃.surface.frames = {P | (P ∈ G₀.surface.frames ∨ P ∈ H.bornFrames k i r) ∧
      P.1.proj ∉ (F₃.ball none).toFun '' ball 0 1} := by
    ext P
    constructor
    · intro hP
      have hx := (F₃.surface.proj_mem_carrier_of_mem_frames hP).1
      obtain ⟨hx', hnot⟩ := hcar.subset hx
      refine ⟨?_, hnot⟩
      rcases hx' with hG' | hB'
      · left
        obtain ⟨_, hQ2, rfl⟩ := hf₃.superset hP
        obtain ⟨Q, hQ, rfl⟩ := hf₂.superset hQ2
        have hQx : Q.1.proj ∈ G₀.surface.carrier := by
          have : ψ Q.1.proj = ψ (ψ Q.1.proj) := (hfix₀ _ (Or.inl hG')).symm
          rw [hψi this]
          exact hG'
        have hQ2x : Q.2.proj ∈ G₀.surface.carrier :=
          (F₁.surface.proj_eq_of_mem_frames hQ).symm ▸ hQx
        have hG₁ := hb₁.frames_eq.superset ⟨hQ, hbody _ hQx⟩
        convert hG₁ using 1
        exact Prod.ext (htan₀ _ hQx) (htan₀ _ hQ2x)
      · obtain ⟨⟨P₀, hP₃, hPb, hP₀⟩, -⟩ := hcommon _ hx hB'
        right
        rw [← hBf] at hPb ⊢
        exact Surface.mem_frames_of_mem_frames hP₃ hPb hP hP₀.symm
    · rintro ⟨hP, hnot⟩
      rcases hP with hP | hP
      · obtain ⟨hx1, hx2⟩ := G₀.surface.proj_mem_carrier_of_mem_frames hP
        exact hf₃.subset ⟨_, hf₂.subset (mem_image_of_mem _ (hb₁.frames_eq.subset hP).1),
          Prod.ext (htan₀ _ hx1) (htan₀ _ hx2)⟩
      · rw [← hBf] at hP
        have hxB : P.1.proj ∈ H.bornCarrier k i r :=
          hBc ▸ (B.proj_mem_carrier_of_mem_frames hP).1
        obtain ⟨⟨P₀, hP₃, hPb, hP₀⟩, -⟩ := hcommon _ (hcar.superset ⟨Or.inr hxB, hnot⟩) hxB
        rw [← hBf] at hPb
        exact Surface.mem_frames_of_mem_frames hPb hP₃ hP hP₀.symm
  have hnor : F₃.surface.normal = {V | (V ∈ G₀.surface.normal ∨ V ∈ H.bornNormal k i r) ∧
      V.proj ∉ (F₃.ball none).toFun '' ball 0 1} := by
    ext V
    constructor
    · intro hV
      obtain ⟨hx', hnot⟩ := hcar.subset (F₃.surface.proj_mem_carrier_of_mem_normal hV)
      refine ⟨?_, hnot⟩
      rcases hx' with hG' | hB'
      · left
        obtain ⟨_, hQ2, rfl⟩ := hn₃.superset hV
        obtain ⟨Q, hQ, rfl⟩ := hn₂.superset hQ2
        have hQx : Q.proj ∈ G₀.surface.carrier := by
          have : ψ Q.proj = ψ (ψ Q.proj) := (hfix₀ _ (Or.inl hG')).symm
          rw [hψi this]
          exact hG'
        rw [htan₀ _ hQx]
        exact hb₁.normal_eq.superset ⟨hQ, hbody _ hQx⟩
      · obtain ⟨-, V₀, hV₃, hVb, hV₀⟩ :=
          hcommon _ (F₃.surface.proj_mem_carrier_of_mem_normal hV) hB'
        exact Or.inr (F₃.surface.eq_of_mem_normal hV hV₃ hV₀.symm ▸ hVb)
    · rintro ⟨hV, hnot⟩
      rcases hV with hV | hV
      · exact hn₃.subset ⟨_, hn₂.subset (mem_image_of_mem _ (hb₁.normal_eq.subset hV).1),
          htan₀ _ (G₀.surface.proj_mem_carrier_of_mem_normal hV)⟩
      · rw [← hBn] at hV
        have hxB : V.proj ∈ H.bornCarrier k i r := hBc ▸ B.proj_mem_carrier_of_mem_normal hV
        obtain ⟨-, V₀, hV₃, hVb, hV₀⟩ := hcommon _ (hcar.superset ⟨Or.inr hxB, hnot⟩) hxB
        rw [← hBn] at hVb
        exact B.eq_of_mem_normal hV hVb hV₀.symm ▸ hV₃
  -- transversality along the second isotopy
  have hfixball : ∀ j, ∀ x ∈ (F₂.ball (some j)).image, x ∉ p '' O₀ := by
    rintro j _ ⟨z, hz, rfl⟩
    have hmem : (F₁.ball (some j)).toFun z ∈ (G₀.ball j).image :=
      hb₁.image_eq j ▸ mem_image_of_mem _ hz
    rw [hball₂, (hna 1 _ (hG₀out _ (Or.inr ⟨j, hmem⟩))).eq_of_nhds]
    exact hG₀out _ (Or.inr ⟨j, hmem⟩)
  have hiso₃ : H.TransverseIsotopic F₂ F₃ := by
    refine ⟨ψb, hF₃, fun u hu => ⟨fun j => ?_, ?_⟩⟩
    · match j with
      | some j =>
        show Disjoint (ψb u '' (F₂.ball (some j)).image) _
        rw [(EqOn.image_eq fun x hx => (hnb u x (hfixball j x hx)).eq_of_nhds :
          ψb u '' (F₂.ball (some j)).image = id '' (F₂.ball (some j)).image), image_id]
        exact htr₂.1 (some j)
      | none =>
        refine disjoint_left.2 ?_
        rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hco
        rw [hball₂] at hco
        obtain ⟨v, hv, e0, hw⟩ := hdotb _ (mem_image_of_mem _ hz) u hu
        rw [e0] at hco
        obtain ⟨l', z', hz', e1⟩ := mem_iUnion.1 hco
        have h0 := ((mem_cocore_bornTube_iff hr hbox hv l').1
          ⟨z', mem_ball_zero_iff.1 hz', e1.symm⟩).2
        rw [h0, norm_zero] at hw
        linarith [hr.2]
    · rintro _ ⟨P, hP, rfl⟩ l' z hz e0
      by_cases hin : P.1.proj ∈ p '' O₀
      · -- a point of the born sphere on the cocore
        obtain ⟨v, hv, hPv⟩ := hin
        have hP3 : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1)) P
            ∈ F₃.surface.frames := hf₃.subset (mem_image_of_mem _ hP)
        have hv3 : ψb 1 P.1.proj = p (Θb 1 v) := by rw [← hPv]; exact happb 1 v hv
        rcases (hfr.subset hP3).1 with hG' | hB'
        · have hm' := (G₀.surface.proj_mem_carrier_of_mem_frames hG').1
          refine absurd ?_ (hG₀out _ (Or.inl hm'))
          exact ⟨_, hΘb.mapsTo 1 hv, hv3.symm⟩
        obtain ⟨q0, hq0, u0, v0, hGu, hGv, hpos, heP⟩ := hB'
        have hO0 : lift q0 ∈ O₀ := by
          obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hΦimg.superset (mem_image_of_mem lift hq0)
          rw [← hy']
          exact hΘb.mapsTo 1 (hΘa.mapsTo 1 (hlO y hy))
        have hv0 : v = lift q0 := by
          refine (hΘb.bijective 1).1 ((hpi (hΘb.mapsTo 1 hv) hO0 ?_).trans
            (hbfix 1 _ (mem_image_of_mem _ hq0)).symm)
          rw [← hv3]
          have := congrArg (fun Q : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W => Q.1.proj)
            heP
          exact this.trans (congrArg (H i) (bornTube_lift q0).symm)
        subst hv0
        have hux : ψb u P.1.proj = P.1.proj := by
          rw [← hPv, happb u _ hv, hbfix u _ (mem_image_of_mem _ hq0)]
        have hq1 : q0.1 = 0 := by
          change ψb u P.1.proj = H l' (0, z) at e0
          rw [hux, ← hPv] at e0
          exact ((mem_cocore_bornTube_iff hr hbox hv l').1 ⟨z, hz, e0⟩).2
        have hout : ‖q0.1‖ ≤ 2 - r := by rw [hq1, norm_zero]; linarith [hr.2]
        have hs := eq_zero_or_one_of_outer hr hq0 hout
        obtain ⟨hu0, hv0', -⟩ := (outer_iff hr hout hs u0 v0).1 ⟨hGu, hGv, hpos⟩
        have hflat : ∀ t (a : ℂ), fderiv ℝ (Θb t) (lift q0) (a, 0) = (a, 0) := fun t a => by
          have hl' : HasDerivAt (fun s : ℝ => lift (q0.1 + s • a, q0.2)) (a, 0) 0 := by
            have h := lift.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              (((((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q0.1)).prodMk
                (hasDerivAt_const (0 : ℝ) q0.2))
            exact h.congr_deriv (by simp [lift_apply])
          refine ((((hΘb.contDiff t).differentiable (by simp) _).hasFDerivAt
            ).comp_hasDerivAt_of_eq (0 : ℝ) hl' (by simp)).unique (hl'.congr_of_eventuallyEq ?_)
          have hc0 : ∀ᶠ s : ℝ in 𝓝 0, ‖q0.1 + s • a‖ < 2 - r :=
            ((continuous_const.add (continuous_id.smul continuous_const)).norm.tendsto' 0 _ rfl)
              |>.eventually (gt_mem_nhds (by simp [hq1]; linarith [hr.2]))
          filter_upwards [hc0] with s hs'
          exact hbfix t _ (mem_image_of_mem _ (mem_bornSet_outer hr hs'.le hs))
        have hvec : ∀ (Q : TangentBundle (𝓡∂ 4) W) (w : Slice), w.2 = 0 →
            Q.proj = p (lift q0) → tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1) Q =
              H.push i (bornPoint k i q0) (bornVector k i q0 w) →
            tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb u) Q = Q := fun Q w hw hQp hQ => by
          obtain ⟨x, Qv⟩ := Q
          obtain rfl : x = p (lift q0) := hQp
          have hlw : lift w = (w.1, 0) := by simp [lift_apply, hw]
          have hkeep : ∀ t, (⟨Θb t (lift q0), fderiv ℝ (Θb t) (lift q0) (lift w)⟩ :
              TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) = ⟨lift q0, lift w⟩ := fun t => by
            rw [hlw, hflat]
            exact Bundle.TotalSpace.ext (hbfix t _ (mem_image_of_mem _ hq0)) HEq.rfl
          have hQ0 : (⟨p (lift q0), Qv⟩ : TangentBundle (𝓡∂ 4) W) =
              tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) p ⟨lift q0, lift w⟩ := by
            have hi' : Injective (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1)) := fun a b hab => by
              have h := congrArg (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb 1).symm) hab
              rwa [← tangentMap_comp_at _ ((ψb 1).symm.mdifferentiable (by simp) _)
                ((ψb 1).mdifferentiable (by simp) _), ← tangentMap_comp_at _
                ((ψb 1).symm.mdifferentiable (by simp) _) ((ψb 1).mdifferentiable (by simp) _),
                show ((ψb 1).symm ∘ ψb 1 : W → W) = id from funext (ψb 1).symm_apply_apply,
                tangentMap_id] at h
            refine hi' (hQ.trans ?_)
            refine ((htanb 1 _ hv _).trans ((congrArg _ (hkeep 1)).trans
              ((tangentMap_bornTube hr hbox hv _).trans ?_))).symm
            rw [fderiv_bornTube_lift, bornTube_lift]
          rw [hQ0]
          exact (htanb u _ hv _).trans (congrArg _ (hkeep u))
        have he1 := hvec P.1 u0 hu0 hPv.symm (congrArg Prod.fst heP :)
        have he2 := hvec P.2 v0 hv0' ((F₂.surface.proj_eq_of_mem_frames hP).trans hPv.symm)
          (congrArg Prod.snd heP :)
        have heq2 : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb u)) P
            = P := Prod.ext he1 he2
        rw [heq2] at e0 ⊢
        exact htr₂.2 P hP l' z hz e0
      · have h1 : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψb u)) P
            = P := Prod.ext (tangentMap_eq_self_of_eventuallyEq (hnb u _ hin))
          (tangentMap_eq_self_of_eventuallyEq
            (hnb u _ ((F₂.surface.proj_eq_of_mem_frames hP).symm ▸ hin)))
        rw [h1] at e0 ⊢
        exact htr₂.2 P hP l' z hz e0
  refine ⟨F₃, hiso₁.trans (hiso₂.trans hiso₃), fun j z hz => ?_, ?_, fun x hx hm' => ?_, hdotG, ?_,
    hcar, hfr, hnor⟩
  · rw [hball, ← hb₁.eqOn_ball j hz]
    exact hfix₀ _ (Or.inr ⟨j, mem_image_of_mem _ hz⟩)
  · intro x hx
    obtain ⟨v, hv, rfl, hw⟩ := hdot x hx
    exact bornTube_mem_image_ball hr hbox hv hw
  · obtain ⟨v, hv, e0, -⟩ := hdot _ hm'
    obtain ⟨-, -, hn'⟩ := H.radialTube_of_eq hm i (bornTube_mem hr hbox hv)
      (by linarith [hr.2]) e0.symm
    have : ‖v.1‖ < 2 - r / 2 := mem_ball_zero_iff.1 hv.1
    simp only [bornTube] at hn'
    linarith
  · rw [Ball.image, himg, ← hψS, ← Set.image_inter hψi, himg]
    exact congrArg (ψ '' ·) h₁.image_inter

end HandleChart

end Lasagna

end
