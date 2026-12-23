/-
The sign of a crossing of two coloured surfaces along a directed circle.
-/
import Canon.Lemmas.GordonLitherland.EllipseLinking
import Canon.Lemmas.GordonLitherland.ColouringForms

/-!
# The sign of a crossing circle

At a point of a crossing circle a chart gives the directions `u₀`, `u₁` of its first two axes,
which point into `S` and into `F`, and the colour `C` lies between them.  With a velocity `u` of
the circle the sign of the triple product of `u₀`, `u₁`, `u` does not depend on the chart, and it
is constant along the circle.

## Main definitions

* `Knot.GordonLitherland.crossingSign`.

## Main results

* `Knot.GordonLitherland.IsCrossingChart.crossingSign_eq`: independence of the chart.
* `Knot.GordonLitherland.IsCrossingChart.eventually_crossingSign_eq`: local constancy.
* `Knot.GordonLitherland.IsCrossedPair.exists_isCrossingChart`: crossing charts exist.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- The triple product of the first two axes of the chart `φ` at `q` and the vector `u`. -/
def crossingTriple (φ : OpenPartialHomeomorph E3 E3) (q u : E3) : ℝ :=
  tripleProduct (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 0 1))
    (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 1 1)) u

/-- The sign of a crossing at `q` in the direction `u` of the circle. -/
def crossingSign (φ : OpenPartialHomeomorph E3 E3) (q u : E3) : ℝ :=
  Real.sign (crossingTriple φ q u)

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S X B C : Set E3}
  {φ φ' : OpenPartialHomeomorph E3 E3} {q u : E3}

/-- Crossing charts exist in every neighbourhood of a point of the circles. -/
theorem IsCrossedPair.exists_isCrossingChart (h : IsCrossedPair L c F S)
    (hc : IsColouring F S B C) {p : E3} (hp : p ∈ c.carrier) {U : Set E3} (hU : U ∈ 𝓝 p) :
    ∃ φ : OpenPartialHomeomorph E3 E3,
      IsCrossingChart F S c.carrier B C φ ∧ p ∈ φ.source ∧ φ.source ⊆ U := by
  obtain ⟨φ, hφ, r, hr, hps, hsub, -, htgt, hF, hS, hX, hC, hB⟩ :=
    h.exists_crossing_form hc hp hU
  have key : ∀ {A M : Set E3}, φ '' (φ.source ∩ A) = φ.target ∩ M →
      ∀ z ∈ φ.source, z ∈ A ↔ φ z ∈ M := by
    intro A M e z hz
    refine ⟨fun hA => (e.subset (mem_image_of_mem φ ⟨hz, hA⟩)).2, fun hM => ?_⟩
    obtain ⟨z', ⟨hz', hA⟩, he⟩ := e.symm.subset ⟨φ.map_source hz, hM⟩
    rwa [← φ.injOn hz' hz he]
  exact ⟨φ, ⟨hφ, htgt ▸ convex_ball 0 r, key hF, key hS, key hX, key hC, key hB⟩, hps, hsub⟩

/-- The differential of a chart inverts that of its inverse. -/
theorem fderiv_chart_apply_symm (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) (hq : q ∈ φ.source)
    (v : E3) : fderiv ℝ φ q (fderiv ℝ φ.symm (φ q) v) = v ∧
      fderiv ℝ φ.symm (φ q) (fderiv ℝ φ q v) = v := by
  have hsm : ContDiffAt ℝ ∞ φ q :=
    contMDiffAt_iff_contDiffAt.1 (contMDiffAt_of_mem_maximalAtlas hφ hq)
  have hsm' : ContDiffAt ℝ ∞ φ.symm (φ q) :=
    (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)).contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hq))
  have h1 : fderiv ℝ (fun z => φ.symm (φ z)) q =
      (fderiv ℝ φ.symm (φ q)).comp (fderiv ℝ φ q) :=
    fderiv_comp q (hsm'.differentiableAt (by simp)) (hsm.differentiableAt (by simp))
  have h2 : fderiv ℝ (fun y => φ (φ.symm y)) (φ q) =
      (fderiv ℝ φ (φ.symm (φ q))).comp (fderiv ℝ φ.symm (φ q)) :=
    fderiv_comp (φ q) ((φ.left_inv hq).symm ▸ hsm.differentiableAt (by simp))
      (hsm'.differentiableAt (by simp))
  rw [φ.left_inv hq] at h2
  have e1 : (fun z => φ.symm (φ z)) =ᶠ[𝓝 q] id :=
    (φ.open_source.mem_nhds hq |> Filter.mem_of_superset <| fun z hz => φ.left_inv hz)
  have e2 : (fun y => φ (φ.symm y)) =ᶠ[𝓝 (φ q)] id :=
    (φ.open_target.mem_nhds (φ.map_source hq) |> Filter.mem_of_superset <| fun y hy =>
      φ.right_inv hy)
  rw [e1.fderiv_eq, fderiv_id] at h1
  rw [e2.fderiv_eq, fderiv_id] at h2
  exact ⟨by simpa using (DFunLike.congr_fun h2 v).symm,
    by simpa using (DFunLike.congr_fun h1 v).symm⟩

/-- The velocity of a curve, seen in a chart. -/
theorem hasDerivAt_chart_comp (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {γ : ℝ → E3} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hq : γ t ∈ φ.source) :
    HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (deriv γ t)) t :=
  ((contMDiffAt_iff_contDiffAt.1 (contMDiffAt_of_mem_maximalAtlas hφ hq)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt

/-- A velocity of a curve in the circles has no components across the circle. -/
theorem IsCrossingChart.fderiv_circle_apply (h : IsCrossingChart F S X B C φ) {γ : ℝ → E3} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (hγX : ∀ s, γ s ∈ X) (hq : γ t ∈ φ.source) :
    fderiv ℝ φ (γ t) (deriv γ t) 0 = 0 ∧ fderiv ℝ φ (γ t) (deriv γ t) 1 = 0 := by
  have hd := hasDerivAt_chart_comp h.mem_maximalAtlas hγ hq
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ φ.source :=
    hγ.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds hq)
  have : ∀ k : Fin 3, (k = 0 ∨ k = 1) → fderiv ℝ φ (γ t) (deriv γ t) k = 0 := by
    intro k hk
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
    refine h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => ?_))
    obtain ⟨e0, e1⟩ := (h.mem_circles_iff _ hs).1 (hγX s)
    rcases hk with rfl | rfl
    · exact e0
    · exact e1
  exact ⟨this 0 (Or.inl rfl), this 1 (Or.inr rfl)⟩

/-- With a velocity of the circle the triple product is the product of the third component with
the Jacobian of the inverse chart. -/
theorem crossingTriple_eq_mul (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3)
    (hq : q ∈ φ.source) :
    crossingTriple φ q u = fderiv ℝ φ q u 2 *
      tripleProduct (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 0 1))
        (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 1 1))
        (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 2 1)) := by
  conv_lhs => rw [crossingTriple, ← (fderiv_chart_apply_symm hφ hq u).2]
  rw [tripleProduct_apply_linearMap, mul_comm]
  congr 1
  simp [tripleProduct, Matrix.det_fin_three]

/-- The Jacobian of the inverse of a chart does not vanish. -/
theorem tripleProduct_chart_symm_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3)
    (hq : q ∈ φ.source) :
    tripleProduct (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 0 1))
      (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 1 1))
      (fderiv ℝ φ.symm (φ q) (EuclideanSpace.single 2 1)) ≠ 0 := by
  intro h0
  have h := tripleProduct_apply_linearMap (fderiv ℝ φ.symm (φ q))
    (fderiv ℝ φ q (EuclideanSpace.single 0 1)) (fderiv ℝ φ q (EuclideanSpace.single 1 1))
    (fderiv ℝ φ q (EuclideanSpace.single 2 1))
  rw [(fderiv_chart_apply_symm hφ hq _).2, (fderiv_chart_apply_symm hφ hq _).2,
    (fderiv_chart_apply_symm hφ hq _).2, h0, zero_mul] at h
  simp [tripleProduct, Matrix.det_fin_three] at h

/-- A nonzero velocity of the circle gives a nonzero triple product. -/
theorem crossingTriple_ne_zero (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) (hq : q ∈ φ.source)
    (h0 : fderiv ℝ φ q u 0 = 0) (h1 : fderiv ℝ φ q u 1 = 0) (hu : u ≠ 0) :
    crossingTriple φ q u ≠ 0 := by
  rw [crossingTriple_eq_mul hφ hq]
  refine mul_ne_zero (fun h2 => hu ?_) (tripleProduct_chart_symm_ne_zero hφ hq)
  rw [← (fderiv_chart_apply_symm hφ hq u).2]
  have : fderiv ℝ φ q u = 0 := by
    ext i
    fin_cases i <;> simp [h0, h1, h2]
  rw [this, map_zero]

/-- **The sign of a crossing does not depend on the chart.** -/
theorem IsCrossingChart.crossingSign_eq (h : IsCrossingChart F S X B C φ)
    (h' : IsCrossingChart F S X B C φ') (hq : q ∈ φ.source) (hq' : q ∈ φ'.source) (hqX : q ∈ X)
    (hu0 : fderiv ℝ φ q u 0 = 0) (hu1 : fderiv ℝ φ q u 1 = 0)
    (hu0' : fderiv ℝ φ' q u 0 = 0) (hu1' : fderiv ℝ φ' q u 1 = 0) :
    crossingSign φ q u = crossingSign φ' q u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [crossingSign, crossingTriple, tripleProduct, Matrix.det_fin_three]
  obtain ⟨e0, e1⟩ := (h'.mem_circles_iff q hq').1 hqX
  set A := fderiv ℝ φ.symm (φ q) with hA
  set A' := fderiv ℝ φ'.symm (φ' q) with hA'
  set T := fun k : Fin 3 => fderiv ℝ φ q (A' (EuclideanSpace.single k 1)) with hT
  have hline : ∀ d : E3, HasDerivAt (fun s : ℝ => φ (φ'.symm (φ' q + s • d)))
      (fderiv ℝ φ q (A' d)) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ),
        φ'.symm (φ' q + s • d) ∈ φ.source ∧ φ'.symm (φ' q + s • d) ∈ φ'.source ∧
          φ' (φ'.symm (φ' q + s • d)) = φ' q + s • d := by
    intro d
    have hl : HasDerivAt (fun s : ℝ => φ' q + s • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (φ' q)
    have h0 : φ' q + (0 : ℝ) • d = φ' q := by simp
    have hmem : φ' q + (0 : ℝ) • d ∈ φ'.target := h0.symm ▸ φ'.map_source hq'
    have hd := deriv_chart_symm_comp h'.mem_maximalAtlas hl hmem
    have hdiff : DifferentiableAt ℝ (fun s : ℝ => φ'.symm (φ' q + s • d)) 0 :=
      ((((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas
        h'.mem_maximalAtlas)).contDiffAt (φ'.open_target.mem_nhds hmem)).differentiableAt
          (by simp)).comp 0 hl.differentiableAt)
    have hval : φ'.symm (φ' q + (0 : ℝ) • d) = q := by
      rw [zero_smul, add_zero, φ'.left_inv hq']
    refine ⟨?_, ?_⟩
    · have := hasDerivAt_chart_comp h.mem_maximalAtlas hdiff (by rw [hval]; exact hq)
      rw [hd, hval, h0] at this
      exact this
    · filter_upwards [hdiff.continuousAt.preimage_mem_nhds
          (φ.open_source.mem_nhds (by rw [hval]; exact hq)),
        hl.continuousAt.preimage_mem_nhds (φ'.open_target.mem_nhds hmem)] with s hs hs'
      exact ⟨hs, φ'.map_target hs', φ'.right_inv hs'⟩
  have hzero : T 1 0 = 0 ∧ T 0 1 = 0 := by
    constructor
    · obtain ⟨hd, hev⟩ := hline (EuclideanSpace.single 1 1)
      refine ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt 0 hd).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => ?_))
      exact (h.mem_left_iff _ hs.1).1 ((h'.mem_left_iff _ hs.2.1).2 (by rw [hs.2.2]; simp [e0]))
    · obtain ⟨hd, hev⟩ := hline (EuclideanSpace.single 0 1)
      refine ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivAt 0 hd).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun s hs => ?_))
      exact (h.mem_right_iff _ hs.1).1 ((h'.mem_right_iff _ hs.2.1).2 (by rw [hs.2.2]; simp [e1]))
  -- the colour gives the product of the two diagonal entries its sign
  have hpos : 0 ≤ T 0 0 * T 1 1 := by
    set d : E3 := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 with hd
    obtain ⟨hder, hev⟩ := hline d
    have hslope := hasDerivAt_iff_tendsto_slope.1 hder
    have hbase : φ (φ'.symm (φ' q + (0 : ℝ) • d)) = φ q := by
      rw [zero_smul, add_zero, φ'.left_inv hq']
    obtain ⟨z0, z1⟩ := (h.mem_circles_iff q hq).1 hqX
    have hlim : Tendsto (fun s => slope (fun s : ℝ => φ (φ'.symm (φ' q + s • d))) 0 s 0 *
        slope (fun s : ℝ => φ (φ'.symm (φ' q + s • d))) 0 s 1) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ φ q (A' d) 0 * fderiv ℝ φ q (A' d) 1)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.tendsto _).comp hslope).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.tendsto _).comp hslope)
    have hTd : fderiv ℝ φ q (A' d) = T 0 + T 1 := by simp [hT, hd]
    rw [hTd, PiLp.add_apply, PiLp.add_apply, hzero.1, hzero.2, add_zero, zero_add] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
    simp only [slope_def_module, sub_zero, hbase, PiLp.smul_apply, PiLp.sub_apply, z0, z1,
      smul_eq_mul]
    have hC := (h.mem_colour_iff _ hs.1).1 ((h'.mem_colour_iff _ hs.2.1).2 (by
      rw [hs.2.2]; simp [hd, e0, e1]; exact hs0))
    nlinarith [mul_self_nonneg s⁻¹, mul_nonneg (mul_self_nonneg s⁻¹) hC.le]
  -- decompose along the axes of the first chart
  have hsplit : ∀ v : E3, A (fderiv ℝ φ q v) = v := fun v =>
    (fderiv_chart_apply_symm h.mem_maximalAtlas hq v).2
  have key : crossingTriple φ' q u = T 0 0 * T 1 1 * crossingTriple φ q u := by
    rw [crossingTriple_eq_mul h.mem_maximalAtlas hq, crossingTriple, ← hA, ← hA']
    have e := tripleProduct_apply_linearMap A (T 0) (T 1) (fderiv ℝ φ q u)
    simp only [hT, hsplit] at e
    rw [e]
    have t10 : fderiv ℝ φ q (A' (EuclideanSpace.single 1 1)) 0 = 0 := hzero.1
    have t01 : fderiv ℝ φ q (A' (EuclideanSpace.single 0 1)) 1 = 0 := hzero.2
    have hdet : tripleProduct (fderiv ℝ φ q (A' (EuclideanSpace.single 0 1)))
        (fderiv ℝ φ q (A' (EuclideanSpace.single 1 1))) (fderiv ℝ φ q u) =
        T 0 0 * T 1 1 * fderiv ℝ φ q u 2 := by
      simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hu0, hu1, t10, t01]
      simp [hT]
    rw [hdet]
    ring
  have hne := crossingTriple_ne_zero h'.mem_maximalAtlas hq' hu0' hu1' hu
  rw [key] at hne
  have hTT : 0 < T 0 0 * T 1 1 := lt_of_le_of_ne hpos fun e => hne (by rw [← e, zero_mul])
  rw [crossingSign, crossingSign, key]
  rcases lt_trichotomy (crossingTriple φ q u) 0 with hlt | h0 | hgt
  · rw [Real.sign_of_neg hlt, Real.sign_of_neg (mul_neg_of_pos_of_neg hTT hlt)]
  · rw [h0, mul_zero]
  · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos hTT hgt)]

/-- **The sign is constant along the circle near a point of the chart.** -/
theorem IsCrossingChart.eventually_crossingSign_eq (h : IsCrossingChart F S X B C φ) {γ : ℝ → E3}
    {t : ℝ} (hγ : ContDiff ℝ ∞ γ) (hγX : ∀ s, γ s ∈ X) (hd : deriv γ t ≠ 0)
    (hq : γ t ∈ φ.source) :
    ∀ᶠ s in 𝓝 t, crossingSign φ (γ s) (deriv γ s) = crossingSign φ (γ t) (deriv γ t) := by
  have hdiff : ∀ s, DifferentiableAt ℝ γ s := fun s => hγ.differentiable (by simp) s
  obtain ⟨h0, h1⟩ := h.fderiv_circle_apply (hdiff t) hγX hq
  have hne := crossingTriple_ne_zero h.mem_maximalAtlas hq h0 h1 hd
  have hAcont : ContinuousAt (fun s => fderiv ℝ φ.symm (φ (γ s))) t := by
    have h1' : ContinuousOn (fderiv ℝ φ.symm) φ.target :=
      (contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas
        h.mem_maximalAtlas)).continuousOn_fderiv_of_isOpen φ.open_target (by simp)
    exact ContinuousAt.comp (g := fderiv ℝ φ.symm) (f := fun s => φ (γ s))
      (h1'.continuousAt (φ.open_target.mem_nhds (φ.map_source hq)))
      (ContinuousAt.comp (g := φ) (φ.continuousAt hq) hγ.continuous.continuousAt)
  have hderiv : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hcont : ContinuousAt (fun s => crossingTriple φ (γ s) (deriv γ s)) t := by
    simp only [crossingTriple, tripleProduct, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · filter_upwards [hcont.eventually_lt_const hlt] with s hs
    rw [crossingSign, crossingSign, Real.sign_of_neg hs, Real.sign_of_neg hlt]
  · filter_upwards [hcont.eventually_const_lt hgt] with s hs
    rw [crossingSign, crossingSign, Real.sign_of_pos hs, Real.sign_of_pos hgt]

end Knot.GordonLitherland
