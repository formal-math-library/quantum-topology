import Canon.Bordism.Basic
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Germ
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Curve
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.TubeGerm
import Mathlib.Order.CompletePartialOrder

/-!
# A knot through the belt sphere of a one-handle

In a band with zeros of index one and two let `p` have index one.  A tube in the upper end is
found whose core meets the belt sphere of `p` once, straight in a linear chart at `p`, and whose
other points lie on orbits from the lower end: there an arc across the sphere is closed up in the
connected set of such points.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_loop`: the tube.
-/

noncomputable section

open Set Function Filter Canon

open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A linear isometry that fixes the first axis carries linear charts of index one to linear
charts of index one. -/
theorem isLinearChart_isometry {D : Type*} [TopologicalSpace D]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]
    {X : D → EuclideanSpace ℝ (Fin 4)} {p : D}
    {χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))} (hχ : IsLinearChart X p 1 χ)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (h : R (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) :
    IsLinearChart X p 1 (χ.transHomeomorph R.toContinuousLinearEquiv.toHomeomorph) := by
  set A := R.toContinuousLinearEquiv
  have hrate : ∀ y z : EuclideanSpace ℝ (Fin 4), (∀ l, z l = morseSign 1 l * y l) →
      ∀ l, A z l = morseSign 1 l * A y l := by
    intro y z hz l
    have e : z = y - (2 * y 0) • EuclideanSpace.single 0 1 := by
      ext k
      rw [hz k]
      fin_cases k <;> simp [morseSign]
      ring
    have h0 : R y 0 = y 0 := by
      have h' := R.inner_map_map (EuclideanSpace.single 0 (1 : ℝ)) y
      rw [h, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h'
      simpa using h'
    show R z l = morseSign 1 l * R y l
    rw [e, map_sub, map_smul, h]
    fin_cases l <;> simp [morseSign, h0]
    ring
  refine ⟨transHomeomorph_mem_maximalAtlas_of_contDiff hχ.mem_atlas _ A.contDiff A.symm.contDiff,
    hχ.mem_source, by simp [hχ.map_center], fun x hx => ?_⟩
  have hd : differential (𝓡 4) (𝓡 4) (χ.transHomeomorph A.toHomeomorph) x (X x) =
      A (differential (𝓡 4) (𝓡 4) χ x (X x)) := by
    have hcomp := mfderiv_comp x (A.differentiableAt (x := χ x)).mdifferentiableAt
      ((contMDiffAt_of_mem_maximalAtlas hχ.mem_atlas hx).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, A.fderiv] at hcomp
    exact DFunLike.congr_fun hcomp (X x)
  rw [hd]
  exact hrate (χ x) _ (hχ.differential_apply x hx)

/-- The conjugation of the disc, on `ℝ × ℂ`. -/
def discConj : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE

/-- The conjugation of the disc in coordinates. -/
theorem discConj_apply (x : ℝ × ℂ) : discConj x = (x.1, starRingEnd ℂ x.2) := rfl

/-- The conjugation of the disc reverses orientation. -/
theorem preservesAt_discConj (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      discConj x := by
  have hdet : Manifold3.realComplexBasis.det
      (fun i => discConj (Manifold3.realComplexBasis i)) < 0 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [discConj_apply, Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
      Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
      Manifold3.realComplexBasis_repr_two]
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg
    Manifold3.finrank_real_prod_complex Manifold3.finrank_real_prod_complex
    Manifold3.realComplexBasis Manifold3.realComplexBasis
    Manifold3.stdOrientationRealComplex_eq Manifold3.stdOrientationRealComplex_eq ?_
  have e : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) discConj x = (discConj : ℝ × ℂ →L[ℝ] ℝ × ℂ) := by
    rw [mfderiv_eq_fderiv]
    exact discConj.fderiv
  erw [e]
  exact hdet

variable {D : Type} [TopologicalSpace D] [T2Space D] [CompactSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D] [IsManifold (𝓡 4) ∞ D]

section

variable {f : D → ℝ} {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D} {O : Set D} {b c : ℝ}
  (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f) (hX : IsGradientLike f X)
  (hgen : ∀ x p q i j, IsLinearZero X p i → IsLinearZero X q j → j ≤ i →
    Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q)
  (hband : HandleCalculus.IsHeightBand 4 f O b c)
  (hidx : ∀ z ∈ O, IsCriticalPoint (𝓡 4) f z → IsLinearZero X z 1 ∨ IsLinearZero X z 2)
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  {jM : L → D} (hrM : range jM = {x ∈ closure O | f x = b})
  (hlM : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jM))
  {p : D} (hp1 : IsLinearZero X p 1)
  {χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))} (hχ : IsLinearChart X p 1 χ)
  {r : ℝ} (hbox : coordBox r ⊆ χ.target ∩ χ.symm ⁻¹' O)

include hφ hf hX hgen hband hidx hrM hlM hp1 hχ hbox

/-- Near the origin of the plane across a direction the points off the middle line come from
the lower end. -/
theorem eventually_from_below {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → χ.symm (planePoint ρ (t, 0)) ∈ range (orbitMap φ jM) := by
  have hr : 0 < r := hρ.trans hρr
  have hU : IsOpen (range (orbitMap φ jM)) := hlM.isOpenMap.isOpen_range
  -- the two branches come from the lower end
  have hbranch : ∀ a : ℝ, |a| = r →
      χ.symm (EuclideanSpace.single 0 a) ∈ range (orbitMap φ jM) := fun a ha => by
    have hmem : EuclideanSpace.single (0 : Fin 4) a ∈ coordBox r := fun l => by
      fin_cases l <;> simp [ha, hr.le]
    have hs := χ.map_target (hbox hmem).1
    have hlim : Tendsto (fun t => φ t (χ.symm (EuclideanSpace.single 0 a))) atTop (𝓝 p) :=
      (hχ.tendsto_atTop_iff hφ hX.1 hr (fun Y hY => (hbox hY).1)).2 ⟨0, by
        rw [hφ.map_zero, χ.right_inv (hbox hmem).1]
        refine ⟨hs, hmem, fun l hl => ?_⟩
        fin_cases l <;> simp [morseSign] at hl ⊢
        norm_num at hl⟩
    by_contra hno
    obtain ⟨z, hzO, hzc, hzlim⟩ :=
      tendsto_atBot_of_not_reach hφ hf hX hband hrM (hbox hmem).2 hno
    obtain ⟨i, hi, hz⟩ : ∃ i, 1 ≤ i ∧ IsLinearZero X z i :=
      (hidx z hzO hzc).elim (fun h => ⟨1, le_rfl, h⟩) fun h => ⟨2, by norm_num, h⟩
    have he := congrArg χ (hgen _ z p i 1 hz hp1 hi hzlim hlim)
    rw [χ.right_inv (hbox hmem).1, hχ.map_center] at he
    have ha0 : a = 0 := by simpa using congrArg (fun Y : EuclideanSpace ℝ (Fin 4) => Y 0) he
    rw [ha0, abs_zero] at ha
    exact hr.ne ha
  have hnear : ∀ a : ℝ, |a| = r → ∀ᶠ u in 𝓝 (0 : ℝ),
      χ.symm (!₂[a, u, 0, 0]) ∈ range (orbitMap φ jM) := fun a ha => by
    have e : (!₂[a, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 0 a := by
      ext l; fin_cases l <;> simp
    have hmem : EuclideanSpace.single (0 : Fin 4) a ∈ χ.target := (hbox fun l => by
      fin_cases l <;> simp [ha, hr.le]).1
    have hc : Tendsto (fun u : ℝ => (!₂[a, u, 0, 0] : EuclideanSpace ℝ (Fin 4))) (𝓝 0)
        (𝓝 (EuclideanSpace.single 0 a)) :=
      ((PiLp.continuous_toLp 2 _).comp (by fun_prop)).tendsto' 0 _ e
    exact ((χ.continuousAt_symm hmem).tendsto.comp hc).eventually
      (hU.eventually_mem (hbranch a ha))
  have hsc : Tendsto (fun t : ℝ => |t| / r * ρ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  filter_upwards [hsc.eventually (hnear r (abs_of_pos hr)),
    hsc.eventually (hnear (-r) (by rw [abs_neg, abs_of_pos hr])),
    Metric.ball_mem_nhds (0 : ℝ) hr] with t h₁ h₂ ht ht0
  rw [Real.ball_eq_Ioo, mem_Ioo] at ht
  have hat : 0 < |t| := abs_pos.2 ht0
  have htr : |t| < r := abs_lt.2 ⟨by linarith, by linarith⟩
  set u := Real.log (|t| / r)
  have he : Real.exp u = |t| / r := Real.exp_log (div_pos hat hr)
  have hlin : linFlow 1 u (planePoint ρ (t, 0)) = !₂[r / |t| * t, |t| / r * ρ, 0, 0] := by
    ext l
    fin_cases l <;> simp [planePoint, morseSign, Real.exp_neg, he]
  have hmem₀ : planePoint ρ (t, 0) ∈ coordBox r := fun l => by
    fin_cases l <;> simp [planePoint, abs_of_pos hρ, hρr.le, htr.le, hr.le]
  have hle : |t| / r * ρ ≤ r :=
    (mul_le_of_le_one_left hρ.le ((div_le_one hr).2 htr.le)).trans hρr.le
  have hmem₁ : linFlow 1 u (planePoint ρ (t, 0)) ∈ coordBox r := by
    rw [hlin]
    intro l
    fin_cases l <;> simp [abs_mul, abs_div, abs_of_pos hρ, abs_of_pos hr, hle, hr.le,
      div_mul_cancel₀ r hat.ne']
  have hflow := hχ.flow_symm hφ hX.1 (fun Y hY => (hbox hY).1) hmem₀ hmem₁
  rw [hlin] at hflow
  have hz : χ.symm !₂[r / |t| * t, |t| / r * ρ, 0, 0] ∈ range (orbitMap φ jM) := by
    rcases lt_or_gt_of_ne ht0 with h | h
    · rw [abs_of_neg h] at h₂ ⊢
      rwa [show r / -t * t = -r by field_simp]
    · rw [abs_of_pos h] at h₁ ⊢
      rwa [show r / t * t = r by field_simp]
  rw [← hflow] at hz
  simpa [hφ.neg_apply] using flow_mem_range_orbitMap hφ hz (-u)

end

omit [CompactSpace D] in
/-- A point of the upper end on an orbit from the lower end gets below the band backwards. -/
theorem exists_lt_of_mem {f : D → ℝ} {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D}
    {O : Set D} {b c : ℝ} (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsGradientLike f X) (hband : HandleCalculus.IsHeightBand 4 f O b c)
    {L L' : Type} {jN : L → D} {jM : L' → D}
    (hrN : range jN = {x ∈ closure O | f x = c}) (hrM : range jM = {x ∈ closure O | f x = b})
    {y : L} (hy : jN y ∈ range (orbitMap φ jM)) : ∃ s ≤ 0, f (φ s (jN y)) < b := by
  obtain ⟨⟨t, m⟩, h⟩ := hy
  have h : φ t (jM m) = jN y := h
  have hy : jN y ∈ {x ∈ closure O | f x = c} := hrN ▸ mem_range_self y
  have hm : jM m ∈ {x ∈ closure O | f x = b} := hrM ▸ mem_range_self m
  have hmono := hX.strictMono_height hφ hf.1 (not_isCriticalPoint_level hband (.inl rfl) hrM m)
  have ht : 0 < t := hmono.lt_iff_lt.1 <| by
    show f (φ 0 (jM m)) < f (φ t (jM m))
    rw [hφ.map_zero, h, hm.2, hy.2]
    exact hband.lt
  refine ⟨-1 - t, by linarith, ?_⟩
  rw [← h, ← hφ.map_add, show -1 - t + t = -1 by ring]
  have := hmono (show (-1 : ℝ) < 0 by norm_num)
  simpa [hφ.map_zero, hm.2] using this

omit [T2Space D] [CompactSpace D] in
/-- A parametrised level is continuous. -/
theorem continuous_level {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D} (hφ : IsFlowOf φ X)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] {j : L → D}
    (hl : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ j)) : Continuous j :=
  (hl.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id : Continuous fun y : L => ((0 : ℝ), y))).congr
    fun _ => hφ.map_zero _

/-- The points of the upper end on orbits from the lower end form a path-connected set. -/
theorem isPathConnected_from_below {f : D → ℝ} {X : D → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → D → D} {O : Set D} {b c : ℝ} (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsGradientLike f X) (hband : HandleCalculus.IsHeightBand 4 f O b c)
    (hidx : ∀ z ∈ O, IsCriticalPoint (𝓡 4) f z → IsLinearZero X z 1 ∨ IsLinearZero X z 2)
    {L L' : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [TopologicalSpace L'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L'] [IsManifold (𝓡 3) ∞ L']
    [PreconnectedSpace L'] [Nonempty L'] {jN : L → D} {jM : L' → D} (hjN : Injective jN)
    (hjM : Injective jM) (hrN : range jN = {x ∈ closure O | f x = c})
    (hrM : range jM = {x ∈ closure O | f x = b})
    (hlN : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jN))
    (hlM : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jM))
    (hne : (jN ⁻¹' range (orbitMap φ jM)).Nonempty) :
    IsPathConnected (jN ⁻¹' range (orbitMap φ jM)) := by
  have : Nonempty L := hne.to_type
  have : LocallyPathConnectedSpace L :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) L
  refine (hlM.isOpenMap.isOpen_range.preimage
    (continuous_level hφ hlN)).isConnected_iff_isPathConnected.1 ⟨hne, ?_⟩
  have hsub : jN ⁻¹' range (orbitMap φ jM) =
      (fun m => levelPoint φ jN (jM m)) '' (jM ⁻¹' range (orbitMap φ jN)) := by
    ext y
    constructor
    · rintro ⟨⟨t, m⟩, h⟩
      have e : φ (-t) (jN y) = jM m := by rw [← h]; exact hφ.neg_apply t _
      refine ⟨m, ⟨(-t, y), e⟩, ?_⟩
      show levelPoint φ jN (jM m) = y
      rw [← e, levelPoint_flow hφ hf hX hband (.inr rfl) hrN hjN]
    · rintro ⟨m, ⟨⟨t, y'⟩, h⟩, rfl⟩
      have h : φ t (jN y') = jM m := h
      have e : levelPoint φ jN (jM m) = y' := by
        rw [← h, levelPoint_flow hφ hf hX hband (.inr rfl) hrN hjN]
      refine ⟨(-t, m), ?_⟩
      show φ (-t) (jM m) = jN (levelPoint φ jN (jM m))
      rw [e, ← h, hφ.neg_apply]
  rw [hsub]
  exact (isPreconnected_reach hφ hf hX hband hidx hjM hrN hrM hlN hlM).image _ fun m hm =>
    (ContinuousAt.comp (g := levelPoint φ jN)
      (contMDiffAt_levelPoint hφ hf hX hband (.inr rfl) hrN hjN hlN hm).continuousAt
      (continuous_level hφ hlM).continuousAt).continuousWithinAt

/-- A linear chart at a saddle of index one in which the second axis leads up. -/
theorem exists_chart_toward {f : D → ℝ} {X : D → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → D → D} {O : Set D} {b c : ℝ} (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsGradientLike f X) (hband : HandleCalculus.IsHeightBand 4 f O b c)
    (hidx : ∀ z ∈ O, IsCriticalPoint (𝓡 4) f z → IsLinearZero X z 1 ∨ IsLinearZero X z 2)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] {jN : L → D}
    (hrN : range jN = {x ∈ closure O | f x = c}) {p : D} (hp : p ∈ O)
    (hp1 : IsLinearZero X p 1) :
    ∃ (χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))) (r ρ : ℝ),
      IsLinearChart X p 1 χ ∧ coordBox r ⊆ χ.target ∩ χ.symm ⁻¹' O ∧ 0 < ρ ∧ ρ < r ∧
        χ.symm (planePoint ρ 0) ∈ range (orbitMap φ jN) := by
  obtain ⟨χ₀, hχ₀⟩ := hp1.exists_chart
  obtain ⟨v, hv0, hv, hreach⟩ := exists_unstable_reach hφ hf hX hband hidx hrN hp hχ₀
  set w : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 ‖v‖ with hwdef
  set R := (ℝ ∙ (v - w))ᗮ.reflection
  have hR : R v = w := Submodule.reflection_sub (by simp [hwdef])
  have hR0 : R (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
        simp [hwdef, inner_sub_left, EuclideanSpace.inner_single_right, hv0]))
  have hχ := isLinearChart_isometry hχ₀ R hR0
  set χ := χ₀.transHomeomorph R.toContinuousLinearEquiv.toHomeomorph
  have h0t : (0 : EuclideanSpace ℝ (Fin 4)) ∈ χ.target :=
    hχ.map_center ▸ χ.map_source hχ.mem_source
  have hp0 : χ.symm (0 : EuclideanSpace ℝ (Fin 4)) = p := by
    rw [← hχ.map_center, χ.left_inv hχ.mem_source]
  obtain ⟨r, hr, hbox⟩ := exists_coordBox_subset
    (inter_mem (χ.open_target.mem_nhds h0t)
      ((χ.continuousAt_symm h0t).preimage_mem_nhds (hband.isOpen.mem_nhds (hp0.symm ▸ hp))))
  obtain ⟨s, hs, hsr⟩ : ∃ s ≤ (0 : ℝ), Real.exp s * ‖v‖ < r :=
    ((eventually_le_atBot (0 : ℝ)).and ((Real.tendsto_exp_atBot.mul_const ‖v‖).eventually
      (eventually_lt_nhds (by simpa using hr)))).exists
  refine ⟨χ, r, Real.exp s * ‖v‖, hχ, hbox, mul_pos (Real.exp_pos s) (norm_pos_iff.2 hv), hsr, ?_⟩
  have e : planePoint (Real.exp s * ‖v‖) 0 = R (Real.exp s • v) := by
    rw [map_smul, hR, hwdef]
    ext l
    fin_cases l <;> simp [planePoint]
  show χ₀.symm (R.symm (planePoint (Real.exp s * ‖v‖) 0)) ∈ _
  rw [e, R.symm_apply_apply]
  exact (hreach s hs).2

/-- The substitution `(t, w) ↦ (arctan t, √(1 + t²) w)` of the plane about a line, which the
angle of a disc makes of the slope. -/
def slopeToAngle (x : ℝ × ℂ) : ℝ × ℂ := (Real.arctan x.1, (√(1 + x.1 ^ 2) : ℂ) * x.2)

/-- The inverse substitution. -/
def angleToSlope (x : ℝ × ℂ) : ℝ × ℂ := (Real.tan x.1, (Real.cos x.1 : ℂ) * x.2)

/-- The substitutions undo each other. -/
theorem angleToSlope_slopeToAngle (x : ℝ × ℂ) : angleToSlope (slopeToAngle x) = x := by
  have h : (√(1 + x.1 ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [angleToSlope, slopeToAngle, Real.tan_arctan, Real.cos_arctan]
  refine Prod.ext rfl ?_
  push_cast
  field_simp

/-- Near the line the substitutions undo each other. -/
theorem slopeToAngle_angleToSlope {x : ℝ × ℂ} (h₁ : -(Real.pi / 2) < x.1)
    (h₂ : x.1 < Real.pi / 2) : slopeToAngle (angleToSlope x) = x := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨h₁, h₂⟩
  simp only [angleToSlope, slopeToAngle]
  refine Prod.ext (Real.arctan_tan h₁ h₂) ?_
  rw [← mul_assoc, ← Complex.ofReal_mul, Real.tan_eq_sin_div_cos, div_pow,
    one_add_div (by positivity),
    Real.cos_sq_add_sin_sq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hc.le, Real.sqrt_one,
    one_div_mul_cancel hc.ne']
  simp

/-- The substitution is smooth. -/
theorem contDiff_slopeToAngle : ContDiff ℝ ∞ slopeToAngle :=
  (Real.contDiff_arctan.comp contDiff_fst).prodMk ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_fst.pow 2)).sqrt fun _ => by positivity)).mul contDiff_snd)

/-- Near the line the inverse substitution is smooth and has bijective differential. -/
theorem angleToSlope_regular : ∀ᶠ x in 𝓝 (0 : ℝ × ℂ), ContDiffAt ℝ ∞ angleToSlope x ∧
    Bijective (fderiv ℝ angleToSlope x) ∧ slopeToAngle (angleToSlope x) = x := by
  have hπ := Real.pi_pos
  have hI : ∀ᶠ x in 𝓝 (0 : ℝ × ℂ), x.1 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simp; linarith) (by simp; linarith))
  filter_upwards [eventually_eventually_nhds.2 hI] with x hx
  have hc := Real.cos_pos_of_mem_Ioo hx.self_of_nhds
  have hsm : ContDiffAt ℝ ∞ angleToSlope x :=
    ((Real.contDiffAt_tan.2 hc.ne').comp x contDiffAt_fst).prodMk
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_fst)).mul
        contDiff_snd).contDiffAt
  refine ⟨hsm, ?_, slopeToAngle_angleToSlope hx.self_of_nhds.1 hx.self_of_nhds.2⟩
  have h := fderiv_comp x ((contDiff_slopeToAngle.differentiable (by simp)) (angleToSlope x))
    (hsm.differentiableAt (by simp))
  have he : slopeToAngle ∘ angleToSlope =ᶠ[𝓝 x] id :=
    hx.mono fun y hy => slopeToAngle_angleToSlope hy.1 hy.2
  rw [he.fderiv_eq, fderiv_id] at h
  have hi : Injective (fderiv ℝ angleToSlope x) := fun u v huv =>
    (DFunLike.congr_fun h u).trans ((congrArg (fderiv ℝ slopeToAngle (angleToSlope x)) huv).trans
      (DFunLike.congr_fun h v).symm)
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ angleToSlope x).toLinearMap)).1 hi⟩

omit [T2Space D] [CompactSpace D] in
/-- The germ, after a reflection of the chart where needed, preserves orientation. -/
theorem exists_positive_germ {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D}
    {N : BordismB.ClosedOrientedManifold 3} {jN : N.carrier → D} {p : D}
    {χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))} (hχ : IsLinearChart X p 1 χ)
    {r : ℝ} (hbox : coordBox r ⊆ χ.target) {ρ : ℝ} {P : ℝ × ℂ → N.carrier}
    (hPsm : ∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P x)
    (hPd : ∀ᶠ x in 𝓝 0, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P x))
    (hPinj : ∃ U ∈ 𝓝 (0 : ℝ × ℂ), InjOn P U)
    (hPorb : ∀ᶠ x in 𝓝 0, planePoint ρ x ∈ χ.target ∧
      ∃ s, 0 < s ∧ φ s (χ.symm (planePoint ρ x)) = jN (P (slopeToAngle x))) :
    ∃ χ' : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4)), IsLinearChart X p 1 χ' ∧
      coordBox r ⊆ χ'.target ∧
      ∃ P' : ℝ × ℂ → N.carrier, (∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P' x) ∧
        (∀ᶠ x in 𝓝 0, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P' x)) ∧
        (∃ U ∈ 𝓝 (0 : ℝ × ℂ), InjOn P' U) ∧ (∀ t, P' (t, 0) = P (t, 0)) ∧
        (∀ᶠ x in 𝓝 0, planePoint ρ x ∈ χ'.target ∧
          ∃ s, 0 < s ∧ φ s (χ'.symm (planePoint ρ x)) = jN (P' (slopeToAngle x))) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt N.orientation P' 0 := by
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
    Manifold3.stdOrientationRealComplex) N.orientation hPd.self_of_nhds with h | h
  · exact ⟨χ, hχ, hbox, P, hPsm, hPd, hPinj, fun _ => rfl, hPorb, h⟩
  set R := (ℝ ∙ (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))ᗮ.reflection
  have hR0 : R (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
        simp [EuclideanSpace.inner_single_left]))
  have hR3 : ∀ y : EuclideanSpace ℝ (Fin 4),
      R.symm y = y - (2 * y 3) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := fun y => by
    have e : y = (y - y 3 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) +
        y 3 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := (sub_add_cancel _ _).symm
    conv_lhs => rw [e]
    rw [Submodule.reflection_symm, map_add, map_smul,
      Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
          simp [EuclideanSpace.inner_single_left])),
      Submodule.reflection_orthogonalComplement_singleton_eq_neg]
    module
  have hRp : ∀ x, R.symm (planePoint ρ x) = planePoint ρ (discConj x) := fun x => by
    rw [hR3]
    ext l
    fin_cases l <;> simp [planePoint, discConj_apply]
    ring
  have hev : Tendsto discConj (𝓝 0) (𝓝 0) := discConj.continuous.tendsto' 0 0 (map_zero _)
  have hcd : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) discConj x := fun _ =>
    discConj.differentiableAt.mdifferentiableAt
  refine ⟨_, isLinearChart_isometry hχ R hR0, fun y hy => ?_, P ∘ discConj, ?_, ?_, ?_,
    fun t => by simp [discConj_apply], ?_, ?_⟩
  · refine hbox fun l => ?_
    show |(R.symm y) l| ≤ r
    rw [hR3]
    rcases eq_or_ne l 3 with rfl | h3
    · simpa [show y 3 - 2 * y 3 = -y 3 by ring] using hy 3
    · simpa [h3] using hy l
  · exact (hev.eventually hPsm).mono fun x hx => hx.comp x discConj.contDiff.contMDiff.contMDiffAt
  · filter_upwards [hev.eventually hPd, hev.eventually hPsm] with x hx hxs
    rw [mfderiv_comp x (hxs.mdifferentiableAt (by simp)) (hcd x), mfderiv_eq_fderiv,
      discConj.fderiv]
    exact hx.comp discConj.bijective
  · obtain ⟨U, hU, hi⟩ := hPinj
    exact ⟨discConj ⁻¹' U, hev hU, hi.comp discConj.injective.injOn fun _ hx => hx⟩
  · filter_upwards [hev.eventually hPorb] with x hx
    show R.symm (planePoint ρ x) ∈ χ.target ∧ ∃ s, 0 < s ∧
      φ s (χ.symm (R.symm (planePoint ρ x))) = jN (P (discConj (slopeToAngle x)))
    rw [hRp]
    have e : slopeToAngle (discConj x) = discConj (slopeToAngle x) := by
      simp [slopeToAngle, discConj_apply]
    exact e ▸ hx
  · have h' := Manifold.Orientation.preservesAt_neg_neg_iff.2 h
    rw [Manifold.Orientation.neg_neg] at h'
    refine Manifold.Orientation.PreservesAt.comp ?_ (preservesAt_discConj 0) ?_ (hcd 0)
    · rwa [map_zero]
    · rw [map_zero]
      exact hPsm.self_of_nhds.mdifferentiableAt (by simp)

/-- **A knot through a belt sphere.**  For a saddle `p` of index one in a band with zeros of
index one and two, in general position, there are a positively oriented tube in the upper end and
a linear chart at `p` such that the core, off the parameter zero, comes from the lower end, and
near zero the tube at `(arctan t, √(1 + t²) w)` is the point `(t, ρ, w)` of the chart moved up
along the orbits. -/
theorem exists_loop {f : D → ℝ} (hf : IsMorseFunction (𝓡 4) f)
    {X : D → EuclideanSpace ℝ (Fin 4)}
    (hX : IsGradientLike f X) {φ : ℝ → D → D} (hφ : IsFlowOf φ X)
    (hgen : ∀ x p q i j, IsLinearZero X p i → IsLinearZero X q j → j ≤ i →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q)
    {O : Set D} {b c : ℝ} (hband : HandleCalculus.IsHeightBand 4 f O b c)
    (hidx : ∀ z ∈ O, IsCriticalPoint (𝓡 4) f z → IsLinearZero X z 1 ∨ IsLinearZero X z 2)
    (N : BordismB.ClosedOrientedManifold 3) {jN : N.carrier → D}
    (hjN : Injective jN) (hrN : range jN = {x ∈ closure O | f x = c})
    (hlN : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun q : ℝ × N.carrier => φ q.1 (jN q.2))
    (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier] {jM : M.carrier → D}
    (hjM : Injective jM) (hrM : range jM = {x ∈ closure O | f x = b})
    (hlM : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun q : ℝ × M.carrier => φ q.1 (jM q.2))
    {p : D} (hp : p ∈ O) (hp1 : IsLinearZero X p 1) :
    ∃ (K : Knot.Link (𝓡 3) N.carrier 1) (T : Knot.Tube K)
      (χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))) (ρ δ : ℝ),
      T.PreservesOrientation N.orientation ∧ IsLinearChart X p 1 χ ∧ 0 < ρ ∧ 0 < δ ∧
      (∃ R, coordBox R ⊆ χ.target ∧ ρ < R) ∧
      (∀ t, 0 < |t| → |t| ≤ Real.pi → ∃ s ≤ 0, f (φ s (jN (T 0 (t, 0)))) < b) ∧
      ∀ (t : ℝ) (w : ℂ), |t| < δ → ‖w‖ < δ → !₂[t, ρ, w.re, w.im] ∈ χ.target ∧
        ∃ s, 0 < s ∧ φ s (χ.symm !₂[t, ρ, w.re, w.im]) =
          jN (T 0 (Real.arctan t, (√(1 + t ^ 2) : ℂ) * w)) := by
  have hlN : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jN) := hlN
  have hlM : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jM) := hlM
  obtain ⟨χ, r, ρ, hχ, hbox, hρ, hρr, hreach⟩ :=
    exists_chart_toward hφ hf hX hband hidx hrN hp hp1
  have : Nonempty N.carrier := let ⟨q, _⟩ := hreach; ⟨q.2⟩
  obtain ⟨P, hPsm, hPd, hPinj, hPorb⟩ :=
    exists_germ hφ hf hX hband hjN hrN hlN hχ hbox hρ hρr hreach
  set G := jN ⁻¹' range (orbitMap φ jM)
  have hG : IsOpen G := hlM.isOpenMap.isOpen_range.preimage (continuous_level hφ hlN)
  have hline : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto' 0 _ rfl
  have hPG : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → P (t, 0) ∈ G := by
    filter_upwards [hline.eventually hPorb, eventually_from_below hφ hf hX hgen hband hidx hrM hlM
      hp1 hχ hbox hρ hρr] with t ht hbelow h
    obtain ⟨-, -, u, -, hu⟩ := ht
    show jN (P (t, 0)) ∈ range (orbitMap φ jM)
    rw [← hu]
    exact flow_mem_range_orbitMap hφ (hbelow h) u
  have hGpc : IsPathConnected G :=
    isPathConnected_from_below hφ hf hX hband hidx hjN hjM hrN hrM hlN hlM <| by
      obtain ⟨t, ht, ht'⟩ := ((hPG.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)) (a := 0))).exists
      exact ⟨_, ht ht'⟩
  -- read in the angle
  set P₁ : ℝ × ℂ → N.carrier := P ∘ angleToSlope with hP₁def
  have h0 : angleToSlope 0 = 0 := by simp [angleToSlope]
  have hto : Tendsto angleToSlope (𝓝 0) (𝓝 0) := by
    have h := angleToSlope_regular.self_of_nhds.1.continuousAt.tendsto
    rwa [h0] at h
  have hP₁sm : ∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P₁ x := by
    filter_upwards [hto.eventually hPsm, angleToSlope_regular] with x hx hx'
    exact hx.comp x hx'.1.contMDiffAt
  have hP₁d : ∀ᶠ x in 𝓝 0, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P₁ x) := by
    filter_upwards [hto.eventually (hPsm.and hPd), angleToSlope_regular] with x hx hx'
    rw [hP₁def, mfderiv_comp x (hx.1.mdifferentiableAt (by simp))
      (hx'.1.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
    exact hx.2.comp hx'.2.1
  have hP₁inj : ∃ U ∈ 𝓝 (0 : ℝ × ℂ), InjOn P₁ U := by
    obtain ⟨U, hU, hi⟩ := hPinj
    refine ⟨angleToSlope ⁻¹' U ∩ {x | slopeToAngle (angleToSlope x) = x},
      inter_mem (hto hU) (angleToSlope_regular.mono fun x hx => hx.2.2),
      fun x hx y hy h => ?_⟩
    rw [← hx.2, ← hy.2, hi hx.1 hy.1 h]
  obtain ⟨χ', hχ', hbox', P', hP'sm, hP'd, ⟨U, hU, hUinj⟩, hP'line, hP'orb, hP'o⟩ :=
    exists_positive_germ hχ (hbox.trans inter_subset_left) hP₁sm hP₁d hP₁inj <|
      hPorb.mono fun x hx => ⟨hx.1, by
        simpa [hP₁def, angleToSlope_slopeToAngle] using hx.2.2⟩
  -- the knot and its tube
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), (ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P' (t, 0) ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P' (t, 0)) ∧ ((t, (0 : ℂ)) : ℝ × ℂ) ∈ U) ∧
      (t ≠ 0 → P' (t, 0) ∈ G) := by
    have htan : Tendsto Real.tan (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuousAt_tan.2 (by simp : Real.cos 0 ≠ 0)).tendsto
    filter_upwards [hline.eventually (hP'sm.and (hP'd.and hU)), htan.eventually hPG,
      Ioo_mem_nhds (show -(Real.pi / 2) < (0 : ℝ) by linarith [Real.pi_pos])
        (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])] with t h₁ h₂ h₃
    refine ⟨h₁, fun h => ?_⟩
    rw [hP'line, hP₁def, comp_apply, show angleToSlope (t, 0) = (Real.tan t, 0) by
      simp [angleToSlope]]
    refine h₂ fun h' => h ?_
    rw [← Real.arctan_tan h₃.1 h₃.2, h', Real.arctan_zero]
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff.1 hall
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo (-a) a → dist t 0 < a := fun ht => by
    simpa [Real.dist_eq, abs_lt] using ht
  have hcl : ∀ t : ℝ, HasFDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ))
      (ContinuousLinearMap.inl ℝ ℝ ℂ) t := fun t => hasFDerivAt_prodMk_left t 0
  obtain ⟨K, hK, hKG⟩ := exists_knot_through_arc hG hGpc (c := fun t => P' (t, 0)) ha
    (fun t ht => (hball (hIoo ht)).1.1.comp t
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt)
    (fun t ht => by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P' (t, 0) :=
        (hball (hIoo ht)).1.1.mdifferentiableAt (by simp)
      rw [show (fun t : ℝ => P' (t, 0)) = P' ∘ fun t => (t, 0) from rfl,
        mfderiv_comp t h1 (hcl t).differentiableAt.mdifferentiableAt]
      refine (hball (hIoo ht)).1.2.1.1.comp fun (u : ℝ) (v : ℝ) huv => ?_
      rw [mfderiv_eq_fderiv, (hcl t).fderiv] at huv
      exact congrArg Prod.fst (show ((u, 0) : ℝ × ℂ) = (v, 0) from huv))
    (fun t ht u hu h => congrArg Prod.fst
      (hUinj (hball (hIoo ht)).1.2.2 (hball (hIoo hu)).1.2.2 h))
    fun t ht h => (hball (hIoo ht)).2 h
  obtain ⟨T, hT, hTP⟩ := K.exists_tube_eventuallyEq N.orientation hP'sm hP'd.self_of_nhds
    (hK.mono fun t ht => ht.symm) hP'o
  have hsa : Tendsto slopeToAngle (𝓝 0) (𝓝 0) :=
    contDiff_slopeToAngle.continuous.tendsto' 0 0 (by simp [slopeToAngle])
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.1 (hP'orb.and (hsa.eventually hTP))
  refine ⟨K, T, χ', ρ, δ, hT, hχ', hρ, hδ, ⟨r, hbox', hρr⟩, fun t h0 hπ => ?_,
    fun t w ht hw => ?_⟩
  · rw [T.core]
    exact exists_lt_of_mem hφ hf hX hband hrN hrM (hKG t h0 hπ)
  · obtain ⟨⟨htar, s, hs0, hs1⟩, he⟩ := hgood (y := ((t, w) : ℝ × ℂ)) (by
      simpa [Prod.dist_eq, Real.dist_eq] using ⟨ht, hw⟩)
    exact ⟨htar, s, hs0, he ▸ hs1⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
