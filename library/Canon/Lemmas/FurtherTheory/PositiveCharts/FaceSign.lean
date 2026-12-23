import Canon.Lemmas.QuantumTrace.Orientation.LiftOrder
import Canon.Lemmas.Teichmuller.Penner.PantsPlaneLine
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Teichmuller.TwistCoordinate

/-!
# Lifted faces in counterclockwise order preserve orientation

A face of an ideal triangulation that is lifted to the upper half-plane, with its corners at three
points at infinity in counterclockwise order, is a map of local degree one in the plane coordinate
of the triangle.

## Main results

* `FurtherTheory.isOrientationPreservingAt_faceLift`
-/

open UpperHalfPlane Topology Filter Set Surface Teichmuller
open scoped MatrixGroups

namespace FurtherTheory

/-- Möbius maps preserve orientation. -/
theorem isOrientationPreservingAt_mobius {a b c d w : ℂ} (h : a * d - b * c ≠ 0)
    (hw : c * w + d ≠ 0) : IsOrientationPreservingAt (fun w => (a * w + b) / (c * w + d)) w := by
  have hd : HasDerivAt (fun w => (a * w + b) / (c * w + d))
      ((a * (c * w + d) - (a * w + b) * c) / (c * w + d) ^ 2) w := by
    have h1 : HasDerivAt (fun w => a * w + b) a w := by
      simpa using ((hasDerivAt_id w).const_mul a).add_const b
    have h2 : HasDerivAt (fun w => c * w + d) c w := by
      simpa using ((hasDerivAt_id w).const_mul c).add_const d
    exact h1.div h2 hw
  refine Complex.isOrientationPreservingAt_of_hasDerivAt hd
    (div_ne_zero (fun e => h (by linear_combination e)) (pow_ne_zero 2 hw)) ?_
  have hc : Continuous fun w : ℂ => c * w + d := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne hw] with y hy
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hy

/-- The Cayley transform after a Möbius transformation of the upper half-plane preserves
orientation. -/
theorem isOrientationPreservingAt_horoCayley_smul (g : SL(2, ℝ)) (z : ℍ) :
    IsOrientationPreservingAt (fun w => horoCayley (g • ofComplex w)) z := by
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have key : ∀ w : ℍ, horoCayley (g • w) =
      (((g 0 0 : ℂ) - Complex.I * g 1 0) * w + (g 0 1 - Complex.I * g 1 1)) /
        (((g 0 0 : ℂ) + Complex.I * g 1 0) * w + (g 0 1 + Complex.I * g 1 1)) := fun w => by
    have hd : (g 1 0 : ℂ) * w + g 1 1 ≠ 0 := denom_ne_zero g w
    have hw := coe_add_I_ne_zero (g • w)
    rw [horoCayley]
    rw [coe_specialLinearGroup_apply] at hw ⊢
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hw ⊢
    rw [div_add' _ _ _ hd] at hw ⊢
    rw [div_sub' hd, div_div_div_cancel_right₀ hd]
    congr 1 <;> ring
  have hne : ((g 0 0 : ℂ) + Complex.I * g 1 0) * z + (g 0 1 + Complex.I * g 1 1) ≠ 0 := by
    have hd : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := denom_ne_zero g z
    have hw := coe_add_I_ne_zero (g • z)
    rw [coe_specialLinearGroup_apply] at hw
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hw
    rw [div_add' _ _ _ hd] at hw
    exact fun h => (div_ne_zero_iff.1 hw).1 (by linear_combination h)
  refine (isOrientationPreservingAt_mobius (a := g 0 0 - Complex.I * g 1 0)
    (b := g 0 1 - Complex.I * g 1 1) (fun h => ?_) hne).congr ?_
  · refine mul_ne_zero two_ne_zero Complex.I_ne_zero ?_
    linear_combination h - 2 * Complex.I * hdet
  · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [key, ofComplex_apply_of_im_pos hw]

/-- The angles of the images of `0`, `∞` and `-1` in the unit circle. -/
noncomputable def standardAngle : Fin 3 → Real.Angle :=
  ![((-Real.pi : ℝ) : Real.Angle), ((0 : ℝ) : Real.Angle), ((Real.pi / 2 : ℝ) : Real.Angle)]

/-- They are in counterclockwise order. -/
theorem sbtw_standardAngle : sbtw (standardAngle 0) (standardAngle 1) (standardAngle 2) := by
  have := Real.pi_pos
  refine (FareySet.sbtw_coe_angle_iff_of_abs_sub_lt ?_ ?_ ?_).2 (Or.inl ⟨by linarith, by linarith⟩)
  all_goals exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Near the vertex `k` the other two coordinates are small. -/
theorem vertexFilter_le (k : Fin 3) : FareySet.IdealTriangulation.vertexFilter k ≤
    comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1)) := by
  have hk : Tendsto (fun z : idealTriangle => (z : Fin 3 → ℝ) k)
      (FareySet.IdealTriangulation.vertexFilter k) (𝓝 1) := tendsto_comap
  refine tendsto_iff_comap.1 (tendsto_pi_nhds.2 fun i => ?_)
  rcases eq_or_ne i k with rfl | hik
  · simpa using hk
  · rw [Pi.single_eq_of_ne hik]
    refine squeeze_zero (fun z => (mem_idealTriangle_iff.1 z.2).1 i) (fun z => ?_)
      (by simpa using hk.const_sub 1)
    obtain ⟨h, hsum, -⟩ := mem_idealTriangle_iff.1 z.2
    have := h 0
    have := h 1
    have := h 2
    fin_cases i <;> fin_cases k <;> first
      | exact absurd rfl hik
      | (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

/-- The interior of the triangle is open. -/
theorem isOpen_openTriangle : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- The plane coordinate is continuous in the interior of the triangle. -/
theorem continuousAt_complexTriangle {w : ℂ} (hw0 : 0 < w.re) (hw1 : 0 < w.im)
    (hw2 : w.re + w.im < 1) : ContinuousAt complexTriangle w :=
  (continuousOn_complexTriangle.mono fun _ h => ⟨h.1, h.2.1.le, h.2.2⟩).continuousAt
    (isOpen_openTriangle.mem_nhds ⟨hw0, hw1, hw2⟩)

variable {S F E : Type*} [TopologicalSpace S]

/-- **A lifted face in counterclockwise order preserves orientation.** -/
theorem isOrientationPreservingAt_faceLift {T : IdealTriangulation S F E} {p : ℍ → S} {f : F}
    {J : idealTriangle → ℍ} (hJ : IsFaceLift T p f J) {g : SL(2, ℝ)}
    (h0 : Tendsto (fun y => ((g • J y : ℍ) : ℂ))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 0 1))) (𝓝 0))
    (h1 : Tendsto (fun y => (g • J y).im)
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 1 1))) atTop)
    (h2 : Tendsto (fun y => ((g • J y : ℍ) : ℂ))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single 2 1))) (𝓝 (-1)))
    {w : ℂ} (hw0 : 0 < w.re) (hw1 : 0 < w.im) (hw2 : w.re + w.im < 1) :
    IsOrientationPreservingAt (fun w => ((J (complexTriangle w) : ℍ) : ℂ)) w := by
  have hs := sbtw_standardAngle
  have hlim : ∀ j : Fin 3, Tendsto (fun y => horoCayley (g • J y))
      (FareySet.IdealTriangulation.vertexFilter j) (𝓝 ((standardAngle j).toCircle : ℂ)) := by
    refine fun j => Tendsto.mono_left ?_ (vertexFilter_le j)
    fin_cases j
    · refine (tendsto_horoCayley_neg_one h0).trans (le_of_eq (congrArg 𝓝 ?_))
      simp [standardAngle, Real.Angle.toCircle_coe]
    · refine (tendsto_horoCayley_one (tendsto_atTop_mono (fun y => ?_) h1)).trans
        (le_of_eq (congrArg 𝓝 (by simp [standardAngle])))
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    · have h : (-1 : ℂ) + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
      refine ((h2.sub_const Complex.I).div (h2.add_const Complex.I) h).trans
        (le_of_eq (congrArg 𝓝 ?_))
      rw [div_eq_iff h]
      simp [standardAngle, Real.Angle.toCircle_coe, mul_add]
      ring
  have hsign := (T.localSign_lift_eq_one_iff_sbtw f (p := p) (d := fun z => horoCayley (g • z))
    (injective_horoCayley.comp (MulAction.injective g)) (fun z => norm_horoCayley_lt_one _)
    (L := J) (continuous_horoCayley.comp ((continuous_const_smul g).comp hJ.1)) hJ.2
    (fun h => sbtw_irrefl_left (h ▸ hs)) (fun h => sbtw_irrefl_right (h ▸ hs))
    (fun h => sbtw_irrefl_left_right (h ▸ hs)) hlim hw0 hw1 hw2).2 hs
  have hop : IsOrientationPreservingAt (fun w => horoCayley (g • J (complexTriangle w))) w := by
    by_contra h
    rw [Complex.localSign, if_neg h] at hsign
    norm_num at hsign
  refine IsOrientationPreservingAt.of_comp_left (g := fun w => horoCayley (g • ofComplex w))
    (f := fun w => ((J (complexTriangle w) : ℍ) : ℂ)) (U := {w | 0 < w.im}) ?_
    (isOrientationPreservingAt_horoCayley_smul g _) isOpen_upperHalfPlaneSet ?_ ?_
    (J (complexTriangle w)).im_pos ?_
  · simpa only [Function.comp_def, ofComplex_apply] using hop
  · exact fun z hz => (isOrientationPreservingAt_horoCayley_smul g ⟨z, hz⟩).1.continuousWithinAt
  · intro z hz z' hz' h
    have h' := MulAction.injective g (injective_horoCayley h)
    rw [ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz'] at h'
    exact congrArg UpperHalfPlane.coe h'
  · exact continuous_coe.continuousAt.comp (hJ.1.continuousAt.comp
      (continuousAt_complexTriangle hw0 hw1 hw2))

end FurtherTheory
