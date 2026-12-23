/-
Surgery on the binding of an open book framed by its pages: the fibration of the result.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.Lemmas.FloerAnalysis.CobordismMaps.SurgeryTriangle
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.ForwardField
import Canon.Manifold3.Contact
import Canon.Lemmas.Knot.TubeScaleOrientation
import Canon.Lemmas.Knot.TubeUnique

/-!
# Surgery on the binding of an open book

Let `K` be the connected binding of an open book with angle `π` and `T` a tube whose angle is `π`.
In the manifold surgered along the framing of `T` the angle is minus the longitude of the dual
tube, so it extends over the dual knot as a submersion to the circle.  A field that crosses its
fibres completes the data of a surgery on the binding.

## Main definition

* `FurtherProofs.ContactClass.dualAngle`: the extended angle.

## Main result

* `FurtherProofs.ContactClass.nonempty_bindingSurgery`: the surgery exists.
-/

open Set Filter FloerAnalysis HeegaardFloer Knot.Tube
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

section Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1}

/-- A tube is made so thin that it avoids a given point off the knot. -/
theorem exists_notMem_closedTube_scale (T : Knot.Tube K) {w : M} (hw : w ∉ range (K 0)) :
    ∃ (c : ℝ) (hc : 0 < c), w ∉ (T.scale c hc.ne').closedTube := by
  by_cases h : w ∈ range (T 0)
  · obtain ⟨p, rfl⟩ := h
    have hp : 0 < ‖p.2‖ := norm_pos_iff.2 fun h0 => hw (T.apply_mem_range_core_iff.2 h0)
    refine ⟨‖p.2‖ / 2, half_pos hp, fun hm => ?_⟩
    obtain ⟨q, hq, hqp⟩ := (T.scale _ (half_pos hp).ne').mem_closedTube_iff_one.1 hm
    have h1 : ((‖p.2‖ / 2 : ℝ) : ℂ) * q.2 = p.2 :=
      (T.injective (s := q.1) (t := p.1) (w := _) (w' := p.2) hqp).2.1
    have h2 := congrArg norm h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hp).le] at h2
    nlinarith
  · exact ⟨1, one_pos, fun hm => h (by
      obtain ⟨q, -, hq⟩ := (T.scale 1 one_pos.ne').mem_closedTube_iff_one.1 hm
      exact ⟨_, hq⟩)⟩

end Thin

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {π : X.carrier → ℂ}

open scoped Classical in
/-- The angle `π` of the complement of the knot, read in the surgered manifold and extended over
the dual knot by minus the longitude. -/
def dualAngle (D : DualTube X X' T) (π : X.carrier → ℂ) (y : X'.carrier) : ℂ :=
  if h : ∃ t, D.knot 0 t = y then Complex.exp (-(h.choose : ℂ) * Complex.I) else π (D.toBase y)

/-- Off the dual knot the extended angle is the angle. -/
theorem dualAngle_of_notMem (D : DualTube X X' T) {y : X'.carrier} (hy : y ∉ range (D.knot 0)) :
    dualAngle D π y = π (D.toBase y) :=
  dif_neg hy

/-- In the dual tube the extended angle is minus the longitude. -/
theorem dualAngle_apply (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K π T) (p : ℝ × ℂ) :
    dualAngle D π (D.tube 0 p) = Complex.exp (-(p.1 : ℂ) * Complex.I) := by
  by_cases hp : p.2 = 0
  · have h : ∃ t, D.knot 0 t = D.tube 0 p := ⟨p.1, by rw [← D.tube.core, ← hp]⟩
    rw [dualAngle, dif_pos h]
    obtain ⟨-, -, k, hk⟩ := D.tube.injective (s := h.choose) (t := p.1) (w := 0) (w' := p.2)
      ((D.tube.core 0 _).trans h.choose_spec)
    rw [show (h.choose : ℝ) = p.1 + k * (2 * Real.pi) from le_antisymm (sub_le_iff_le_add'.1 hk.le)
        (le_sub_iff_add_le'.1 hk.ge),
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-k, by push_cast; ring⟩
  · rw [dualAngle_of_notMem D fun h => hp (D.tube.apply_mem_range_core_iff.1 h),
      ← dualPolarMap_log hp, D.toBase_dualPolarMap, dualTurn_apply, dualPolarMap,
      hT 0 _ _ (Complex.exp_ne_zero _), Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
    congr 1
    apply Complex.ext <;> simp [dualPolarMap]

/-- The extended angle is smooth. -/
theorem contMDiff_dualAngle (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K π T)
    (hπ : ∀ x ∉ range (K 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (dualAngle D π) := by
  intro y
  by_cases hy : y ∈ range (D.knot 0)
  · obtain ⟨t, rfl⟩ := hy
    rw [← D.tube.core 0 t]
    refine Manifold.contMDiffAt_of_comp_eventuallyEq
      (f' := fun q : ℝ × ℂ => Complex.exp (-(q.1 : ℂ) * Complex.I)) (by simp)
      (D.tube.contMDiff_self 0 _) (D.tube.mfderiv_self_bijective 0 _) ?_
      (Eventually.of_forall fun q => dualAngle_apply D hT q)
    exact ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).neg.mul
      contDiff_const).cexp).contMDiff).contMDiffAt
  · refine ((hπ _ fun h => hy ((D.toBase_mem_core_iff y).1 h)).comp y
      (D.contMDiffAt_toBase y hy)).congr_of_eventuallyEq ?_
    filter_upwards [(Knot.Tube.isOpen_compl_range D.knot 0).mem_nhds hy] with z hz
    exact dualAngle_of_notMem D hz

/-- The extended angle has norm one. -/
theorem norm_dualAngle (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K π T)
    (hπ : ∀ x ∉ range (K 0), ‖π x‖ = 1) (y : X'.carrier) : ‖dualAngle D π y‖ = 1 := by
  by_cases hy : y ∈ range (D.knot 0)
  · obtain ⟨t, rfl⟩ := hy
    rw [← D.tube.core 0 t, dualAngle_apply D hT, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I]
  · rw [dualAngle_of_notMem D hy]
    exact hπ _ fun h => hy ((D.toBase_mem_core_iff y).1 h)

/-- The extended angle is a submersion. -/
theorem mfderiv_dualAngle_ne_zero (D : DualTube X X' T) (hT : Manifold3.IsPageFramed K π T)
    (hπ : ∀ x ∉ range (K 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (y : X'.carrier) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (dualAngle D π) y ≠ 0 := by
  have hsm := contMDiff_dualAngle D hT fun x hx => (hπ x hx).1
  intro h0
  by_cases hy : y ∈ range (D.knot 0)
  · obtain ⟨t, rfl⟩ := hy
    have h := mfderiv_comp_apply t ((hsm _).mdifferentiableAt (by simp))
      (((D.knot.contMDiff 0) t).mdifferentiableAt (by simp)) (1 : ℝ)
    have he : dualAngle D π ∘ D.knot 0 = fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I) :=
      funext fun s => by rw [Function.comp_apply, ← D.tube.core 0 s, dualAngle_apply D hT]
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I))
        (Complex.exp (-(t : ℂ) * Complex.I) * (-1 * Complex.I)) t :=
      ((Complex.ofRealCLM.hasDerivAt.neg).mul_const Complex.I).cexp
    rw [he, mfderiv_eq_fderiv, h0] at h
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (hd.deriv.symm.trans h)
  · have hx : D.toBase y ∉ range (K 0) := fun h => hy ((D.toBase_mem_core_iff y).1 h)
    have he : dualAngle D π =ᶠ[𝓝 y] π ∘ D.toBase := by
      filter_upwards [(Knot.Tube.isOpen_compl_range D.knot 0).mem_nhds hy] with z hz
      exact dualAngle_of_notMem D hz
    have hl := D.isLocalDiffeomorphAt_toBase hy
    rw [he.mfderiv_eq, mfderiv_comp y ((hπ _ hx).1.mdifferentiableAt (by simp))
      (hl.mdifferentiableAt (by simp))] at h0
    refine (hπ _ hx).2 ?_
    ext v
    obtain ⟨u, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact congrArg (fun A => A u) h0

/-- The page framing of a tube is that of the thinner tubes. -/
theorem isPageFramed_scale (hT : Manifold3.IsPageFramed K π T) {c : ℝ} (hc : 0 < c) :
    Manifold3.IsPageFramed K π (T.scale c hc.ne') := fun i t w hw => by
  rw [Knot.Tube.scale_apply, hT i t _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hw), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]

/-- **Surgery on the binding.**  The connected binding of an open book has a surgery framed by the
pages, with the fibration and a normal field. -/
theorem nonempty_bindingSurgery
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook X.orientation K π)
    (hw : X.basepoint ∉ range (K 0)) : Nonempty (BindingSurgery X K π) := by
  have hK : ∀ x ∉ range (K 0), x ∉ ⋃ i, range (K i) := fun x hx h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hx (by rwa [Subsingleton.elim i 0] at hi)
  obtain ⟨T₀, hT₀, hπ₀⟩ := hB.2.2
  obtain ⟨c, hc, hwc⟩ := exists_notMem_closedTube_scale T₀ hw
  have hT := Knot.Tube.scale_preservesOrientation hT₀ hc
  have hπ : Manifold3.IsPageFramed K π (T₀.scale c hc.ne') := isPageFramed_scale hπ₀ hc
  obtain ⟨X₀, ⟨D⟩⟩ := exists_dualTube _ hT hw
  have hsm := contMDiff_dualAngle D hπ fun x hx => (hB.1 x (hK x hx)).1
  have h1 := norm_dualAngle D hπ fun x hx => (hB.1 x (hK x hx)).2.1
  have h2 := mfderiv_dualAngle_ne_zero D hπ
    fun x hx => ⟨(hB.1 x (hK x hx)).1, (hB.1 x (hK x hx)).2.2⟩
  obtain ⟨Y, hY, hpos⟩ := exists_forwardField hsm h1 h2
  exact ⟨{
    result := X₀
    cobordism := traceCobordism _ D hwc
    tube := ⟨_, hπ⟩
    cylinder := traceCylinder _
    isTwoHandle := isTwoHandle_traceCobordism D hT hwc
    fibration := dualAngle D π
    isExtended := ⟨hsm, fun x => ⟨h1 x, h2 x⟩, fun x hx x₀ h => by
      obtain ⟨rfl, -⟩ := eq_symm_of_outEnd_eq D hx h
      rw [dualAngle_of_notMem D, D.toBase.apply_symm_apply]
      rw [← D.toBase_mem_core_iff, D.toBase.apply_symm_apply]
      rintro ⟨t, rfl⟩
      exact hx (Knot.Tube.mem_closedTube_iff_one _ |>.2 ⟨(t, 0), by simp, Knot.Tube.core _ 0 t⟩)⟩
    normal := ⟨Y, ⟨hY.continuous, fun x h0 => by
      have h := hpos x
      rw [h0, map_zero] at h
      have h' : 0 < (starRingEnd ℂ (dualAngle D π x) * (0 : ℂ)).im := h
      rw [mul_zero, Complex.zero_im] at h'
      exact lt_irrefl 0 h', fun x hx => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim⟩, hpos⟩ }⟩

end FurtherProofs.ContactClass
