/-
Coherent orientations for the real plane and the twisted cylinder.
-/
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Family
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty

/-!
# Orientations for the twisted bigon

The cylinder is totally real: a complex linear map depending smoothly on the point carries its
tangent planes to `ℝ²`.  So the standard path is tamed for the two subsets, they are framed, and
coherent orientations exist.

## Main results

* `FloerTheory.ContactIndependence.TwistedBigon.nonempty_coherentOrientation_standardPath`: coherent
  orientations of the standard path exist.
-/

open Set Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.ContactIndependence.TwistedBigon

/-- The complex linear frame `(a, b) ↦ i (z a, z̄ b - w a)` at the point `(z, w)`. -/
def cylinderFrame (x : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![(Complex.I * x 0) • ContinuousLinearMap.proj 0,
    (Complex.I * conj (x 0)) • ContinuousLinearMap.proj 1 -
      (Complex.I * x 1) • ContinuousLinearMap.proj 0]

/-- Its inverse on the cylinder, `(a, b) ↦ -i (z̄ a, w a + z b)`. -/
def cylinderCoframe (x : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![(-Complex.I * conj (x 0)) • ContinuousLinearMap.proj 0,
    (-Complex.I * x 1) • ContinuousLinearMap.proj 0 +
      (-Complex.I * x 0) • ContinuousLinearMap.proj 1]

theorem cylinderFrame_apply (x v : Fin 2 → ℂ) : cylinderFrame x v =
    ![Complex.I * x 0 * v 0, Complex.I * conj (x 0) * v 1 - Complex.I * x 1 * v 0] := by
  funext k
  fin_cases k <;> simp [cylinderFrame]

theorem cylinderCoframe_apply (x v : Fin 2 → ℂ) : cylinderCoframe x v =
    ![-Complex.I * conj (x 0) * v 0, -Complex.I * x 1 * v 0 + -Complex.I * x 0 * v 1] := by
  funext k
  fin_cases k <;> simp [cylinderCoframe]

theorem cylinderFrame_inverse {x : Fin 2 → ℂ} (hx : x ∈ twistedCylinder) (v : Fin 2 → ℂ) :
    cylinderFrame x (cylinderCoframe x v) = v ∧ cylinderCoframe x (cylinderFrame x v) = v := by
  have h : x 0 * conj (x 0) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx.1]; simp
  constructor <;> funext k <;> fin_cases k <;>
    simp [cylinderFrame_apply, cylinderCoframe_apply]
  · linear_combination v 0 * h - (x 0 * conj (x 0) * v 0) * Complex.I_mul_I
  · linear_combination v 1 * h - (x 0 * conj (x 0) * v 1) * Complex.I_mul_I
  · linear_combination v 0 * h - (x 0 * conj (x 0) * v 0) * Complex.I_mul_I
  · linear_combination v 1 * h - (x 0 * conj (x 0) * v 1) * Complex.I_mul_I

/-- The coframe makes the tangent vectors of the cylinder real. -/
theorem mem_tangentVectors_twistedCylinder_iff {x : Fin 2 → ℂ} (hx : x ∈ twistedCylinder)
    (v : Fin 2 → ℂ) :
    v ∈ tangentVectors twistedCylinder x ↔ cylinderCoframe x v ∈ realVectors 2 := by
  rw [tangentVectors_twistedCylinder hx]
  simp only [realVectors, mem_ofPred, Fin.forall_fin_two, cylinderCoframe_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;>
    simp [Complex.mul_re, Complex.mul_im] at h0 h1 ⊢ <;> linarith

theorem image_cylinderFrame {x : Fin 2 → ℂ} (hx : x ∈ twistedCylinder) :
    cylinderFrame x '' realVectors 2 = tangentVectors twistedCylinder x := by
  ext v
  rw [mem_tangentVectors_twistedCylinder_iff hx]
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ (cylinderFrame_inverse hx w).2.symm ▸ hw,
    fun h => ⟨_, h, (cylinderFrame_inverse hx v).1⟩⟩

theorem contDiff_cylinderFrame :
    ContDiff ℝ ∞ fun x => (cylinderFrame x).restrictScalars ℝ := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', cylinderFrame_apply]
  refine contDiff_pi.2 fun k => ?_
  have h0 : ContDiff ℝ ∞ fun x : Fin 2 → ℂ => x 0 := contDiff_apply ℝ ℂ 0
  have h1 : ContDiff ℝ ∞ fun x : Fin 2 → ℂ => x 1 := contDiff_apply ℝ ℂ 1
  fin_cases k
  · exact (contDiff_const.mul h0).mul contDiff_const
  · exact ((contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp h0)).mul
      contDiff_const).sub ((contDiff_const.mul h1).mul contDiff_const)

/-- At a crossing the cylinder is the imaginary plane. -/
theorem crossing_cases {x : Fin 2 → ℂ} (hx : x ∈ realPlane ∩ twistedCylinder) :
    (x 0 = 1 ∨ x 0 = -1) ∧ x 1 = 0 := by
  rw [realPlane_inter_twistedCylinder] at hx
  rcases hx with rfl | rfl <;> simp

/-- The real plane and the cylinder with the frames of the identity and of `cylinderFrame`. -/
def framing : FramedTori (d := 2) realPlane twistedCylinder where
  frameα _ := ContinuousLinearMap.id ℂ _
  frameβ := cylinderFrame
  angle x _ := -(x 0).re * (π / 2)
  bijective_α _ _ := Function.bijective_id
  bijective_β x hx := ⟨fun v w h => by
      simpa [(cylinderFrame_inverse hx _).2] using congrArg (cylinderCoframe x) h,
    fun v => ⟨_, (cylinderFrame_inverse hx v).1⟩⟩
  image_α x hx := by
    rw [tangentVectors_realPlane hx]
    ext v
    simp [realVectors, realPlane, Fin.forall_fin_two]
  image_β x hx := image_cylinderFrame hx
  smooth_α γ s hγ _ v b hb := by
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hγ b hb, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_const
  smooth_β γ s hγ _ v b hb := by
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hγ b hb, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact (contMDiffWithinAt_iff_contDiffWithinAt.2
      ((contDiff_cylinderFrame.clm_apply contDiff_const).contDiffAt.comp_contDiffWithinAt b
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (hγ b hb))))
  isGeneric x hx k n h := by
    have hn : (2 * n + 1 : ℤ) = 0 ∨ (2 * n - 1 : ℤ) = 0 := by
      rcases (crossing_cases hx).1 with e | e <;> simp [e] at h <;> field_simp at h
      · exact Or.inl (by exact_mod_cast (by linarith : (2 * n + 1 : ℝ) = 0))
      · exact Or.inr (by exact_mod_cast (by linarith : (2 * n - 1 : ℝ) = 0))
    omega
  rotation x hx v := by
    have he : Complex.exp ((π : ℂ) / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    funext k
    rcases crossing_cases hx with ⟨e | e, e1⟩ <;> fin_cases k <;>
      simp [cylinderFrame_apply, e, e1, neg_mul, Complex.exp_neg, he, ← mul_assoc]

theorem extendsLocally_framing : framing.ExtendsLocally := by
  have h : ∀ (T : Set (Fin 2 → ℂ)) (g : (Fin 2 → ℂ) → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)),
      ContDiff ℝ ∞ (fun x => (g x).restrictScalars ℝ) → ExtendsLocallyAlong T g :=
    fun T g hg x _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, by simp [chartAt_self_eq],
      fun y => (g y).restrictScalars ℝ,
      hg.contDiffOn, fun z _ => ContinuousLinearMap.ext fun v => ?_⟩
    simp [chartDeriv, chartAt_self_eq]
    rfl
  exact ⟨h _ (fun _ => ContinuousLinearMap.id ℂ _) contDiff_const,
    h _ _ contDiff_cylinderFrame⟩

/-- The standard path is tamed for the two subsets. -/
theorem isTamedPath_standardPath : IsTamedPath realPlane twistedCylinder standardPath := by
  have hpath : IsAlmostComplexPath 𝓘(ℝ, Fin 2 → ℂ) standardPath := by
    refine ⟨fun s _ x v => ?_, ?_⟩
    · refine funext fun k => ?_
      show Complex.I * (Complex.I * (show Fin 2 → ℂ from v) k) = -(show Fin 2 → ℂ from v) k
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · intro b hb
      rw [Bundle.contMDiffWithinAt_totalSpace]
      refine ⟨((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))).comp
        contMDiff_snd).contMDiffAt.contMDiffWithinAt, ?_⟩
      simp only [trivializationAt_model_space_apply]
      exact (Gauge.mulI 2).contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt b
        ((contMDiff_snd_tangentBundle_modelSpace (Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)).comp
          contMDiff_snd).contMDiffAt.contMDiffWithinAt
  refine ⟨hpath, fun x => ?_⟩
  by_cases hx : x ∈ twistedCylinder
  · set A := (cylinderCoframe x).restrictScalars ℝ
    have hinj : ∀ v, A v = 0 → v = 0 := fun v h => by
      rw [← (cylinderFrame_inverse hx v).1, show cylinderCoframe x v = 0 from h, map_zero]
    have hA : ∀ v : Fin 2 → ℂ, A (Complex.I • v) = Complex.I • A v := fun v =>
      map_smul (cylinderCoframe x) _ _
    have hs := isTamingForm_standardForm 2
    refine ⟨(standardForm 2).bilinearComp A A, ⟨fun v w => hs.skew _ _, fun v w => ?_,
      fun v hv => ?_⟩, fun s _ v hv => ?_, fun hα v hv w hw => ?_, fun _ v hv w hw => ?_⟩
    · simp only [ContinuousLinearMap.bilinearComp_apply, hA, hs.map_smul_I]
    · simp only [ContinuousLinearMap.bilinearComp_apply, hA]
      exact hs.pos _ fun h => hv (hinj v h)
    · show 0 < standardForm 2 (A v) (A (Gauge.mulI 2 v))
      rw [show A (Gauge.mulI 2 v) = Complex.I • A v from hA v]
      exact hs.pos _ fun h => hv (hinj v h)
    · rw [tangentVectors_realPlane hα] at hv hw
      obtain ⟨e | e, e1⟩ := crossing_cases ⟨hα, hx⟩ <;>
        simp [standardForm_two, A, cylinderCoframe_apply, e, e1, Complex.inner,
          hv.1, hv.2, hw.1, hw.2]
    · exact isIsotropicReal_standardForm _ _
        ((mem_tangentVectors_twistedCylinder_iff hx v).1 hv)
        ((mem_tangentVectors_twistedCylinder_iff hx w).1 hw)
  · refine ⟨standardForm 2, isTamingForm_standardForm 2, fun s _ v hv => ?_,
      fun hα v hv w hw => ?_, fun h => absurd h hx⟩
    · exact (isTamingForm_standardForm 2).pos v hv
    · rw [tangentVectors_realPlane hα] at hv hw
      exact isIsotropicReal_standardForm v w (Fin.forall_fin_two.2 hv) (Fin.forall_fin_two.2 hw)

/-- **Coherent orientations of the standard path exist.** -/
theorem nonempty_coherentOrientation_standardPath :
    Nonempty (CoherentOrientation ({standardPath} : Set (EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ)
      (Fin 2 → ℂ))) realPlane twistedCylinder) :=
  nonempty_coherentOrientation extendsLocally_framing fun _ hJ => hJ ▸ isTamedPath_standardPath

end FloerTheory.ContactIndependence.TwistedBigon
